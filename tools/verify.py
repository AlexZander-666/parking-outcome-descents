"""Offline, serial Lean verification. Requires locked, built dependencies."""
import os, pathlib, sys, json, re, subprocess, hashlib, shutil
from pathlib import Path
if not __debug__: raise RuntimeError("Run without -O")
base=Path(__file__).resolve().parents[1]
formal=base/'formal'
out=Path(sys.argv[1]).resolve()
out.mkdir(exist_ok=False)
cold=out/'cold'
(cold/'Lucky46').mkdir(parents=True)
packages=Path(os.environ.get('LUCKY46_PACKAGES',formal/'.lake/packages')).resolve()
binpath=Path(os.getenv('LUCKY46_LEAN_BIN',Path.home()/'.elan/toolchains'/ (formal/'lean-toolchain').read_text().strip().replace('/','--').replace(':','---')/'bin')).resolve()
env={**os.environ,'TMPDIR':str(out),'LEAN_NUM_THREADS':'1','OMP_NUM_THREADS':'1','OPENBLAS_NUM_THREADS':'1','GIT_OPTIONAL_LOCKS':'0'}
def digest(path):return hashlib.sha256(path.read_bytes()).hexdigest()
def run(*args,wd=cold):
 c=subprocess.run(list(map(str,args)),cwd=wd,env=env,capture_output=True,text=True)
 print(Path(args[0]).name,*args[1:],'exit',c.returncode,flush=True)
 if c.returncode or c.stderr:
  print(c.stdout,c.stderr);raise SystemExit(1)
 return c.stdout
print(run(binpath/'lean','--version').strip())
libs=[]
for p in json.loads((formal/'lake-manifest.json').read_text())['packages']:
 dep=packages/p['name']
 assert run('git','rev-parse','HEAD',wd=dep).strip()==p['rev']
 print('pin',p['name'],p['rev'])
 lib=dep/'.lake/build/lib/lean'
 if lib.is_dir():libs.append(lib)
env['LEAN_PATH']=os.pathsep.join(map(str,[cold,*libs]))
files={'.'.join(f.relative_to(formal).with_suffix('').parts):f for f in formal.rglob('*.lean') if '.lake' not in f.parts}
hashes={k:digest(f) for k,f in files.items()}
seen=[]
def build(k):
 if k in seen:return
 f=files[k]
 assert not re.search(r'\b(sorry|admit|native_decide|axiom|extern|unsafe|implemented_by|run_tac)\b',f.read_text())
 for mod in re.findall(r'^import (Lucky46[.\w]*)$',f.read_text(),re.M):build(mod)
 rel=f.relative_to(formal)
 shutil.copyfile(f,cold/rel)
 assert not run(binpath/'lean','-j1','-DwarningAsError=true','-o',rel.with_suffix('.olean'),rel).strip()
 print('source',k,hashes[k])
 seen.append(k)
build('Lucky46.Edition')
assert len(seen)==len(set(seen))==len(files) and set(seen)==files.keys()
assert all(m=='Lucky46' or m.startswith('Lucky46.') for m in seen)
print('total modules',len(seen),flush=True)
kernel=run(binpath/'leanchecker','-v','Lucky46')
(out/'kernel.log').write_text(kernel)
replayed=re.findall(r'^replaying (\S+)$',kernel,re.M)
assert len(replayed)==len(files) and set(replayed)==files.keys()
print('kernel replay PASS',len(replayed))
import collections
decls={}
for f in [cold/'Lucky46.lean',*sorted((cold/'Lucky46').glob('*.lean'))]:
 assert f.read_bytes()==(formal/f.relative_to(cold)).read_bytes()
 stack=[]
 for i,s in enumerate(f.read_text().splitlines(),1):
  if s.startswith('namespace '):stack.append(s.split()[1])
  if s.startswith('end '):assert stack.pop()==s.split()[1]
  m=re.match(r'^(?:@\[simp\] )?(def|abbrev|inductive|structure|lemma|theorem) (\S+)',s)
  if not m:continue
  k,n=m.groups(); name='.'.join(stack+[n])
  assert name not in decls
  decls[name]=(k,str(f.relative_to(cold)),i)
print(collections.Counter(x[0] for x in decls.values()))
(out/'declarations.json').write_text(json.dumps(decls,indent=1))
src='import Lucky46.Edition\nexample : Lucky46.Statement := Lucky46.verified\nset_option pp.universes true\nset_option pp.explicit true\n'
for n,(k,f,i) in decls.items():
 src+='#check @'+n+'\n#print axioms '+n+'\n'
 if k not in ('theorem','lemma'):src+='#print '+n+'\n'
(cold/'FullAudit.lean').write_text(src)
raw=run(binpath/'lean','-j1','-DwarningAsError=true','FullAudit.lean')
(out/'full.log').write_text(raw)
def parse(s):
 seen={}
 for n,ax in re.findall(r"^'([^'\n]+(?:'[^'\n]*)*)' (?:does not depend on any axioms|depends on axioms:\s*\[([^\]]*)\])",s,re.M):
  a=set(x.strip() for x in ax.split(',') if x.strip())
  if n in seen or not a <= {'propext','Classical.choice.{u}','Quot.sound.{u}'}:raise ValueError((n,a))
  seen[n]=a
 if list(seen)!=list(decls): raise ValueError((decls.keys()-seen.keys(),seen.keys()-decls.keys()))
 return seen
entries=parse(raw)
print('COVERED',len(entries),'BASE',sorted(set.union(*entries.values())))
for replacement in ['depends on axioms: [propext,\n sorryAx]', 'depends on axioms: [propext', 'OMITTED']:
 bad=re.sub(r'depends on axioms:\s*\[[^\]]*\]',replacement,raw,count=1)
 try:parse(bad)
 except ValueError:print('REJECT',repr(replacement))
 else:raise ValueError('missed mutant')
assert all(hashes[k]==digest(p)==digest(cold/p.relative_to(formal)) for k,p in files.items())
positions=[]
for name in decls:
 matches=list(re.finditer(r'^@?'+re.escape(name)+r'(?:\.\{[^\n]*?\})? :',raw,re.M))
 assert matches, name
 positions.append(matches[0].start())
assert positions==sorted(positions)
print('type records and axiom order PASS',len(decls))
print('verified : Statement PASS')
shutil.copyfile(base/'tools/Run.lean',cold/'Run.lean')
print(run(binpath/'lean','-j1','-DwarningAsError=true','--run','Run.lean','101'))
