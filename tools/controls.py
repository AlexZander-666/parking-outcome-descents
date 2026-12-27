from itertools import permutations,product,combinations
from collections import defaultdict
def actual(n,I):
 out=set()
 for p in product(range(n),repeat=n):
  w=[0]*n; hit=set()
  for x,s in enumerate(p,1):
   j=next((i for i in range(s,n) if w[i]==0),None)
   if j is None:break
   w[j]=x
   if j==s:hit.add(x)
  else:
   if hit==I:out.add(tuple(w))
 return out
def need(w):return {w[0]}|{b for a,b in zip(w,w[1:]) if a>b}
def tops(w):return {a for a,b in zip(w,w[1:]) if a>b}
def no(w,p):return all(tuple(sorted(t).index(x)+1 for x in t)!=p for t in combinations(w,3))
for n in range(1,6):
 P=list(permutations(range(1,n+1)))
 for bits in product((0,1),repeat=n):
  I={i for i,b in enumerate(bits,1) if b}
  A=actual(n,I)
  assert A=={w for w in P if need(w)<=I}
  assert A=={w for w in P if set(w)-I<=tops(w[::-1])}
  if n==3 and I=={1,3}:
   print('101',sorted(A))
   assert (1,3,2) not in A and (1,3,2)[0] in I
   assert not tops((3,1,2)[::-1])<=I and tops((1,3,2)[::-1])<=I
   print('wrong direction rejects 312, admits 132')
  if n==4 and I=={1,2}:
   for a,b in [(0,1),(1,1)]:
    tails=[]
    for z in permutations((3,4)):
     y=list(z);y.insert(b,2);y.insert(a,1)
     assert no(y,(3,2,1))
     if tuple(y) in A:tails.append(y)
    print('321',a,b,tails)
    assert len(tails)==(2 if a==0 else 0)
print('PASS all masks, n=1..5')
