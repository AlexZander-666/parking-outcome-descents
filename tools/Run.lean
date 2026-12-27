import Lucky46
open Lucky46

def label : Pat → String
  | .p123 => "123"
  | .p132 => "132"
  | .p213 => "213"
  | .p231 => "231"
  | .p312 => "312"
  | .p321 => "321"

def outputWord (v : List Bool) : String :=
  String.ofList (v.reverse.map fun b ↦ if b then '1' else '0')

/-- Print big-endian fixed-width coefficients. The first two columns are
    the input and the pattern. An optional list of inputs shares one import. -/
def main (args : List String) : IO Unit := do
  if args.isEmpty then throw (IO.userError "expected at least one bit vector")
  for s in args do
    if s.isEmpty || s.toList.any (fun c ↦ c != '0' && c != '1') then
      throw (IO.userError "expected a nonempty binary string")
    let bits := s.toList.map (· == '1')
    let r := machine bits
    for item in r.result do
      IO.println (String.intercalate " " ([s,label item.1] ++ item.2.map outputWord))
