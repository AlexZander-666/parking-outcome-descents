import Lucky46.Input

namespace Lucky46

/-- The small counters are unary. Increment, saturated predecessor and testing
    whether the head is at the zero mark are single local actions. -/
inductive Bin | plus | minus | eq | le
  deriving DecidableEq, Repr

def Bin.meaning : Bin → ℕ → ℕ → ℕ
  | .plus, a,b => a+b
  | .minus,a,b => a-b
  | .eq,   a,b => if a=b then 1 else 0
  | .le,   a,b => if a≤b then 1 else 0

def shiftUnary (up : Bool) : ℕ → ℕ → Meter
  | a, 0 => ⟨a,1⟩
  | a, b+1 =>
    let r := shiftUnary up a b
    ⟨if up then r.val+1 else r.val-1,r.ticks+2⟩

lemma shift_spec (up : Bool) (a b : ℕ) :
    shiftUnary up a b = ⟨if up then a+b else a-b,1+2*b⟩ := by
  induction b with
  | zero => simp [shiftUnary]
  | succ b ih =>
    cases up <;> simp [shiftUnary,ih] <;> omega

def Bin.perform : Bin → ℕ → ℕ → Meter
  | .plus, a,b => shiftUnary true a b
  | .minus,a,b => shiftUnary false a b
  | .le,   a,b =>
    let z := shiftUnary false a b
    ⟨if z.val=0 then 1 else 0,z.ticks+1⟩
  | .eq,   a,b =>
    let u := shiftUnary false a b
    let v := shiftUnary false b a
    ⟨if u.val=0 ∧ v.val=0 then 1 else 0,u.ticks+v.ticks+3⟩

theorem Bin.perform_spec (f : Bin) (a b : ℕ) :
    (f.perform a b).val = f.meaning a b := by
  cases f <;> simp [perform,shift_spec,meaning] <;> split_ifs <;> omega

theorem Bin.perform_cost {a b w : ℕ} (f : Bin) (ha : a ≤ w) (hb : b ≤ w) :
    (f.perform a b).ticks ≤ 5*(w+1) := by
  cases f <;> simp [perform,shift_spec] <;> omega

inductive Reg | n | m | s | e | k | a | i | j
  deriving DecidableEq, Repr

abbrev Env := Reg → ℕ

def initial (n : ℕ) (u : Addr) : Env
  | .n => n
  | .m => u.m
  | .s => u.s
  | .e => if u.e then 1 else 0
  | .k => u.k
  | _ => 0

def bindReg (ρ : Env) (r : Reg) (x : ℕ) : Env := fun key ↦ if key = r then x else ρ key
def Small (n : ℕ) (ρ : Env) := ∀ key, ρ key ≤ n+1

lemma initial_small {n : ℕ} {u : Addr} (hi : inside n (n+1) u) :
    Small n (initial n u) := by
  obtain ⟨hm,hs,hk⟩ := hi
  intro key
  cases key <;> simp [initial] <;> first | omega | split <;> omega

lemma Small.put_le {n x : ℕ} {ρ : Env} (h : Small n ρ) (r : Reg) (hx : x < n+1) :
    Small n (bindReg ρ r x) := by
  intro key
  unfold bindReg
  split
  · exact hx.le
  · exact h key

theorem unary_room (n : ℕ) : 4*(n+1) ≤ width n := by
  unfold width
  rcases n with _|n
  · decide
  · have : (n+1+1)*(n+1+1)+4 = n*n+4*(n+1+1) := by ring
    omega

end Lucky46
