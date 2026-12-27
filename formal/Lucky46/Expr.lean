import Lucky46.Digits

namespace Lucky46

/-- A fixed finite syntax for the index and guard computation. Constants
    are bits. All other data come from the eight small loop registers. -/
inductive Expr where
  | get (r : Reg)
  | bit (b : Bool)
  | bin (f : Bin) (x y : Expr)
  | pick (t x y : Expr)
  deriving Repr

namespace Expr

def val (ρ : Env) : Expr → ℕ
  | .get r => ρ r
  | .bit b => if b then 1 else 0
  | .bin f x y => f.meaning (val ρ x) (val ρ y)
  | .pick t x y => if val ρ t = 1 then val ρ x else val ρ y

def size : Expr → ℕ
  | .get _ | .bit _ => 1
  | .bin _ x y => x.size+y.size+1
  | .pick t x y => t.size+x.size+y.size+1

/-- Linear size bound for every operand. It includes the unchosen arm. -/
def factor : Expr → ℕ
  | .get _ | .bit _ => 1
  | .bin .plus x y => x.factor + y.factor
  | .bin _ x y => max x.factor y.factor
  | .pick t x y => max t.factor (max x.factor y.factor)

lemma factor_pos (e : Expr) : 0 < e.factor := by
  induction e with
  | get | bit => exact Nat.zero_lt_one
  | bin f x y hx hy => cases f <;> simp only [factor] <;> omega
  | pick t x y ht hx hy => simp only [factor]; omega

variable {ρ : Env} {n : ℕ} {e : Expr}

lemma val_le (h : Small n ρ) (e : Expr) : val ρ e ≤ e.factor*(n+1) := by
  induction e with
  | get r => simpa [val,factor] using h r
  | bit b => cases b <;> simp [val,factor]
  | bin f x y hx hy =>
    have bx := hx.trans (Nat.mul_le_mul_right _ (le_max_left x.factor y.factor))
    have hp : 0 < max x.factor y.factor * (n+1) := (Nat.mul_pos (x.factor_pos.trans_le (le_max_left _ y.factor))
      (Nat.succ_pos n))
    cases f <;> simp only [val,Bin.meaning,factor,Nat.add_mul] <;> first | omega | split <;> omega
  | pick t x y _ hx hy =>
    simp only [val,factor]
    split
    · exact hx.trans (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_left _ _)))
    · exact hy.trans (Nat.mul_le_mul_right _ (le_max_of_le_right (le_max_right _ _)))

lemma fits (h : Small n ρ) (he : e.factor ≤ 4) : val ρ e ≤ width n :=
  (val_le h _).trans ((Nat.mul_le_mul_right _ he).trans (unary_room _))

/-- Slice allowance covers movement, copying and the unary binary operation.
    Evaluation uses the same three fixed child slots for a selection. -/
def unit (w : ℕ) := 32*(w+1)

def meter (w : ℕ) (ρ : Env) : Expr → Meter
  | .get r => ⟨ρ r,unit w⟩
  | .bit b => ⟨if b then 1 else 0,unit w⟩
  | .bin f x y =>
    let a := meter w ρ x
    let b := meter w ρ y
    let z := f.perform a.val b.val
    ⟨z.val,a.ticks+b.ticks+z.ticks+20*(w+1)⟩
  | .pick t x y =>
    let u := meter w ρ t
    let a := meter w ρ x
    let b := meter w ρ y
    ⟨if u.val=1 then a.val else b.val,u.ticks+a.ticks+b.ticks+unit w⟩

@[simp] theorem meter_exact (w : ℕ) (ρ : Env) (e : Expr) : (meter w ρ e).val = val ρ e := by
  induction e <;> simp_all only [meter,val,Bin.perform_spec]

theorem meter_bound (h : Small n ρ) (he : e.factor ≤ 4) :
    (meter (width n) ρ e).ticks ≤ e.size * unit (width n) := by
  induction e with
  | get | bit => simp [meter,size]
  | bin f x y hx hy =>
    have lim : x.factor ≤ 4 ∧ y.factor ≤ 4 := by
      cases f <;> simp only [factor] at he <;> omega
    have ha := hx lim.1
    have hb := hy lim.2
    have hz := f.perform_cost (fits h lim.1) (fits h lim.2)
    simp only [meter,meter_exact,size,Nat.add_mul,Nat.one_mul]
    unfold unit at *
    omega
  | pick t x y ht hx hy =>
    simp only [factor,max_le_iff] at he
    simp only [meter,size,Nat.add_mul,Nat.one_mul]
    exact Nat.add_le_add_right (Nat.add_le_add
      (Nat.add_le_add (ht he.1) (hx he.2.1)) (hy he.2.2)) _

end Expr
end Lucky46
