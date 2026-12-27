import Lucky46.Memory

namespace Lucky46

/-- A summand has at most one input-bit test and at most two earlier table operands. -/
inductive Op where
  | zero
  | one
  | copy (test : Bool) (x : ℕ) (src : Addr)
  | prod (test : Bool) (x : ℕ) (left right : Addr)
  deriving Repr

abbrev Code := List Op

def gate (I : Mask) (g : Bool) (x : ℕ) := if g then I x else true

def Op.value (I : Mask) (R : Valuation) : Op → ℕ
  | .zero => 0
  | .one => 1
  | .copy g x a => if gate I g x then R a else 0
  | .prod g x a b => if gate I g x then R a * R b else 0

def Op.safe (n m : ℕ) : Op → Prop
  | .zero | .one => True
  | .copy _ x i => x < n ∧ inside n m i
  | .prod _ x i j => x < n ∧ inside n m i ∧ inside n m j

def run (I : Mask) (R : Valuation) (p : Code) : ℕ := (p.map (Op.value I R)).sum
def Safe (n m : ℕ) (p : Code) := ∀ o ∈ p, Op.safe n m o
def batch (n : ℕ) (body : ℕ → Code) : Code := (List.range n).flatMap body

variable {m n N k : ℕ} {b : ℕ → Code} {p : Code} {R F : Valuation}

lemma run_batch (I : Mask) (R : Valuation) (n : ℕ) (b : ℕ → Code) :
    run I R (batch n b) = ∑ u ∈ Finset.range n, run I R (b u) := by
  induction n with
  | zero => simp [run,batch]
  | succ n ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [run,batch,List.range_succ]

lemma length_batch (h : ∀ j < n, (b j).length ≤ k) : (batch n b).length ≤ n*k := by
  induction n with
  | zero => simp [batch]
  | succ n ih =>
    have old := ih (fun j hj ↦ h j (by omega))
    rw [Nat.succ_mul]
    simpa [batch,List.range_succ] using Nat.add_le_add old (h n (by omega))

lemma safe_batch (h : ∀ j < n, Safe N m (b j)) : Safe N m (batch n b) :=
  fun o ho ↦
    let ⟨j,hj,hop⟩ := List.mem_flatMap.mp ho
    h j (List.mem_range.mp hj) o hop

lemma run_congr (I : Mask) (hs : Safe n m p) (h : Agrees n m R F) :
    run I R p = run I F p := by
  apply congrArg List.sum
  refine List.map_congr_left (fun o ho ↦ ?_)
  have ok := hs o ho
  cases o with
  | zero | one => rfl
  | copy g x i => simp only [Op.value, h i ok.2]
  | prod g x i j => simp only [Op.value, h i ok.2.1, h j ok.2.2]

end Lucky46

