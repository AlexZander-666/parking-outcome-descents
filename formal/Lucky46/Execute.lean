import Lucky46.Binary

namespace Lucky46

/-- Space for one result, address component or loop digit. -/
def width (n : ℕ) := (n+1)*(n+1)+4

lemma count_fits (n : ℕ) : n.factorial < 2^(width n) :=
  (factorial_bits n).trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _))

lemma index_fits (n : ℕ) : 4*(n+1)+4 < 2^(width n) := by
  have h := Nat.lt_two_pow_self (n := (n+1)*(n+1))
  have hn : n+1 ≤ (n+1)*(n+1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  rw [width,pow_add]
  norm_num
  omega

def Op.binary (I : Mask) (R : Valuation) (w : ℕ) : Op → Meter
  | .zero => ⟨0,w⟩
  | .one => ⟨1,w⟩
  | .copy g x i => ⟨if gate I g x then R i else 0,w⟩
  | .prod g x i j =>
    let prod := school w w (if gate I g x then R i else 0) (R j)
    ⟨prod.val, prod.ticks + w⟩

/-- A single accumulator per word. Only addresses in the op are read. -/
def execute (I : Mask) (R : Valuation) (w : ℕ) : Code → Meter
  | [] => ⟨0,w⟩
  | o::os =>
    let term := o.binary I R w
    let tail := execute I R w os
    let z := ripple w term.val tail.val 0
    ⟨z.val,term.ticks + tail.ticks + z.ticks⟩

variable {n m w : ℕ} {I : Mask} {R : Valuation} {π : Pat} {p : Code} {o : Op} {u : Addr}

def Fits (n m w : ℕ) (R : Valuation) := ∀ i, inside n m i → R i < 2^w

lemma agrees_fits (hi : inside n (n+1) u) (ha : Agrees n u.m R (spec I n π)) :
    Fits n u.m (width n) R := by
  intro i h
  rw [ha i h]
  exact (spec_bound I π ⟨h.1.trans hi.1,h.2⟩).trans_lt (count_fits _)

/-- The guard masks the first operand before multiplication. All partial
    school products in an executed, even a disabled, term fit the register. -/
lemma Op.binary_exact (hs : Op.safe n m o) (hr : Fits n m w R)
    (hz : o.value I R < 2^w) : (o.binary I R w).val = o.value I R := by
  cases o with
  | zero | one | copy => rfl
  | prod g x i j =>
    by_cases h : gate I g x = true
    · simp only [Op.value,if_pos h] at hz
      simp [Op.binary,Op.value,h,school_exact (hr i hs.2.1) hz]
    · simp only [Op.binary,Op.value,if_neg h]
      rw [school_exact (Nat.two_pow_pos _) (by simp),zero_mul]

lemma run_cons (I : Mask) (R : Valuation) (o : Op) (p : Code) :
    run I R (o::p) = o.value I R + run I R p := by simp [run]

theorem execute_exact (hs : Safe n m p) (hr : Fits n m w R)
    (hz : run I R p < 2^w) : (execute I R w p).val = run I R p := by
  induction p with
  | nil => rfl
  | cons o os ih =>
    rw [run_cons] at hz ⊢
    simp only [execute]
    rw [Op.binary_exact (hs o List.mem_cons_self) hr (by omega),
      ih (fun x hx ↦ hs x (List.mem_cons_of_mem _ hx)) (by omega),
      ripple_exact (by decide) (by omega),Nat.add_zero]

theorem execute_plan (hi : inside n (n+1) u) (ha : Agrees n u.m R (spec I n π)) :
    (execute I R (width n) (plan n π u)).val = spec I n π u := by
  have eq := step_correct hi ha
  exact (execute_exact (plan_safe π hi) (agrees_fits hi ha)
    (eq.trans_lt ((spec_bound I π hi).trans_lt (count_fits n)))).trans eq

def bitStep (I : Mask) (n : ℕ) (π : Pat) (R : Valuation) (u : Addr) :=
  (execute I R (width n) (plan n π u)).val

def bitTable (I : Mask) (n : ℕ) (π : Pat) : Store :=
  build n (bitStep I n π) (n+1)

theorem bitTable_correct (I : Mask) (n : ℕ) (π : Pat) :
    Agrees n (n+1) (readCell (bitTable I n π)) (spec I n π) :=
  build_correct (fun _ _ hi ha ↦ execute_plan hi ha) le_rfl

end Lucky46
