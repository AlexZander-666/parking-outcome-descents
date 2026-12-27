import Lucky46.Volume

namespace Lucky46

def maxTerm (w : ℕ) := 3*w + w*(3*w+1)

lemma op_arithmetic (I : Mask) (R : Valuation) (w : ℕ) (o : Op) :
    (o.binary I R w).ticks + w ≤ maxTerm w := by
  cases o <;> simp only [Op.binary,school_ticks,maxTerm] <;> omega

lemma code_arithmetic (I : Mask) (R : Valuation) (w : ℕ) (p : Code) :
    (execute I R w p).ticks ≤ w + p.length * maxTerm w := by
  induction p with
  | nil => simp [execute]
  | cons o p ih =>
    simp only [execute,ripple_ticks,List.length_cons,Nat.succ_mul]
    have h := op_arithmetic I R w o
    omega

/-- The same prefix stores as in the bottom-up build. The meter is an audit,
    not a program which repeatedly reconstructs a prefix. -/
def past (I : Mask) (n : ℕ) (π : Pat) (m : ℕ) := build n (bitStep I n π) m

def arithmetic (I : Mask) (n : ℕ) :=
  allRows fun π ↦ tally n fun u ↦
    (execute I (readCell (past I n π u.m)) (width n) (plan n π u)).ticks

def arithmeticLimit (n : ℕ) := 6*(slots n*(width n + quota n*maxTerm (width n)))

theorem arithmetic_bound (I : Mask) (n : ℕ) : arithmetic I n ≤ arithmeticLimit n :=
  allRows_le fun π ↦ tally_le fun _ hu ↦
    (code_arithmetic _ _ _ _).trans (Nat.add_le_add_left
      (Nat.mul_le_mul_right _ (plan_length π hu)) _)

theorem actual_prefix (I : Mask) (π : Pat) (n : ℕ) (u : Addr) (h : inside n (n+1) u) :
    Agrees n u.m (readCell (past I n π u.m)) (spec I n π) :=
  build_correct (fun _ _ hi ha ↦ execute_plan hi ha) h.1.le

theorem actual_operands (I : Mask) (π : Pat) (n : ℕ) (u : Addr) (h : inside n (n+1) u) :
    Fits n u.m (width n) (readCell (past I n π u.m)) :=
  agrees_fits h (actual_prefix I π n u h)

theorem actual_sum (I : Mask) (π : Pat) (n : ℕ) (u : Addr) (h : inside n (n+1) u) :
    run I (readCell (past I n π u.m)) (plan n π u) < 2^(width n) :=
  (step_correct h (actual_prefix I π n u h)).trans_lt
    ((spec_bound I π h).trans_lt (count_fits _))

variable {I : Mask} {R : Valuation} {p q : Code}

theorem partial_sums (h : q.Sublist p) : run I R q ≤ run I R p := by
  induction h with
  | slnil => exact le_rfl
  | cons _ _ ih => rw [run_cons]; omega
  | cons_cons _ _ ih => rw [run_cons,run_cons]; omega

theorem actual_partial (I : Mask) (π : Pat) (n : ℕ) (u : Addr) (h : inside n (n+1) u)
    (hs : q.Sublist (plan n π u)) :
    run I (readCell (past I n π u.m)) q < 2^(width n) :=
  (partial_sums hs).trans_lt (actual_sum I π n u h)

end Lucky46
