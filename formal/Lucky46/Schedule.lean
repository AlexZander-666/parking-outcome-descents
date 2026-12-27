import Lucky46.MonoPlan

namespace Lucky46

def plan (n : ℕ) : Pat → Addr → Code
  | .p123 => mcPlan n true
  | .p321 => mcPlan n false
  | .p132 => ivPlan n true true
  | .p231 => ivPlan n true false
  | .p213 => ivPlan n false true
  | .p312 => ivPlan n false false

def spec (I : Mask) (n : ℕ) : Pat → Valuation
  | .p123 => mcSpec I n true
  | .p321 => mcSpec I n false
  | .p132 => ivSpec I n true true
  | .p231 => ivSpec I n true false
  | .p213 => ivSpec I n false true
  | .p312 => ivSpec I n false false

def root (n : ℕ) (π : Pat) (k : ℕ) : Addr :=
  ⟨n,0,true,degree (π == .p123) n k⟩

variable {n m k : ℕ} {π : Pat} {I : Mask} {u : Addr} {R : Valuation}

theorem plan_safe (π : Pat) (hu : inside n (n+1) u) : Safe n u.m (plan n π u) := by
  cases π <;> first | exact mcPlan_safe hu | exact ivPlan_safe _ _ _ _

theorem plan_length (π : Pat) (hu : inside n (n+1) u) :
    (plan n π u).length ≤ (n+1)*((n+1)*(n+1)) := by
  cases π <;> first | exact mcPlan_length hu | exact ivPlan_length

theorem plan_exact (I : Mask) (π : Pat) (hu : inside n (n+1) u) :
    run I (spec I n π) (plan n π u) = spec I n π u := by
  cases π <;> first | exact mcPlan_exact _ hu | exact ivPlan_exact _ _ _ _ _

lemma ivSpec_bound (I : Mask) (m h : Bool) (hu : inside n (n+1) u) :
    ivSpec I n m h u ≤ n.factorial := by
  unfold ivSpec
  split
  · exact (iv_bound _ _ _ _ _ _ _).trans (Nat.factorial_le (Nat.le_of_lt_succ hu.1))
  · exact Nat.zero_le _

lemma mcSpec_bound (I : Mask) (d : Bool) (hu : inside n (n+1) u) :
    mcSpec I n d u ≤ n.factorial :=
  (mc_bound _ _ _ suffix_sorted _ _ _).trans (Nat.factorial_le (by
    rw [suffix_length]
    exact Nat.le_of_lt_succ hu.1))

theorem spec_bound (I : Mask) (π : Pat) (hu : inside n (n+1) u) :
    spec I n π u ≤ n.factorial := by
  cases π <;> first | exact mcSpec_bound _ _ hu | exact ivSpec_bound _ _ _ hu

lemma root_inside (π : Pat) (hk : k < n) : inside n (n+1) (root n π k) := by
  simp only [inside,root,degree]
  split <;> omega

lemma spec_root (I : Mask) (n : ℕ) (π : Pat) (k : ℕ) :
    spec I n π (root n π k) = coefficient I n π k := by
  cases π <;> simp [spec,ivSpec,mcSpec,root,coefficient,suffix_full,degree]

lemma step_correct (hi : inside n (n+1) u) (ha : Agrees n u.m R (spec I n π)) :
    run I R (plan n π u) = spec I n π u :=
  (run_congr I (plan_safe π hi) ha).trans (plan_exact I π hi)

def table (I : Mask) (n : ℕ) (π : Pat) : Store :=
  build n (fun R i ↦ run I R (plan n π i)) (n+1)

theorem table_correct (I : Mask) (n : ℕ) (π : Pat) :
    Agrees n (n+1) (readCell (table I n π)) (spec I n π) :=
  build_correct (fun _ _ hi ha ↦ step_correct hi ha) le_rfl

def extract (n : ℕ) (π : Pat) (T : Store) :=
  (List.range n).map fun k ↦ readCell T (root n π k)

theorem extract_correct {T : Store} (ha : Agrees n (n+1) (readCell T) (spec I n π))
    (hk : k < n) : (extract n π T)[k]? = some (coefficient I n π k) := by
  simp [extract,List.getElem?_range hk,ha _ (root_inside π hk),spec_root]

end Lucky46
