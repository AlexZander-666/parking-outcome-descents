import Lucky46.Program

namespace Lucky46

def pivotTest (m e : Bool) (a : ℕ) := if a = 0 then e else !m

def ivOp (m h e : Bool) (s l k a i j : ℕ) : Op :=
  if i+j+extra m a (l-a) = k then
    .prod (pivotTest m e a) (pivot m s l)
      ⟨a,startL h (base m s) (l-a),e,i⟩ ⟨l-a,startR h (base m s) a,m,j⟩
  else .zero

def ivPlan (n : ℕ) (m h : Bool) (u : Addr) : Code :=
  if u.s + u.m ≤ n then
    match u.m with
    | 0 => [if u.k = 0 then .one else .zero]
    | l+1 =>
      batch (l+1) fun a ↦ batch (a+1) fun i ↦ batch (l-a+1) fun j ↦
        [ivOp m h u.e u.s l u.k a i j]
  else [.zero]

def ivSpec (I : Mask) (n : ℕ) (m h : Bool) (u : Addr) : ℕ :=
  if u.s + u.m ≤ n then iv I m h u.m u.s u.e u.k else 0

variable {n l s k a i j : ℕ} {m h e : Bool} {u : Addr}

lemma in_children (hb : s + (l+1) ≤ n) (ha : a ≤ l) :
    startL h (base m s) (l-a) + a ≤ n ∧
    startR h (base m s) a + (l-a) ≤ n ∧ pivot m s l < n := by
  cases m <;> cases h <;> simp [startL,startR,base,pivot] <;> omega

lemma ivOp_safe (hb : s + (l+1) ≤ n) (ha : a ≤ l) (hi : i ≤ a) (hj : j ≤ l-a) :
    Op.safe n (l+1) (ivOp m h e s l k a i j) := by
  have limits := in_children (m := m) (h := h) hb ha
  unfold ivOp
  split <;> simp [Op.safe,inside]
  omega

lemma ivPlan_safe (n : ℕ) (m h : Bool) (u : Addr) :
    Safe n u.m (ivPlan n m h u) := by
  rcases u with ⟨l,s,e,k⟩
  cases l with
  | zero => simp [ivPlan,Safe]; split_ifs <;> simp [Op.safe]
  | succ l =>
    by_cases hb : s+(l+1) ≤ n
    · simp only [ivPlan, if_pos hb]
      exact safe_batch fun a ha ↦ safe_batch fun i hi ↦ safe_batch fun j hj ↦
        fun o ho ↦ (List.mem_singleton.mp ho).symm ▸ ivOp_safe hb
          (Nat.le_of_lt_succ ha) (Nat.le_of_lt_succ hi) (Nat.le_of_lt_succ hj)
    · simp [ivPlan,hb,Safe,Op.safe]


lemma ivPlan_length :
    (ivPlan n m h u).length ≤ (n+1)*((n+1)*(n+1)) := by
  rcases u with ⟨l,s,e,k⟩
  have one : 1 ≤ (n+1)*((n+1)*(n+1)) := Nat.succ_pos _
  cases l with
  | zero => simp [ivPlan]; split <;> simpa using one
  | succ l =>
    by_cases hb : s+(l+1) ≤ n
    · simp only [ivPlan, if_pos hb]
      apply le_trans _ (Nat.mul_le_mul_right _ (show l+1 ≤ n+1 by omega))
      refine length_batch fun a ha ↦ ?_
      apply le_trans _ (Nat.mul_le_mul_right _ (show a+1 ≤ n+1 by omega))
      refine length_batch fun i _ ↦ ?_
      apply le_trans _ (show (l-a+1)*1 ≤ n+1 by omega)
      exact length_batch (fun _ _ ↦ Nat.le_refl _)
    · simpa [ivPlan,hb] using one


lemma ivOp_exact (I : Mask) (hb : s + (l+1) ≤ n) (ha : a ≤ l) :
    run I (ivSpec I n m h) [ivOp m h e s l k a i j] =
    if checkPivot I m e (pivot m s l) a = true ∧ i+j+extra m a (l-a) = k then
      iv I m h a (startL h (base m s) (l-a)) e i *
      iv I m h (l-a) (startR h (base m s) a) m j
    else 0 := by
  have limits := in_children (m := m) (h := h) hb ha
  by_cases eq : i+j+extra m a (l-a) = k <;>
    simp [ivOp,eq,run,Op.value,gate,pivotTest,ivSpec,limits.1,limits.2.1,checkPivot]

theorem ivPlan_exact (I : Mask) (n : ℕ) (m h : Bool) (u : Addr) :
    run I (ivSpec I n m h) (ivPlan n m h u) = ivSpec I n m h u := by
  rcases u with ⟨l,s,e,k⟩
  cases l with
  | zero =>
    simp only [ivPlan,ivSpec,iv]
    split_ifs <;> simp [run,Op.value]
  | succ l =>
    by_cases hb : s+(l+1) ≤ n
    · simp only [ivPlan,if_pos hb,run_batch]
      rw [ivSpec, if_pos hb, iv]

      refine Finset.sum_congr rfl (fun a ha ↦ ?_)
      have ha' := Nat.le_of_lt_succ (Finset.mem_range.mp ha)
      rw [dif_pos ha']
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ ivOp_exact I hb ha'
    · simp [ivPlan,ivSpec,hb,run,Op.value]

end Lucky46
