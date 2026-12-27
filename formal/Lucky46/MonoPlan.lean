import Lucky46.SplitPlan

namespace Lucky46

def suffixV (d : Bool) (n m : ℕ) : Word :=
  if d then (List.range m).reverse else List.range' (n-m) m

def leading (d : Bool) (n l : ℕ) := if d then l else n-(l+1)

variable {n l q t c : ℕ} {u : Addr} {d f : Bool}

lemma suffix_succ (hl : l < n) :
    suffixV d n (l+1) = leading d n l :: suffixV d n l := by
  cases d with
  | true => simp [suffixV,leading,List.range_succ]
  | false => simp [suffixV,leading,List.range'_succ, show n-(l+1)+1 = n-l by omega]

@[simp] lemma suffix_length : (suffixV d n l).length = l := by
  cases d <;> simp [suffixV]

lemma suffix_sorted : (suffixV d n l).Pairwise (prior d) := by
  cases d with
  | true => exact List.pairwise_reverse.mpr List.pairwise_lt_range
  | false => exact List.pairwise_lt_range' 1

lemma suffix_full : suffixV d n n = values d n := by
  cases d <;> simp [suffixV, values, List.range_eq_range']

def mcOp (n l : ℕ) (d f : Bool) (q c t : ℕ) : Op :=
  if t = 0 ∨ (q ≤ t ∧ bump q t ≤ c) then
    .copy (if t=0 then f else if q=t then d else !d) (leading d n l)
      ⟨l,newQ q t,newF d f t,newC q c t⟩
  else .zero

def mcPlan (n : ℕ) (d : Bool) (u : Addr) : Code :=
  match u.m with
  | 0 => [if u.s=0 ∧ u.k=0 then .one else .zero]
  | l+1 => batch (l+1) fun t ↦ [mcOp n l d u.e u.s u.k t]

def mcSpec (I : Mask) (n : ℕ) (d : Bool) (u : Addr) :=
  mc I d (suffixV d n u.m) u.e u.s u.k

lemma mcOp_safe (hl : l < n) (ht : t ≤ l) (hq : q ≤ n) (hc : c ≤ n) :
    Op.safe n (l+1) (mcOp n l d f q c t) := by
  unfold mcOp
  split <;> simp only [Op.safe,inside,leading,newQ,newC]
  · split_ifs <;> omega



lemma mcPlan_safe (hu : inside n (n+1) u) : Safe n u.m (mcPlan n d u) := by
  rcases u with ⟨l,s,e,k⟩
  rcases hu with ⟨hl,hs,hk⟩
  cases l with
  | zero => simp [mcPlan,Safe]; split_ifs <;> simp [Op.safe]
  | succ l =>
    change l+1 < n+1 at hl
    exact safe_batch fun t ht o ho ↦
      (List.mem_singleton.mp ho).symm ▸ mcOp_safe (by omega) (Nat.le_of_lt_succ ht) hs hk

lemma mcPlan_length (hu : inside n (n+1) u) :
    (mcPlan n d u).length ≤ (n+1)*((n+1)*(n+1)) := by
  have one : 1 ≤ (n+1)*((n+1)*(n+1)) := Nat.succ_pos _
  rcases u with ⟨l,s,e,k⟩
  cases l with
  | zero => simp only [mcPlan,List.length_singleton]; exact one
  | succ l =>
    apply le_trans _ (Nat.mul_le_mul (Nat.le_of_lt hu.1) (show 1 ≤ (n+1)*(n+1) from Nat.succ_pos _))
    exact length_batch fun _ _ ↦ Nat.le_refl _

lemma gate_iff (I : Mask) (g : Bool) (x : ℕ) : gate I g x = true ↔ need I g x := by
  cases g <;> simp [gate,need]

lemma mcOp_exact (I : Mask) :
    run I (mcSpec I n d) [mcOp n l d f q c t] =
    if allowed I d f (leading d n l) q c t then
      mc I d (suffixV d n l) (newF d f t) (newQ q t) (newC q c t)
    else 0 := by
  by_cases ha : allowed I d f (leading d n l) q c t
  · rw [if_pos ha]
    by_cases ht : t = 0
    · rw [allowed, if_pos ht] at ha
      simp [mcOp,ht,run,Op.value,mcSpec,(gate_iff _ _ _).mpr ha]
    rw [allowed, if_neg ht] at ha
    simp [mcOp,ht,ha.1,ha.2.2,run,Op.value,mcSpec,(gate_iff _ _ _).mpr ha.2.1]
  · rw [if_neg ha]
    unfold mcOp
    split
    · rename_i cond
      have h : ¬gate I (if t = 0 then f else if q=t then d else !d) (leading d n l) = true := by
        rw [gate_iff]
        intro hg
        apply ha
        unfold allowed
        split_ifs at hg ⊢ <;> simp_all [jumpOK]
      simp only [run,List.map_singleton,Op.value,if_neg h,List.sum_singleton]
    · simp [run,Op.value]

theorem mcPlan_exact (I : Mask) (hu : inside n (n+1) u) :
    run I (mcSpec I n d) (mcPlan n d u) = mcSpec I n d u := by
  rcases u with ⟨l,s,e,k⟩
  cases l with
  | zero =>
    have z : suffixV d n 0 = [] := by cases d <;> simp [suffixV]
    simp only [mcPlan,mcSpec,z,mc]
    split_ifs <;> simp [run,Op.value]
  | succ l =>
    have hl : l < n := Nat.lt_of_succ_lt_succ hu.1
    simp only [mcPlan,run_batch]
    rw [mcSpec,suffix_succ hl,mc,suffix_length]
    exact Finset.sum_congr rfl (fun _ _ ↦ mcOp_exact I)

end Lucky46
