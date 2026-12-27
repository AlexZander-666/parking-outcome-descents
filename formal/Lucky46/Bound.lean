import Lucky46.All
import Mathlib.Data.List.Permutation

namespace Lucky46

/-- Permutations serve solely as a cardinality bound. No table evaluates this witness. -/
lemma Counts.perm_bound {P : Word → Prop} {c : ℕ} (h : Counts P c)
    (v : Word) (hp : ∀ w, P w → w.Perm v) : c ≤ v.length.factorial :=
  let ⟨s,hs,he⟩ := h
  have sub : s ⊆ v.permutations.toFinset := fun {w} hw ↦
    List.mem_toFinset.mpr (List.mem_permutations.mpr (hp w ((hs w).mp hw)))
  he ▸ (Finset.card_le_card sub).trans
    (v.permutations.toFinset_card_le.trans_eq (List.length_permutations v))

lemma iv_bound (I : Mask) (m h : Bool) (n s : ℕ) (e : Bool) (d : ℕ) :
    iv I m h n s e d ≤ n.factorial := by
  simpa using (iv_counts I m h n s e d).perm_bound (List.range' s n) (fun _ hw ↦ hw.1)

lemma mc_bound (I : Mask) (d : Bool) (v : Word) (hs : v.Pairwise (prior d))
    (f : Bool) (q c : ℕ) : mc I d v f q c ≤ v.length.factorial :=
  (mc_counts I d v hs f q c).perm_bound v (fun _ hw ↦ hw.1)

lemma factorial_bits (n : ℕ) : n.factorial < 2 ^ ((n+1)*(n+1)) := by
  have h : n.factorial ≤ (2^n)^n :=
    (Nat.factorial_le_pow n).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := n)).le n)
  rw [← Nat.pow_mul] at h
  exact h.trans_lt (Nat.pow_lt_pow_right (by decide) (by
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
    omega))

end Lucky46

