import Lucky46.Next

namespace Lucky46

/-- The value word shrinks by one in either branch. The sum is over actual positions. -/
def mc (I : Mask) (d : Bool) : Word → Bool → ℕ → ℕ → ℕ
  | [], _, q, c => if q=0 ∧ c=0 then 1 else 0
  | x::v, f, q, c =>
    ∑ t ∈ Finset.range (v.length+1), if allowed I d f x q c t then
      mc I d v (newF d f t) (newQ q t) (newC q c t)
    else 0

variable {I : Mask} {d f : Bool} {q t x c n k : ℕ} {v w : Word}

theorem mc_counts (I : Mask) (d : Bool) (v : Word) (hs : v.Pairwise (prior d))
    (f : Bool) (q c : ℕ) : Counts (Residual I d f v q c) (mc I d v f q c) := by
  induction v generalizing f q c with
  | nil =>
    rw [mc]
    exact (Counts.guard (q=0 ∧ c=0) fun _ ↦ Counts.single ([] : Word)).change
      fun _ ↦ residual_nil.symm
  | cons x v ih =>
    rw [mc]
    have sub := List.pairwise_cons.mp hs
    refine Counts.change ?_ fun w ↦ (residual_partition hs).symm
    refine Counts.sum (R := Next I d f x v q c)
      (fun t _ ↦ ?_) (fun _ ht _ ht' _ a b ↦
        Next.unique hs (Nat.le_of_lt_succ ht) (Nat.le_of_lt_succ ht') a b)
    exact Counts.guard _ fun _ ↦
      (ih sub.2 (newF d f t) (newQ q t) (newC q c t)).map (Insert x t)
        fun _ _ hu _ ↦ insert_inj hs hu.1


def values (d : Bool) (n : ℕ) : Word :=
  if d then (List.range n).reverse else List.range n

lemma sorted_values : (values d n).Pairwise (prior d) := by
  cases d with
  | false => exact List.pairwise_lt_range
  | true => exact List.pairwise_reverse.mpr List.pairwise_lt_range

lemma perm_values : (values d n).Perm (List.range n) := by
  cases d with
  | false => exact List.Perm.refl _
  | true => exact List.reverse_perm _

def degree (d : Bool) (n k : ℕ) := if d then n-1-k else k

lemma score_iff (hk : k < n) (hp : w.Perm (List.range n)) :
    revs d w = degree d n k ↔ D w = k := by
  have hn := hp.symm.nodup List.nodup_range
  have hl : w.length = n := hp.length_eq.trans List.length_range
  cases d with
  | false => simp [degree,revs_up]
  | true =>
    have hr := revs_down hn
    simp only [degree, if_true]
    omega

lemma residual_root (hk : k < n) :
    Residual I d true (values d n) 0 (degree d n k) w ↔ Row n I (monoPat d) k w := by
  have he : w.Perm (values d n) ↔ w.Perm (List.range n) :=
    ⟨fun h ↦ h.trans perm_values, fun h ↦ h.trans perm_values.symm⟩
  by_cases hp : w.Perm (List.range n)
  · simp [Residual, Row, outcome_iff, he, hp, edges_zero, score_iff hk hp, and_left_comm]
  · simp [Residual, Row, outcome_iff, he, hp]

theorem two (I : Mask) (d : Bool) (hk : k < n) :
    Counts (Row n I (monoPat d) k) (mc I d (values d n) true 0 (degree d n k)) :=
  (mc_counts I d _ sorted_values true 0 _).change fun _ ↦ residual_root hk

end Lucky46

