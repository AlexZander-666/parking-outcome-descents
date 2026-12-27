import Lucky46.Blocks

namespace Lucky46

/-- One output coefficient of the four interval recurrences.
The extra condition a ≤ n exposes the termination bound to the kernel. -/
def iv (I : Mask) (m h : Bool) (n s : ℕ) (e : Bool) (d : ℕ) : ℕ :=
  match n with
  | 0 => if d = 0 then 1 else 0
  | n+1 =>
    ∑ a ∈ Finset.range (n+1), if _ha : a ≤ n then
      ∑ i ∈ Finset.range (a+1), ∑ k ∈ Finset.range (n-a+1),
        if checkPivot I m e (pivot m s n) a = true ∧ i + k + extra m a (n-a) = d then
          iv I m h a (startL h (base m s) (n-a)) e i *
          iv I m h (n-a) (startR h (base m s) a) m k
        else 0
    else 0
termination_by n
decreasing_by all_goals omega


variable {I : Mask} {m h e : Bool} {s n d a i k : ℕ}

lemma branch_count (ha : a ≤ n)
    (hl : Counts (Slice I m h e (startL h (base m s) (n-a)) a i)
      (iv I m h a (startL h (base m s) (n-a)) e i))
    (hr : Counts (Slice I m h m (startR h (base m s) a) (n-a) k)
      (iv I m h (n-a) (startR h (base m s) a) m k)) :
    Counts (Branch I m h e s n d a i k)
      (if checkPivot I m e (pivot m s n) a = true ∧ i+k+extra m a (n-a) = d then
        iv I m h a (startL h (base m s) (n-a)) e i *
        iv I m h (n-a) (startR h (base m s) a) m k
       else 0) :=
  Counts.guard _ fun _ ↦ (hl.prod hr).map (put (pivot m s n)) fun u _ hu _ eq ↦
    let hu' : Children I m h e s n a i k u := hu
    let same := pivot_unique (hu'.span ha).nodup eq
    Prod.ext same.1 same.2


theorem iv_counts (I : Mask) (m h : Bool) (n s : ℕ) (e : Bool) (d : ℕ) :
    Counts (Slice I m h e s n d) (iv I m h n s e d) := by
  induction n using Nat.strong_induction_on generalizing s e d with
  | h n ih =>
    cases n with
    | zero =>
      rw [iv]
      exact (Counts.guard (d=0) fun _ ↦ Counts.single ([] : Word)).change
        fun _ ↦ slice_nil.symm
    | succ n =>
      rw [iv]
      refine Counts.change ?_ fun w ↦ (@slice_succ I m h e s n d w).symm

      refine Counts.sum (R := fun a w ↦ ∃ i < a+1, ∃ k < n-a+1, Branch I m h e s n d a i k w)
        (fun a ha ↦ ?_) (fun a ha _ _ _ ⟨_,_,_,_,hb⟩ ⟨_,_,_,_,hb'⟩ ↦
          (hb.unique (Nat.le_of_lt_succ ha) hb').1)
      rw [dif_pos (Nat.le_of_lt_succ ha)]

      have le := Nat.le_of_lt_succ ha
      exact Counts.sum (R := fun i w ↦ ∃ k < n-a+1, Branch I m h e s n d a i k w)
        (fun i _ ↦ Counts.sum (R := Branch I m h e s n d a i)
          (fun k _ ↦ branch_count le (ih a ha _ _ _) (ih (n-a) (by omega) _ _ _))
          (fun _ _ _ _ _ hb hb' ↦ (hb.unique le hb').2.2))
        (fun _ _ _ _ _ ⟨_,_,hb⟩ ⟨_,_,hb'⟩ ↦ (hb.unique le hb').2.1)

theorem four (I : Mask) (m h : Bool) (n d : ℕ) :
    Counts (Row n I (splitPat m h) d) (iv I m h n 0 true d) :=
  (iv_counts I m h n 0 true d).change fun w ↦ by
    simp only [Slice, Span, Row, outcome_iff, List.range_eq_range', and_assoc]

end Lucky46

