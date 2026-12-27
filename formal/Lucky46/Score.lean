import Lucky46.MonoSplit

namespace Lucky46

/-- An out-of-order adjacent pair in the chosen value direction. -/
def revs (d : Bool) : Word → ℕ
  | [] | [_] => 0
  | a :: b :: w =>
    (if (if d then a < b else b < a) then 1 else 0) + revs d (b :: w)

variable {d : Bool} {q x a b : ℕ} {l r w : Word}

lemma revs_up (w : Word) : revs false w = D w := by
  induction w using List.twoStepInduction with
  | nil | singleton => rfl
  | cons_cons a b r _ ih => simpa [revs,D] using ih b

lemma revs_down (hn : w.Nodup) : revs true w + D w = w.length - 1 := by
  induction w using List.twoStepInduction with
  | nil | singleton => rfl
  | cons_cons a b r _ ih =>
    have hn' := List.nodup_cons.mp hn
    have hne : a ≠ b := fun he ↦ hn'.1 (by simp [he])
    have lower := ih b hn'.2
    simp only [List.length_cons] at lower ⊢
    rw [revs, D]
    simp only [if_true]
    split_ifs <;> omega


lemma revs_le (d : Bool) (hn : w.Nodup) : revs d w ≤ w.length-1 := by
  cases d with
  | false =>
    rw [revs_up]
    cases w with
    | nil => simp [D]
    | cons x r => simpa using Nat.le_of_lt_succ (D_lt (x := x) r)
  | true => exact (Nat.le_add_right _ _).trans_eq (revs_down hn)

lemma revs_cons (hr : ∀ y ∈ r, prior d x y) : revs d (x :: r) = revs d r := by
  cases r with
  | nil => rfl
  | cons y r =>
    have hy := hr y List.mem_cons_self
    cases d <;> simp [revs,prior] at * <;> omega

lemma revs_back (h : prior d x a) : revs d (a :: x :: r) = revs d (x :: r) + 1 := by
  cases d <;> simp [prior] at h <;> simp [revs,h,Nat.add_comm]

lemma revs_insert (sorted : l.Pairwise (prior d)) (hl : ∀ y ∈ l, prior d x y)
    (hr : ∀ y ∈ r, prior d x y) :
    revs d (l ++ x :: r) = revs d r + (if l = [] then 0 else 1) := by
  induction l using List.twoStepInduction with
  | nil => simpa using revs_cons hr
  | singleton y => simp [revs_back (hl y List.mem_cons_self), revs_cons hr]
  | cons_cons a b l _ ih =>
    have h := List.pairwise_cons.mp sorted
    have g := ih b h.2 (fun z hz ↦ hl z (List.mem_cons_of_mem _ hz))
    simp only [List.cons_append, List.cons_ne_nil, if_false] at g ⊢
    have h' := h.1 b List.mem_cons_self
    cases d <;> simp [prior] at h' <;> simp [revs,g,Nat.not_lt_of_ge h'.le]

