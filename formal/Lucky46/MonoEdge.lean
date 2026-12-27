import Lucky46.Score

namespace Lucky46

variable {I : Mask} {d f : Bool} {q t x : ℕ} {l r w : Word}

def need (I : Mask) (f : Bool) (x : ℕ) : Prop := f = true → I x = true

def after (d f : Bool) (q : ℕ) := if q = 0 then f else d

lemma pre_eligible (hr : ∀ y ∈ r, prior d x y) :
    Eligible I f (x :: r) ↔ need I f x ∧ Eligible I d r := by
  simp only [Eligible, need, List.head?_cons, Option.mem_some_iff, forall_eq',
    List.isChain_cons, compat_right (m := d) hr]

lemma link_eligible (hl : l ≠ []) (hs : (l++r).Pairwise (prior d)) :
    (∀ x ∈ l.getLast?, ∀ y ∈ r.head?, x < y ∨ I y = true) ↔
      (∀ y ∈ r.head?, d = true → I y = true) := by
  cases h : l.getLast? with
  | none => exact absurd (List.getLast?_eq_none_iff.mp h) hl
  | some x =>
    have hr := fun y (hy : y ∈ r) ↦
      (List.pairwise_append.mp hs).2.2 x (List.mem_of_mem_getLast? h) y hy
    simpa only [Option.mem_some_iff,forall_eq'] using
      (compat_right (I := I) (m := d) hr)


lemma order_join (hs : (l++r).Pairwise (prior d)) :
    Eligible I f (l++r) ↔ Eligible I f l ∧ Eligible I (after d f l.length) r := by
  cases l with
  | nil => simp [Eligible, after]
  | cons a u =>
    simp only [Eligible, List.isChain_append, link_eligible (List.cons_ne_nil _ _) hs,
      List.head?_append, List.head?_cons, Option.some_or, after, List.length_cons,
      Nat.succ_ne_zero, if_false]
    grind only

lemma eligible_cut (h : q ≤ w.length) (hs : w.Pairwise (prior d)) :
    Eligible I f w ↔
      Eligible I f (w.take q) ∧ Eligible I (after d f q) (w.drop q) :=
  have h' : (w.take q ++ w.drop q).Pairwise (prior d) := by simpa using hs
  by simpa [Nat.min_eq_left h] using (order_join (I := I) (f := f) h')

lemma pivot_insert (hl : l ≠ []) (hq : q ≤ l.length) :
    pivotOK d (after d f q) (l.drop q) I x ↔
      need I (if q = l.length then d else !d) x := by
  have hlen : 0 < l.length := List.length_pos_of_ne_nil hl
  by_cases h : q = l.length
  · simp [pivotOK, after, need, h, Nat.ne_of_gt hlen]
  · have h' : l.drop q ≠ [] := by simp; omega
    simp [pivotOK, need, h, h']


def edges (I : Mask) (d f : Bool) (q : ℕ) (w : Word) :=
  Eligible I f (w.take q) ∧ Eligible I (after d f q) (w.drop q)

lemma edges_zero : edges I d f 0 w ↔ Eligible I f w := by
  simp [edges, after, Eligible]

theorem edges_cons (hr : ∀ y ∈ r, prior d x y) :
    edges I d f q (x :: r) ↔ need I f x ∧ edges I d d (q-1) r := by
  cases q with
  | zero => simp only [edges_zero, Nat.zero_sub, pre_eligible hr]
  | succ q =>
    have ht := fun y (hy : y ∈ r.take q) ↦ hr y ((List.take_sublist q r).subset hy)
    simp only [edges, after, List.take_succ_cons, List.drop_succ_cons, pre_eligible ht,
      Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, ite_self, and_assoc]

lemma edges_insert (hl : ∀ y ∈ l, prior d x y) (hr : ∀ y ∈ r, prior d x y)
    (hne : l ≠ []) (hq : q ≤ l.length) (hs : l.Pairwise (prior d)) :
    edges I d f q (l ++ x :: r) ↔
      need I (if q = l.length then d else !d) x ∧ edges I d f l.length (l++r) := by
  have hd := fun y (hy : y ∈ l.drop q) ↦ hl y ((List.drop_sublist q l).subset hy)
  have hpos : l.length ≠ 0 := (List.length_pos_of_ne_nil hne).ne'
  simp only [edges, List.take_append_of_le_length hq, List.drop_append_of_le_length hq,
    eligible_split (m := d) hd hr, pivot_insert hne hq]

  simp only [List.take_left, List.drop_left, eligible_cut hq hs, after, hpos, if_false]
  grind only

end Lucky46
