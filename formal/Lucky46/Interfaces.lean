import Lucky46.Patterns

namespace Lucky46

variable {l r : Word} {e m : Bool} {t : ℕ} {I : Mask}

def pivotOK (m e : Bool) (l : Word) (I : Mask) (t : ℕ) : Prop :=
  ((l = [] ∧ e = true) ∨ (l ≠ [] ∧ m = false)) → I t = true

lemma compat_left (hl : ∀ x ∈ l, extreme m t x) :
    (∀ x ∈ l.getLast?, x < t ∨ I t = true) ↔
      (l ≠ [] ∧ m = false → I t = true) := by
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h]
  | some x =>
    have hx := hl x (List.mem_of_mem_getLast? h)
    have hn : l ≠ [] := fun he ↦ by simp [he] at h
    cases m <;> simp [hn, extreme] at * <;> omega

lemma compat_right (hr : ∀ x ∈ r, extreme m t x) :
    (∀ x ∈ r.head?, t < x ∨ I x = true) ↔
      (∀ x ∈ r.head?, m = true → I x = true) := by
  cases h : r.head? with
  | none => simp
  | some x =>
    have hx := hr x (List.mem_of_mem_head? h)
    cases m <;> simp [extreme] at * <;> omega


lemma compat_start :
    (∀ x ∈ (l ++ t :: r).head?, e = true → I x = true) ↔
    (∀ x ∈ l.head?, e = true → I x = true) ∧ (l = [] ∧ e = true → I t = true) := by
  cases l <;> simp

theorem eligible_split (hl : ∀ x ∈ l, extreme m t x) (hr : ∀ x ∈ r, extreme m t x) :
    Eligible I e (l ++ t :: r) ↔
    Eligible I e l ∧ Eligible I m r ∧ pivotOK m e l I t := by
  simp only [Eligible, compat_start, List.isChain_append, List.isChain_cons,
    compat_right hr, List.head?_cons, Option.mem_some_iff, forall_eq', compat_left hl, pivotOK]

  grind only

def extra (m : Bool) (a b : ℕ) : ℕ :=
  if m then (if b = 0 then 0 else 1) else (if a = 0 then 0 else 1)

lemma left_cut (hl : ∀ x ∈ l, extreme m t x) :
    cut l.getLast? (some t) = if m then 0 else if l.length = 0 then 0 else 1 := by
  cases h : l.getLast? with
  | none => simp [List.getLast?_eq_none_iff.mp h, cut]
  | some x =>
    have hx := hl x (List.mem_of_mem_getLast? h)
    have hn : l ≠ [] := fun he ↦ by simp [he] at h
    cases m <;> simp [hn, extreme, cut] at * <;> omega

lemma right_cut (hr : ∀ x ∈ r, extreme m t x) :
    cut (some t) r.head? = if m then (if r.length = 0 then 0 else 1) else 0 := by
  cases h : r.head? with
  | none => simp [List.head?_eq_none_iff.mp h, cut]
  | some x =>
    have hx := hr x (List.mem_of_mem_head? h)
    have hn : r ≠ [] := fun he ↦ by simp [he] at h
    cases m <;> simp [hn, extreme, cut] at * <;> omega

theorem D_split (hl : ∀ x ∈ l, extreme m t x) (hr : ∀ x ∈ r, extreme m t x) :
    D (l ++ t :: r) = D l + D r + extra m l.length r.length := by
  rw [D_append, D_cons, List.head?_cons, left_cut hl, right_cut hr]

  cases m <;> simp [extra, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]

end Lucky46
