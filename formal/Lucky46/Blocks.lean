import Lucky46.Intervals
import Lucky46.Count

namespace Lucky46

/-- Interval population at a fixed descent degree. -/
def Slice (I : Mask) (m h e : Bool) (s n d : ℕ) (w : Word) : Prop :=
  Span s n w ∧ Eligible I e w ∧ Avoid (splitPat m h) w ∧ D w = d

def checkPivot (I : Mask) (m e : Bool) (t a : ℕ) : Bool :=
  if (if a = 0 then e else !m) then I t else true

variable {I : Mask} {m h e : Bool} {s n d a i k : ℕ} {w l r : Word}

lemma checkPivot_iff {t : ℕ} :
    checkPivot I m e t l.length = true ↔ pivotOK m e l I t := by
  cases l <;> cases m <;> cases e <;> simp [checkPivot, pivotOK]

def put (t : ℕ) (u : Word × Word) : Word := u.1 ++ t :: u.2

def Children (I : Mask) (m h e : Bool) (s n a i k : ℕ) (u : Word × Word) : Prop :=
  Slice I m h e (startL h (base m s) (n-a)) a i u.1 ∧
  Slice I m h m (startR h (base m s) a) (n-a) k u.2

def Branch (I : Mask) (m h e : Bool) (s n d a i k : ℕ) (w : Word) : Prop :=
  (checkPivot I m e (pivot m s n) a = true ∧ i+k+extra m a (n-a) = d) ∧
  ∃ u, Children I m h e s n a i k u ∧ put (pivot m s n) u = w

lemma boundD (w : Word) : D w < w.length + 1 := by
  cases w with
  | nil => simp [D]
  | cons x r => exact Nat.lt_succ_of_lt (D_lt r)

lemma Children.span {u : Word × Word} (hc : Children I m h e s n a i k u)
    (ha : a ≤ n) : Span s (n+1) (put (pivot m s n) u) :=
  around_pivot.mpr (Nat.add_sub_of_le ha ▸ join_span hc.1.1 hc.2.1)


lemma Branch.sound (ha : a ≤ n) (hb : Branch I m h e s n d a i k w) :
    Slice I m h e s (n+1) d w := by
  obtain ⟨⟨pg,deg⟩,u,hc,rfl⟩ := hb
  have sp := hc.span ha
  have ex := extremes (around_pivot.mp sp)
  have hl := fun x (hx : x ∈ u.1) ↦ ex x (List.mem_append_left u.2 hx)
  have hr := fun x (hx : x ∈ u.2) ↦ ex x (List.mem_append_right u.1 hx)
  have eqL := hc.1.1.length
  have eqR := hc.2.1.length
  exact ⟨sp, (eligible_split hl hr).mpr
    ⟨hc.1.2.1,hc.2.2.1,checkPivot_iff.mp (eqL.symm ▸ pg)⟩,
    (avoid_split sp.nodup hl hr).mpr ⟨hc.1.2.2.1,hc.2.2.2.1,join_sep hc.1.1 hc.2.1⟩,
    (D_split hl hr).trans (by rw [hc.1.2.2.2, hc.2.2.2.2, eqL, eqR, deg])⟩

lemma Branch.unique {a' i' k' : ℕ} (ha : a ≤ n)
    (hb : Branch I m h e s n d a i k w) (hb' : Branch I m h e s n d a' i' k' w) :
    a = a' ∧ i = i' ∧ k = k' := by
  obtain ⟨_,u,hc,rfl⟩ := hb
  obtain ⟨_,v,hc',he⟩ := hb'
  obtain ⟨hl,hr⟩ := pivot_unique (hc.span ha).nodup he.symm
  exact ⟨hc.1.1.length.symm.trans ((congrArg List.length hl).trans hc'.1.1.length),
    hc.1.2.2.2.symm.trans ((congrArg D hl).trans hc'.1.2.2.2),
    hc.2.2.2.2.symm.trans ((congrArg D hr).trans hc'.2.2.2.2)⟩


theorem split_complete (hw : Slice I m h e s (n+1) d w) :
    ∃ a < n+1, ∃ i < a+1, ∃ k < n-a+1, Branch I m h e s n d a i k w := by
  obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (pivot_mem (m := m) hw.1)
  have sp := around_pivot.mp hw.1
  have ex := extremes sp
  have hl := fun x (hx : x ∈ l) ↦ ex x (List.mem_append_left r hx)
  have hr := fun x (hx : x ∈ r) ↦ ex x (List.mem_append_right l hx)
  have ⟨ol,orr,hp⟩ := (eligible_split hl hr).mp hw.2.1
  have ⟨al,ar,hs⟩ := (avoid_split hw.1.nodup hl hr).mp hw.2.2.1
  have he : l.length + r.length = n := List.length_append.symm.trans sp.length
  have sizes : Span (base m s) (l.length+r.length) (l++r) := he.symm ▸ sp
  have ⟨sl,sr⟩ := split_span sizes rfl rfl hs
  have sub : n-l.length = r.length := by omega
  refine ⟨l.length, by omega, D l, boundD l, D r, by rw [sub]; exact boundD r, ?_⟩

  exact ⟨⟨checkPivot_iff.mpr hp, by rw [sub, ← D_split hl hr, hw.2.2.2]⟩,
    (l,r), by
      simp only [Children, sub]
      exact ⟨⟨sl,ol,al,rfl⟩,⟨sr,orr,ar,rfl⟩⟩, rfl⟩

theorem slice_succ :
    Slice I m h e s (n+1) d w ↔
    ∃ a < n+1, ∃ i < a+1, ∃ k < n-a+1, Branch I m h e s n d a i k w :=
  ⟨split_complete, fun ⟨_,ha,_,_,_,_,hb⟩ ↦ hb.sound (Nat.le_of_lt_succ ha)⟩

theorem slice_nil : Slice I m h e s 0 d w ↔ d = 0 ∧ w = [] := by
  constructor
  · intro hw
    have emp := List.length_eq_zero_iff.mp hw.1.length
    exact ⟨by simpa [emp,D] using hw.2.2.2.symm,emp⟩
  · rintro ⟨rfl,rfl⟩
    simp [Slice, Span, Eligible, Avoid, D]

end Lucky46

