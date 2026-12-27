import Lucky46.Basic

namespace Lucky46

/-- All six possible strict relative orders of a 3-subsequence. -/
inductive Pat | p123 | p132 | p213 | p231 | p312 | p321
  deriving DecidableEq, Repr

def Matches : Pat → ℕ → ℕ → ℕ → Prop
  | .p123, x, y, z => x < y ∧ y < z
  | .p132, x, y, z => x < z ∧ z < y
  | .p213, x, y, z => y < x ∧ x < z
  | .p231, x, y, z => z < x ∧ x < y
  | .p312, x, y, z => y < z ∧ z < x
  | .p321, x, y, z => z < y ∧ y < x

/-- Sublist is order-preserving and need not be contiguous. -/
def Avoid (π : Pat) (w : Word) :=
  ∀ ⦃x y z : ℕ⦄, [x,y,z].Sublist w → ¬ Matches π x y z

def D : Word → ℕ
  | [] | [_] => 0
  | x :: y :: l => (if y < x then 1 else 0) + D (y :: l)

def cut : Option ℕ → Option ℕ → ℕ
  | some x, some y => if y < x then 1 else 0
  | _, _ => 0

lemma D_cons (x : ℕ) (r : Word) : D (x :: r) = cut (some x) r.head? + D r := by
  cases r <;> simp [D, cut]

/-- A first or internal constraint is imposed only on actual members. -/
def Row (n : ℕ) (I : Mask) (π : Pat) (d : ℕ) (w : Word) :=
  Outcome n I w ∧ Avoid π w ∧ D w = d


theorem D_append (l r : Word) :
    D (l ++ r) = D l + D r + cut l.getLast? r.head? := by
  induction l with
  | nil => simp [D, cut]
  | cons x t ih =>
    cases t with
    | nil => simp [D_cons, D, Nat.add_comm]
    | cons y t =>
      simpa only [List.cons_append, D_cons x, List.head?_cons,
        List.getLast?_cons_cons, Nat.add_assoc] using
        congrArg (fun z ↦ cut (some x) (some y) + z) ih


theorem D_lt {x : ℕ} (r : Word) : D (x :: r) < r.length + 1 := by
  induction r generalizing x with
  | nil => simp [D]
  | cons y r ih =>
    simpa only [D, List.length_cons] using
      Nat.add_lt_add_of_le_of_lt (show (if y < x then 1 else 0) ≤ 1 by split <;> omega)
        (ih (x := y)) |>.trans_le (by omega)

lemma Avoid.restrict {p : Pat} {l w : Word} (h : Avoid p w) (sub : l.Sublist w) :
    Avoid p l := fun _ _ _ hs ↦ h (hs.trans sub)

lemma triple_append {a b c : ℕ} {l r : Word} (hs : [a,b,c].Sublist (l ++ r)) :
    [a,b,c].Sublist l ∨ [a,b,c].Sublist r ∨ (a ∈ l ∧ c ∈ r) := by
  rcases List.sublist_append_iff.mp hs with ⟨x,y,hxy,hx,hy⟩

  simp only [List.cons_eq_append_iff, List.nil_eq_append_iff] at hxy
  rcases hxy with ⟨rfl,rfl⟩ |
    ⟨_,rfl,⟨rfl,rfl⟩ | ⟨_,rfl,⟨rfl,rfl⟩ | ⟨_,rfl,rfl,rfl⟩⟩⟩
  all_goals first | exact .inl hx | exact .inr (.inl hy) | exact .inr (.inr ⟨hx.subset (by simp), hy.subset (by simp)⟩)

/-- maxPivot and highLeft are exactly the two choices in the split table. -/
def splitPat (maxPivot highLeft : Bool) : Pat :=
  if maxPivot then (if highLeft then .p132 else .p231)
  else (if highLeft then .p213 else .p312)

def extreme (m : Bool) (t x : ℕ) : Prop := if m then x < t else t < x

def sep (h : Bool) (x z : ℕ) : Prop := if h then z < x else x < z

lemma match_split {m h : Bool} {x y z : ℕ} :
    Matches (splitPat m h) x y z ↔
    extreme m y x ∧ extreme m y z ∧ sep (!h) x z := by
  cases m <;> cases h <;> simp [Matches, splitPat, extreme, sep] <;> omega

lemma extreme_asymm {m : Bool} {t x : ℕ} (ht : extreme m t x) : ¬ extreme m x t := by
  cases m <;> simp [extreme] at * <;> omega

lemma sep_asymm {h : Bool} {x z : ℕ} (hx : sep h x z) : ¬ sep (!h) x z := by
  cases h <;> simp [sep] at * <;> omega

lemma sep_of_ne {h : Bool} {x z : ℕ} (hne : x ≠ z) (hs : ¬ sep (!h) x z) : sep h x z := by
  cases h <;> simp [sep] at * <;> omega


variable {l r : Word} {m h : Bool} {t : ℕ}

theorem sep_forced (hn : (l ++ t :: r).Nodup)
    (hl : ∀ x ∈ l, extreme m t x) (hr : ∀ z ∈ r, extreme m t z)
    (ha : Avoid (splitPat m h) (l ++ t :: r)) :
    ∀ x ∈ l, ∀ z ∈ r, sep h x z :=
  fun x hx z hz ↦
    let hxz := (List.nodup_append.mp hn).2.2 x hx z (List.mem_cons_of_mem _ hz)
    let sub : [x,t,z].Sublist (l ++ t :: r) :=
      (List.singleton_sublist.mpr hx).append ((List.singleton_sublist.mpr hz).cons_cons t)
    sep_of_ne hxz fun bad ↦ ha sub (match_split.mpr ⟨hl x hx, hr z hz, bad⟩)

lemma no_first_pivot (hr : ∀ z ∈ r, extreme m t z) (ha : Avoid (splitPat m h) r) :
    Avoid (splitPat m h) (t :: r) := by
  intro a b c sub hm
  rcases (List.sublist_cons_iff.mp sub).resolve_left (fun hs ↦ ha hs hm) with ⟨u, hu, hs⟩

  exact extreme_asymm (hr b (hs.subset (by simp [← (List.cons.inj hu).2])))
    ((List.cons.inj hu).1 ▸ (match_split.mp hm).1)

theorem split_sufficient (hl : ∀ x ∈ l, extreme m t x)
    (hr : ∀ z ∈ r, extreme m t z) (al : Avoid (splitPat m h) l)
    (ar : Avoid (splitPat m h) r) (hs : ∀ x ∈ l, ∀ z ∈ r, sep h x z) :
    Avoid (splitPat m h) (l ++ t :: r) := by
  intro a b c sub hm
  rcases triple_append sub with h₁ | h₂ | ⟨ha,hc⟩
  · exact al h₁ hm
  · exact no_first_pivot hr ar h₂ hm
  · rcases List.mem_cons.mp hc with rfl | hc

    · have hb := (match_split.mp hm).2.1
      exact (List.mem_append.mp (sub.subset (show b ∈ [a,b,c] by simp))).elim
        (fun hbl ↦ extreme_asymm (hl b hbl) hb)
        (fun hbr ↦ (List.mem_cons.mp hbr).elim
          (fun e ↦ extreme_asymm hb (by simpa [e] using hb))
          (fun hbr' ↦ extreme_asymm (hr b hbr') hb))
    · exact sep_asymm (hs a ha c hc) (match_split.mp hm).2.2

theorem avoid_split (hn : (l ++ t :: r).Nodup) (hl : ∀ x ∈ l, extreme m t x)
    (hr : ∀ z ∈ r, extreme m t z) :
    Avoid (splitPat m h) (l ++ t :: r) ↔
      Avoid (splitPat m h) l ∧ Avoid (splitPat m h) r ∧
        ∀ x ∈ l, ∀ z ∈ r, sep h x z :=
  ⟨fun ha ↦ ⟨ha.restrict (List.sublist_append_left _ _),
    ha.restrict ((List.sublist_cons_of_sublist _ (.refl _)).trans
      (List.sublist_append_right _ _)), sep_forced hn hl hr ha⟩,
   fun ⟨al,ar,hs⟩ ↦ split_sufficient hl hr al ar hs⟩

end Lucky46

