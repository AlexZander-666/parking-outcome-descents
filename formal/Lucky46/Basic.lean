import Mathlib.Data.List.Chain

/-! Zero-based spots and labels. Each word is read in spot order. -/
namespace Lucky46

abbrev Word := List ℕ
abbrev Mask := ℕ → Bool

/-- In spot order, the prefix strictly before the target consists of an arbitrary
part followed by exactly the cars passed by this car. These have all arrived. -/
def Parking (I : Mask) (w : Word) : Prop :=
  ∃ pref : ℕ → ℕ, ∀ (l : Word) (x : ℕ) (r : Word), w = l ++ x :: r →
    ∃ a b : Word, l = a ++ b ∧ pref x = a.length ∧
      (∀ y ∈ b, y < x) ∧ (I x = true ↔ b = [])

/-- A whole word needs a lucky first car. A subinterval may have an incoming ascent. -/
def Eligible (I : Mask) (e : Bool) (w : Word) : Prop :=
  (∀ x ∈ w.head?, e = true → I x = true) ∧
  w.IsChain (fun x y ↦ x < y ∨ I y = true)

lemma idx_decomp {l r : Word} {x : ℕ} (hn : (l ++ x :: r).Nodup) :
    (l ++ x :: r).idxOf x = l.length := by
  simp [List.idxOf_append_of_notMem (show x ∉ l from
    fun hx ↦ (List.nodup_append.mp hn).2.2 x hx x (List.mem_cons_self) rfl)]

variable {I : Mask} {w : Word}

lemma Parking.first (h : Parking I w) : ∀ x ∈ w.head?, true = true → I x = true :=
  fun x hx _ ↦
    let ⟨r,hr⟩ := List.head?_eq_some_iff.mp hx
    let ⟨_,h'⟩ := h
    let ⟨_,_,hab,_,_,hb⟩ := h' [] x r hr
    hb.mpr (List.append_eq_nil_iff.mp hab.symm).2

lemma Parking.edge (h : Parking I w) {l r : Word} {x y : ℕ} (he : w = l ++ x :: y :: r) :
    x < y ∨ I y = true :=
  let ⟨_,h'⟩ := h
  let ⟨_,b,hab,_,hpass,hb⟩ := h' (l ++ [x]) y r (by simpa using he)
  match List.eq_nil_or_concat b with
  | .inl hn => .inr (hb.mpr hn)
  | .inr ⟨t,z,ht⟩ =>
    let eq : x = z := by
      simpa [ht, List.concat_eq_append, List.getLast?_append] using congrArg List.getLast? hab
    .inl (hpass x (by simp [ht, List.concat_eq_append, eq]))

theorem Parking.eligible (h : Parking I w) : Eligible I true w :=
  ⟨h.first, List.isChain_iff_forall_rel_of_append_cons_cons.mpr fun _ _ _ _ ↦ h.edge⟩


/-- The witness function is indexed by car, not by space or by history. -/
def preferences (I : Mask) (w : Word) (x : ℕ) :=
  if I x then w.idxOf x else w.idxOf x - 1

lemma prefers_target {x : ℕ} {l r : Word} (hx : I x = true) (hn : w.Nodup)
    (hw : w = l ++ x :: r) : preferences I w x = l.length :=
  if_pos hx |>.trans (hw ▸ idx_decomp (hw ▸ hn))

lemma prefers_previous {x : ℕ} {l r : Word} (hx : I x = false) (hn : w.Nodup)
    (hw : w = l ++ x :: r) : preferences I w x = l.length - 1 := by
  simpa [preferences, hx] using congrArg (fun v ↦ v - 1)
    (show w.idxOf x = l.length by rw [hw, idx_decomp (hw ▸ hn)])


lemma Eligible.predecessor (h : Eligible I true w) {l r : Word} {x : ℕ}
    (hw : w = l ++ x :: r) (hx : I x = false) :
    ∃ t y, l = t ++ [y] ∧ y < x :=
  match List.eq_nil_or_concat l with
  | .inl hl =>
    absurd (h.1 x (by simp [hw, hl]) rfl) (by simp [hx])
  | .inr ⟨t,y,ht⟩ =>
    let he : w = t ++ y :: x :: r := by simpa [ht] using hw
    let hy := List.isChain_iff_forall_rel_of_append_cons_cons.mp h.2 he
    ⟨t, y, by simpa using ht, hy.resolve_right (by simp [hx])⟩


/-- Exact feasibility, independent of the number of preference preimages. -/
theorem parking_iff (hn : w.Nodup) : Parking I w ↔ Eligible I true w :=
  ⟨Parking.eligible, fun h ↦ ⟨preferences I w, fun l x r hw ↦
    match hx : I x with
    | true => ⟨l, [], (List.append_nil l).symm, prefers_target hx hn hw, by simp,
        by simp⟩
    | false =>
      let ⟨t,y,ht,hy⟩ := h.predecessor hw hx
      ⟨t, [y], ht, (prefers_previous hx hn hw).trans (by simp [ht]), by simpa using hy,
        by simp⟩⟩⟩

/-- Actual outcomes have exactly the zero-based labels in the input word. -/
def Outcome (n : ℕ) (I : Mask) (w : Word) : Prop := w.Perm (List.range n) ∧ Parking I w

theorem outcome_iff {n : ℕ} :
    Outcome n I w ↔ w.Perm (List.range n) ∧ Eligible I true w :=
  and_congr_right fun hp ↦ parking_iff (hp.symm.nodup List.nodup_range)

end Lucky46

