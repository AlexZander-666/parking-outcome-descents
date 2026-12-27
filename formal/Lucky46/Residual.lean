import Lucky46.MonoEdge

namespace Lucky46

/-- A residual word is the pending records followed by the unconsumed suffix.
The artificial seam is skipped when testing edges and counting reversed pairs. -/
def Residual (I : Mask) (d f : Bool) (v : Word) (q c : ℕ) (w : Word) : Prop :=
  w.Perm v ∧ q ≤ w.length ∧ Avoid (monoPat d) w ∧
  (w.take q).Pairwise (prior d) ∧ edges I d f q w ∧ revs d (w.drop q) = c

variable {I : Mask} {d f : Bool} {q t x c : ℕ} {l r w v : Word}

lemma residual_nil :
    Residual I d f [] q c w ↔ (q=0 ∧ c=0) ∧ w=[] := by
  by_cases h : w = []
  · simp [h, Residual, Avoid, edges, Eligible, revs, and_comm]
    omega
  · simp [Residual,h]

lemma head_revs (h : ∀ y ∈ r, prior d x y) :
    revs d ((x :: r).drop q) = revs d (r.drop (q-1)) := by
  cases q <;> simp [revs_cons h]

lemma head_sorted (h : ∀ y ∈ r, prior d x y) :
    ((x :: r).take q).Pairwise (prior d) ↔ (r.take (q-1)).Pairwise (prior d) := by
  cases q with
  | zero => simp
  | succ q =>
    have ht := fun y (hy : y ∈ r.take q) ↦ h y ((List.take_sublist q r).subset hy)
    simpa only [List.take_succ_cons, List.pairwise_cons, Nat.add_sub_cancel] using
      (and_iff_right ht : ((∀ y ∈ r.take q, prior d x y) ∧ (r.take q).Pairwise (prior d)) ↔ _)

lemma head_avoid (h : ∀ y ∈ r, prior d x y) :
    Avoid (monoPat d) (x :: r) ↔ Avoid (monoPat d) r :=
  ⟨fun h' ↦ h'.restrict ((List.Sublist.refl r).cons x),
    fun h' ↦ insert_safe h (l := []) (by simp) h'⟩

theorem residual_head (hv : (x :: v).Pairwise (prior d)) :
    Residual I d f (x :: v) q c (x :: r) ↔
    need I f x ∧ Residual I d d v (q-1) c r := by
  by_cases hp : r.Perm v
  · have h := fun y (hy : y ∈ r) ↦ (List.pairwise_cons.mp hv).1 y (hp.subset hy)
    have eq : q ≤ (x::r).length ↔ q-1 ≤ r.length := by simp
    simp only [Residual, List.perm_cons, hp, eq, head_avoid h, head_sorted h,
      edges_cons h, head_revs h]
    grind only
  · simp [Residual,hp]


def bump (q t : ℕ) := if q = t then 0 else 1

def jumpOK (I : Mask) (d : Bool) (x q t c : ℕ) : Prop :=
  q ≤ t ∧ need I (if q = t then d else !d) x ∧ bump q t ≤ c

lemma shifted (hq : q ≤ l.length) (hs : l.Pairwise (prior d))
    (hl : ∀ y ∈ l, prior d x y) (hr : ∀ y ∈ r, prior d x y) :
    revs d ((l ++ x :: r).drop q) = revs d r + bump q l.length := by
  have hd := fun y (hy : y ∈ l.drop q) ↦ hl y ((List.drop_sublist q l).subset hy)
  rw [List.drop_append_of_le_length hq, revs_insert (hs.sublist (List.drop_sublist _ _)) hd hr]
  simp [bump, show l.length ≤ q ↔ q=l.length by omega]

theorem residual_jump (hv : (x :: v).Pairwise (prior d)) (hne : l ≠ []) :
    Residual I d f (x :: v) q c (l ++ x :: r) ↔
    jumpOK I d x q l.length c ∧ Residual I d f v l.length (c-bump q l.length) (l++r) := by
  have he : (l ++ x :: r).Perm (x :: v) ↔ (l++r).Perm v :=
    ⟨fun h ↦ (List.perm_middle.symm.trans h).cons_inv,
      fun h ↦ List.perm_middle.trans (h.cons x)⟩
  by_cases hp : (l++r).Perm v
  · have hn := (he.mpr hp).symm.nodup (prior_nodup hv)
    have ⟨hl,hr⟩ := before_all hv hp
    constructor
    · rintro ⟨_,_,ha,hs,hedges,hc⟩
      have hq := wait_bound hl hne hs
      have ⟨hs',ha'⟩ := (mono_insert_iff hn hl hr).mp ha
      have ⟨hg,hedges'⟩ := (edges_insert hl hr hne hq hs').mp hedges
      rw [shifted hq hs' hl hr] at hc
      exact ⟨⟨hq,hg,by omega⟩, hp, by simp, ha', by simpa, hedges', by rw [List.drop_left]; omega⟩

    · rintro ⟨⟨hq,hg,hb⟩,_,_,ha',hs',hedges',hc⟩
      rw [List.take_left] at hs'
      rw [List.drop_left] at hc
      exact ⟨he.mpr hp, by simp; omega, (mono_insert_iff hn hl hr).mpr ⟨hs',ha'⟩,
        by rw [List.take_append_of_le_length hq]; exact hs'.sublist (List.take_sublist _ _),
        (edges_insert hl hr hne hq hs').mpr ⟨hg,hedges'⟩, by rw [shifted hq hs' hl hr]; omega⟩
  · simp [Residual,he,hp]

end Lucky46

