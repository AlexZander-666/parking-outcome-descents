import Lucky46.Residual

namespace Lucky46

def allowed (I : Mask) (d f : Bool) (x q c t : ℕ) : Prop :=
  if t=0 then need I f x else jumpOK I d x q t c

instance allowedDec (I : Mask) (d f : Bool) (x q c t : ℕ) :
    Decidable (allowed I d f x q c t) := by
  unfold allowed jumpOK need
  split <;> infer_instance

def newQ (q t : ℕ) := if t=0 then q-1 else t
def newF (d f : Bool) (t : ℕ) := if t=0 then d else f
def newC (q c t : ℕ) := if t=0 then c else c - bump q t

def Insert (x t : ℕ) (u : Word) := u.take t ++ x :: u.drop t

def Child (I : Mask) (d f : Bool) (v : Word) (q c t : ℕ) :=
  Residual I d (newF d f t) v (newQ q t) (newC q c t)

def Next (I : Mask) (d f : Bool) (x : ℕ) (v : Word) (q c t : ℕ) (w : Word) : Prop :=
  allowed I d f x q c t ∧ ∃ u, Child I d f v q c t u ∧ Insert x t u = w

variable {I : Mask} {d f : Bool} {q t t' x c : ℕ} {l r w v : Word}

theorem residual_cut (hv : (x :: v).Pairwise (prior d)) :
    Residual I d f (x :: v) q c (l ++ x :: r) ↔
    allowed I d f x q c l.length ∧ Child I d f v q c l.length (l++r) := by
  by_cases hn : l = []
  · simpa [hn,allowed,Child,newQ,newF,newC] using
      (residual_head (I := I) (f := f) (q := q) (c := c) (r := r) hv)
  · simpa [hn,allowed,Child,newQ,newF,newC] using
      (residual_jump (I := I) (f := f) (q := q) (c := c) (r := r) hv hn)


lemma Insert_split : Insert x l.length (l++r) = l ++ x :: r := by
  simp [Insert]

lemma Child.len {u : Word} (hu : Child I d f v q c t u) (ht : t ≤ v.length) :
    (u.take t).length = t := by
  simp [hu.1.length_eq, Nat.min_eq_left ht]

lemma inserted_perm {u : Word} (hu : u.Perm v) :
    (Insert x t u).Perm (x :: v) :=
  List.perm_middle.trans ((show (u.take t ++ u.drop t).Perm v by simpa using hu).cons x)

lemma insert_inj {u u' : Word} (hv : (x::v).Pairwise (prior d)) (hu : u.Perm v)
    (he : Insert x t u = Insert x t u') : u = u' :=
  let hn := (inserted_perm (x := x) (t := t) hu).symm.nodup (prior_nodup hv)
  let ⟨hl,hr⟩ := pivot_unique hn he
  (List.take_append_drop t u).symm.trans ((congrArg₂ (· ++ ·) hl hr).trans
    (List.take_append_drop t u'))

lemma Next.unique (hv : (x::v).Pairwise (prior d)) (ht : t ≤ v.length) (ht' : t' ≤ v.length)
    (h : Next I d f x v q c t w) (h' : Next I d f x v q c t' w) : t = t' := by
  obtain ⟨_,u,hu,rfl⟩ := h
  obtain ⟨_,u',hu',he⟩ := h'
  have hn := (inserted_perm (x := x) (t := t) hu.1).symm.nodup (prior_nodup hv)
  exact (hu.len ht).symm.trans
    ((congrArg List.length (pivot_unique hn he.symm).1).trans (hu'.len ht'))


theorem residual_partition (hv : (x::v).Pairwise (prior d)) :
    Residual I d f (x::v) q c w ↔ ∃ t < v.length+1, Next I d f x v q c t w := by
  constructor
  · intro hw
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (hw.1.mem_iff.mpr List.mem_cons_self)
    have ⟨ok,ch⟩ := (residual_cut hv).mp hw
    have sz : l.length + r.length = v.length := List.length_append.symm.trans ch.1.length_eq
    exact ⟨l.length, by omega, ok, l++r, ch, Insert_split⟩
  · rintro ⟨t,ht,ok,u,hu,rfl⟩
    apply (residual_cut hv).mpr
    simpa only [hu.len (Nat.le_of_lt_succ ht),List.take_append_drop] using
      (show allowed I d f x q c t ∧ Child I d f v q c t u from ⟨ok,hu⟩)

end Lucky46

