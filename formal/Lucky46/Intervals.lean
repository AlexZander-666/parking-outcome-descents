import Lucky46.Chains
import Mathlib.Data.List.Range
import Mathlib.Data.List.Perm.Basic

namespace Lucky46

def Span (s n : ℕ) (w : Word) : Prop := w.Perm (List.range' s n)

variable {s n a b : ℕ} {l r w : Word} {t : ℕ} {m h : Bool}

lemma Span.length (hp : Span s n w) : w.length = n :=
  hp.length_eq.trans List.length_range'

lemma Span.nodup (hp : Span s n w) : w.Nodup :=
  hp.symm.nodup (List.nodup_range' 1)

lemma mem_span {x : ℕ} (hp : Span s n w) : x ∈ w ↔ s ≤ x ∧ x < s+n := by
  simp only [hp.mem_iff, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i,hi,he⟩
    omega
  · exact fun h' ↦ ⟨x-s, by omega, by omega⟩


lemma Span.low_subset (h : Span s (a+b) (l++r)) (ha : l.length = a)
    (sep : ∀ x ∈ l, ∀ y ∈ r, x < y) : l ⊆ List.range' s a := by
  intro x hx
  have bound := (mem_span h).mp (List.mem_append_left r hx)
  apply (mem_span (show Span s a (List.range' s a) from List.Perm.refl _)).mpr
  refine ⟨bound.1, ?_⟩
  by_contra! bad
  have incl : List.range' s (a+1) ⊆ l := by
    intro y hy
    have yi := (mem_span (show Span s (a+1) _ from List.Perm.refl _)).mp hy
    have mem : y ∈ l ++ r := (mem_span h).mpr (by omega)
    exact (List.mem_append.mp mem).resolve_right (fun h' ↦ (by have := sep x hx y h'; omega))
  have le := (List.subperm_of_subset (List.nodup_range' 1) incl).length_le
  simp [ha] at le

  omega

lemma Span.low (hp : Span s (a+b) (l++r)) (ha : l.length = a)
    (sep : ∀ x ∈ l, ∀ y ∈ r, x < y) : Span s a l ∧ Span (s+a) b r :=
  let hl : Span s a l :=
    (List.subperm_of_subset (List.nodup_append.mp hp.nodup).1
      (hp.low_subset ha sep)).perm_of_length_le (by simp [ha])
  let eq : (List.range' s a) ++ (List.range' (s+a) b) = List.range' s (a+b) := by
    simp
  ⟨hl, (List.perm_append_left_iff _).mp
    ((hl.symm.append_right r).trans (show (l++r).Perm _ from eq.symm ▸ hp))⟩


def pivot (m : Bool) (s n : ℕ) := if m then s+n else s
def base (m : Bool) (s : ℕ) := if m then s else s+1
def startL (h : Bool) (s b : ℕ) := if h then s+b else s
def startR (h : Bool) (s a : ℕ) := if h then s else s+a

lemma pivot_perm :
    Span s (n+1) (pivot m s n :: List.range' (base m s) n) := by
  cases m with
  | true => simpa [Span, pivot, base, List.range'_1_concat] using
      (List.perm_middle (l₁ := List.range' s n) (a := s+n) (l₂ := [])).symm
  | false => exact List.Perm.refl _

lemma pivot_mem (hp : Span s (n+1) w) : pivot m s n ∈ w :=
  (hp.trans (pivot_perm (m := m)).symm).mem_iff.mpr List.mem_cons_self

lemma around_pivot :
    Span s (n+1) (l ++ pivot m s n :: r) ↔ Span (base m s) n (l ++ r) :=
  ⟨fun hp ↦ (List.perm_middle.symm.trans (hp.trans pivot_perm.symm)).cons_inv,
   fun hp ↦ (List.perm_middle.trans (hp.cons _)).trans pivot_perm⟩

lemma extremes (hp : Span (base m s) n w) :
    ∀ x ∈ w, extreme m (pivot m s n) x := fun x hx ↦
  have hbound := (mem_span hp).mp hx
  by cases m <;> simp [extreme, base, pivot] at * <;> omega


lemma split_span (hp : Span s (a+b) (l ++ r)) (ha : l.length = a) (hb : r.length = b)
    (hs : ∀ x ∈ l, ∀ z ∈ r, sep h x z) :
    Span (startL h s b) a l ∧ Span (startR h s a) b r := by
  cases h with
  | false => exact hp.low ha hs
  | true =>
    have hp' : Span s (b+a) (r ++ l) :=
      List.perm_append_comm.trans (show (l++r).Perm _ from Nat.add_comm a b ▸ hp)
    exact (hp'.low hb (fun x hx z hz ↦ hs z hz x hx)).symm

lemma join_span_low (hl : Span s a l) (hr : Span (s+a) b r) : Span s (a+b) (l ++ r) := by
  simpa [Span] using hl.append hr

lemma join_span (hl : Span (startL h s b) a l) (hr : Span (startR h s a) b r) :
    Span s (a+b) (l++r) := by
  cases h with
  | false => exact join_span_low hl hr
  | true =>
    have hp : Span s (b+a) (r++l) := join_span_low hr hl
    exact List.perm_append_comm.trans (show (r++l).Perm _ from Nat.add_comm b a ▸ hp)

lemma join_sep (hl : Span (startL h s b) a l) (hr : Span (startR h s a) b r) :
    ∀ x ∈ l, ∀ z ∈ r, sep h x z := fun x hx z hz ↦
  have xbd := (mem_span hl).mp hx
  have zbd := (mem_span hr).mp hz
  by cases h <;> simp [startL, startR, sep] at * <;> omega


lemma pivot_unique {l' r' : Word} (hn : (l ++ t :: r).Nodup)
    (he : l ++ t :: r = l' ++ t :: r') : l = l' ∧ r = r' := by
  have heq : l.length = l'.length :=
    (idx_decomp hn).symm.trans ((congrArg (List.idxOf t) he).trans (idx_decomp (he ▸ hn)))
  have leq : l = l' := by simpa [heq.symm] using congrArg (List.take l.length) he
  exact ⟨leq, by simpa [leq] using he⟩

end Lucky46

