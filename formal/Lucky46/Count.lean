import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Lucky46

/-- The cardinality counts distinct objects. The witnessing finset is proof-only. -/
def Counts {α : Type} (P : α → Prop) (n : ℕ) : Prop :=
  ∃ s : Finset α, (∀ x, x ∈ s ↔ P x) ∧ s.card = n

namespace Counts

variable {α β : Type} {P Q : α → Prop} {m n : ℕ}

theorem unique (hp : Counts P n) (hq : Counts P m) : n = m :=
  let ⟨_,hs,hn⟩ := hp
  let ⟨_,ht,hm⟩ := hq
  hn.symm.trans ((congrArg Finset.card (Finset.ext fun x ↦ (hs x).trans (ht x).symm)).trans hm)

theorem change (hp : Counts P n) (h : ∀ x, P x ↔ Q x) : Counts Q n :=
  let ⟨s,hs,hn⟩ := hp
  ⟨s, fun x ↦ (hs x).trans (h x), hn⟩

theorem none (h : ∀ x, ¬ P x) : Counts P 0 := ⟨∅, by simp [h], rfl⟩

theorem single (a : α) : Counts (fun x ↦ x = a) 1 :=
  ⟨{a}, by simp, Finset.card_singleton a⟩

theorem add [DecidableEq α] (hp : Counts P m) (hq : Counts Q n)
    (h : ∀ x, P x → Q x → False) : Counts (fun x ↦ P x ∨ Q x) (m+n) :=
  let ⟨s,hs,hm⟩ := hp
  let ⟨t,ht,hn⟩ := hq
  ⟨s ∪ t, by simp [hs,ht], (Finset.card_union_of_disjoint
    (Finset.disjoint_left.mpr fun {x} hx hy ↦ h x ((hs x).mp hx) ((ht x).mp hy))).trans
      (congrArg₂ (· + ·) hm hn)⟩

theorem prod {R : β → Prop} (hp : Counts P m) (hr : Counts R n) :
    Counts (fun p : α × β ↦ P p.1 ∧ R p.2) (m*n) :=
  let ⟨s,hs,hm⟩ := hp
  let ⟨t,ht,hn⟩ := hr
  ⟨s ×ˢ t, by simp [hs,ht], by simp [hm,hn]⟩


theorem map [DecidableEq β] (hp : Counts P n) (f : α → β)
    (hi : ∀ x y, P x → P y → f x = f y → x = y) :
    Counts (fun y ↦ ∃ x, P x ∧ f x = y) n :=
  let ⟨s,hs,hn⟩ := hp
  ⟨s.image f, by simp [hs], (Finset.card_image_of_injOn
    (show Set.InjOn f ↑s from fun {x} hx {y} hy ↦ hi x y ((hs x).mp hx) ((hs y).mp hy))).trans hn⟩

theorem guard (p : Prop) [Decidable p] (hp : p → Counts P n) :
    Counts (fun x ↦ p ∧ P x) (if p then n else 0) := by
  by_cases h : p
  · simpa [h] using hp h
  · simpa [h] using (none (P := fun _ : α ↦ False) (by simp))

theorem sum [DecidableEq α] {f : ℕ → ℕ} {R : ℕ → α → Prop}
    (valid : ∀ i < n, Counts (R i) (f i))
    (separate : ∀ i < n, ∀ j < n, ∀ x, R i x → R j x → i = j) :
    Counts (fun x ↦ ∃ i < n, R i x) (∑ i ∈ Finset.range n, f i) := by
  induction n with
  | zero => exact (Finset.sum_range_zero f).symm ▸ none (by simp)
  | succ n ih =>
    have old := ih (fun i hi ↦ valid i (by omega))
      (fun i hi j hj ↦ separate i (by omega) j (by omega))
    have last := valid n (by omega)
    rw [Finset.sum_range_succ]

    exact (old.add last fun x ⟨i,hi,hr⟩ hr' ↦
      (Nat.ne_of_lt hi) (separate i (by omega) n (by omega) x hr hr')).change
        fun x ↦ ⟨fun h ↦ h.elim (fun ⟨i,hi,hr⟩ ↦ ⟨i,by omega,hr⟩)
          (fun hr ↦ ⟨n,by omega,hr⟩),
          fun ⟨i,hi,hr⟩ ↦ (Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi)).elim
            (fun e ↦ .inl ⟨i,e,hr⟩) (fun e ↦ .inr (e ▸ hr))⟩

end Counts
end Lucky46

