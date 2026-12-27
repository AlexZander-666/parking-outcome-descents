import Lucky46.Interfaces

namespace Lucky46

variable {w : Word} {a b c : ℕ} {down : Bool}

lemma splice (hn : w.Nodup) (hab : [a,b].Sublist w) (hbc : [b,c].Sublist w) :
    [a,b,c].Sublist w := by
  induction w with
  | nil => simp at hab
  | cons x r ih =>
    have hn' := List.nodup_cons.mp hn
    have hbr : b ∈ r := by
      rcases List.cons_sublist_cons'.mp hab with h | ⟨_,h⟩
      · exact h.subset (by simp)
      · exact List.singleton_sublist.mp h
    have hbc' := (List.cons_sublist_cons'.mp hbc).resolve_right
      (fun h ↦ hn'.1 (h.1 ▸ hbr))
    exact (List.cons_sublist_cons'.mp hab).elim (fun ha ↦ (ih hn'.2 ha hbc').cons x)
      fun h ↦ List.cons_sublist_cons'.mpr (.inr ⟨h.1,hbc'⟩)

def monoPat (down : Bool) := if down then Pat.p123 else Pat.p321

/-- Earlier in the value word V, before the possible change of direction. -/
def prior (down : Bool) (x y : ℕ) := if down then y < x else x < y

/-- Non-record: an earlier entry lies later in the value word. -/
def NonRec (down : Bool) (w : Word) (x : ℕ) :=
  ∃ a, [a,x].Sublist w ∧ prior down x a

lemma matches_mono :
    Matches (monoPat down) a b c ↔ prior down b a ∧ prior down c b := by
  cases down <;> simp [monoPat, Matches, prior, and_comm]


lemma reverse_prior (hne : b ≠ c) : ¬ prior down b c ↔ prior down c b := by
  cases down <;> simp [prior] <;> omega

lemma pair_ne (hn : w.Nodup) (hs : [b,c].Sublist w) : b ≠ c :=
  fun he ↦ (List.nodup_cons.mp (hs.nodup hn)).1 (by simp [he])

theorem mono_chains (hn : w.Nodup) :
    Avoid (monoPat down) w ↔
    w.Pairwise (fun b c ↦ NonRec down w b → NonRec down w c → prior down b c) := by
  rw [List.pairwise_iff_forall_sublist]

  exact ⟨fun h {_ _} hbc ⟨a,hab,ha⟩ _ ↦
    (reverse_prior (pair_ne hn hbc).symm).mp fun hc ↦
      h (splice hn hab hbc) (matches_mono.mpr ⟨ha,hc⟩),
    fun h a b c sub hm ↦
      let ab : [a,b].Sublist w :=
        ((List.nil_sublist [c]).cons_cons b |>.cons_cons a).trans sub
      let bc := List.sublist_of_cons_sublist sub
      let both := matches_mono.mp hm
      (reverse_prior (pair_ne hn bc)).mpr both.2
        (h bc ⟨a,ab,both.1⟩ ⟨b,bc,both.2⟩)⟩

theorem record_chain (hn : w.Nodup) :
    w.Pairwise (fun b c ↦ ¬ NonRec down w c → prior down b c) :=
  List.pairwise_iff_forall_sublist.mpr fun {b _} sub hc ↦
    (reverse_prior (pair_ne hn sub).symm).mp (fun e ↦ hc ⟨b,sub,e⟩)

end Lucky46

