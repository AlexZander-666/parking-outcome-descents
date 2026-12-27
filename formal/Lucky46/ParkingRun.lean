import Lucky46.Output

namespace Lucky46

/-- Step semantics: the exact occupied cells are the spots chosen so far. -/
def Vacant (n : ℕ) (occ : Word) (p s : ℕ) : Prop :=
  p ≤ s ∧ s < n ∧ s ∉ occ ∧ ∀ j, p ≤ j → j < s → j ∈ occ

inductive Drive (n : ℕ) (I : Mask) (p : ℕ → ℕ) : ℕ → Word → Prop where
  | start : Drive n I p 0 []
  | park {x s occ} : Drive n I p x occ → x < n → Vacant n occ (p x) s →
      (I x = true ↔ p x = s) → Drive n I p (x+1) (occ ++ [s])

/-- Car x's spot is at index x in the trace. -/
def locations (w : Word) (k : ℕ) := (List.range k).map fun x ↦ w.idxOf x

def Arrived (n : ℕ) (I : Mask) (w : Word) :=
  w.Perm (List.range n) ∧ ∃ p, Drive n I p n (locations w n)

variable {n k x y j s t : ℕ} {occ w l r : Word} {I : Mask} {p : ℕ → ℕ}

lemma Vacant.unique {a : ℕ} (hs : Vacant n occ a s) (ht : Vacant n occ a t) : s = t := by
  rcases Nat.lt_trichotomy s t with h|h|h
  · exact (hs.2.2.1 (ht.2.2.2 s hs.1 h)).elim
  · exact h
  · exact (ht.2.2.1 (hs.2.2.2 t ht.1 h)).elim

theorem Drive.deterministic {a b : Word} (h : Drive n I p k a) (g : Drive n I p k b) :
    a = b := by
  induction h generalizing b with
  | start => cases g; rfl
  | park _ _ hp _ ih =>
    cases g with
    | park g _ hq _ =>
      cases ih g
      rw [hp.unique hq]

lemma locations_succ : locations w (k+1) = locations w k ++ [w.idxOf k] := by
  simp [locations,List.range_succ]

lemma mem_locations : j ∈ locations w x ↔ ∃ y < x, w.idxOf y = j := by
  simp [locations]

lemma drive_iff (hk : k ≤ n) :
    Drive n I p k (locations w k) ↔
    ∀ x < k, Vacant n (locations w x) (p x) (w.idxOf x) ∧
      (I x = true ↔ p x = w.idxOf x) := by
  induction k with
  | zero => exact ⟨fun _ x hx ↦ absurd hx (Nat.not_lt_zero _), fun _ ↦ .start⟩
  | succ k ih =>
    rw [locations_succ]
    constructor
    · intro h
      have last : ∀ a b, a = locations w k ++ [w.idxOf k] → Drive n I p (k+1) a →
          b < k+1 → Vacant n (locations w b) (p b) (w.idxOf b) ∧
            (I b = true ↔ p b = w.idxOf b) := by
        intro a b he hd hb
        cases hd with
        | park prior _ hv hi =>
          obtain ⟨rfl,hb'⟩ := List.append_inj' he (by simp)
          simp only [List.cons.injEq,and_true] at hb'
          cases hb'
          rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hb) with hlt | rfl
          · exact (ih (by omega)).mp prior _ hlt
          · exact ⟨hv,hi⟩
      exact fun b ↦ last _ b rfl h
    · intro h
      have hg := h k (by omega)
      exact .park ((ih (by omega)).mpr (fun x hx ↦ h x (by omega))) hk hg.1 hg.2


lemma location_injective (h : w.Perm (List.range n)) (hx : x < n) (hy : y < n)
    (he : w.idxOf x = w.idxOf y) : x = y := by
  have lx := List.idxOf_lt_length_of_mem (h.mem_iff.mpr (List.mem_range.mpr hx))
  have ly := List.idxOf_lt_length_of_mem (h.mem_iff.mpr (List.mem_range.mpr hy))
  have h1 := List.getElem_idxOf lx
  simp only [he] at h1
  exact h1.symm.trans (List.getElem_idxOf ly)

lemma eligible_drives (hp : w.Perm (List.range n)) (h : Eligible I true w) :
    Drive n I (preferences I w) n (locations w n) := by
  refine (drive_iff le_rfl).mpr ?_
  intro x hx
  have hm := hp.mem_iff.mpr (List.mem_range.mpr hx)
  have hl : w.idxOf x < n :=
    (List.idxOf_lt_length_of_mem hm).trans_eq (hp.length_eq.trans List.length_range)
  have hv : w.idxOf x ∉ locations w x := by
    intro hm'
    obtain ⟨y,hy,he⟩ := mem_locations.mp hm'
    exact (Nat.ne_of_lt hy) (location_injective hp (hy.trans hx) hx he)
  by_cases hi : I x = true
  · simp [Vacant,preferences,hi,hl,hv]
    omega
  · obtain ⟨l,r,hw⟩ := List.mem_iff_append.mp hm
    obtain ⟨t,y,rfl,hy⟩ := h.predecessor hw (by simpa using hi)
    have hn := hp.symm.nodup List.nodup_range
    have he : w.idxOf x = t.length+1 := by
      rw [hw,idx_decomp (hw ▸ hn)]
      simp
    have hw' : w = t ++ y::x::r := by simpa using hw
    have he' : w.idxOf y = t.length := by rw [hw',idx_decomp (hw' ▸ hn)]
    simp only [preferences,if_neg hi]
    refine ⟨⟨by omega,hl,hv,fun j hj ht ↦ ?_⟩,by simp [hi]; omega⟩
    exact mem_locations.mpr ⟨y,hy,by omega⟩


lemma drive_eligible (hp : w.Perm (List.range n)) (h : Drive n I p n (locations w n)) :
    Eligible I true w := by
  have ha := (drive_iff le_rfl).mp h
  have hn := hp.symm.nodup List.nodup_range
  constructor
  · intro x hx _
    obtain ⟨l,hl⟩ := List.head?_eq_some_iff.mp hx
    have hm : x ∈ w := by simp [hl]
    have ⟨hv,hi⟩ := ha x (List.mem_range.mp (hp.mem_iff.mp hm))
    have he : w.idxOf x = 0 := by simp [hl]
    exact hi.mpr (Nat.le_antisymm hv.1 (by omega))
  · refine List.isChain_iff_forall_rel_of_append_cons_cons.mpr ?_
    intro x y l r he
    have hm : y ∈ w := by simp [he]
    have ⟨hv,hi⟩ := ha y (List.mem_range.mp (hp.mem_iff.mp hm))
    apply or_iff_not_imp_right.mpr
    intro hny
    have ht := Nat.lt_of_le_of_ne hv.1 (fun hpy ↦ hny (hi.mpr hpy))
    have hl : w.idxOf x = l.length := by rw [he,idx_decomp (he ▸ hn)]
    have he' : w = (l ++ [x]) ++ y::r := by simpa using he
    have hr : w.idxOf y = l.length+1 := by
      rw [he',idx_decomp (he' ▸ hn)]
      simp
    obtain ⟨a,ha,hx⟩ := mem_locations.mp (hv.2.2.2 l.length (by omega) (by omega))
    have hy := List.mem_range.mp (hp.mem_iff.mp hm)
    have hx' : x < n := List.mem_range.mp (hp.mem_iff.mp (by simp [he]))
    exact (location_injective hp hx' (ha.trans hy) (hl.trans hx.symm)).trans_lt ha

theorem arrived_iff : Arrived n I w ↔ Outcome n I w := by
  rw [outcome_iff]
  exact and_congr_right fun hp ↦ ⟨fun ⟨_,h⟩ ↦ drive_eligible hp h,fun h ↦ ⟨_,eligible_drives hp h⟩⟩

theorem solve_parking (bits : List Bool) (π : Pat) (k : Fin bits.length)
    {r : List ℕ} {c : ℕ} (hr : (π,r) ∈ solve bits) (hc : r[k.val]? = some c) :
    Counts (fun w ↦ Arrived bits.length (maskOf bits) w ∧ Avoid π w ∧ D w = k.val) c := by
  rw [(solve_rows _ _ _).mp hr,get_row _ _ k.isLt] at hc
  cases Option.some.inj hc
  exact (all_coeffs (maskOf bits) bits.length π k.val k.isLt).change fun _ ↦
    and_congr arrived_iff.symm Iff.rfl

end Lucky46
