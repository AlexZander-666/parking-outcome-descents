import Lucky46.SafeData

namespace Lucky46

variable {n d : ℕ} {I : Mask} {w l : Word} {bits : List Bool} {π : Pat}

theorem short_free (hl : w.length < 3) (π : Pat) : Avoid π w := by
  intro x y z hs
  have hn : 3 ≤ w.length := hs.length_le
  omega

theorem first_car (hn : 0 < n) (h : Arrived n I w) : I 0 = true := by
  obtain ⟨hp,hk⟩ := (arrived_iff.mp h)
  obtain ⟨l,r,he⟩ := List.mem_iff_append.mp (hp.mem_iff.mpr (List.mem_range.mpr hn))
  rcases List.eq_nil_or_concat l with hl | ⟨t,x,ht⟩
  · exact hk.first _ (by simp [he,hl]) rfl
  · have eq : w = t ++ x::0::r := by simpa [ht] using he
    exact (hk.edge eq).resolve_left (Nat.not_lt_zero _)

theorem absent_first (hn : 0 < bits.length) (hi : maskOf bits 0 = false) (π : Pat) (d : ℕ) :
    Counts (Original bits π d) 0 :=
  Counts.none fun _ h ↦ Bool.false_ne_true (hi.symm.trans (first_car hn h.1))

theorem high_degree (hn : 0 < bits.length) (hd : bits.length ≤ d) (π : Pat) :
    Counts (Original bits π d) 0 := by
  apply Counts.none
  intro w hw
  have hp := hw.1.1
  have len : w.length = bits.length := hp.length_eq.trans List.length_range
  have hv : D w ≤ w.length-1 := by
    rw [← revs_up]
    exact revs_le false (hp.symm.nodup List.nodup_range)
  have := hw.2.2
  omega

theorem short_all (hn : bits.length < 3) (π : Pat) (d : ℕ) (w : Word) :
    Original bits π d w ↔ Arrived bits.length (maskOf bits) w ∧ D w = d := by
  refine ⟨fun h ↦ ⟨h.1,h.2.2⟩, fun ⟨ha,hd⟩ ↦ ⟨ha,?_,hd⟩⟩
  exact short_free ((ha.1.length_eq.trans List.length_range).trans_lt hn) _

theorem output_no_first {r : List (List Bool)} {k : ℕ} {v : List Bool}
    (hi : maskOf bits 0 = false) (hr : (π,r) ∈ (machine bits).result)
    (hv : r[k]? = some v) : asNat v = 0 := by
  have hn := (List.getElem?_eq_some_iff.mp hv).1
  rw [(row_iff _ _ _).mp hr, List.length_map,row_length] at hn
  exact (every_output hr hv).unique (absent_first (by omega) hi _ _)

end Lucky46
