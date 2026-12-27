import Lucky46.ParkingRun

namespace Lucky46

/-- Little-endian bit vectors. Zero high padding is allowed. -/
def asBits : ℕ → ℕ → List Bool
  | 0, _ => []
  | w+1, a => (a%2 == 1) :: asBits w (a/2)

def asNat : List Bool → ℕ
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2*asNat bs

@[simp] theorem asBits_length (w a : ℕ) : (asBits w a).length = w := by
  induction w generalizing a with
  | zero => rfl
  | succ w ih => simp [asBits,ih]

theorem asBits_inverse {w a : ℕ} (h : a < 2^w) : asNat (asBits w a) = a := by
  induction w generalizing a with
  | zero => simp only [pow_zero] at h; simp only [asBits,asNat]; omega
  | succ w ih =>
    rw [pow_succ] at h
    simp only [asBits,asNat,ih (a := a/2) (by omega),beq_iff_eq]
    split <;> omega

def answer (bits : List Bool) : List (Pat × List (List Bool)) :=
  (solve bits).map (fun r ↦ (r.1,r.2.map (asBits (width bits.length))))

theorem answer_shape (bits : List Bool) :
    (answer bits).map Prod.fst = patterns ∧
    ∀ r ∈ answer bits, r.2.length = bits.length ∧
      ∀ v ∈ r.2, v.length = width bits.length := by
  constructor
  · simpa [answer,Function.comp_def] using solve_keys bits
  · rintro r hr
    obtain ⟨⟨π,t⟩,ht,rfl⟩ := List.mem_map.mp hr
    simp [(solve_rows _ _ _).mp ht]

lemma coefficient_fits (I : Mask) (π : Pat) {k n : ℕ} (hk : k < n) :
    coefficient I n π k < 2^(width n) := by
  rw [← spec_root]
  exact (spec_bound I π (root_inside π hk)).trans_lt (count_fits _)

theorem answer_exact (bits : List Bool) (π : Pat) (k : Fin bits.length) :
    ∃ r v, (π,r) ∈ answer bits ∧ r[k.val]? = some v ∧
      Counts (fun w ↦ Arrived bits.length (maskOf bits) w ∧ Avoid π w ∧ D w = k.val) (asNat v) := by
  have hx := (solve_rows bits π _).mpr rfl
  have hc := get_row bits π k.isLt
  refine ⟨_,asBits (width bits.length) (coefficient (maskOf bits) bits.length π k.val),
    List.mem_map_of_mem (f := fun r : Pat × List ℕ ↦
      (r.1,r.2.map (asBits (width bits.length)))) hx, ?_, ?_⟩
  · simp only [List.getElem?_map,hc,Option.map_some]
  · rw [asBits_inverse (coefficient_fits _ _ k.isLt)]
    exact solve_parking bits π k hx hc

end Lucky46
