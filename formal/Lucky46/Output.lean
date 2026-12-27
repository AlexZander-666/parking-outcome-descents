import Lucky46.Execute

namespace Lucky46

def patterns : List Pat := [.p123,.p132,.p213,.p231,.p312,.p321]

theorem patterns_all (π : Pat) : π ∈ patterns := by cases π <;> decide
theorem patterns_nodup : patterns.Nodup := by decide
theorem patterns_count : patterns.length = 6 := rfl

def maskOf (bits : List Bool) : Mask := fun i ↦ bits[i]?.getD false

theorem maskOf_eq (bits : List Bool) :
    maskOf bits = inputMask (n := bits.length) (fun i ↦ bits[i.val]) := by
  ext i
  by_cases hi : i < bits.length
  · simp [maskOf,inputMask,hi]
  · simp [maskOf,inputMask,hi]

def rowOf (bits : List Bool) (π : Pat) : List ℕ :=
  let T := bitTable (maskOf bits) bits.length π
  extract bits.length π T

def solve (bits : List Bool) := patterns.map fun π ↦ (π,rowOf bits π)

theorem solve_keys (bits : List Bool) : (solve bits).map Prod.fst = patterns := by
  simp [solve,Function.comp_def]

theorem solve_rows (bits : List Bool) (π : Pat) (r : List ℕ) :
    (π,r) ∈ solve bits ↔ r = rowOf bits π := by
  simp [solve,patterns_all,eq_comm]

@[simp] lemma row_length (bits : List Bool) (π : Pat) :
    (rowOf bits π).length = bits.length := by simp [rowOf,extract]

lemma get_row (bits : List Bool) (π : Pat) {k : ℕ} (hk : k < bits.length) :
    (rowOf bits π)[k]? = some (coefficient (maskOf bits) bits.length π k) :=
  extract_correct (bitTable_correct _ _ _) hk

/-- Every bit vector, every label, each requested degree, distinct outcomes only. -/
theorem solve_exact (bits : List Bool) (π : Pat) (k : Fin bits.length) :
    ∃ r c, (π,r) ∈ solve bits ∧ r.length = bits.length ∧ r[k.val]? = some c ∧
      Counts (fun w ↦ Outcome bits.length (maskOf bits) w ∧ Avoid π w ∧ D w = k.val) c :=
  ⟨_,_,(solve_rows _ _ _).mpr rfl, row_length _ _, get_row _ _ k.isLt,
    all_coeffs _ _ _ _ k.isLt⟩

end Lucky46
