import Lucky46.Two

namespace Lucky46

/-- Public input type. The bit at Fin n index i refers to car i+1. -/
def inputMask {n : ℕ} (bits : Fin n → Bool) : Mask :=
  fun i ↦ if h : i < n then bits ⟨i,h⟩ else false

def coefficient (I : Mask) (n : ℕ) (π : Pat) (k : ℕ) : ℕ :=
  match π with
  | .p123 => mc I true (values true n) true 0 (degree true n k)
  | .p321 => mc I false (values false n) true 0 (degree false n k)
  | .p132 => iv I true true n 0 true k
  | .p231 => iv I true false n 0 true k
  | .p213 => iv I false true n 0 true k
  | .p312 => iv I false false n 0 true k

theorem all_coeffs (I : Mask) (n : ℕ) (π : Pat) (k : ℕ) (hk : k < n) :
    Counts (Row n I π k) (coefficient I n π k) := by
  cases π with
  | p123 => exact two I true hk
  | p321 => exact two I false hk
  | p132 => exact four I true true n k
  | p231 => exact four I true false n k
  | p213 => exact four I false true n k
  | p312 => exact four I false false n k

theorem six {n : ℕ} (bits : Fin n → Bool) (π : Pat) (k : Fin n) :
    Counts (fun w ↦ Outcome n (inputMask bits) w ∧ Avoid π w ∧ D w = k.val)
      (coefficient (inputMask bits) n π k.val) :=
  all_coeffs _ _ _ _ k.isLt

end Lucky46

