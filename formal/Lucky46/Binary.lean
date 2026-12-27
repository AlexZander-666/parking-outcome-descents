import Lucky46.Schedule
import Mathlib.Tactic.Ring

namespace Lucky46

/-- A metered bit-vector result. A tick is one constant-arity bit operation
    (a full-adder slice including its carry counts as one), or a bit copy. -/
structure Meter where
  val : ℕ
  ticks : ℕ
  deriving Repr

/-- Least significant end first. Only the low bit of each argument enters a slice. -/
def ripple : ℕ → ℕ → ℕ → ℕ → Meter
  | 0, _, _, _ => ⟨0,0⟩
  | w+1, a, b, carry =>
    let s := a%2 + b%2 + carry
    let hi := ripple w (a/2) (b/2) (s/2)
    ⟨s%2 + 2*hi.val, 1 + hi.ticks⟩

variable {w k a b c : ℕ}

@[simp] lemma ripple_ticks (w a b c : ℕ) : (ripple w a b c).ticks = w := by
  induction w generalizing a b c with
  | zero => rfl
  | succ w ih => simp [ripple,ih,Nat.add_comm]

theorem ripple_exact (hc : c ≤ 1) (h : a+b+c < 2^w) :
    (ripple w a b c).val = a+b+c := by
  induction w generalizing a b c with
  | zero => simp only [ripple]; simp only [pow_zero] at h; omega
  | succ w ih =>
    rw [pow_succ] at h
    simp only [ripple]
    rw [ih (by omega) (by omega)]
    omega

/-- Binary school multiplication, with w-bit registers and k multiplier bits.
    Select a row, shift the previous result and add. Terminal zeroing costs w. -/
def school (w : ℕ) : ℕ → ℕ → ℕ → Meter
  | 0, _, _ => ⟨0,w⟩
  | k+1, a, b =>
    let hi := school w k (a/2) b
    let row := if a%2 = 1 then b else 0
    let tot := ripple w (2*hi.val) row 0
    ⟨tot.val,hi.ticks + (2*w+1) + tot.ticks⟩

lemma school_ticks (w k a b : ℕ) : (school w k a b).ticks = w + k*(3*w+1) := by
  induction k generalizing a with
  | zero => simp [school]
  | succ k ih =>
    simp only [school,ih,ripple_ticks]
    ring

lemma row_split (a b : ℕ) :
    2*(a/2*b) + (if a%2=1 then b else 0) = a*b := by
  rw [← Nat.mul_assoc]
  by_cases h : a%2=1
  · rw [if_pos h,← Nat.succ_mul,show (2*(a/2)).succ=a by omega]
  · rw [if_neg h,Nat.add_zero,show 2*(a/2)=a by omega]

theorem school_exact (ha : a < 2^k) (hp : a*b < 2^w) :
    (school w k a b).val = a*b := by
  induction k generalizing a with
  | zero =>
    simp only [pow_zero] at ha
    simp [school,show a = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at ha
    have hs := row_split a b
    simp only [school]
    rw [ih (by omega) (by omega),ripple_exact (by decide) (by omega),Nat.add_zero,hs]

end Lucky46
