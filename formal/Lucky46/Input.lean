import Lucky46.Tape

namespace Lucky46

/-- Copy the bits once and allocate the word width in unary. Forming the extra
    square is just a pair of nested loops over the copied string with an end mark. -/
def marks (bits : List Bool) : List Unit := () :: bits.map (fun _ ↦ ())
def wordTemplate (bits : List Bool) : List Unit :=
  ((marks bits).flatMap (fun _ ↦ marks bits)) ++ List.replicate 4 ()

theorem template_length (bits : List Bool) :
    (wordTemplate bits).length = width bits.length := by
  simp [wordTemplate,List.length_flatMap,List.map_const',marks,width,Nat.add_mul]
  ring

/-- Compare a W-bit offset to zero, decrement saturating at zero, then select
    the first matching input bit. Both scans include a return sweep. -/
def inputPass (w : ℕ) : List Bool → ℕ → Bool × ℕ
  | [], _ => (false,w)
  | b::bs, x =>
    let tail := inputPass w bs (x-1)
    (if x=0 then b else tail.1,tail.2+16*(w+1))

theorem inputPass_exact (w : ℕ) (bits : List Bool) (x : ℕ) :
    (inputPass w bits x).1 = maskOf bits x := by
  induction bits generalizing x with
  | nil => simp [inputPass,maskOf]
  | cons b bs ih => cases x <;> simp [inputPass,ih,maskOf]

theorem inputPass_ticks (w : ℕ) (bits : List Bool) (x : ℕ) :
    (inputPass w bits x).2 = w + bits.length*(16*(w+1)) := by
  induction bits generalizing x with
  | nil => simp [inputPass]
  | cons b bs ih => simp [inputPass,ih,Nat.succ_mul,Nat.add_assoc]

def inputCost (n : ℕ) := width n + n*(16*(width n+1))
def readMask (bits : List Bool) : Mask := fun x ↦ (inputPass (width bits.length) bits x).1
theorem readMask_eq (bits : List Bool) : readMask bits = maskOf bits :=
  funext (inputPass_exact _ _)

def stream (bits : List Bool) :=
  let n := bits.length
  let w := (wordTemplate bits).length
  patterns.map fun π ↦
    let T := roll (readMask bits) n π (n+1)
    (π, (List.range n).map fun k ↦ asBits w (scan n T (root n π k)))

theorem stream_eq (bits : List Bool) : stream bits = answer bits := by
  rw [← tape_eq]
  simp [stream,tapeAnswer,fromTape,template_length,readMask_eq,Function.comp_def]

end Lucky46
