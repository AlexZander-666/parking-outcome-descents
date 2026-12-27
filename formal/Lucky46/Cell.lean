import Lucky46.Dispatch

namespace Lucky46

/-- Each live job builds one stream of instructions, one accumulator,
    and one result record. Locals are erased after the result is copied. -/
def buffer (n : ℕ) (p : Code) := p.length*packetBits n + width n
def bufferMax (n : ℕ) := quota n*packetBits n + width n

def genTime (n : ℕ) (π : Pat) (u : Addr) :=
  headerCost n + (controller π).work n (initial n u) + width n
def genMax (n : ℕ) := headerCost n + 203*Expr.unit (width n)*(n+1)^3 + width n

def cellTime (n : ℕ) :=
  (5*genMax n + bufferMax n) + quota n*(5*opLimit n) +
    (5*headerCost n + recordBits n) + bufferMax n
def cellSpace (n : ℕ) :=
  bufferMax n + (2*genMax n + 2*opLimit n + 2*headerCost n)

structure Cell where
  record : Addr × ℕ
  bill : Bill

def computeCell (bits : List Bool) (π : Pat) (T : Tape) (u : Addr) : Cell :=
  let n := bits.length
  let p := instructions n π u
  let result := execute (readMask bits) (scan n T) (width n) p
  let b := buffer n p
  let prepare := Bill.block (genTime n π u) b
  let copy := Bill.block (headerCost n) (recordBits n)
  let bill := ((prepare.seq (codeBill bits T p)).seq copy).release b
  ⟨(u,result.val),bill⟩

variable {bits : List Bool} {π : Pat} {T : Tape} {u : Addr}

theorem cell_record (bits : List Bool) (π : Pat) (T : Tape) (hi : inside bits.length (bits.length+1) u) :
    (computeCell bits π T u).record =
      (u,bitStep (readMask bits) bits.length π (scan bits.length T) u) := by
  simp only [computeCell,control_exact π hi,bitStep]

theorem cell_bill (π : Pat) (hi : inside bits.length (bits.length+1) u)
    (ht : T.length ≤ slots bits.length) :
    (computeCell bits π T u).bill.Within (cellTime bits.length)
      (recordBits bits.length) (cellSpace bits.length) := by
  let n := bits.length
  let p := instructions n π u
  have hp : p.length ≤ quota n := (control_safe π hi).2
  have hb : buffer n p ≤ bufferMax n :=
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hp) _
  have hg : genTime n π u ≤ genMax n :=
    Nat.add_le_add_right (Nat.add_le_add_left (control_bound π hi) _) _
  have cp := Bill.block_le (le_refl (headerCost n)) (recordBits n)
  have hw := ((Bill.block_le hg (buffer n p)).seq (codeBill_bound ht hp)).seq cp
  rw [Nat.add_zero] at hw
  apply hw.release.weaken
  · exact Nat.add_le_add (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add_left hb _) _) _) hb
  · exact Nat.add_le_add_right hb _

end Lucky46
