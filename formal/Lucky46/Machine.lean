import Lucky46.Layers

namespace Lucky46

/-- A first pass keeps the input, end-marked digits, and the width template.
    One constant-size scan body per mark and per pair of marks is charged. -/
def startup (bits : List Bool) :=
  let a := (marks bits).length
  let w := (wordTemplate bits).length
  Bill.block (32*(1+a+a*a+w)) (bits.length+a+w)

def startTime (n : ℕ) :=
  5*(32*(1+(n+1)+(n+1)*(n+1)+width n)) + (n+(n+1)+width n)
def startKeep (n : ℕ) := n+(n+1)+width n
def startSpace (n : ℕ) := 2*(32*(1+(n+1)+(n+1)*(n+1)+width n))

theorem startup_bound (bits : List Bool) :
    (startup bits).Within (startTime bits.length) (startKeep bits.length) (startSpace bits.length) := by
  simp only [startup,template_length,marks,List.length_cons,List.length_map]
  exact Bill.block_le (le_refl _) _

def extractTime (n : ℕ) := headerCost n + scanCost n + width n

def outputBill (n : ℕ) (π : Pat) (T : Tape) (k : ℕ) :=
  Bill.block (headerCost n + (probe (width n) (root n π k) T).ticks + width n) (width n)

def rowTime (n : ℕ) := slots n*cellTime n + (5*headerCost n+3) +
    n*(5*extractTime n + width n)
def rowKeep (n : ℕ) := slots n*recordBits n + 3 + n*width n
def rowSpace (n : ℕ) := cellSpace n + 2*headerCost n + 2*extractTime n

structure Report (α : Type) where
  result : α
  bill : Bill

abbrev BinaryRow := Pat × List (List Bool)

def report (bits : List Bool) (π : Pat) : Report BinaryRow :=
  let n := bits.length
  let S := populate bits π (n+1)
  let w := (wordTemplate bits).length
  let degrees := List.range n
  let r := degrees.map (fun k ↦ asBits w (scan n S.tape (root n π k)))
  let labeled := S.bill.seq (Bill.block (headerCost n) 3)
  ⟨(π,r),labeled.seq (Bill.chain (outputBill n π S.tape) degrees)⟩

theorem report_cost (bits : List Bool) (π : Pat) :
    (report bits π).bill.Within (rowTime bits.length) (rowKeep bits.length) (rowSpace bits.length) := by
  let n := bits.length
  let S := populate bits π (n+1)
  have hb := populate_capacity (bits:=bits) π (l:=n+1) le_rfl
  have hdeg : ∀ k ∈ List.range n, (outputBill n π S.tape k).Within
      (5*extractTime n+width n) (width n) (2*extractTime n) := fun k _ ↦
    Bill.block_le (Nat.add_le_add_right (Nat.add_le_add_left (probe_bound hb (root n π k)) _) _) _
  have hr := Bill.chain_le hdeg
  rw [List.length_range] at hr
  have hc := populate_cost (bits:=bits) (l:=n+1) π le_rfl
  rw [← Nat.mul_assoc,← Nat.mul_assoc (n+1) (layerCount _)] at hc
  exact (hc.seq (Bill.block_le (le_refl (headerCost n)) 3)).seq hr

/-- The bill records upper bit charges, and is not data used to compute an answer. -/
def machine (bits : List Bool) : Report (List BinaryRow) :=
  ⟨patterns.map (fun π ↦ (report bits π).result),
    (startup bits).seq (Bill.chain (fun π ↦ (report bits π).bill) patterns)⟩

def totalTime (n : ℕ) := startTime n + 6*rowTime n
def totalKeep (n : ℕ) := startKeep n + 6*rowKeep n
def extraSpace (n : ℕ) := startSpace n + rowSpace n
def peakSpace (n : ℕ) := totalKeep n + extraSpace n

theorem machine_cost (bits : List Bool) :
    (machine bits).bill.Within (totalTime bits.length) (totalKeep bits.length)
      (extraSpace bits.length) := by
  have h : ∀ π ∈ patterns, (report bits π).bill.Within
      (rowTime bits.length) (rowKeep bits.length) (rowSpace bits.length) :=
    fun π _ ↦ report_cost bits π
  exact (startup_bound bits).seq (Bill.chain_le h)

theorem machine_eq (bits : List Bool) : (machine bits).result = answer bits := by
  rw [← stream_eq]
  simp only [stream,machine,report,populate_eq _ le_rfl]

end Lucky46
