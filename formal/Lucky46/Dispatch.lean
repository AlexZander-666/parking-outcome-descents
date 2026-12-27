import Lucky46.Ledger

namespace Lucky46

/-- Only read an input bit when the guard calls for it. -/
def guardCost (bits : List Bool) (test : Bool) (x : ℕ) :=
  if test then (inputPass (width bits.length) bits x).2 else 0

def accessCost (bits : List Bool) (T : Tape) : Op → ℕ
  | .zero | .one => 0
  | .copy g x i => guardCost bits g x + (probe (width bits.length) i T).ticks
  | .prod g x i j =>
    guardCost bits g x + (probe (width bits.length) i T).ticks +
      (probe (width bits.length) j T).ticks

def opTicks (bits : List Bool) (T : Tape) (o : Op) :=
  let n := bits.length
  let a := o.binary (readMask bits) (scan n T) (width n)
  headerCost n + accessCost bits T o + (a.ticks + width n)

def opLimit (n : ℕ) :=
  headerCost n + (inputCost n + 2*scanCost n) + maxTerm (width n)

/-- Each member consumes and rewrites the W-bit accumulator, retaining no
    other scratch. Visiting the stored packet sequence backwards realizes
    the right fold in 'execute'. -/
def opBill (bits : List Bool) (T : Tape) (o : Op) :=
  Bill.block (opTicks bits T o) 0

def codeBill (bits : List Bool) (T : Tape) (p : Code) :=
  Bill.chain (opBill bits T) p.reverse

variable {bits : List Bool} {T : Tape} {n : ℕ} {π : Pat} {p : Code}

lemma guardCost_bound (bits : List Bool) (g : Bool) (x : ℕ) :
    guardCost bits g x ≤ inputCost bits.length := by
  cases g <;> simp [guardCost,inputCost,inputPass_ticks]

lemma probe_bound (h : T.length ≤ slots n) (i : Addr) :
    (probe (width n) i T).ticks ≤ scanCost n := by
  rw [probe_ticks]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

lemma access_bound (h : T.length ≤ slots bits.length) (o : Op) :
    accessCost bits T o ≤ inputCost bits.length + 2*scanCost bits.length := by
  cases o with
  | zero | one => exact Nat.zero_le _
  | copy g x i =>
    have := guardCost_bound bits g x
    have := probe_bound h i
    simp only [accessCost]
    omega
  | prod g x i j =>
    have hg := guardCost_bound bits g x
    have hi := probe_bound h i
    have hj := probe_bound h j
    simp only [accessCost]
    omega

lemma opTicks_bound (h : T.length ≤ slots bits.length) (o : Op) :
    opTicks bits T o ≤ opLimit bits.length :=
  Nat.add_le_add (Nat.add_le_add_left (access_bound h o) _) (op_arithmetic _ _ _ _)

theorem codeBill_bound (h : T.length ≤ slots bits.length) (hp : p.length ≤ quota bits.length) :
    (codeBill bits T p).Within (quota bits.length*(5*opLimit bits.length)) 0
      (2*opLimit bits.length) := by
  have hw : ∀ o ∈ p.reverse,
      (opBill bits T o).Within (5*opLimit bits.length + 0) 0 (2*opLimit bits.length) :=
    fun o _ ↦ Bill.block_le (opTicks_bound h o) _
  have hc := Bill.chain_le hw
  simp only [List.length_reverse,Nat.mul_zero,Nat.add_zero] at hc
  exact hc.weaken (Nat.mul_le_mul_right _ hp) le_rfl

/-- Total charged arithmetic is the exact execute meter, apart from the
    initial zero accumulator. Access and routing costs are additional. -/
theorem charged_arithmetic (bits : List Bool) (T : Tape) (p : Code) :
    (execute (readMask bits) (scan bits.length T) (width bits.length) p).ticks +
      (p.map (fun o ↦ headerCost bits.length + accessCost bits T o)).sum =
    width bits.length + (p.map (opTicks bits T)).sum := by
  induction p with
  | nil => simp [execute]
  | cons o p ih =>
    simp only [execute,List.map_cons,List.sum_cons,opTicks,ripple_ticks] at *
    omega

end Lucky46
