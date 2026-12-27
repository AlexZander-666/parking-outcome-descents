import Lucky46

/-! A sequential bit-level realization of the table probe. The packed tape is
a single list of bits. The empty list marks its end. Each record begins with
one frame bit, followed by the query-shaped key and the little-endian value.
Numeric lengths and ticks in the statements are accounting quantities. -/

namespace Lucky46.Probes

variable {w n l : ℕ} {i j : Addr} {T : Tape} {bits : List Bool}

/-- A word of unary marks followed by blank cells. -/
def unary (w a : ℕ) : List Bool :=
  List.replicate (min a w) true ++ List.replicate (w-a) false

theorem unary_length (w a : ℕ) : (unary w a).length = w := by
  simp only [unary, List.length_append, List.length_replicate]
  omega

theorem unary_read {a : ℕ} (ha : a ≤ w) : (unary w a).count true = a := by
  simp [unary, min_eq_left ha, List.count_replicate]

def FitsKey (w : ℕ) (i : Addr) : Prop := i.m ≤ w ∧ i.s ≤ w ∧ i.k ≤ w

def key (w : ℕ) (i : Addr) : List Bool :=
  unary w i.m ++ (unary w i.s ++ (unary w i.k ++ [i.e]))

theorem key_length (w : ℕ) (i : Addr) : (key w i).length = 3*w+1 := by
  simp only [key, List.length_append, unary_length, List.length_cons, List.length_nil]
  omega

theorem key_eq (hi : FitsKey w i) (hj : FitsKey w j) : key w i = key w j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ congrArg _ h⟩
  unfold key at h
  obtain ⟨hm, h⟩ := List.append_inj h (by simp only [unary_length])
  obtain ⟨hs, h⟩ := List.append_inj h (by simp only [unary_length])
  obtain ⟨hk, he⟩ := List.append_inj h (by simp only [unary_length])
  have field : ∀ {x y : ℕ}, x ≤ w → y ≤ w → unary w x = unary w y → x = y := by
    intro x y hx hy hxy
    rw [← unary_read hx, hxy, unary_read hy]
  have em := field hi.1 hj.1 hm
  have es := field hi.2.1 hj.2.1 hs
  have ek := field hi.2.2 hj.2.2 hk
  cases i
  cases j
  simp_all only [List.cons.injEq, and_true]

def record (w : ℕ) (a : Addr × ℕ) : List Bool := true :: (key w a.1 ++ asBits w a.2)

def pack (w : ℕ) (T : Tape) : List Bool := T.flatMap (record w)

theorem record_length (w : ℕ) (a : Addr × ℕ) : (record w a).length = 4*w+2 := by
  simp only [record, List.length_cons, List.length_append, key_length, asBits_length]
  omega

theorem record_room (n : ℕ) (a : Addr × ℕ) :
    (record (width n) a).length ≤ recordBits n := by
  rw [record_length, recordBits]
  omega

theorem pack_length (w : ℕ) (T : Tape) : (pack w T).length = T.length*(4*w+2) := by
  simp [pack, List.length_flatMap, record_length, List.map_const']

theorem pack_room (n : ℕ) (T : Tape) :
    (pack (width n) T).length ≤ T.length*recordBits n := by
  rw [pack_length, recordBits]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The last two fields are the unconsumed suffix and the slice tally.
Each comparison slice allows two reads, XNOR, AND, two advances and
two returns. The running equality bit is updated even after a mismatch. -/
def compareKey : List Bool → List Bool → Bool → Bool × List Bool × ℕ
  | [], t, eq => (eq, t, 1)
  | _::_, [], _ => (false, [], 1)
  | a::q, b::t, eq =>
    let r := compareKey q t (eq && decide (a = b))
    (r.1, r.2.1, r.2.2+8)

theorem compareKey_spec (q k t : List Bool) (eq : Bool) (h : q.length = k.length) :
    compareKey q (k ++ t) eq = (eq && decide (q = k), t, 8*q.length+1) := by
  induction q generalizing k eq with
  | nil =>
    cases k with
    | nil => simp [compareKey]
    | cons => simp at h
  | cons a q ih =>
    cases k with
    | nil => simp at h
    | cons b k =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      simp [compareKey, ih k _ h, Bool.and_assoc, Nat.mul_succ,
        Nat.add_comm, Nat.add_left_comm]

theorem compareKey_rest (q t : List Bool) (eq : Bool) :
    (compareKey q t eq).2.1.length ≤ t.length := by
  induction q generalizing eq t with
  | nil => exact le_rfl
  | cons a q ih =>
    cases t with
    | nil => exact le_rfl
    | cons b t => exact Nat.le_succ_of_le (ih t _)

/-- A conditional overwrite per bit. Each slice allows two reads, one
controlled selection, one write, two advances and two returns. -/
def selectWord (takeNew : Bool) : List Bool → List Bool → List Bool × List Bool × ℕ
  | [], t => ([], t, 1)
  | _::_, [] => ([], [], 1)
  | a::old, b::t =>
    let r := selectWord takeNew old t
    ((if takeNew then b else a)::r.1, r.2.1, r.2.2+8)

theorem selectWord_spec (takeNew : Bool) (old data t : List Bool)
    (h : old.length = data.length) :
    selectWord takeNew old (data ++ t) =
      (if takeNew then data else old, t, 8*old.length+1) := by
  induction old generalizing data with
  | nil =>
    cases data with
    | nil => simp [selectWord]
    | cons => simp at h
  | cons a old ih =>
    cases data with
    | nil => simp at h
    | cons b data =>
      simp only [List.length_cons, Nat.succ.injEq] at h
      cases takeNew <;> simp [selectWord, ih data h, Nat.mul_succ,
        Nat.add_comm, Nat.add_left_comm]

theorem selectWord_rest (takeNew : Bool) (old t : List Bool) :
    (selectWord takeNew old t).2.1.length ≤ t.length := by
  induction old generalizing t with
  | nil => exact le_rfl
  | cons a old ih =>
    cases t with
    | nil => exact le_rfl
    | cons b t => exact Nat.le_succ_of_le (ih t)

/-- The first bit records whether any earlier record matched. -/
abbrev Cursor := Bool × List Bool

/-- One parsed record, starting just after its frame bit. Six further slots
cover the frame visit and return, the test for a fresh hit, and flag update. -/
def visit (q : List Bool) (c : Cursor) (t : List Bool) : Cursor × List Bool × ℕ :=
  let test := compareKey q t true
  let word := selectWord (!c.1 && test.1) c.2 test.2.1
  ((c.1 || test.1, word.1), word.2.1, test.2.2 + word.2.2 + 6)

theorem visit_rest (q : List Bool) (c : Cursor) (t : List Bool) :
    (visit q c t).2.1.length ≤ t.length :=
  (selectWord_rest _ _ _).trans (compareKey_rest _ _ _)

def visitTicks (w : ℕ) := (8*(3*w+1)+1) + (8*w+1) + 6

theorem visit_le (w : ℕ) : visitTicks w ≤ recordTicks w := by
  unfold visitTicks recordTicks
  omega

theorem visit_spec (hi : FitsKey w i) (hj : FitsKey w j) (found : Bool) (acc : List Bool)
    (ha : acc.length = w) (x : ℕ) (t : List Bool) :
    visit (key w i) (found, acc) (key w j ++ (asBits w x ++ t)) =
      ((found || decide (i = j), if !found && decide (i = j) then asBits w x else acc),
        t, visitTicks w) := by
  unfold visit
  rw [compareKey_spec _ _ _ _ (by simp only [key_length])]
  simp only [Bool.true_and, key_eq hi hj, key_length]
  rw [selectWord_spec _ _ _ _ (by rw [ha, asBits_length])]
  simp only [ha, visitTicks]

/-- Forward sweep. The frame bit guarantees structural progress, without
a record-count parameter or an address lookup. The tally is a ghost. -/
def sweep (q : List Bool) (c : Cursor) (t : List Bool) : List Bool × ℕ :=
  match t with
  | [] => (c.2, 0)
  | _::tail =>
    let r := visit q c tail
    let next := sweep q r.1 r.2.1
    (next.1, r.2.2 + next.2)
termination_by t.length
decreasing_by exact Nat.lt_succ_of_le (visit_rest _ _ _)

def FitsTape (w : ℕ) (T : Tape) : Prop := ∀ a ∈ T, FitsKey w a.1 ∧ a.2 < 2^w

theorem sweep_spec (hi : FitsKey w i) (ht : FitsTape w T) (found : Bool) (acc : List Bool)
    (ha : acc.length = w) (hz : found = false → acc = asBits w 0) :
    sweep (key w i) (found, acc) (pack w T) =
      (if found then acc else asBits w (probe w i T).val, T.length*visitTicks w) := by
  induction T generalizing found acc with
  | nil =>
    change sweep _ _ [] = _
    rw [sweep]
    cases found <;> simp [probe, hz]
  | cons a T ih =>
    rcases a with ⟨j,x⟩
    have hj := (ht (j,x) List.mem_cons_self).1
    have hs : FitsTape w T := fun b hb ↦ ht b (List.mem_cons_of_mem _ hb)
    have unpack : pack w ((j,x)::T) = true :: (key w j ++ (asBits w x ++ pack w T)) := by
      simp only [pack, List.flatMap_cons, record, List.cons_append, List.append_assoc]
    rw [unpack, sweep, visit_spec hi hj found acc ha]
    have hu : (if !found && decide (i = j) then asBits w x else acc).length = w := by
      split <;> simp only [asBits_length, ha]
    have hv : (found || decide (i = j)) = false →
        (if !found && decide (i = j) then asBits w x else acc) = asBits w 0 := by
      cases found <;> by_cases h : i = j <;> simp [h, hz]
    simp only [ih hs _ _ hu hv, List.length_cons, Nat.succ_mul, probe]
    cases found <;> by_cases h : i = j <;> simp [h, Nat.add_comm]

/-- The zero accumulator takes one initialization slice per bit.
The query is already a bit word, separate from the packed store. -/
def bitProbe (w : ℕ) (q tape : List Bool) : List Bool × ℕ :=
  let r := sweep q (false, asBits w 0) tape
  (r.1, w + r.2)

theorem bitProbe_eq (hi : FitsKey w i) (ht : FitsTape w T) :
    bitProbe w (key w i) (pack w T) =
      (asBits w (probe w i T).val, w + T.length * visitTicks w) := by
  unfold bitProbe
  rw [sweep_spec hi ht _ _ (asBits_length _ _) (fun _ ↦ rfl)]
  rfl

theorem probe_range (ht : FitsTape w T) (i : Addr) : (probe w i T).val < 2^w := by
  induction T with
  | nil => exact Nat.two_pow_pos _
  | cons a T ih =>
    rcases a with ⟨j,x⟩
    simp only [probe]
    split
    · exact (ht _ List.mem_cons_self).2
    · exact ih (fun b hb ↦ ht b (List.mem_cons_of_mem _ hb))

theorem bitProbe_correct (hi : FitsKey w i) (ht : FitsTape w T) :
    asNat (bitProbe w (key w i) (pack w T)).1 = (probe w i T).val ∧
    (bitProbe w (key w i) (pack w T)).2 ≤ (probe w i T).ticks := by
  rw [bitProbe_eq hi ht, probe_ticks]
  exact ⟨asBits_inverse (probe_range ht i), Nat.add_le_add_left
    (Nat.mul_le_mul_left _ (visit_le _)) _⟩

theorem key_fits (hl : l ≤ n+1) (hi : inside n l i) : FitsKey (width n) i := by
  have := unary_room n
  obtain ⟨hm,hs,hk⟩ := hi
  unfold FitsKey
  omega

theorem populate_fits (π : Pat) (hl : l ≤ bits.length+1) :
    FitsTape (width bits.length) (populate bits π l).tape := by
  intro a ha
  obtain ⟨hm,hs,hk,hx⟩ := all_records π hl a ha
  exact ⟨key_fits le_rfl ⟨Nat.lt_succ_of_le hm,hs,hk⟩,hx⟩

def packedTable (bits : List Bool) (π : Pat) (l : ℕ) : List Bool :=
  pack (width bits.length) (populate bits π l).tape

theorem table_room (π : Pat) (hl : l ≤ bits.length+1) :
    (packedTable bits π l).length ≤ slots bits.length * recordBits bits.length :=
  (pack_room _ _).trans (Nat.mul_le_mul_right _ (populate_capacity π hl))

/-- Extending the packed store writes just the new layer, in the same order. -/
theorem packedTable_succ (bits : List Bool) (π : Pat) (l : ℕ) :
    packedTable bits π (l+1) = packedTable bits π l ++
      (keys bits.length l).flatMap (fun u ↦ record (width bits.length)
        (computeCell bits π (populate bits π l).tape u).record) := by
  simp only [packedTable, pack, populate, List.flatMap_append, List.flatMap_map]

def fetch (bits : List Bool) (π : Pat) (l : ℕ) (i : Addr) : List Bool × ℕ :=
  bitProbe (width bits.length) (key (width bits.length) i) (packedTable bits π l)

def ValidFetch (bits : List Bool) (π : Pat) (l : ℕ) (i : Addr) : Prop :=
  let T := (populate bits π l).tape
  let r := fetch bits π l i
  r.1 = asBits (width bits.length) (scan bits.length T i) ∧
  asNat r.1 = spec (maskOf bits) bits.length π i ∧
  r.2 ≤ (probe (width bits.length) i T).ticks ∧
  (probe (width bits.length) i T).ticks ≤ scanCost bits.length

theorem valid_fetch (π : Pat) (hl : l ≤ bits.length+1) (hi : inside bits.length l i) :
    ValidFetch bits π l i := by
  have hk := key_fits hl hi
  have ht := populate_fits π hl
  have h := bitProbe_correct hk ht
  exact ⟨congrArg Prod.fst (bitProbe_eq hk ht),
    h.1.trans ((populate_accurate π hl).agrees _ hi),
    h.2, probe_bound (populate_capacity π hl) i⟩

/-- All operand reads are covered, including both operands of a product
whose guard is false. -/
theorem instruction_fetch (π : Pat) {u : Addr} (hu : inside bits.length (bits.length+1) u)
    (o : Op) (ho : o ∈ instructions bits.length π u) :
    match o with
    | .zero | .one => True
    | .copy _ _ a => ValidFetch bits π u.m a
    | .prod _ _ a b => ValidFetch bits π u.m a ∧ ValidFetch bits π u.m b := by
  have hs := (control_safe π hu).1 o ho
  cases o with
  | zero | one => trivial
  | copy => exact valid_fetch π hu.1.le hs.2
  | prod => exact ⟨valid_fetch π hu.1.le hs.2.1, valid_fetch π hu.1.le hs.2.2⟩

theorem output_fetch (bits : List Bool) (π : Pat) (k : Fin bits.length) :
    ValidFetch bits π (bits.length+1) (root bits.length π k.val) :=
  valid_fetch π le_rfl (root_inside π k.isLt)

/-- Copy a source track to the output stream. Each bit permits a read, a
write, two advances and two return moves. -/
def emit : List Bool → List Bool × ℕ
  | [] => ([], 0)
  | b::bs =>
    let r := emit bs
    (b::r.1, r.2+6)

theorem emit_eq (s : List Bool) : emit s = (s, 6*s.length) := by
  induction s with
  | nil => rfl
  | cons b bs ih => simp only [emit, ih, List.length_cons, Nat.mul_succ]

theorem emit_bill (n : ℕ) (a : Addr × ℕ) :
    let r := emit (record (width n) a)
    r.1 = record (width n) a ∧ r.1.length ≤ recordBits n ∧
    r.2 ≤ headerCost n ∧ (Bill.block r.2 (recordBits n)).Within
      (5*headerCost n + recordBits n) (recordBits n) (2*headerCost n) := by
  have hb : 6*(record (width n) a).length ≤ headerCost n := by
    rw [record_length, headerCost]
    omega
  simp only [emit_eq]
  exact ⟨trivial,record_room n a,hb,Bill.block_le hb _⟩

/-- Valuation interface of the original arithmetic unit. -/
def packedRead (n : ℕ) (t : List Bool) : Valuation :=
  fun a ↦ asNat (bitProbe (width n) (key (width n) a) t).1

theorem packed_agrees (π : Pat) (hl : l ≤ bits.length+1) :
    Agrees bits.length l (packedRead bits.length (packedTable bits π l))
      (spec (maskOf bits) bits.length π) :=
  fun _ hi ↦ (valid_fetch π hl hi).2.1

def packedCell (bits : List Bool) (π : Pat) (t : List Bool) (u : Addr) : List Bool :=
  let n := bits.length
  let z := execute (readMask bits) (packedRead n t) (width n) (instructions n π u)
  (emit (record (width n) (u,z.val))).1

theorem packedCell_eq (π : Pat) {u : Addr} (hu : inside bits.length (bits.length+1) u) :
    packedCell bits π (packedTable bits π u.m) u =
      record (width bits.length) (computeCell bits π (populate bits π u.m).tape u).record := by
  have hs := packed_agrees (bits:=bits) π hu.1.le
  have ht := (populate_accurate (bits:=bits) π hu.1.le).agrees
  simp only [packedCell, emit_eq, cell_record _ _ _ hu, bitStep, readMask_eq, control_exact π hu,
    execute_plan hu hs, execute_plan hu ht]

/-- Append to a flat tape. The old prefix stays fixed during each layer. -/
def packedBuild (bits : List Bool) (π : Pat) : ℕ → List Bool
  | 0 => []
  | l+1 =>
    let t := packedBuild bits π l
    t ++ (keys bits.length l).flatMap (packedCell bits π t)

theorem packedBuild_eq (π : Pat) (hl : l ≤ bits.length+1) :
    packedBuild bits π l = packedTable bits π l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    rw [packedBuild, ih (by omega), packedTable_succ]
    apply congrArg (List.append _)
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro u hu
    have hm := (mem_keys.mp hu).1
    simpa only [hm] using packedCell_eq (bits:=bits) π (keys_valid hl hu)

def packedRow (bits : List Bool) (π : Pat) : BinaryRow :=
  let n := bits.length
  let t := packedBuild bits π (n+1)
  (π, (List.range n).map fun k ↦ (bitProbe (width n) (key (width n) (root n π k)) t).1)

theorem packedRow_eq (bits : List Bool) (π : Pat) :
    packedRow bits π = (report bits π).result := by
  simp only [packedRow, report, packedBuild_eq π le_rfl, template_length, Prod.mk.injEq, true_and]
  apply List.map_congr_left
  intro k hk
  exact (output_fetch bits π ⟨k,List.mem_range.mp hk⟩).1

def packedResult (bits : List Bool) : List BinaryRow := patterns.map (packedRow bits)

theorem packedResult_eq (bits : List Bool) : packedResult bits = (machine bits).result := by
  simp only [packedResult, machine, funext (packedRow_eq bits)]

/-- Use the measured bit sweeps in the existing dispatch ledger. -/
def packedAccess (bits : List Bool) (t : List Bool) (o : Op) : ℕ :=
  let w := width bits.length
  let read := fun i ↦ (bitProbe w (key w i) t).2
  match o with
  | .zero | .one => 0
  | .copy g x i => guardCost bits g x + read i
  | .prod g x i j => guardCost bits g x + read i + read j

theorem packedAccess_le (π : Pat) {u : Addr} (hu : inside bits.length (bits.length+1) u)
    (o : Op) (ho : o ∈ instructions bits.length π u) :
    packedAccess bits (packedBuild bits π u.m) o ≤
      accessCost bits (populate bits π u.m).tape o := by
  rw [packedBuild_eq π hu.1.le]
  have hs := instruction_fetch π hu o ho
  cases o with
  | zero | one => exact le_rfl
  | copy => exact Nat.add_le_add_left hs.2.2.1 _
  | prod => exact Nat.add_le_add (Nat.add_le_add_left hs.1.2.2.1 _) hs.2.2.2.1

end Lucky46.Probes
