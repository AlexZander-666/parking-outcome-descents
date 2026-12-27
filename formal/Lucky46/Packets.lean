import Lucky46

/-! Fixed-size unary packets for the actual instruction stream. -/

namespace Lucky46.Packets

/-- The first x positions are set for x ≤ w. The final bit is always clear. -/
def field : ℕ → ℕ → List Bool
  | 0, _ => [false]
  | w+1, x => (x != 0) :: field w (x-1)

/-- Consume one field, retaining the suffix and counting the bit visits. -/
def readField : ℕ → List Bool → ℕ × List Bool × ℕ
  | _, [] => (0, [], 0)
  | 0, _::s => (0, s, 1)
  | w+1, b::s =>
    let r := readField w s
    (if b then r.1 + 1 else r.1, r.2.1, r.2.2 + 1)

theorem field_length (w x : ℕ) : (field w x).length = w+1 := by
  induction w generalizing x with
  | zero => rfl
  | succ w ih => simp [field, ih]

theorem read_field {w x : ℕ} (h : x ≤ w) (s : List Bool) :
    readField w (field w x ++ s) = (x, s, w+1) := by
  induction w generalizing x with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero h; rfl
  | succ w ih =>
    have hx : x-1 ≤ w := by omega
    rw [field, List.cons_append, readField, ih hx]
    cases x <;> rfl

/-- The address flag is in the header. The three remaining coordinates are consecutive. -/
def coords (w : ℕ) (a : Addr) := field w a.m ++ field w a.s ++ field w a.k

def readCoords (w : ℕ) (e : Bool) (s : List Bool) : Addr × List Bool × ℕ :=
  let m := readField w s
  let r := readField w m.2.1
  let k := readField w r.2.1
  (⟨m.1,r.1,e,k.1⟩, k.2.1, m.2.2 + r.2.2 + k.2.2)

def within (w : ℕ) (a : Addr) := a.m ≤ w ∧ a.s ≤ w ∧ a.k ≤ w

theorem read_coords {w : ℕ} {a : Addr} (h : within w a) (s : List Bool) :
    readCoords w a.e (coords w a ++ s) = (a, s, 3*(w+1)) := by
  simp only [coords, List.append_assoc, readCoords, read_field h.1, read_field h.2.1,
    read_field h.2.2]
  congr 2
  omega

/-- Two tag bits, guard and two address flags, seven marked unary fields and final padding. -/
def frame (w : ℕ) (hi lo g : Bool) (x : ℕ) (a b : Addr) : List Bool :=
  hi :: lo :: g :: a.e :: b.e ::
    (field w x ++ coords w a ++ coords w b ++ List.replicate (w-4) false)

def blank : Addr := ⟨0,0,false,0⟩

def encode (n : ℕ) : Op → List Bool
  | .zero => frame (width n) false false false 0 blank blank
  | .one => frame (width n) false true false 0 blank blank
  | .copy g x a => frame (width n) true false g x a blank
  | .prod g x a b => frame (width n) true true g x a b

def unpack : Bool → Bool → Bool → ℕ → Addr → Addr → Op
  | false, false, _, _, _, _ => .zero
  | false, true, _, _, _, _ => .one
  | true, false, g, x, a, _ => .copy g x a
  | true, true, g, x, a, b => .prod g x a b

/-- Read the instruction at the head of the bit stream. -/
def inspectPacket (n : ℕ) : List Bool → Op × ℕ
  | hi::lo::g::e::f::s =>
    let x := readField (width n) s
    let a := readCoords (width n) e x.2.1
    let b := readCoords (width n) f a.2.1
    (unpack hi lo g x.1 a.1 b.1, 5 + x.2.2 + a.2.2 + b.2.2)
  | _ => (.zero, 5)

def decode (n : ℕ) (s : List Bool) := (inspectPacket n s).1

theorem encode_length (n : ℕ) (o : Op) : (encode n o).length = packetBits n := by
  have hw := unary_room n
  cases o <;> simp only [encode, frame, coords, List.length_cons, List.length_append,
    field_length, List.length_replicate, packetBits] <;> omega

variable {n m x : ℕ} {a b : Addr} {o : Op} {p : Code} {u : Addr}

theorem inspect_frame (hi lo g : Bool) (hx : x ≤ width n) (ha : within (width n) a)
    (hb : within (width n) b) (s : List Bool) :
    inspectPacket n (frame (width n) hi lo g x a b ++ s) =
      (unpack hi lo g x a b, 5 + 7*(width n + 1)) := by
  simp only [frame, List.cons_append, List.append_assoc, inspectPacket, read_field hx,
    read_coords ha, read_coords hb]
  congr 1
  omega

theorem within_of_inside (hm : m ≤ n+1) (ha : inside n m a) : within (width n) a := by
  have hw := unary_room n
  obtain ⟨h₁,h₂,h₃⟩ := ha
  exact ⟨by omega, by omega, by omega⟩

theorem inspect_append (hm : m ≤ n+1) (ho : Op.safe n m o) (s : List Bool) :
    inspectPacket n (encode n o ++ s) = (o, 5 + 7*(width n + 1)) := by
  have hz : within (width n) blank := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩
  have hw := unary_room n
  cases o with
  | zero | one => exact inspect_frame _ _ _ (Nat.zero_le _) hz hz s
  | copy g x i =>
    obtain ⟨hx,hi⟩ := ho
    exact inspect_frame _ _ _ (by omega) (within_of_inside hm hi) hz s
  | prod g x i j =>
    obtain ⟨hx,hi,hj⟩ := ho
    exact inspect_frame _ _ _ (by omega) (within_of_inside hm hi) (within_of_inside hm hj) s

theorem decode_append (hm : m ≤ n+1) (ho : Op.safe n m o) (s : List Bool) :
    decode n (encode n o ++ s) = o :=
  congrArg Prod.fst (inspect_append hm ho s)

/-- Five slices per inspected bit plus two full positioning passes fit in headerCost. -/
theorem read_budget (hm : m ≤ n+1) (ho : Op.safe n m o) (s : List Bool) :
    5*(inspectPacket n (encode n o ++ s)).2 + 2*packetBits n ≤ headerCost n := by
  rw [inspect_append hm ho s]
  simp only [packetBits, headerCost]
  omega

theorem decode_encode (hm : m ≤ n+1) (ho : Op.safe n m o) : decode n (encode n o) = o := by
  simpa only [List.append_nil] using decode_append hm ho []

/-- Lay out the packets in the order in which the accumulator visits them.
    Emission can prepend a packet to this track as each instruction is produced. -/
def stream (n : ℕ) (p : Code) := p.reverse.flatMap (encode n)

theorem stream_length (n : ℕ) (p : Code) :
    (stream n p).length = p.length * packetBits n := by
  simp [stream, List.length_flatMap, encode_length, List.map_const']

/-- One prepend per emitted packet realizes the layout, without list reversal at run time. -/
theorem stream_write (n : ℕ) (p : Code) :
    p.foldl (fun s o ↦ encode n o ++ s) [] = stream n p := by
  rw [List.foldl_flip_append_eq_append, List.append_nil, ← List.map_reverse, stream]
  rfl

/-- A bounded loop in the generator carries the already written tape. -/
def writeLoop (f : ℕ → List Bool → List Bool) (s : List Bool) : ℕ → List Bool
  | 0 => s
  | j+1 => f j (writeLoop f s j)

/-- Emit bits directly, without materializing an intermediate list of instructions. -/
def emitBits (n : ℕ) (ρ : Env) : Recipe → List Bool → List Bool
  | .out tag args, s =>
    encode n (pack tag (args.map fun e ↦ (e.meter (width n) ρ).val)) ++ s
  | .test t yes no, s =>
    if (t.meter (width n) ρ).val = 1 then emitBits n ρ yes s else emitBits n ρ no s
  | .each r c body, s =>
    writeLoop (fun j ↦ emitBits n (bindReg ρ r j) body) s (min (c.meter (width n) ρ).val (n+1))

theorem write_batch (n k : ℕ) (s : List Bool) (body : ℕ → Code) :
    (batch k body).foldl (fun b o ↦ encode n o ++ b) s =
      writeLoop (fun j b ↦ (body j).foldl (fun t o ↦ encode n o ++ t) b) s k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [writeLoop, ← ih]
    simp [batch, List.range_succ]

theorem emit_exact (n : ℕ) (ρ : Env) (r : Recipe) (s : List Bool) :
    emitBits n ρ r s = (r.emit n ρ).foldl (fun t o ↦ encode n o ++ t) s := by
  induction r generalizing ρ s with
  | out tag args => rfl
  | test t yes no ih jh =>
    simp only [emitBits, Recipe.emit]
    split <;> first | exact ih _ _ | exact jh _ _
  | each r c body ih =>
    rw [emitBits, Recipe.emit, write_batch]
    apply congrArg (fun f ↦ writeLoop f s (min (c.meter (width n) ρ).val (n+1)))
    funext j t
    exact ih _ _

theorem direct_stream (n : ℕ) (π : Pat) (u : Addr) :
    emitBits n (initial n u) (controller π) [] = stream n (instructions n π u) := by
  rw [emit_exact, stream_write, instructions]

/-- Retain all of Recipe.work except the 16 units for writing a packet at each leaf. -/
def otherWork (n : ℕ) (ρ : Env) : Recipe → ℕ
  | .out _ args => (args.map fun e ↦ (e.meter (width n) ρ).ticks).sum
  | .test t yes no =>
    (t.meter (width n) ρ).ticks + 2*Expr.unit (width n) +
      if (t.meter (width n) ρ).val = 1 then otherWork n ρ yes else otherWork n ρ no
  | .each r c body =>
    (c.meter (width n) ρ).ticks + 8*Expr.unit (width n) +
      ∑ x ∈ Finset.range (min (c.val ρ) (n+1)),
        (8*Expr.unit (width n) + otherWork n (bindReg ρ r x) body)

theorem batch_charge (k c : ℕ) (body : ℕ → Code) :
    (batch k body).length * c = ∑ x ∈ Finset.range k, (body x).length * c := by
  induction k with
  | zero => simp [batch]
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    simp [batch, List.range_succ, Nat.add_mul]

theorem work_split (n : ℕ) (ρ : Env) (r : Recipe) :
    r.work n ρ = otherWork n ρ r + (r.emit n ρ).length * (16*Expr.unit (width n)) := by
  induction r generalizing ρ with
  | out tag args => simp [Recipe.work, otherWork, Recipe.emit]
  | test t yes no ih jh =>
    simp only [Recipe.work, otherWork, Recipe.emit]
    split <;> simp only [ih, jh, Nat.add_assoc]
  | each r c body ih =>
    simp only [Recipe.work, otherWork, Recipe.emit, Expr.meter_exact, batch_charge]
    simp only [ih, ← Nat.add_assoc, Finset.sum_add_distrib]

/-- Sixty-four slices per output bit are already reserved, independently of argument costs. -/
theorem write_budget (n : ℕ) (π : Pat) (u : Addr) :
    (controller π).work n (initial n u) = otherWork n (initial n u) (controller π) +
      (stream n (instructions n π u)).length * 64 := by
  rw [work_split, stream_length, instructions, Nat.mul_assoc, Expr.unit, packetBits]
  ring

/-- Advance a full record at a time. The recursion uses no supplied instruction count. -/
def walk {α : Type} (n : ℕ) (step : α → Op → α) (s : List Bool) (acc : α) : α :=
  if s = [] then acc else walk n step (s.drop (packetBits n)) (step acc (decode n s))
termination_by s.length
decreasing_by
  have hs : 0 < s.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop, packetBits]
  omega

theorem walk_flatMap {α : Type} (step : α → Op → α) (acc : α)
    (hm : m ≤ n+1) (hp : Safe n m p) :
    walk n step (p.flatMap (encode n)) acc = p.foldl step acc := by
  induction p generalizing acc with
  | nil => rw [walk]; rfl
  | cons o p ih =>
    have hs : encode n o ++ p.flatMap (encode n) ≠ [] := by
      intro h
      have hz := congrArg List.length h
      rw [List.length_append, encode_length, List.length_nil, packetBits] at hz
      omega
    have hd : (encode n o ++ p.flatMap (encode n)).drop (packetBits n) =
        p.flatMap (encode n) := by
      rw [← encode_length n o, List.drop_append_length]
    rw [List.flatMap_cons, walk, if_neg hs, hd, decode_append hm (hp o List.mem_cons_self),
      List.foldl_cons]
    exact ih _ (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))

theorem walk_stream {α : Type} (step : α → Op → α) (acc : α)
    (hm : m ≤ n+1) (hp : Safe n m p) :
    walk n step (stream n p) acc = p.foldr (fun o z ↦ step z o) acc := by
  have hr : Safe n m p.reverse := fun o ho ↦ hp o (List.mem_reverse.mp ho)
  rw [stream, walk_flatMap step acc hm hr, List.foldl_reverse]

/-- Logical readback for comparison with the emitted program. -/
def readStream (n : ℕ) (s : List Bool) : Code := walk n (fun p o ↦ o::p) s []

theorem read_stream (hm : m ≤ n+1) (hp : Safe n m p) : readStream n (stream n p) = p := by
  rw [readStream, walk_stream _ _ hm hp]
  clear hp
  induction p with
  | nil => rfl
  | cons o p ih => rw [List.foldr_cons, ih]

/-- The actual per-packet arithmetic combines the decoded term with one accumulator. -/
def advance (I : Mask) (R : Valuation) (w : ℕ) (acc : Meter) (o : Op) : Meter :=
  let term := o.binary I R w
  let z := ripple w term.val acc.val 0
  ⟨z.val, term.ticks + acc.ticks + z.ticks⟩

def consume (n : ℕ) (I : Mask) (R : Valuation) (s : List Bool) :=
  walk n (advance I R (width n)) s ⟨0,width n⟩

theorem consume_stream (I : Mask) (R : Valuation) (hm : m ≤ n+1) (hp : Safe n m p) :
    consume n I R (stream n p) = execute I R (width n) p := by
  rw [consume, walk_stream _ _ hm hp]
  clear hp
  induction p with
  | nil => rfl
  | cons o p ih => rw [List.foldr_cons, ih]; rfl

theorem instructions_exact (π : Pat) (hu : inside n (n+1) u) :
    let p := instructions n π u
    (∀ o ∈ p, (encode n o).length = packetBits n ∧ decode n (encode n o) = o) ∧
    readStream n (stream n p) = p ∧
    (stream n p).length + width n = buffer n p ∧
    buffer n p ≤ bufferMax n ∧
    ∀ I R, consume n I R (stream n p) = execute I R (width n) p := by
  obtain ⟨hs,hq⟩ := control_safe π hu
  exact ⟨fun o ho ↦ ⟨encode_length n o,decode_encode hu.1.le (hs o ho)⟩,read_stream hu.1.le hs,
    congrArg (· + width n) (stream_length n _),
    Nat.add_le_add_right (Nat.mul_le_mul_right _ hq) _,
    fun I R ↦ consume_stream I R hu.1.le hs⟩

theorem cell_exact (bits : List Bool) (π : Pat) (T : Tape)
    (hu : inside bits.length (bits.length+1) u) :
    let n := bits.length
    let s := stream n (instructions n π u)
    (computeCell bits π T u).record = (u,(consume n (readMask bits) (scan n T) s).val) ∧
    codeBill bits T (readStream n s) = codeBill bits T (instructions n π u) := by
  have hs := (control_safe π hu).1
  dsimp only
  rw [consume_stream _ _ hu.1.le hs, read_stream hu.1.le hs]
  exact ⟨rfl,rfl⟩

/-- Uniform bridge for any actual cell. Only the tape and one accumulator are retained
    by the execution pass. The readback and the bill are logical observations. -/
theorem direct_cell (bits : List Bool) (π : Pat) (T : Tape)
    (hu : inside bits.length (bits.length+1) u) :
    let n := bits.length
    let s := emitBits n (initial n u) (controller π) []
    let p := instructions n π u
    readStream n s = p ∧
    s.length + width n = buffer n p ∧ buffer n p ≤ bufferMax n ∧
    (controller π).work n (initial n u) = otherWork n (initial n u) (controller π) +
      s.length * 64 ∧
    (∀ o ∈ p, ∀ tail, 5*(inspectPacket n (encode n o ++ tail)).2 + 2*packetBits n ≤
      headerCost n) ∧
    (computeCell bits π T u).record = (u,(consume n (readMask bits) (scan n T) s).val) ∧
    codeBill bits T (readStream n s) = codeBill bits T p := by
  obtain ⟨_,hr,hl,hb,_⟩ := instructions_exact π hu
  dsimp only
  rw [direct_stream]
  exact ⟨hr,hl,hb,write_budget _ _ _,fun o ho ↦ read_budget hu.1.le ((control_safe π hu).1 o ho),
    cell_exact bits π T hu⟩

end Lucky46.Packets
