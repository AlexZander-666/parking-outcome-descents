import Lucky46.Arithmetic

namespace Lucky46

/-- An explicit sequential store. Each record contains three word-sized
    coordinates, one flag, and one word of data. No hidden dictionary. -/
abbrev Tape := List (Addr × ℕ)

def keys (n m : ℕ) : List Addr :=
  (List.range (n+1)).flatMap fun s ↦ (List.range (n+1)).flatMap fun k ↦
    [⟨m,s,false,k⟩,⟨m,s,true,k⟩]

variable {n m l k : ℕ} {i : Addr} {T : Tape} {F : Valuation}
    {I : Mask} {π : Pat} {v : ℕ}

lemma mem_keys : i ∈ keys n m ↔ i.m = m ∧ i.s ≤ n ∧ i.k ≤ n := by
  rcases i with ⟨a,b,e,c⟩
  cases e <;> simp [keys,Nat.lt_succ_iff, and_assoc,and_comm,eq_comm]

lemma keys_length (n m : ℕ) : (keys n m).length = (n+1)*((n+1)*2) := by
  simp [keys,List.length_flatMap,List.map_const']

/-- Compare three W-bit coordinates and a flag. A full scan reserves the same
    per-record slots even for an early match. -/
def recordTicks (w : ℕ) := 32*(w+1)

def probe (w : ℕ) (i : Addr) : Tape → Meter
  | [] => ⟨0,w⟩
  | (j,x)::t =>
    let tail := probe w i t
    ⟨if i = j then x else tail.val,tail.ticks+recordTicks w⟩

theorem probe_ticks (w : ℕ) (i : Addr) (T : Tape) :
    (probe w i T).ticks = w+T.length*recordTicks w := by
  induction T with
  | nil => simp [probe]
  | cons a t ih => simp [probe,ih,Nat.succ_mul,Nat.add_assoc]

lemma probe_read (w : ℕ) (h : (i,v) ∈ T) (hs : ∀ a ∈ T, a.2 = F a.1) :
    (probe w i T).val = F i := by
  induction T with
  | nil => exact absurd h (List.not_mem_nil)
  | cons a t ih =>
    rcases a with ⟨j,x⟩
    simp only [probe]
    by_cases he : i = j
    · subst j
      rw [if_pos rfl]
      exact hs _ List.mem_cons_self
    · rw [if_neg he]
      exact ih ((List.mem_cons.mp h).resolve_left (by simp [he]))
        (fun _ ha ↦ hs _ (List.mem_cons_of_mem _ ha))

def scan (n : ℕ) (T : Tape) : Valuation := fun i ↦ (probe (width n) i T).val

def writeLayer (I : Mask) (n : ℕ) (π : Pat) (l : ℕ) (T : Tape) : Tape :=
  (keys n l).map fun i ↦ (i,bitStep I n π (scan n T) i)

def roll (I : Mask) (n : ℕ) (π : Pat) : ℕ → Tape
  | 0 => []
  | l+1 =>
    let past := roll I n π l
    past ++ writeLayer I n π l past

lemma roll_length (I : Mask) (n : ℕ) (π : Pat) (l : ℕ) :
    (roll I n π l).length = l*((n+1)*((n+1)*2)) := by
  induction l with
  | zero => simp [roll]
  | succ l ih => simp [roll,writeLayer,ih,keys_length,Nat.succ_mul]

def Stores (n l : ℕ) (T : Tape) (F : Valuation) : Prop :=
  (∀ i, inside n l i → (i,F i) ∈ T) ∧ (∀ a ∈ T, inside n l a.1 ∧ a.2 = F a.1)

lemma Stores.agrees (h : Stores n l T F) : Agrees n l (scan n T) F :=
  fun i hi ↦ probe_read _ (h.1 i hi) (fun _ ha ↦ (h.2 _ ha).2)


theorem roll_stores (I : Mask) (π : Pat) (hl : l ≤ n+1) :
    Stores n l (roll I n π l) (spec I n π) := by
  induction l with
  | zero => exact ⟨fun _ h ↦ absurd h.1 (Nat.not_lt_zero _), by simp [roll]⟩
  | succ l ih =>
    have prev := ih (by omega)
    have eval : ∀ i ∈ keys n l, bitStep I n π (scan n (roll I n π l)) i = spec I n π i := by
      intro i hi
      obtain ⟨hm,hsk⟩ := mem_keys.mp hi
      exact execute_plan ⟨by rw [hm]; omega,hsk⟩ (by rw [hm]; exact prev.agrees)
    rw [roll]
    constructor
    · intro i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi.1) with ht|he
      · exact List.mem_append_left _ (prev.1 i ⟨ht,hi.2⟩)
      · have hm : i ∈ keys n l := mem_keys.mpr ⟨he,hi.2⟩
        exact List.mem_append_right _ (List.mem_map.mpr ⟨i,hm,by simp [eval _ hm]⟩)
    · intro a ha
      rcases List.mem_append.mp ha with old|new
      · obtain ⟨h,e⟩ := prev.2 a old
        exact ⟨⟨Nat.lt_succ_of_lt h.1,h.2⟩,e⟩
      · obtain ⟨i,hi,rfl⟩ := List.mem_map.mp new
        obtain ⟨hm,hsk⟩ := mem_keys.mp hi
        exact ⟨⟨hm.trans_lt (Nat.lt_succ_self l),hsk⟩,eval i hi⟩

theorem scan_bound (I : Mask) (π : Pat) (hl : l ≤ n+1) (i : Addr) :
    (probe (width n) i (roll I n π l)).ticks ≤ width n + slots n * recordTicks (width n) := by
  rw [probe_ticks,roll_length]
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hl)) _

def fromTape (bits : List Bool) (π : Pat) : List ℕ :=
  let T := roll (maskOf bits) bits.length π (bits.length+1)
  (List.range bits.length).map (fun k ↦ scan bits.length T (root bits.length π k))

theorem tape_row (bits : List Bool) (π : Pat) :
    fromTape bits π = rowOf bits π := by
  refine List.map_congr_left fun k hk ↦ ?_
  have h := root_inside π (List.mem_range.mp hk)
  exact ((roll_stores (maskOf bits) π le_rfl).agrees _ h).trans
    ((bitTable_correct _ _ _) _ h).symm

def tapeAnswer (bits : List Bool) :=
  patterns.map (fun π ↦ (π, (fromTape bits π).map (asBits (width bits.length))))

theorem tape_eq (bits : List Bool) : tapeAnswer bits = answer bits := by
  simp [tapeAnswer,tape_row,answer,solve,Function.comp_def]

end Lucky46
