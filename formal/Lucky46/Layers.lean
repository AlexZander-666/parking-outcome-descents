import Lucky46.Cell

namespace Lucky46

def layerCount (n : ℕ) := (n+1)*((n+1)*2)

/-- The trace keeps a frozen prefix for operand reads. The generated records
    are emitted once, in key order. The bill is a ghost field. -/
structure State where
  tape : Tape
  bill : Bill

def populate (bits : List Bool) (π : Pat) : ℕ → State
  | 0 => ⟨[],Bill.empty⟩
  | l+1 =>
    let prev := populate bits π l
    let ks := keys bits.length l
    let f := computeCell bits π prev.tape
    let tape := prev.tape ++ ks.map (fun u ↦ (f u).record)
    let bill := prev.bill.seq (Bill.chain (fun u ↦ (f u).bill) ks)
    ⟨tape,bill⟩

variable {bits : List Bool} {π : Pat} {l : ℕ} {u : Addr}

lemma keys_valid {n : ℕ} (hl : l+1 ≤ n+1) (hu : u ∈ keys n l) :
    inside n (n+1) u := by
  obtain ⟨hm,hsk⟩ := mem_keys.mp hu
  exact ⟨by omega,hsk⟩

theorem populate_eq (π : Pat) (hl : l ≤ bits.length+1) :
    (populate bits π l).tape = roll (readMask bits) bits.length π l := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [populate,roll,ih (by omega)]
    apply congrArg (List.append _)
    exact List.map_congr_left fun u hu ↦ cell_record _ _ _ (keys_valid hl hu)

theorem populate_capacity (π : Pat) (hl : l ≤ bits.length+1) :
    (populate bits π l).tape.length ≤ slots bits.length := by
  rw [populate_eq π hl,roll_length]
  exact Nat.mul_le_mul_right _ hl

theorem populate_cost (π : Pat) (hl : l ≤ bits.length+1) :
    (populate bits π l).bill.Within
      (l*(layerCount bits.length * cellTime bits.length))
      (l*(layerCount bits.length * recordBits bits.length))
      (cellSpace bits.length) := by
  induction l with
  | zero => simp [populate,Bill.empty,Bill.Within]
  | succ l ih =>
    have h' : l ≤ bits.length+1 := by omega
    let f := computeCell bits π (populate bits π l).tape
    have hc : ∀ u ∈ keys bits.length l,
        (f u).bill.Within (cellTime bits.length) (recordBits bits.length) (cellSpace bits.length) :=
      fun _ hu ↦ cell_bill _ (keys_valid hl hu) (populate_capacity π h')
    have total := (ih h').reuse (Bill.chain_le hc)
    rw [keys_length] at total
    rw [Nat.succ_mul,Nat.succ_mul]
    exact total

theorem populate_accurate (π : Pat) (hl : l ≤ bits.length+1) :
    Stores bits.length l (populate bits π l).tape (spec (maskOf bits) bits.length π) := by
  rw [populate_eq π hl,readMask_eq]
  exact roll_stores _ _ hl

theorem all_records (π : Pat) (hl : l ≤ bits.length+1) :
    ∀ a ∈ (populate bits π l).tape,
      a.1.m ≤ bits.length ∧ a.1.s ≤ bits.length ∧ a.1.k ≤ bits.length ∧
        a.2 < 2^(width bits.length) := by
  intro a ha
  have ⟨⟨hm,hs,hk⟩,hv⟩ := (populate_accurate π hl).2 a ha
  rw [hv]
  exact ⟨by omega,hs,hk,(spec_bound _ π (u:=a.1)
    ⟨hm.trans_le hl,hs,hk⟩).trans_lt (count_fits _)⟩

end Lucky46
