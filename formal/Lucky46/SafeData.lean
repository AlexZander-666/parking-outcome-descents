import Lucky46.SafeControl

namespace Lucky46

def RippleSafe : ℕ → ℕ → ℕ → ℕ → Prop
  | 0,a,b,c => a=0 ∧ b=0 ∧ c=0
  | w+1,a,b,c =>
    let s := a%2 + b%2 + c
    c ≤ 1 ∧ s ≤ 3 ∧ a+b+c < 2^(w+1) ∧ RippleSafe w (a/2) (b/2) (s/2)

theorem safe_ripple {w a b c : ℕ} (hc : c ≤ 1) (hs : a+b+c < 2^w) :
    RippleSafe w a b c := by
  induction w generalizing a b c with
  | zero => rw [pow_zero] at hs; simp only [RippleSafe]; omega
  | succ w ih =>
    simp only [RippleSafe]
    refine ⟨hc,by omega,hs,?_⟩
    rw [pow_succ] at hs
    exact ih (by omega) (by omega)

/-- In every multiplication, even before each addition, the shifted partial
    product and the selected row fit. The multiplier loses one bit per step. -/
def SchoolSafe (w : ℕ) : ℕ → ℕ → ℕ → Prop
  | 0,a,b => a=0 ∧ b < 2^w
  | k+1,a,b =>
    let shifted := 2*(school w k (a/2) b).val
    let row := if a%2=1 then b else 0
    SchoolSafe w k (a/2) b ∧ a < 2^(k+1) ∧ shifted+row < 2^w ∧
      RippleSafe w shifted row 0

theorem safe_school {w k a b : ℕ} (ha : a < 2^k) (hb : b < 2^w)
    (hp : a*b < 2^w) : SchoolSafe w k a b := by
  induction k generalizing a with
  | zero => simp only [SchoolSafe]; rw [pow_zero] at ha; exact ⟨by omega,hb⟩
  | succ k ih =>
    have lo : a/2 < 2^k := by rw [pow_succ] at ha; omega
    have hp' : a/2*b < 2^w := (Nat.mul_le_mul_right _ (show a/2 ≤ a by omega)).trans_lt hp
    simp only [SchoolSafe,school_exact lo hp']
    rw [row_split]
    exact ⟨ih lo hp',ha,hp,safe_ripple (by decide) (by rw [Nat.add_zero,row_split]; exact hp)⟩

def Op.inRange (I : Mask) (R : Valuation) (w : ℕ) : Op → Prop
  | .zero => True
  | .one => 1 < 2^w
  | .copy _ _ i => R i < 2^w
  | .prod g x i j => R i < 2^w ∧ R j < 2^w ∧
    SchoolSafe w w (if gate I g x then R i else 0) (R j)

variable {n m w : ℕ} {o : Op} {p : Code} {R : Valuation} {I : Mask}

theorem op_range (hs : Op.safe n m o) (hf : Fits n m w R)
    (hz : o.value I R < 2^w) : o.inRange I R w := by
  cases o with
  | zero => trivial
  | one => exact hz
  | copy g x i => exact hf i hs.2
  | prod g x i j =>
    have a := hf i hs.2.1
    have b := hf j hs.2.2
    refine ⟨a,b,safe_school (by split; exact a; exact Nat.two_pow_pos _) b ?_⟩
    simpa only [ite_mul,zero_mul] using (show (if gate I g x then R i * R j else 0) < 2^w from hz)

def ProgramSafe (I : Mask) (R : Valuation) (w : ℕ) : Code → Prop
  | [] => True
  | o::p =>
    let a := (o.binary I R w).val
    let b := (execute I R w p).val
    o.inRange I R w ∧ ProgramSafe I R w p ∧ a+b < 2^w ∧ RippleSafe w a b 0

theorem program_range (hs : Safe n m p) (hf : Fits n m w R)
    (hz : run I R p < 2^w) : ProgramSafe I R w p := by
  induction p with
  | nil => trivial
  | cons o p ih =>
    have ho := hs o List.mem_cons_self
    have ht : Safe n m p := fun _ hn ↦ hs _ (List.mem_cons_of_mem _ hn)
    rw [run_cons] at hz
    have ha : o.value I R < 2^w := by omega
    have hb : run I R p < 2^w := by omega
    simp only [ProgramSafe,Op.binary_exact ho hf ha,execute_exact ht hf hb]
    exact ⟨op_range ho hf ha,ih ht hb,hz,safe_ripple (by decide) (by omega)⟩


def AtCell (bits : List Bool) (π : Pat) (u : Addr) :=
  let size := bits.length
  let T := (populate bits π u.m).tape
  (controller π).bounded size (initial size u) ∧
  Safe size u.m (instructions size π u) ∧
  (instructions size π u).length ≤ quota size ∧
  ProgramSafe (readMask bits) (scan size T) (width size) (instructions size π u) ∧
  (computeCell bits π T u).record.2 = spec (maskOf bits) size π u ∧
  spec (maskOf bits) size π u < 2^(width size)

theorem at_cell (bits : List Bool) (π : Pat) (u : Addr)
    (hu : inside bits.length (bits.length+1) u) : AtCell bits π u := by
  have ⟨hc,hs,hl⟩ := address_safety π hu
  have agree := (populate_accurate (bits:=bits) π hu.1.le).agrees
  have lim := (spec_bound (maskOf bits) π hu).trans_lt (count_fits _)
  refine ⟨hc,hs,hl,?_,?_,lim⟩
  · rw [readMask_eq,control_exact π hu]
    exact program_range (plan_safe π hu) (agrees_fits hu agree)
      ((step_correct hu agree).trans_lt lim)
  · rw [cell_record _ _ _ hu,readMask_eq]
    exact execute_plan hu agree

theorem loop_cells (bits : List Bool) (π : Pat) (l : ℕ) (hl : l ≤ bits.length)
    (u : Addr) (h : u ∈ keys bits.length l) : AtCell bits π u :=
  at_cell _ _ _ (keys_valid (Nat.succ_le_succ hl) h)

end Lucky46
