import Lucky46.Bound

namespace Lucky46

/-- Level m is the number of cars still in an interval or residual word. -/
structure Addr where
  m : ℕ
  s : ℕ
  e : Bool
  k : ℕ
  deriving Repr, DecidableEq

def inside (n depth : ℕ) (i : Addr) := i.m < depth ∧ i.s ≤ n ∧ i.k ≤ n
abbrev Valuation := Addr → ℕ
abbrev Layer := List (List (ℕ × ℕ))
abbrev Store := List Layer

def readCell (T : Store) (i : Addr) :=
  let layer := T[i.m]?.getD []
  let row := layer[i.s]?.getD []
  let pair := row[i.k]?.getD (0,0)
  if i.e then pair.2 else pair.1

def fill (n m : ℕ) (F : Valuation) : Layer :=
  (List.range (n+1)).map fun s ↦ (List.range (n+1)).map fun k ↦
    (F ⟨m,s,false,k⟩, F ⟨m,s,true,k⟩)

/-- Materialize all registers at a level before any use by larger levels. -/
def build (n : ℕ) (step : Valuation → Valuation) : ℕ → Store
  | 0 => []
  | l+1 =>
    let past := build n step l
    past ++ [fill n l (step (readCell past))]

variable {n m l : ℕ} {step : Valuation → Valuation} {T : Store} {F : Valuation}

@[simp] lemma build_length : (build n step l).length = l := by
  induction l with
  | zero => rfl
  | succ l ih => simp [build,ih]

lemma read_old {i : Addr} {L : Layer} (hi : i.m < T.length) :
    readCell (T ++ [L]) i = readCell T i := by
  simp [readCell,List.getElem?_append_left hi]

lemma read_new {s k : ℕ} {e : Bool} (ht : T.length = m) (hs : s ≤ n) (hk : k ≤ n) :
    readCell (T ++ [fill n m F]) ⟨m,s,e,k⟩ = F ⟨m,s,e,k⟩ := by
  cases e <;> simp [readCell,fill,ht,
    List.getElem?_range (Nat.lt_succ_of_le hs),List.getElem?_range (Nat.lt_succ_of_le hk)]


def Agrees (n depth : ℕ) (R F : Valuation) :=
  ∀ i, inside n depth i → R i = F i

theorem build_correct
    (localStep : ∀ (R : Valuation) (i : Addr), inside n (n+1) i →
      Agrees n i.m R F → step R i = F i)
    (hl : l ≤ n+1) : Agrees n l (readCell (build n step l)) F := by
  induction l with
  | zero => exact fun _ h ↦ absurd h.1 (Nat.not_lt_zero _)
  | succ l ih =>
    have prev := ih (by omega)
    rintro ⟨m,s,e,k⟩ ⟨hm,hs,hk⟩
    change m < l+1 at hm
    rw [build]
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hm) with lt | rfl
    · rw [read_old (by simpa using lt)]
      exact prev _ ⟨lt,hs,hk⟩
    · rw [read_new build_length hs hk]
      exact localStep _ _ ⟨by exact hl,hs,hk⟩ prev


def cells (T : Store) :=
  (T.map fun L ↦ (L.map fun line ↦ 2*line.length).sum).sum

lemma build_cells (n : ℕ) (step : Valuation → Valuation) (l : ℕ) :
    cells (build n step l) = l * ((n+1)*((n+1)*2)) := by
  induction l with
  | zero => simp [build,cells]
  | succ l ih =>
    rw [build, Nat.succ_mul]
    unfold cells at *
    rw [List.map_append, List.sum_append, ih]
    congr 1
    simp [fill,Function.comp_def,List.map_const',Nat.mul_comm]


end Lucky46
