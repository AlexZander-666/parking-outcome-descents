import Lucky46.Serialize

namespace Lucky46

/-- Iteration order agrees with build, fill and the order of both flags. -/
def tally (n : ℕ) (cost : Addr → ℕ) :=
  ∑ m ∈ Finset.range (n+1), ∑ s ∈ Finset.range (n+1), ∑ k ∈ Finset.range (n+1),
    (cost ⟨m,s,false,k⟩ + cost ⟨m,s,true,k⟩)

def allRows (cost : Pat → ℕ) := (patterns.map cost).sum

def slots (n : ℕ) := (n+1)*((n+1)*((n+1)*2))
def quota (n : ℕ) := (n+1)*((n+1)*(n+1))

variable {a b n k : ℕ} {cost : Addr → ℕ} {row : Pat → ℕ}

lemma sum_ceiling {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ b) :
    ∑ i ∈ Finset.range n, f i ≤ n*b := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.succ_mul]
    exact Nat.add_le_add (ih (fun i hi ↦ h i (by omega))) (h n (by omega))

lemma tally_le (h : ∀ u, inside n (n+1) u → cost u ≤ b) : tally n cost ≤ slots n * b := by
  unfold slots tally
  simp only [Nat.mul_assoc, Nat.two_mul]
  exact sum_ceiling fun _ hm ↦ sum_ceiling fun _ hs ↦ sum_ceiling fun _ hk ↦
    Nat.add_le_add (h _ ⟨hm,Nat.le_of_lt_succ hs,Nat.le_of_lt_succ hk⟩)
      (h _ ⟨hm,Nat.le_of_lt_succ hs,Nat.le_of_lt_succ hk⟩)

theorem tally_ones (n : ℕ) : tally n (fun _ ↦ 1) = slots n := by
  simp [tally,slots]

lemma allRows_le (h : ∀ π, row π ≤ b) : allRows row ≤ 6*b := by
  have h1 := h .p123
  have h2 := h .p132
  have h3 := h .p213
  have h4 := h .p231
  have h5 := h .p312
  have h6 := h .p321
  simp [allRows,patterns]
  omega

theorem states_exact (I : Mask) (n : ℕ) :
    allRows (fun π ↦ cells (bitTable I n π)) = 12*(n+1)^3 := by
  simp [allRows,patterns,bitTable,build_cells]
  ring

def terms (n : ℕ) := allRows fun π ↦ tally n fun u ↦ (plan n π u).length

theorem terms_bound (n : ℕ) : terms n ≤ 12*(n+1)^6 := by
  calc
    _ ≤ 6*(slots n * quota n) := allRows_le fun π ↦ tally_le (fun _ hu ↦ plan_length π hu)
    _ = _ := by unfold slots quota; ring

def Op.ports : Op → ℕ
  | .zero | .one => 0
  | .copy .. => 1
  | .prod .. => 2

def Op.inputs : Op → ℕ
  | .zero | .one => 0
  | .copy g .. | .prod g .. => if g then 1 else 0

def requests (n : ℕ) (f : Op → ℕ) :=
  allRows fun π ↦ tally n fun u ↦ ((plan n π u).map f).sum

lemma code_cost {f : Op → ℕ} (h : ∀ o, f o ≤ b) (p : Code) :
    (p.map f).sum ≤ p.length*b := by
  induction p with
  | nil => simp
  | cons o p ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have := h o
    omega

theorem request_bound {f : Op → ℕ} (h : ∀ o, f o ≤ b) (n : ℕ) :
    requests n f ≤ 12*(n+1)^6*b := by
  calc
    _ ≤ 6*(slots n * (quota n * b)) := allRows_le fun π ↦ tally_le fun u hu ↦
      (code_cost h _).trans (Nat.mul_le_mul_right _ (plan_length π hu))
    _ = _ := by unfold slots quota; ring

theorem input_queries (n : ℕ) : requests n Op.inputs ≤ 12*(n+1)^6 := by
  simpa using request_bound (f := Op.inputs) (b := 1) (fun o ↦ by
    cases o <;> simp [Op.inputs]; all_goals split <;> decide) n

theorem table_queries (n : ℕ) : requests n Op.ports + 6*n ≤ 24*(n+1)^6+6*n := by
  have := request_bound (f := Op.ports) (b := 2) (fun o ↦ by cases o <;> simp [Op.ports]) n
  omega

end Lucky46
