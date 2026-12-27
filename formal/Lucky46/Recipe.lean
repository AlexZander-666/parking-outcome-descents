import Lucky46.Expr

namespace Lucky46

inductive Tag | zero | one | copy | prod deriving Repr

def pack : Tag → List ℕ → Op
  | .one, [] => .one
  | .copy, [g,x,m,s,e,k] => .copy (g==1) x ⟨m,s,e==1,k⟩
  | .prod, [g,x,m,s,e,k,a,b,f,c] => .prod (g==1) x ⟨m,s,e==1,k⟩ ⟨a,b,f==1,c⟩
  | _, _ => .zero

/-- A control program has no data-dependent recursion. Each loop is capped by
    the input length plus one, and emits its body to a stream. -/
inductive Recipe where
  | out (tag : Tag) (args : List Expr)
  | test (t : Expr) (yes no : Recipe)
  | each (r : Reg) (count : Expr) (body : Recipe)
  deriving Repr

namespace Recipe

def gen (n : ℕ) (ρ : Env) : Recipe → Code
  | .out tag args => [pack tag (args.map (Expr.val ρ))]
  | .test t yes no => if t.val ρ = 1 then gen n ρ yes else gen n ρ no
  | .each r c body =>
    batch (min (c.val ρ) (n+1)) (fun x ↦ gen n (bindReg ρ r x) body)

def checked : Recipe → Bool
  | .out _ args => decide (args.length ≤ 10) && args.all (fun e ↦ decide (e.factor ≤ 4))
  | .test t yes no => decide (t.factor ≤ 4) && yes.checked && no.checked
  | .each _ c body => decide (c.factor ≤ 4) && body.checked

def depth : Recipe → ℕ
  | .out .. => 0
  | .test _ yes no => max yes.depth no.depth
  | .each _ _ body => body.depth+1

/-- Static size including loop control, copying registers and output fields. -/
def mass : Recipe → ℕ
  | .out _ args => (args.map Expr.size).sum+16
  | .test t yes no => t.size+2+yes.mass+no.mass
  | .each _ c body => c.size+8+8+body.mass

def work (n : ℕ) (ρ : Env) : Recipe → ℕ
  | .out _ args =>
    (args.map fun e ↦ (e.meter (width n) ρ).ticks).sum + 16*Expr.unit (width n)
  | .test t yes no =>
    (t.meter (width n) ρ).ticks + 2*Expr.unit (width n) +
      if (t.meter (width n) ρ).val = 1 then work n ρ yes else work n ρ no
  | .each r c body =>
    (c.meter (width n) ρ).ticks + 8*Expr.unit (width n) +
      ∑ x ∈ Finset.range (min (c.val ρ) (n+1)),
        (8*Expr.unit (width n) + work n (bindReg ρ r x) body)

variable {n d : ℕ} {ρ : Env} {args : List Expr} {p : Recipe}

lemma args_bound (h : Small n ρ) (ha : ∀ e ∈ args, e.factor ≤ 4) :
    (args.map fun e ↦ (e.meter (width n) ρ).ticks).sum ≤
    (args.map Expr.size).sum * Expr.unit (width n) := by
  induction args with
  | nil => simp
  | cons e es ih =>
    simp only [List.map_cons,List.sum_cons,Nat.add_mul]
    exact Nat.add_le_add (Expr.meter_bound h (ha e List.mem_cons_self))
      (ih (fun a hm ↦ ha a (List.mem_cons_of_mem _ hm)))

lemma once (a : ℕ) : a ≤ a*(n+1)^d :=
  Nat.le_mul_of_pos_right _ (Nat.pow_pos (Nat.succ_pos _))

theorem work_bound (h : Small n ρ) (hs : p.checked = true) (hd : p.depth ≤ d) :
    work n ρ p ≤ p.mass * Expr.unit (width n) * (n+1)^d := by
  induction p generalizing d ρ with
  | out tag args =>
    simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hs
    apply le_trans _ (once _)
    rw [work,mass,Nat.add_mul]
    exact Nat.add_le_add_right (args_bound h hs.2) _
  | test t yes no ih jh =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at hs
    simp only [depth,max_le_iff] at hd
    have base := ((Nat.add_le_add_right (Expr.meter_bound h hs.1.1)
      (2*Expr.unit (width n))).trans (once (n:=n) (d:=d) _))
    have left := ih h hs.1.2 hd.1
    have right := jh h hs.2 hd.2
    simp only [work,mass,Nat.add_mul] at *
    split <;> omega
  | each r c body ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at hs
    cases d with
    | zero => simp [depth] at hd
    | succ d =>
      have base := (Nat.add_le_add_right (Expr.meter_bound h hs.1)
        (8*Expr.unit (width n))).trans (once (n:=n) (d:=d+1) _)
      have loop : ∀ x < min (c.val ρ) (n+1),
          8*Expr.unit (width n) + work n (bindReg ρ r x) body ≤
          8*Expr.unit (width n)*(n+1)^d + body.mass*Expr.unit (width n)*(n+1)^d :=
        fun x hx ↦ Nat.add_le_add (once _) (ih (h.put_le _ (lt_of_lt_of_le hx
          (min_le_right _ _))) hs.2 (Nat.le_of_succ_le_succ hd))
      have many := (sum_ceiling loop).trans (Nat.mul_le_mul_right _ (min_le_right _ _))
      rw [work,mass]
      apply le_trans (Nat.add_le_add base many)
      exact le_of_eq (by ring)

end Recipe
end Lucky46
