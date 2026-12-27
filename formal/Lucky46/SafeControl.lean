import Lucky46.Conclusion

namespace Lucky46

/-- All results and intermediate operands in a unary control expression,
    including those of both branches, must fit an end-marked W-bit track. -/
def Expr.bounded (w : ℕ) (ρ : Env) : Expr → Prop
  | .bit b => (if b then 1 else 0 : ℕ) ≤ w
  | .get r => ρ r ≤ w
  | .bin f x y => x.bounded w ρ ∧ y.bounded w ρ ∧
      (f.perform (x.val ρ) (y.val ρ)).val ≤ w
  | .pick t x y => t.bounded w ρ ∧ x.bounded w ρ ∧ y.bounded w ρ

variable {n : ℕ} {ρ : Env} {e : Expr} {u : Addr} {p : Recipe}

theorem Expr.all_bounded (h : Small n ρ) (he : e.factor ≤ 4) :
    e.bounded (width n) ρ := by
  induction e with
  | get | bit => exact fits h he
  | bin f x y hx hy =>
    have hf : x.factor ≤ 4 ∧ y.factor ≤ 4 := by
      cases f <;> simp only [factor] at he <;> omega
    exact ⟨hx hf.1,hy hf.2,by rw [Bin.perform_spec]; exact fits h he⟩
  | pick t x y ht hx hy =>
    simp only [factor,max_le_iff] at he
    exact ⟨ht he.1,hx he.2.1,hy he.2.2⟩

def Recipe.bounded (n : ℕ) (ρ : Env) : Recipe → Prop
  | .out _ args => args.length ≤ 10 ∧ ∀ e ∈ args, Expr.bounded (width n) ρ e
  | .test t yes no => Expr.bounded (width n) ρ t ∧ yes.bounded n ρ ∧ no.bounded n ρ
  | .each r c body =>
    Expr.bounded (width n) ρ c ∧ ∀ x < min (c.val ρ) (n+1),
      Small n (bindReg ρ r x) ∧ body.bounded n (bindReg ρ r x)

theorem Recipe.all_bounded (h : Small n ρ) (hp : p.checked = true) : p.bounded n ρ := by
  induction p generalizing ρ with
  | out tag args =>
    simp only [checked,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hp
    exact ⟨hp.1,fun _ he ↦ Expr.all_bounded h (hp.2 _ he)⟩
  | test t yes no ih jh =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at hp
    exact ⟨Expr.all_bounded h hp.1.1,ih h hp.1.2,jh h hp.2⟩
  | each r c body ih =>
    simp only [checked,Bool.and_eq_true,decide_eq_true_eq] at hp
    refine ⟨Expr.all_bounded h hp.1,fun x hx ↦ ?_⟩
    have he := h.put_le r (hx.trans_le (min_le_right _ _))
    exact ⟨he,ih he hp.2⟩

theorem address_safety (π : Pat) (h : inside n (n+1) u) :
    (controller π).bounded n (initial n u) ∧
    Safe n u.m (instructions n π u) ∧ (instructions n π u).length ≤ quota n :=
  ⟨Recipe.all_bounded (initial_small h) (controller_checked π).1,control_safe π h⟩

/-- The position of an end marker can equal w. Moving the unary counter
    never requires any position not already attained at one of its ends. -/
theorem shift_bounded (up : Bool) {a b t w : ℕ} (ha : a ≤ w)
    (hz : (shiftUnary up a b).val ≤ w) (ht : t ≤ b) : (shiftUnary up a t).val ≤ w := by
  rw [shift_spec] at hz ⊢
  cases up <;> simp at hz ⊢ <;> omega

end Lucky46
