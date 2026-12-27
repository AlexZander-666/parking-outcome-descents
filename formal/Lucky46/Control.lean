import Lucky46.Recipe

namespace Lucky46
namespace Recipe

open Expr

def z : Recipe := .out .zero []
def o : Recipe := .out .one []

def e0 := bit false
def e1 := bit true
def equal := bin .eq
def leq := bin .le
def add := bin .plus
def sub := bin .minus
def lExpr := sub (get .m) e1

def mono (d : Bool) : Recipe :=
  let q := get .s
  let c := get .k
  let t := get .a
  let f := get .e
  let head := equal t e0
  let tie := equal q t
  let inc := pick tie e0 e1
  let ok := pick head e1 (pick (leq q t) (leq inc c) e0)
  let g := pick head f (pick tie (bit d) (bit (!d)))
  let car := if d then lExpr else sub (get .n) (get .m)
  let q' := pick head (sub q e1) t
  let f' := pick head (bit d) f
  let c' := pick head c (sub c inc)
  .test (equal (get .m) e0) (.test (equal (add q c) e0) o z)
    (.each .a (get .m) (.test ok (.out .copy [g,car,lExpr,q',f',c']) z))

def interval (m h : Bool) : Recipe :=
  let s := get .s
  let a := get .a
  let b := sub lExpr a
  let l := if m then s else add s e1
  let left := if h then add l b else l
  let right := if h then l else add l a
  let g := pick (equal a e0) (get .e) (bit (!m))
  let car := if m then add s lExpr else s
  let cross := pick (equal (if m then b else a) e0) e0 e1
  let ok := equal (add (add (get .i) (get .j)) cross) (get .k)
  let leaf := Recipe.out .prod [g,car,a,left,get .e,get .i,b,right,bit m,get .j]
  .test (leq (add s (get .m)) (get .n))
    (.test (equal (get .m) e0) (.test (equal (get .k) e0) o z)
      (.each .a (get .m) (.each .i (add a e1) (.each .j (add b e1) (.test ok leaf z))))) z

end Recipe

def controller : Pat → Recipe
  | .p123 => .mono true
  | .p321 => .mono false
  | .p132 => .interval true true
  | .p231 => .interval true false
  | .p213 => .interval false true
  | .p312 => .interval false false

theorem controller_checked (π : Pat) :
    (controller π).checked = true ∧ (controller π).mass ≤ 203 ∧
    (controller π).depth ≤ 3 := by cases π <;> decide

variable {n : ℕ} {u : Addr}

theorem control_bound (π : Pat) (h : inside n (n+1) u) :
    (controller π).work n (initial n u) ≤ 203 * Expr.unit (width n) * (n+1)^3 := by
  obtain ⟨hh,hm,hd⟩ := controller_checked π
  exact (Recipe.work_bound (initial_small h) hh hd).trans
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hm))

namespace Recipe
open Expr

lemma bit_read (e : Bool) : ((if e then 1 else 0 : ℕ) == 1) = e := by cases e <;> rfl
lemma test_one (P : Prop) [Decidable P] : ((if P then 1 else 0 : ℕ) = 1) ↔ P := by
  split <;> simp_all

lemma gen_mono (d : Bool) (h : inside n (n+1) u) :
    gen n (initial n u) (mono d) = mcPlan n d u := by
  rcases u with ⟨m,s,e,k⟩
  have hl : m ≤ n+1 := h.1.le
  cases m with
  | zero =>
    simp [mono,gen,add,equal,e0,Expr.val,initial,Bin.meaning,mcPlan,z,o,pack]
    split <;> rfl
  | succ m =>
    simp only [mono,gen,add,equal,sub,leq,e0,e1,lExpr,Expr.val,initial,Bin.meaning,
      mcPlan,min_eq_left hl]
    apply congrArg (batch (m+1))
    funext t
    cases d <;> by_cases ht : t=0 <;> by_cases hs : s=t <;> by_cases hst : s≤t <;>
      simp [bindReg,Expr.val,initial,Bin.meaning,z,gen,pack,mcOp,bump,newQ,newF,newC,leading,
        ht,hs,hst,bit_read]

    all_goals cases k <;> simp

lemma batch_eq {a : ℕ} {f g : ℕ → Code} (he : ∀ t < a, f t = g t) :
    batch a f = batch a g := by
  unfold batch
  exact List.flatMap_congr fun t ht ↦ he t (List.mem_range.mp ht)

lemma gen_interval (m h : Bool) (hi : inside n (n+1) u) :
    gen n (initial n u) (interval m h) = ivPlan n m h u := by
  rcases u with ⟨l,s,e,k⟩
  have hl : l ≤ n+1 := hi.1.le
  cases l with
  | zero =>
    simp [interval,gen,leq,add,equal,e0,Expr.val,initial,Bin.meaning,ivPlan,z,o,pack]
    split_ifs <;> rfl
  | succ l =>
    by_cases hb : s+(l+1) ≤ n
    · simp [interval,gen,leq,add,equal,sub,e0,e1,lExpr,Expr.val,initial,Bin.meaning,
        ivPlan,hb,min_eq_left hl,bindReg,z]
      refine batch_eq (fun a ha ↦ ?_)
      have ha' : a ≤ n := by omega
      have hb' : l-a ≤ n := by omega
      rw [min_eq_left ha']
      refine batch_eq (fun i _ ↦ ?_)
      rw [min_eq_left hb']
      refine batch_eq (fun j _ ↦ ?_)
      cases m <;> cases h <;> simp [Expr.val,initial,bindReg,Bin.meaning,ivOp,pivotTest,pivot,base,startL,startR,extra,pack,bit_read]
      all_goals by_cases hz : a=0 <;> simp [hz,bit_read] <;> split_ifs <;> rfl
    · simp [interval,gen,leq,add,Expr.val,initial,Bin.meaning,ivPlan,hb,z,pack]


/-- The code generator can use only the metered word routines. -/
def emit (n : ℕ) (ρ : Env) : Recipe → Code
  | .out tag args => [pack tag (args.map fun e ↦ (e.meter (width n) ρ).val)]
  | .test t yes no =>
      if (t.meter (width n) ρ).val = 1 then emit n ρ yes else emit n ρ no
  | .each r c body =>
      batch (min (c.meter (width n) ρ).val (n+1)) (fun x ↦ emit n (bindReg ρ r x) body)

theorem emit_eq (n : ℕ) (ρ : Env) (p : Recipe) : p.emit n ρ = p.gen n ρ := by
  induction p generalizing ρ <;> simp_all only [emit,gen,Expr.meter_exact]

end Recipe

def instructions (n : ℕ) (π : Pat) (u : Addr) :=
  (controller π).emit n (initial n u)

theorem control_exact (π : Pat) (hi : inside n (n+1) u) :
    instructions n π u = plan n π u := by
  rw [instructions,Recipe.emit_eq]
  cases π <;> first | exact Recipe.gen_mono _ hi | exact Recipe.gen_interval _ _ hi

theorem control_safe (π : Pat) (hi : inside n (n+1) u) :
    Safe n u.m (instructions n π u) ∧ (instructions n π u).length ≤ quota n := by
  rw [control_exact π hi]
  exact ⟨plan_safe π hi,plan_length π hi⟩

end Lucky46
