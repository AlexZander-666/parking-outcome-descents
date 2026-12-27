import Lucky46.Control

namespace Lucky46

/-- Compositional bit costs. A segment appends 'keep' bits and can discard
    local temporaries. 'peak' is the maximum *additional* space while running. -/
structure Bill where
  time : ℕ
  keep : ℕ
  peak : ℕ
  deriving Repr

namespace Bill

def empty : Bill := ⟨0,0,0⟩

/-- Each elementary bit slice can write at most two temporary bits (sum and
    carry). Charge initialization and erasure of all scratch and writing
    the persistent result, even where these can share a single cycle. -/
def block (t k : ℕ) : Bill := ⟨5*t+k,k,k+2*t⟩

def seq (a b : Bill) : Bill :=
  ⟨a.time+b.time,a.keep+b.keep,max a.peak (a.keep+b.peak)⟩

/-- Erase a local buffer, keeping only the outer result on a separate track. -/
def release (a : Bill) (k : ℕ) : Bill := ⟨a.time+k,a.keep-k,a.peak⟩

def chain {α : Type} (f : α → Bill) : List α → Bill
  | [] => empty
  | a::as => seq (f a) (chain f as)

def Within (b : Bill) (t k p : ℕ) := b.time ≤ t ∧ b.keep = k ∧ b.peak ≤ k+p

variable {a b : Bill} {t u k j p q : ℕ}

lemma block_le {s : ℕ} (h : s ≤ t) (k : ℕ) :
    Within (block s k) (5*t+k) k (2*t) := by
  exact ⟨Nat.add_le_add_right (Nat.mul_le_mul_left 5 h) _,rfl,
    Nat.add_le_add_left (Nat.mul_le_mul_left 2 h) _⟩

lemma Within.weaken (ha : Within a t k p) (ht : t ≤ u) (hp : p ≤ q) : Within a u k q :=
  ⟨ha.1.trans ht,ha.2.1,ha.2.2.trans (Nat.add_le_add_left hp _)⟩

lemma Within.seq (ha : Within a t k p) (hb : Within b u j q) :
    Within (a.seq b) (t+u) (k+j) (p+q) := by
  simp only [Within,Bill.seq] at *
  omega

lemma Within.reuse (ha : Within a t k p) (hb : Within b u j p) :
    Within (a.seq b) (t+u) (k+j) p := by
  simp only [Within,Bill.seq] at *
  omega

lemma Within.release (ha : Within a t (k+j) p) :
    Within (a.release k) (t+k) j (k+p) := by
  simp only [Within,Bill.release] at *
  omega

lemma chain_le {α : Type} {f : α → Bill} {as : List α}
    (h : ∀ x ∈ as, Within (f x) t k p) :
    Within (chain f as) (as.length*t) (as.length*k) p := by
  induction as with
  | nil => simp [Within,chain,empty]
  | cons x xs ih =>
    rw [chain,List.length_cons,Nat.succ_mul,Nat.succ_mul,Nat.add_comm _ t,Nat.add_comm _ k]
    exact (h x List.mem_cons_self).reuse (ih fun _ hm ↦ h _ (List.mem_cons_of_mem _ hm))

end Bill

/-- At most 7 integer fields, 2 address flags, 1 test flag, 2 tag bits and
    framing fit in a padded instruction. Table records and frame delimiters
    are accounted for separately. -/
def packetBits (n : ℕ) := 8*(width n+1)
def recordBits (n : ℕ) := 4*(width n+1)
def scanCost (n : ℕ) := width n + slots n*recordTicks (width n)

/-- Outer loop counters, control flags, copying the fixed-width header,
    and full forward/backward sweeps of an instruction record. -/
def headerCost (n : ℕ) := 128*(width n+1)

end Lucky46
