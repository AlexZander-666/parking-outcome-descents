import Lucky46.Machine

namespace Lucky46

theorem time_poly {n : ℕ} (h : 1 ≤ n) : totalTime n ≤ 131000*(n+1)^11 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold totalTime rowTime startTime extractTime cellTime genMax bufferMax
    opLimit maxTerm scanCost inputCost slots quota Expr.unit recordTicks packetBits
    headerCost recordBits width
  ring_nf
  omega

theorem peak_poly {n : ℕ} (h : 1 ≤ n) : peakSpace n ≤ 31000*(n+1)^5 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  unfold peakSpace extraSpace totalKeep startSpace startKeep rowKeep rowSpace cellSpace
    extractTime genMax bufferMax opLimit maxTerm scanCost inputCost slots quota
    Expr.unit recordTicks packetBits headerCost recordBits width
  ring_nf
  omega

def Original (bits : List Bool) (π : Pat) (d : ℕ) (w : Word) :=
  Arrived bits.length (maskOf bits) w ∧ Avoid π w ∧ D w = d

theorem row_iff (bits : List Bool) (π : Pat) (r : List (List Bool)) :
    (π,r) ∈ (machine bits).result ↔
      r = (rowOf bits π).map (asBits (width bits.length)) := by
  rw [machine_eq]
  simp [answer,solve,patterns_all,eq_comm]

theorem every_output {bits : List Bool} {π : Pat} {r : List (List Bool)}
    {v : List Bool} {k : ℕ} (hr : (π,r) ∈ (machine bits).result)
    (hk : r[k]? = some v) : Counts (Original bits π k) (asNat v) := by
  rw [(row_iff _ _ _).mp hr] at hk
  have hs := List.getElem?_eq_some_iff.mp hk
  have hl : k < bits.length := by simpa using hs.1
  obtain ⟨r',v',hr',hk',hc⟩ := answer_exact bits π ⟨k,hl⟩
  change r'[k]? = some v' at hk'
  rw [← machine_eq] at hr'
  rw [(row_iff _ _ _).mp hr'] at hk'
  cases Option.some.inj (hk.symm.trans hk')
  exact hc

/-- One deterministic procedure. One row for each of the six patterns, in
    the stated order. Degrees 0,...,n-1 all occur, including zero counts.
    The charge and workspace bounds apply to this same metered computation. -/
theorem problem46 (bits : List Bool) (hn : 1 ≤ bits.length) :
    (machine bits).result.map Prod.fst = [.p123,.p132,.p213,.p231,.p312,.p321] ∧
    (∀ r ∈ (machine bits).result, r.2.length = bits.length ∧
      ∀ v ∈ r.2, v.length = width bits.length) ∧
    (∀ π : Pat, ∀ k : Fin bits.length,
      ∃ r v, (π,r) ∈ (machine bits).result ∧ r[k.val]? = some v ∧
        Counts (Original bits π k.val) (asNat v)) ∧
    (machine bits).bill.time ≤ 131000*(bits.length+1)^11 ∧
    (machine bits).bill.peak ≤ 31000*(bits.length+1)^5 := by
  have cost := machine_cost bits
  rw [machine_eq]
  exact ⟨(answer_shape bits).1,(answer_shape bits).2,answer_exact bits,
    cost.1.trans (time_poly hn),cost.2.2.trans (peak_poly hn)⟩

end Lucky46
