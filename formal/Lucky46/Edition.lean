import Lucky46.Packets
import Lucky46.Probes

namespace Lucky46

/-- The original runs and the packed output share one input and one table of coefficients. -/
def Statement : Prop :=
  ∀ bits : List Bool, 1 ≤ bits.length →
    let n := bits.length
    let rows := (machine bits).result
    rows.map Prod.fst = [.p123,.p132,.p213,.p231,.p312,.p321] ∧
    Probes.packedResult bits = rows ∧
    (∀ r ∈ rows, r.2.length = n ∧ ∀ v ∈ r.2, v.length = (n+1)*(n+1)+4) ∧
    (∀ π : Pat, ∀ k : Fin n, ∃ r v, (π,r) ∈ rows ∧ r[k.val]? = some v ∧
      ∃ s : Finset Word, (∀ w, w ∈ s ↔
        (w.Perm (List.range n) ∧ ∃ p, Drive n (maskOf bits) p n (locations w n)) ∧
        Avoid π w ∧ D w = k.val) ∧ s.card = asNat v) ∧
    (∀ π r v k, (π,r) ∈ rows → r[k]? = some v → Counts (Original bits π k) (asNat v)) ∧
    (∀ π u, inside n (n+1) u → AtCell bits π u) ∧
    allRows (fun π ↦ cells (bitTable (maskOf bits) n π)) = 12*(n+1)^3 ∧
    terms n ≤ 12*(n+1)^6 ∧
    requests n Op.inputs ≤ 12*(n+1)^6 ∧
    requests n Op.ports + 6*n ≤ 24*(n+1)^6 + 6*n ∧
    (machine bits).bill.time ≤ 131000*(n+1)^11 ∧
    (machine bits).bill.peak ≤ 31000*(n+1)^5

theorem verified : Statement := by
  intro bits hn
  obtain ⟨ho,hw,hc,ha,hb,hi,hq,ht,hp⟩ := certificate bits hn
  exact ⟨ho,Probes.packedResult_eq bits,hw,hc,fun _ _ _ _ hr hk ↦ every_output hr hk,
    ha,states_exact _ _,hb,hi,hq,ht,hp⟩

/-- Combine the two encodings at every actual cell without assuming reachable histories. -/
theorem joint_cell (bits : List Bool) (π : Pat) (u : Addr)
    (hu : inside bits.length (bits.length+1) u) :
    let n := bits.length
    let t := Probes.packedBuild bits π u.m
    let s := Packets.emitBits n (initial n u) (controller π) []
    Probes.packedCell bits π t u =
      Probes.record (width n) (u,(Packets.consume n (readMask bits) (Probes.packedRead n t) s).val) ∧
    (∀ o ∈ instructions n π u, Probes.packedAccess bits t o ≤
      accessCost bits (populate bits π u.m).tape o) := by
  dsimp only
  rw [Packets.direct_stream, Packets.consume_stream _ _ hu.1.le (control_safe π hu).1]
  exact ⟨by simp only [Probes.packedCell, Probes.emit_eq], Probes.packedAccess_le π hu⟩

end Lucky46
