import Lucky46.Boundary

namespace Lucky46

/-- Joint certificate for the actual Boolean-input machine. -/
theorem certificate (bits : List Bool) (hn : 1 ≤ bits.length) :
    (machine bits).result.map Prod.fst = patterns ∧
    (∀ r ∈ (machine bits).result, r.2.length = bits.length ∧
      ∀ v ∈ r.2, v.length = width bits.length) ∧
    (∀ π : Pat, ∀ k : Fin bits.length,
      ∃ r v, (π,r) ∈ (machine bits).result ∧ r[k.val]? = some v ∧
        Counts (Original bits π k.val) (asNat v)) ∧
    (∀ π u, inside bits.length (bits.length+1) u → AtCell bits π u) ∧
    terms bits.length ≤ 12*(bits.length+1)^6 ∧
    requests bits.length Op.inputs ≤ 12*(bits.length+1)^6 ∧
    requests bits.length Op.ports + 6*bits.length ≤ 24*(bits.length+1)^6 + 6*bits.length ∧
    (machine bits).bill.time ≤ 131000*(bits.length+1)^11 ∧
    (machine bits).bill.peak ≤ 31000*(bits.length+1)^5 := by
  obtain ⟨hs,hw,he,ht,hp⟩ := problem46 bits hn
  exact ⟨hs,hw,he,at_cell bits,terms_bound _,input_queries _,table_queries _,ht,hp⟩

end Lucky46
