# Statement and implementation map

Theorem 1 is represented by Lucky46.Statement in formal/Lucky46/Edition.lean. Lucky46.verified inhabits that type. The only input restriction is positive length. Bits range freely, including a false first bit. The pattern and coefficient are universally quantified inside the same computation. Both directions of membership in the finite set of words are required. All six row names, lengths, output widths and arbitrary readbacks are specified.

| Article | Lean declarations in namespace Lucky46 | Scope |
|---|---|---|
| Sections 1–2 | Vacant, Drive, locations, Arrived, arrived_iff, parking_iff | A common preference function, one empty-start drive in label order, first vacant spot, and exact equality of luck flags. Positions and labels are zero based. |
| Sections 1–2 | Matches, Avoid, D, Counts, Original | Strict ranks at any three increasing positions, adjacent descents, cardinality of a finite set of words. |
| Section 3 | Residual, residual_head, residual_jump, residual_partition, Next.unique, mc_counts, two | Deletion and its inverse act on every residual class. No artificial seam charge. The 123 degree reversal is restricted to degrees below n. |
| Section 4 | eligible_split, D_split, iv_counts, four | Interval constraints use the actual translated car labels. Empty intervals, both directions and boundary terms are included. The separate unrestricted product is a cited check, unused in the proof. |
| Sections 5–6 | plan_exact, states_exact, terms_bound, input_queries, table_queries, control_exact, at_cell | Source layers are smaller. Unary bounds, intermediate operands and padded cells use the same mask. |
| Sections 5–7 | Packets.direct_cell, Probes.packedBuild_eq, Probes.packedResult_eq, Probes.packedAccess_le, joint_cell | Encoding is required only for legal instructions. Each address layer is bounded by the actual cell layer. The output and the query charges connect to the measured program. |
| Sections 5–7 | machine_eq, machine_cost, time_poly, peak_poly, certificate, every_output, verified | Charges include preprocessing, sequential access, retained records, scratch and output. No external computational certificate or runtime benchmark is a proof premise. |
| Boundary cases | output_no_first, short_all, high_degree | Missing car 1, fewer than three cars, degrees at least n. |

The verification script checks the main proof against the stated type. It records the expanded types, definitions and axiom lists of explicit declarations and verifies their presence and order. It does not compare every auxiliary type to a separately supplied specification. The paper's small examples are illustrative, and its cited unrestricted formula is independent of the six-pattern theorem.
