/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Constructions
import Mathlib.Topology.InductiveDimension.Functions
import Mathlib.Topology.Separation.GDelta
import TauCeti.Data.Pi.Countable
import TauCeti.Topology.Constructions.Pi
import TauCeti.Topology.Instances.NatNat.Characterization
import TauCeti.Topology.MetricSpace.Polish.Pi

/-!
# A copy of Baire space in Cantor space

The sequences with infinitely many ones form a dense Gδ subspace of Cantor space.
Its complement, the eventually zero sequences, is countable and dense. By
`IsDenseInducing.interior_compact_eq_empty` every compact subset of the subspace has
empty interior, so the Alexandrov–Urysohn theorem (`TauCeti.nonempty_homeomorph_baire`)
identifies this subspace with Baire space, as in the argument for the irrationals in
`TauCeti.Topology.Instances.Irrational`.

## References

* A. Tserunyan, *Introduction to descriptive set theory*, Proposition 1.12 (a Gδ copy of
  Baire space in Cantor space) and Theorem 5.4 (the Alexandrov–Urysohn characterization).
-/

public section

open Filter Set

namespace TauCeti

/-- The binary sequences taking the value `true` infinitely often form a subspace of
Cantor space homeomorphic to Baire space. -/
theorem nonempty_homeomorph_frequently_true_baire :
    Nonempty ({x : ℕ → Bool // ∃ᶠ n in atTop, x n = true} ≃ₜ (ℕ → ℕ)) := by
  have htail (b : Bool) : Dense {x : ℕ → Bool | ∀ᶠ n in atTop, x n = b} := by
    -- With the chosen tail value as zero, these are exactly the finitely supported sequences.
    let : Zero Bool := ⟨b⟩
    simp only [← Nat.cofinite_eq_atTop, eventually_cofinite]
    exact dense_setOf_support_finite
  let S := {x : ℕ → Bool | ∃ᶠ n in atTop, x n = true}
  have hcompl : Sᶜ = {x : ℕ → Bool | ∀ᶠ n in atTop, x n = false} := by
    ext x
    simp [S, not_frequently]
  have hG : IsGδ S := by
    rw [← compl_compl S, hcompl]
    exact Set.Countable.isGδ_compl (countable_setOf_eventually_eq false)
  have hd : Dense S := (htail true).mono fun _ hx ↦ Eventually.frequently hx
  have : PolishSpace S := hG.polishSpace
  have : Nonempty S := hd.nonempty.to_subtype
  refine nonempty_homeomorph_baire fun _ hK ↦
    hd.isDenseInducing_val.interior_compact_eq_empty ?_ hK
  rw [Subtype.range_val, hcompl]
  exact htail false

end TauCeti
