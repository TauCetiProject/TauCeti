/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuativeRel

/-!
# Ring isomorphisms of valued fields

A ring isomorphism of fields that preserves and reflects their valuative relations identifies the
valuation rings, and so induces an isomorphism of residue fields.

By F. K. Schmidt's theorem, a ring isomorphism from a Henselian field with nontrivial archimedean
valuation onto a field with nontrivial discrete archimedean valuation respects the valuative
relations automatically: see `RingEquiv.map_vle_map_iff_of_henselianRing`, in
`TauCeti.RingTheory.Valuation.ValuativeRel.Henselian`.

## Main definitions

* `RingEquiv.residueFieldEquivOfVleIff`: the isomorphism `𝓀[K] ≃+* 𝓀[L]` induced by `e : K ≃+* L`
  with `e x ≤ᵥ e y ↔ x ≤ᵥ y`.

## Main results

* `RingEquiv.map_mem_integer_iff_of_vle_iff`: such an `e` identifies the valuation rings.
-/

public section

open ValuativeRel IsLocalRing

namespace RingEquiv

variable {K L : Type*} [Field K] [ValuativeRel K] [Field L] [ValuativeRel L]

/-- A ring isomorphism that preserves and reflects the valuative relations identifies the valuation
rings. -/
theorem map_mem_integer_iff_of_vle_iff (e : K ≃+* L) (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y) {x : K} :
    e x ∈ 𝒪[L] ↔ x ∈ 𝒪[K] := by
  simp only [Valuation.mem_integer_iff, ← Valuation.vle_one_iff]
  rw [← map_one e, he]

/-- The isomorphism of residue fields induced by a ring isomorphism of valued fields that preserves
and reflects the valuative relations. -/
noncomputable def residueFieldEquivOfVleIff (e : K ≃+* L) (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y) :
    𝓀[K] ≃+* 𝓀[L] :=
  ResidueField.mapEquiv <|
    e.restrict 𝒪[K] 𝒪[L] fun _ ↦ (e.map_mem_integer_iff_of_vle_iff he).symm

/-- The induced isomorphism of residue fields sends the residue of `x` to the residue of `e x`. -/
@[simp]
theorem residueFieldEquivOfVleIff_residue (e : K ≃+* L) (he : ∀ x y, e x ≤ᵥ e y ↔ x ≤ᵥ y)
    (x : 𝒪[K]) :
    e.residueFieldEquivOfVleIff he (residue 𝒪[K] x) =
      residue 𝒪[L] ⟨e x, (e.map_mem_integer_iff_of_vle_iff he).2 x.property⟩ :=
  (rfl)

end RingEquiv
