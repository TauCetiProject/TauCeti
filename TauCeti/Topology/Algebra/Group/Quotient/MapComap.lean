/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.Algebra.Group.Subgroup.Map

/-!
# The topology of coset-space maps along a homomorphism

A homomorphism `ψ : G →* H` and a subgroup `B` of `H` induce the injective map of coset spaces
`TauCeti.QuotientGroup.mapComap ψ B : G ⧸ ψ⁻¹(B) → H ⧸ B`. This file shows that it is continuous if
`ψ` is. If moreover `G ⧸ ψ⁻¹(B)` is compact, `H ⧸ B` is Hausdorff and `ψ` meets every coset of `B`,
it is a homeomorphism.

For compact `G` this describes a homogeneous space of `H` as a homogeneous space of a compact group
which acts transitively on it. Examples are the flag manifold `GL n 𝕜 ⧸ B ≃ₜ U(n) ⧸ T`
(`TauCeti.unitaryQuotientHomeomorph`) and the quotient `G ⧸ P ≃ₜ K ⧸ M` of a real reductive group by
its minimal parabolic subgroup (`TauCeti.Lie.IwasawaData.quotientMHomeomorph`).

## Main definitions

* `TauCeti.QuotientGroup.homeomorphComapOfSurjectiveMk`: the homeomorphism
  `G ⧸ ψ⁻¹(B) ≃ₜ H ⧸ B`.

## Main results

* `TauCeti.QuotientGroup.continuous_mapComap`: `mapComap ψ B` is continuous if `ψ` is.
-/

public section

namespace TauCeti.QuotientGroup

variable {G H : Type*} [Group G] [TopologicalSpace G] [Group H] [TopologicalSpace H] {ψ : G →* H}

/-- The coset-space map `G ⧸ ψ⁻¹(B) → H ⧸ B` along a continuous homomorphism `ψ` is continuous. -/
@[fun_prop]
theorem continuous_mapComap (hψ : Continuous ψ) (B : Subgroup H) : Continuous (mapComap ψ B) := by
  rw [(_root_.QuotientGroup.isQuotientMap_mk _).continuous_iff, mapComap_comp_mk]
  exact _root_.QuotientGroup.continuous_mk.comp hψ

/-- **Compact coset spaces transport to a preimage.** Let `ψ : G →* H` be a continuous homomorphism
and `B` a subgroup of `H`, with `G ⧸ ψ⁻¹(B)` compact and `H ⧸ B` Hausdorff. If `ψ` meets every left
coset of `B`, that is, `G` acts transitively on `H ⧸ B` through `ψ`, then `ψ` induces a
homeomorphism `G ⧸ ψ⁻¹(B) ≃ₜ H ⧸ B`. The underlying bijection is
`TauCeti.QuotientGroup.congrComapOfSurjectiveMk`. -/
noncomputable def homeomorphComapOfSurjectiveMk (hψ : Continuous ψ) (B : Subgroup H)
    [CompactSpace (G ⧸ B.comap ψ)] [T2Space (H ⧸ B)]
    (hsurj : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) :
    G ⧸ B.comap ψ ≃ₜ H ⧸ B :=
  Continuous.homeoOfEquivCompactToT2 (f := congrComapOfSurjectiveMk ψ B hsurj) <| by
    rw [coe_congrComapOfSurjectiveMk]
    exact continuous_mapComap hψ B

/-- The homeomorphism `TauCeti.QuotientGroup.homeomorphComapOfSurjectiveMk` is
`TauCeti.QuotientGroup.mapComap`. -/
@[simp]
theorem coe_homeomorphComapOfSurjectiveMk (hψ : Continuous ψ) (B : Subgroup H)
    [CompactSpace (G ⧸ B.comap ψ)] [T2Space (H ⧸ B)]
    (hsurj : Function.Surjective fun g : G ↦ (ψ g : H ⧸ B)) :
    ⇑(homeomorphComapOfSurjectiveMk hψ B hsurj) = mapComap ψ B :=
  coe_congrComapOfSurjectiveMk ψ B hsurj

end TauCeti.QuotientGroup
