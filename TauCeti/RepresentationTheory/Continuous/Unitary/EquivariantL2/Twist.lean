/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.Char.Twist
public import TauCeti.RepresentationTheory.Continuous.Unitary.EquivariantL2.RightTranslation
public import TauCeti.RepresentationTheory.Continuous.Unitary.UnitarilyEquivalent

/-!
# Twisting `L²(H \ G, ω)` by a character of `G`

Let `H` be a subgroup of a group `G` with a unitary character `ω`, let `ρ` be a right invariant
measure on `H \ G`, and let `χ` be a measurable unitary character of `G`. Multiplication by `χ` is a
unitary equivalence from `L²(H \ G, ω; ρ)` to `L²(H \ G, ω'; ρ)`, where `ω' = χ ω` on `H`. It does
not commute with right translation `R`: from `χ (x g) = χ x χ g` one gets

`R(g) (χ f) = χ g • χ (R(g) f)`.

So it identifies the twist of the representation on `L²(H \ G, ω; ρ)` by `χ` with the representation
on `L²(H \ G, ω'; ρ)`. In particular a representation `σ` has the same multiplicity in the first
space as its twist by `χ` has in the second.

## Main definitions

* `TauCeti.EquivariantL2.twist`: multiplication by `χ`, as a unitary equivalence.

## Main results

* `TauCeti.EquivariantL2.rightTranslation_twist`: the effect on right translation.
* `TauCeti.EquivariantL2.unitarilyEquivalent_charTwist_rightTranslation`: the twist by `χ` of right
  translation on `L²(H \ G, ω; ρ)` is right translation on `L²(H \ G, ω'; ρ)`.
* `TauCeti.EquivariantL2.finrank_contIntertwiningMap_charTwist_rightTranslation`: the multiplicities
  of `σ` and of its twist.

## References

* H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Mathematics 114,
  Springer, 1970, §10.
-/

public noncomputable section

open MeasureTheory MulAction ContRepresentation
open scoped ContRepresentation

namespace TauCeti.EquivariantL2

variable {𝕜 G E : Type*} [RCLike 𝕜] [Group G] [MeasurableSpace G] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] {H : Subgroup G} {ω ω' : H →* unitary 𝕜}
  {ρ : Measure (orbitRel.Quotient H G)} {f : G → E} {χ : G →* unitary 𝕜}
  (hχ : Measurable fun g ↦ (χ g : 𝕜)) (h : ∀ k : H, ω' k = χ k * ω k)

omit [MeasurableSpace G] in
include h in
private theorem apply_smul_mul (k : H) (x : G) : χ (k • x) * ω k = ω' k * χ x := by
  rw [Subgroup.smul_def, smul_eq_mul, map_mul, h, mul_right_comm]

include hχ h in
/-- The product of a unitary character `χ` of `G` and a function in the space for `ω` lies in the
space for the character `χ ω` of `H`. -/
theorem _root_.TauCeti.IsEquivariantL2.character_smul (hf : IsEquivariantL2 ω ρ f) :
    IsEquivariantL2 ω' ρ fun x ↦ (χ x : 𝕜) • f x :=
  hf.unitary_smul hχ (apply_smul_mul h)

/-- **Twisting by a character**: multiplication by a measurable unitary character `χ` of `G`, as a
unitary equivalence from `L²(H \ G, ω; ρ)` to `L²(H \ G, ω'; ρ)`, where `ω' = χ ω` on `H`. -/
def twist : EquivariantL2 ω ρ E ≃ₗᵢ[𝕜] EquivariantL2 ω' ρ E :=
  unitarySMul hχ (apply_smul_mul h)

/-- Twisting by `χ` sends the class of `f` to the class of `χ f`. -/
@[simp]
theorem twist_toEquivariantL2 (hf : IsEquivariantL2 ω ρ f) :
    twist hχ h hf.toEquivariantL2 = (hf.character_smul hχ h).toEquivariantL2 :=
  unitarySMul_toEquivariantL2 _ _ hf

/-- The inverse of twisting by `χ` is twisting by `χ⁻¹`. -/
theorem twist_symm (hχ' : Measurable fun g ↦ (χ⁻¹ g : 𝕜)) (h' : ∀ k : H, ω k = χ⁻¹ k * ω' k) :
    (twist (ρ := ρ) (E := E) hχ h).symm = twist hχ' h' := by
  have hinv : ⇑χ⁻¹ = (⇑χ)⁻¹ := funext (_root_.inv_apply χ)
  simpa only [twist, hinv] using unitarySMul_symm hχ (apply_smul_mul h)
    (by simpa only [hinv] using hχ') (by simpa only [hinv] using apply_smul_mul h')

section Representation

variable [MeasurableMul G] [SMulInvariantMeasure Gᵐᵒᵖ (orbitRel.Quotient H G) ρ]

/-- Right translation of a twist by `χ` is the twist of the right translation, times `χ g`. -/
theorem rightTranslation_twist (g : G) (u : EquivariantL2 ω ρ E) :
    rightTranslation G E ω' ρ g (twist hχ h u) =
      (χ g : 𝕜) • twist hχ h (rightTranslation G E ω ρ g u) := by
  induction u using induction_on with | h f hf => ?_
  simp only [twist_toEquivariantL2, rightTranslation_toEquivariantL2,
    ← IsEquivariantL2.toEquivariantL2_const_smul, op_smul_eq_mul, map_mul, Submonoid.coe_mul,
    Pi.smul_def, smul_smul, mul_comm]

include hχ h in
/-- **Twisting by a character**: the twist by `χ` of the representation on `L²(H \ G, ω; ρ)` is
unitarily equivalent to the representation on `L²(H \ G, ω'; ρ)`, where `ω' = χ ω` on `H`. -/
theorem unitarilyEquivalent_charTwist_rightTranslation :
    (charTwist (Unitary.toUnits.comp χ) (rightTranslation G E ω ρ)).UnitarilyEquivalent
      (rightTranslation G E ω' ρ) :=
  unitarilyEquivalent_iff.2 ⟨twist hχ h, fun g u ↦ by
    simp [rightTranslation_twist]⟩

include hχ h in
/-- **Twisting preserves multiplicities**: a representation `σ` of `G` has the same multiplicity in
`L²(H \ G, ω; ρ)` as its twist by `χ` has in `L²(H \ G, ω'; ρ)`, where `ω' = χ ω` on `H`. -/
theorem finrank_contIntertwiningMap_charTwist_rightTranslation {V : Type*} [AddCommGroup V]
    [TopologicalSpace V] [IsTopologicalAddGroup V] [Module 𝕜 V] [ContinuousConstSMul 𝕜 V]
    (σ : ContRepresentation 𝕜 G V) :
    Module.finrank 𝕜 (charTwist (Unitary.toUnits.comp χ) σ →ⁱL rightTranslation G E ω' ρ) =
      Module.finrank 𝕜 (σ →ⁱL rightTranslation G E ω ρ) :=
  ((unitarilyEquivalent_charTwist_rightTranslation hχ
    h).finrank_contIntertwiningMap_eq _).symm.trans
      (ContIntertwiningMap.charTwistLinearEquiv _).finrank_eq.symm

end Representation

end TauCeti.EquivariantL2
