/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Lie.UniversalEnveloping.InfinitesimalCharacter.Basic
public import TauCeti.RepresentationTheory.GL2.CompactCartan
import TauCeti.Algebra.Lie.OfAssociative

/-!
# The Casimir operator of `𝔤𝔩₂(ℂ)` as an element of the enveloping algebra

The Casimir operator `TauCeti.gl2Casimir V` of a `𝔤𝔩₂(ℂ)`-module `V` is the action of one element
`Ω = (H_c² + 2 X_c Y_c + 2 Y_c X_c) / 4` of `U(𝔤𝔩₂(ℂ))`, which is central. So on a module with
infinitesimal character `χ` it is the scalar `χ Ω`.

## Main definitions

* `TauCeti.gl2CasimirElement`: the element `Ω` of the centre of `U(𝔤𝔩₂(ℂ))`.

## Main results

* `TauCeti.centralAction_gl2CasimirElement`: `Ω` acts by the Casimir operator.
* `TauCeti.UniversalEnvelopingAlgebra.HasInfinitesimalCharacter.gl2Casimir_apply_eq_smul`: the
  Casimir operator of a module with infinitesimal character `χ` is `χ Ω`.
-/

public section

noncomputable section

open Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

namespace TauCeti

open _root_.TauCeti.UniversalEnvelopingAlgebra

local notation "𝔤" => Matrix (Fin 2) (Fin 2) ℂ
local notation "ι" => _root_.UniversalEnvelopingAlgebra.ι ℂ (L := 𝔤)

/-- The Casimir element commutes with `𝔤𝔩₂(ℂ)`, because the Casimir operator of `U(𝔤𝔩₂(ℂ))`, as a
module under left multiplication, does. -/
private theorem gl2CasimirElement_mem_center :
    (4⁻¹ : ℂ) • (ι compactCartanH * ι compactCartanH +
      (2 : ℂ) • (ι compactCartanX * ι compactCartanY) +
      (2 : ℂ) • (ι compactCartanY * ι compactCartanX)) ∈
    Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ 𝔤) := by
  let U := _root_.UniversalEnvelopingAlgebra ℂ 𝔤
  let f : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ U := LieHom.leftRegularRep ι
  let : LieRingModule 𝔤 U := LieRingModule.compLieHom U f
  let : LieModule ℂ 𝔤 U := LieModule.compLieHom U f
  have hl (N : 𝔤) (u : U) : ⁅N, u⁆ = ι N * u := by
    rw [LieRingModule.compLieHom_apply, Module.End.lie_apply, LieHom.leftRegularRep_apply]
  set z : U := (4⁻¹ : ℂ) • (ι compactCartanH * ι compactCartanH +
    (2 : ℂ) • (ι compactCartanX * ι compactCartanY) +
    (2 : ℂ) • (ι compactCartanY * ι compactCartanX)) with hz
  have hΩ (u : U) : gl2Casimir U u = z * u := by
    simp only [gl2Casimir_apply, hl, hz, add_mul, smul_mul_assoc, mul_assoc]
  refine (mem_center_iff_forall_lie_ι ℂ 𝔤).2 fun N ↦ ?_
  have := lie_gl2Casimir (V := U) N 1
  rw [hΩ, hl, hl, hΩ, mul_one, mul_one] at this
  rw [LieRing.of_associative_ring_bracket, this, sub_self]

/-- **The Casimir element** `Ω = (H_c² + 2 X_c Y_c + 2 Y_c X_c) / 4` of the centre of `U(𝔤𝔩₂(ℂ))`.
Its action on a module is `TauCeti.gl2Casimir`. -/
def gl2CasimirElement : Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ 𝔤) :=
  ⟨_, gl2CasimirElement_mem_center⟩

/-- `Ω = (H_c² + 2 X_c Y_c + 2 Y_c X_c) / 4`. -/
theorem coe_gl2CasimirElement :
    (gl2CasimirElement : _root_.UniversalEnvelopingAlgebra ℂ 𝔤) =
      (4⁻¹ : ℂ) • (ι compactCartanH * ι compactCartanH +
        (2 : ℂ) • (ι compactCartanX * ι compactCartanY) +
        (2 : ℂ) • (ι compactCartanY * ι compactCartanX)) :=
  (rfl)

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [LieRingModule 𝔤 V] [LieModule ℂ 𝔤 V]

variable (V) in
/-- The Casimir element acts by the Casimir operator. -/
@[simp]
theorem centralAction_gl2CasimirElement :
    centralAction ℂ 𝔤 V gl2CasimirElement = gl2Casimir V := by
  ext v
  simp only [centralAction_apply, coe_gl2CasimirElement, gl2Casimir_apply, map_smul, map_add,
    map_mul, LinearMap.smul_apply, LinearMap.add_apply, mul_apply_eq_comp, representation_ι,
    LieModule.toEnd_apply_apply]

/-- On a module with infinitesimal character `χ`, the Casimir operator is the scalar `χ Ω`. -/
theorem UniversalEnvelopingAlgebra.HasInfinitesimalCharacter.gl2Casimir_apply_eq_smul
    {χ : Subalgebra.center ℂ (_root_.UniversalEnvelopingAlgebra ℂ 𝔤) →ₐ[ℂ] ℂ}
    (h : HasInfinitesimalCharacter ℂ 𝔤 V χ) (v : V) :
    gl2Casimir V v = χ gl2CasimirElement • v := by
  rw [← centralAction_gl2CasimirElement, h.apply]

end TauCeti
