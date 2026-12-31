/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
public import Mathlib.Topology.ContinuousMap.Compact
public import Mathlib.Topology.LocallyConstant.Basic

import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Topology.Algebra.Group.LocallyConstant

/-!
# Additive characters trivial on a neighbourhood of zero

An additive character `ψ` of a topological additive group is trivial on a neighbourhood of `0`
when `{x | ψ x = 1} ∈ 𝓝 0`. Over a nonarchimedean local field this is the condition under which
a nontrivial `ψ` has a conductor, the largest fractional ideal on which it is trivial.

This file records two sources of such characters. A continuous circle-valued character of a
nonarchimedean additive group is trivial on a neighbourhood of `0`: some open subgroup maps into
the arc of angles less than `π / 2`, and the only subgroup of the circle inside that arc is
trivial. The condition is also preserved by the shifts `x ↦ ψ (b * x)` of a character of a
topological ring. Conversely, a character of an additive group with continuous translations that
is trivial on a neighbourhood of `0` is constant on a neighbourhood of every point, so it is locally
constant and continuous for every topology on its values. Finally, the inverse `ψ⁻¹ = ψ ∘ neg` and
the shifts `x ↦ ψ (b * x)` of a continuous character are continuous.

## Main results

* `AddChar.setOf_eq_one_mem_nhds_zero`: a continuous circle-valued additive character of a
  nonarchimedean additive group is trivial on a neighbourhood of `0`.
* `AddChar.setOf_mulShift_eq_one_mem_nhds_zero`: the shift `ψ.mulShift b` of a character trivial
  on a neighbourhood of `0` is again trivial on a neighbourhood of `0`.
* `AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero`: a character of an additive group with
  continuous translations which is trivial on a neighbourhood of `0` is locally constant.
* `AddChar.circleToUnits_compAddChar_eq_one_iff`: a circle-valued character is trivial exactly
  when it is trivial as a character with values in `ℂˣ`.
* `AddChar.coe_div_apply_eq_mul_conj`: a quotient `ψ / φ` of circle-valued characters takes the
  complex value `ψ x * conj (φ x)`.
* `AddChar.toContinuousMapCircle`: the complex-valued continuous lift of one character, with
  evaluation and sup-norm simp lemmas.
* `AddChar.addCharContinuousMap`: the bundled continuous lift of an additive character family.
* `AddChar.continuous_inv`, `AddChar.continuous_inv_iff`: the inverse `x ↦ ψ (-x)` of a character is
  continuous exactly when the character is.
* `AddChar.continuous_mulShift`, `AddChar.continuous_mulShift_iff`: the shift `x ↦ ψ (u * x)` of a
  character by a unit `u` is continuous exactly when the character is.
* `AddChar.isClosedEmbedding_pi_toAddMonoidHom_of_separates`: on a compact additive group, a
  point-separating family of continuous additive characters into a Hausdorff topological monoid
  induces a closed embedding via `AddMonoidHom.pi`.
-/

public section

open Filter Topology Complex
open scoped ComplexConjugate

namespace AddChar

/-- A circle-valued additive character is trivial exactly when it is trivial as a character with
values in `ℂˣ`. -/
@[simp]
theorem circleToUnits_compAddChar_eq_one_iff {A : Type*} [AddMonoid A] {ψ : AddChar A Circle} :
    Circle.toUnits.compAddChar ψ = 1 ↔ ψ = 1 := by
  simp [AddChar.ext_iff, Units.ext_iff, Circle.coe_eq_one]

/-- The complex value of a quotient `ψ / φ` of circle-valued additive characters at `x` is
`ψ x * conj (φ x)`. -/
theorem coe_div_apply_eq_mul_conj {G : Type*} [AddCommGroup G] (ψ φ : AddChar G Circle) (x : G) :
    ((ψ / φ : AddChar G Circle) x : ℂ) = ψ x * conj (φ x : ℂ) := by
  rw [div_apply', div_eq_mul_inv, Circle.coe_mul, Circle.coe_inv_eq_conj]

/-- A continuous additive character of a nonarchimedean additive group with values in the unit
circle is trivial on a neighbourhood of `0`. -/
theorem setOf_eq_one_mem_nhds_zero {G : Type*} [AddGroup G] [TopologicalSpace G]
    [NonarchimedeanAddGroup G] {ψ : AddChar G Circle} (hψ : Continuous ψ) :
    {x | ψ x = 1} ∈ 𝓝 (0 : G) := by
  have hN : ψ ⁻¹' Circle.centeredArc (Real.pi / 2) ∈ 𝓝 (0 : G) := by
    refine hψ.continuousAt.preimage_mem_nhds ((Circle.isOpen_centeredArc _).mem_nhds ?_)
    rw [map_zero_eq_one, Circle.mem_centeredArc (by linarith [Real.pi_pos])]
    simp [Real.pi_pos]
  obtain ⟨V, hV⟩ := NonarchimedeanAddGroup.is_nonarchimedean _ hN
  refine mem_of_superset V.mem_nhds_zero fun x hx ↦
    Circle.eq_one_of_forall_pow_mem_centeredArc_pi_div_two fun k _ ↦ ?_
  rw [← map_nsmul_eq_pow]
  exact hV (nsmul_mem hx k)

/-- The shift `x ↦ ψ (b * x)` of an additive character of a topological ring which is trivial on a
neighbourhood of `0` is again trivial on a neighbourhood of `0`. -/
theorem setOf_mulShift_eq_one_mem_nhds_zero {R M : Type*} [Ring R] [TopologicalSpace R]
    [ContinuousMul R] [CommMonoid M] {ψ : AddChar R M} (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : R)) (b : R) :
    {x | ψ.mulShift b x = 1} ∈ 𝓝 (0 : R) := by
  have hb : Tendsto (b * ·) (𝓝 (0 : R)) (𝓝 0) := by
    simpa using (continuous_const_mul b).tendsto (0 : R)
  simpa using hb h0

/-- An additive character of an additive group with continuous translations which is trivial on a
neighbourhood of `0` is locally constant. This is `AddMonoidHom.isLocallyConstant_of_isOpen_ker`
for `ψ.toAddMonoidHom`, whose kernel `{x | ψ x = 1}` is an open subgroup as it is a neighbourhood
of `0`. -/
theorem isLocallyConstant_of_setOf_eq_one_mem_nhds_zero {G M : Type*} [AddGroup G]
    [TopologicalSpace G] [SeparatelyContinuousAdd G] [Monoid M] {ψ : AddChar G M}
    (h0 : {x | ψ x = 1} ∈ 𝓝 (0 : G)) : IsLocallyConstant ψ :=
  (ψ.toAddMonoidHom.isLocallyConstant_of_isOpen_ker
    (ψ.toAddMonoidHom.ker.isOpen_of_mem_nhds h0)).comp Additive.toMul

/-- The inverse `x ↦ ψ (-x)` of a continuous additive character is continuous. -/
theorem continuous_inv {G M : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousNeg G]
    [CommMonoid M] [TopologicalSpace M] {ψ : AddChar G M} (hψ : Continuous ψ) :
    Continuous ⇑ψ⁻¹ :=
  (continuous_congr fun x ↦ (inv_apply ψ x).symm).1 (hψ.comp continuous_neg)

/-- A character is continuous exactly when its inverse `x ↦ ψ (-x)` is. -/
theorem continuous_inv_iff {G M : Type*} [AddCommGroup G] [TopologicalSpace G] [ContinuousNeg G]
    [CommMonoid M] [TopologicalSpace M] {ψ : AddChar G M} :
    Continuous ⇑ψ⁻¹ ↔ Continuous ψ :=
  ⟨fun h ↦ by simpa only [inv_inv] using continuous_inv h, continuous_inv⟩

/-- The shift `x ↦ ψ (r * x)` of a continuous additive character of a topological ring is
continuous. -/
theorem continuous_mulShift {R M : Type*} [Ring R] [TopologicalSpace R] [ContinuousMul R]
    [CommMonoid M] [TopologicalSpace M] {ψ : AddChar R M} (hψ : Continuous ψ) (r : R) :
    Continuous (ψ.mulShift r) :=
  hψ.comp (continuous_const.mul continuous_id)

/-- For a unit `u`, the shift `x ↦ ψ (u * x)` of an additive character is continuous exactly when
the character is. -/
theorem continuous_mulShift_iff {R M : Type*} [Ring R] [TopologicalSpace R] [ContinuousMul R]
    [CommMonoid M] [TopologicalSpace M] {ψ : AddChar R M} (u : Rˣ) :
    Continuous (ψ.mulShift (u : R)) ↔ Continuous ψ :=
  ⟨fun h ↦ by simpa [mulShift_mulShift] using continuous_mulShift h ((u⁻¹ : Rˣ) : R),
    fun h ↦ continuous_mulShift h _⟩

/-- On a compact additive group `G`, a point-separating family of continuous additive characters
into a Hausdorff topological monoid `M` induces a closed embedding via
`AddMonoidHom.pi (fun i ↦ (χ i).toAddMonoidHom)`. -/
theorem isClosedEmbedding_pi_toAddMonoidHom_of_separates {G I M : Type*} [AddGroup G]
    [TopologicalSpace G] [CompactSpace G] [Monoid M] [TopologicalSpace M] [T2Space M]
    {χ : I → AddChar G M} (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) :
    Topology.IsClosedEmbedding (AddMonoidHom.pi fun i ↦ (χ i).toAddMonoidHom) := by
  have : T2Space (Additive M) :=
    T2Space.of_injective_continuous Additive.toMul.injective continuous_toMul
  exact (continuous_pi fun i ↦ continuous_ofMul.comp (hcont i)).isClosedEmbedding
    (injective_pi_toAddMonoidHom_of_separates hsep)

/-- A continuous circle-valued additive character, viewed as a complex-valued continuous map. -/
def toContinuousMapCircle {G : Type*} [AddMonoid G] [TopologicalSpace G]
    (ψ : AddChar G Circle) (hψ : Continuous ψ) : C(G, ℂ) :=
  ⟨fun x ↦ (ψ x : ℂ), continuous_subtypeVal.comp hψ⟩

/-- The continuous lift evaluates to the original circle-valued character coerced to `ℂ`. -/
@[simp]
theorem toContinuousMapCircle_apply {G : Type*} [AddMonoid G] [TopologicalSpace G]
    (ψ : AddChar G Circle) (hψ : Continuous ψ) (x : G) :
    ψ.toContinuousMapCircle hψ x = (ψ x : ℂ) := (rfl)

/-- A continuous circle-valued character has sup-norm `1` on a compact additive monoid. -/
@[simp]
theorem norm_toContinuousMapCircle {G : Type*} [AddMonoid G] [TopologicalSpace G] [CompactSpace G]
    (ψ : AddChar G Circle) (hψ : Continuous ψ) : ‖ψ.toContinuousMapCircle hψ‖ = 1 :=
  le_antisymm ((ContinuousMap.norm_le _ zero_le_one).mpr fun x ↦ by simp)
    (by simpa using (ψ.toContinuousMapCircle hψ).norm_coe_le_norm 0)

section ContinuousMap

variable {G I : Type*} [AddMonoid G] [TopologicalSpace G]

/-- An additive family of continuous circle-valued characters, bundled as a character with
values in the multiplicative monoid of complex-valued continuous maps. -/
def addCharContinuousMap [AddMonoid I] (χ : AddChar I (AddChar G Circle))
    (hcont : ∀ i : I, Continuous (χ i)) : AddChar I C(G, ℂ) where
  toFun i := (χ i).toContinuousMapCircle (hcont i)
  map_zero_eq_one' := by ext x; simp
  map_add_eq_mul' i j := by ext x; simp [AddChar.map_add_eq_mul]

/-- The bundled family at `i` is the continuous lift of its `i`-th character. -/
@[simp]
theorem addCharContinuousMap_apply [AddMonoid I] (χ : AddChar I (AddChar G Circle))
    (hcont : ∀ i : I, Continuous (χ i)) (i : I) :
    addCharContinuousMap χ hcont i = (χ i).toContinuousMapCircle (hcont i) := (rfl)

/-- The `star` of a continuous character in an additive family is the character at `-i`. -/
theorem star_addCharContinuousMap [AddGroup I] (χ : AddChar I (AddChar G Circle))
    (hcont : ∀ i : I, Continuous (χ i)) (i : I) :
    star (addCharContinuousMap χ hcont i) = addCharContinuousMap χ hcont (-i) := by
  ext x; simp [← Circle.coe_inv_eq_conj]

end ContinuousMap

end AddChar
