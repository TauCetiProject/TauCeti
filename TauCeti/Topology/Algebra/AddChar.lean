/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Nonarchimedean.Basic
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
constant and continuous for every topology on its values. Finally, the inverse `ψ⁻¹ = ψ ∘ neg` of
a continuous character is continuous.

## Main results

* `AddChar.setOf_eq_one_mem_nhds_zero`: a continuous circle-valued additive character of a
  nonarchimedean additive group is trivial on a neighbourhood of `0`.
* `AddChar.setOf_mulShift_eq_one_mem_nhds_zero`: the shift `ψ.mulShift b` of a character trivial
  on a neighbourhood of `0` is again trivial on a neighbourhood of `0`.
* `AddChar.isLocallyConstant_of_setOf_eq_one_mem_nhds_zero`: a character of an additive group with
  continuous translations which is trivial on a neighbourhood of `0` is locally constant.
* `AddChar.continuous_inv`: the inverse `x ↦ ψ (-x)` of a continuous character is continuous.
* `AddChar.continuous_add_right_of_separates`: right translation is continuous on a compact
  additive group admitting a point-separating family of continuous additive characters.
-/

public section

open Filter Topology

namespace AddChar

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

/-- On a compact additive group `G`, if a family of continuous additive characters into a Hausdorff
topological group `M` separates points of `G`, then right translation `(· + a)` is continuous for
every `a : G`. -/
theorem continuous_add_right_of_separates {G I M : Type*} [AddGroup G] [TopologicalSpace G]
    [CompactSpace G] [Group M] [TopologicalSpace M] [T2Space M] [ContinuousMul M]
    {χ : I → AddChar G M} (hcont : ∀ i : I, Continuous (χ i))
    (hsep : ∀ x : G, (∀ i : I, χ i x = 1) → x = 0) (a : G) :
    Continuous (· + a) := by
  let φ : G → I → M := fun x i ↦ χ i x
  have hφ_cont : Continuous φ := continuous_pi hcont
  have hφ_inj : Function.Injective φ := fun x y hxy ↦ by
    by_contra hne
    obtain ⟨i, hi⟩ := AddChar.exists_ne_of_separates hsep hne
    exact hi (congrFun hxy i)
  have hφ_ind : Topology.IsInducing φ := (hφ_cont.isClosedEmbedding hφ_inj).isInducing
  rw [hφ_ind.continuous_iff]
  have hcomp : φ ∘ (· + a) = (· * φ a) ∘ φ := by
    funext x i
    exact AddChar.map_add_eq_mul (χ i) x a
  rw [hcomp]
  exact (continuous_id.mul continuous_const).comp hφ_cont

end AddChar
