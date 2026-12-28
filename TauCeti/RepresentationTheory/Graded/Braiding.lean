/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.LinearAlgebra.TensorProduct.Associator
public import Mathlib.RepresentationTheory.Basic

/-!
# The braiding of a graded module past a representation

Let `V` be a module graded by a group `G`, and `σ` a representation of `G` on `W`. Moving `V` past
`W` and acting on `W` by the degree gives a linear equivalence `V ⊗ W ≃ W ⊗ V`, with
`x ⊗ w ↦ σ g w ⊗ x` for `x` of degree `g`. If `G` also acts on `V` and permutes the degrees by
conjugation, the equivalence is equivariant for the diagonal actions. The group may be infinite,
since every element of `V` has only finitely many nonzero components.

In terms of the coaction `x ↦ g ⊗ x` for `x` of degree `g`, this is `x ⊗ w ↦ x₋₁ · w ⊗ x₀`, the
braiding of left-left Yetter–Drinfeld modules.

## Main definitions

* `Representation.gradedBraiding`: the linear equivalence.

## Main results

* `Representation.gradedBraiding_tmul_of_mem`, `Representation.gradedBraiding_symm_tmul_of_mem`:
  the values of the equivalence and its inverse.
* `Representation.gradedBraiding_map`: equivariance.
* `Representation.lid_rTensor_gradedBraiding_tmul`: the braiding determines the components of the
  grading.

## References

* [P. Etingof, S. Gelaki, D. Nikshych, V. Ostrik, *Tensor categories*][egno15], §§7.14, 7.15
-/

public section

open scoped TensorProduct

namespace Representation

variable {k G V W : Type*} [CommRing k] [Group G] [DecidableEq G] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W]

/-- **The braiding of a graded module past a representation**: for a module `V` graded by the group
`G` and a representation `σ` of `G` on `W`, the linear equivalence `V ⊗ W ≃ W ⊗ V` that sends
`x ⊗ w` to `σ g w ⊗ x` for `x` of degree `g`. -/
noncomputable def gradedBraiding (σ : Representation k G W) (𝒜 : G → Submodule k V)
    [DirectSum.Decomposition 𝒜] : V ⊗[k] W ≃ₗ[k] W ⊗[k] V :=
  let a : V ⊗[k] W →ₗ[k] W ⊗[k] V := TensorProduct.lift <|
    DirectSum.toModule k G _ (fun g ↦
      ((TensorProduct.mk k W V).flip.compl₂ (σ g)).domRestrict (𝒜 g)) ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap
  let b : W ⊗[k] V →ₗ[k] V ⊗[k] W := TensorProduct.lift (
    DirectSum.toModule k G _ (fun g ↦
      ((TensorProduct.mk k V W).compl₂ (σ g⁻¹)).domRestrict (𝒜 g)) ∘ₗ
        (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap).flip
  have ha {g : G} (x : 𝒜 g) (w : W) : a ((x : V) ⊗ₜ w) = σ g w ⊗ₜ (x : V) := by simp [a]
  have hb {g : G} (x : 𝒜 g) (w : W) : b (w ⊗ₜ (x : V)) = (x : V) ⊗ₜ σ g⁻¹ w := by simp [b]
  .ofLinearMap a b
    (TensorProduct.ext' fun w x ↦ by
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous x => simp [ha, hb]
      | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy])
    (TensorProduct.ext' fun x w ↦ by
      induction x using DirectSum.Decomposition.inductionOn 𝒜 with
      | zero => simp
      | homogeneous x => simp [ha, hb]
      | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy])

variable (σ : Representation k G W) (𝒜 : G → Submodule k V) [DirectSum.Decomposition 𝒜]

/-- The braiding on `x ⊗ w` for `x` of degree `g`. -/
theorem gradedBraiding_tmul_of_mem {g : G} {x : V} (hx : x ∈ 𝒜 g) (w : W) :
    σ.gradedBraiding 𝒜 (x ⊗ₜ w) = σ g w ⊗ₜ x := by
  lift x to 𝒜 g using hx
  simp [gradedBraiding]

/-- The inverse of the braiding on `w ⊗ x` for `x` of degree `g`. -/
theorem gradedBraiding_symm_tmul_of_mem {g : G} {x : V} (hx : x ∈ 𝒜 g) (w : W) :
    (σ.gradedBraiding 𝒜).symm (w ⊗ₜ x) = x ⊗ₜ σ g⁻¹ w := by
  rw [LinearEquiv.symm_apply_eq, σ.gradedBraiding_tmul_of_mem 𝒜 hx]
  simp

/-- **The braiding is equivariant** for the diagonal actions if `G` acts on `V` such that `h` maps
the part of degree `g` into the part of degree `h * g * h⁻¹`. -/
theorem gradedBraiding_map {ρ : Representation k G V}
    (h𝒜 : ∀ (h g : G) (x : V), x ∈ 𝒜 g → ρ h x ∈ 𝒜 (h * g * h⁻¹)) (h : G) (z : V ⊗[k] W) :
    σ.gradedBraiding 𝒜 (TensorProduct.map (ρ h) (σ h) z) =
      TensorProduct.map (σ h) (ρ h) (σ.gradedBraiding 𝒜 z) := by
  induction z with
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x w =>
    induction x using DirectSum.Decomposition.inductionOn 𝒜 with
    | zero => simp
    | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy]
    | @homogeneous g x =>
      rw [TensorProduct.map_tmul, gradedBraiding_tmul_of_mem _ _ (h𝒜 h g x x.property),
        gradedBraiding_tmul_of_mem _ _ x.property, TensorProduct.map_tmul]
      simp [← mul_apply_eq_comp, ← map_mul]

/-- The braiding with a representation detects the components of the grading, given a vector `w` and
a linear form `φ` that is one at `σ g w` and zero at the other translates of `w`. -/
theorem lid_rTensor_gradedBraiding_tmul {g : G} {w : W} {φ : W →ₗ[k] k}
    (hφ : ∀ h, φ (σ h w) = if h = g then 1 else 0) (x : V) :
    _root_.TensorProduct.lid k V (φ.rTensor V (σ.gradedBraiding 𝒜 (x ⊗ₜ w))) =
      (DirectSum.decompose 𝒜 x g : V) := by
  induction x using DirectSum.Decomposition.inductionOn 𝒜 with
  | zero => simp
  | add x y hx hy => simp only [TensorProduct.add_tmul, map_add, hx, hy,
      DirectSum.decompose_add, DirectSum.add_apply, Submodule.coe_add]
  | @homogeneous h x =>
    rw [gradedBraiding_tmul_of_mem _ _ x.property, LinearMap.rTensor_tmul,
      _root_.TensorProduct.lid_tmul, hφ]
    split_ifs with hh
    · subst hh; rw [DirectSum.decompose_of_mem_same 𝒜 x.property, one_smul]
    · rw [DirectSum.decompose_of_mem_ne 𝒜 x.property hh, zero_smul]

end Representation
