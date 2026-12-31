/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition
public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.Coalgebra.Comodule.MonoidAlgebra.Internal
public import TauCeti.Algebra.Coalgebra.Comodule.TensorProduct.Shear

/-!
# The braiding of a graded module past a representation

Let `V` be a module graded by a group `G`, and `σ` a representation of `G` on `W`. Moving `V` past
`W` and acting on `W` by the degree gives a linear equivalence `V ⊗ W ≃ W ⊗ V`, with
`x ⊗ w ↦ σ g w ⊗ x` for `x` of degree `g`. If `G` also acts on `V` and permutes the degrees by
conjugation, the equivalence is equivariant for the diagonal actions. The group may be infinite,
since every element of `V` has only finitely many nonzero components.

A grading by `G` is a coaction of `k[G]`, with `x ↦ x ⊗ g` for `x` of degree `g`
(`DirectSum.IsInternal.monoidAlgebraComodule`), and the braiding is the twist of `V ⊗ W` by the
action (`TauCeti.Comodule.twistEquiv`), followed by the swap of the factors. In terms of the left
coaction `x ↦ g ⊗ x` it is `x ⊗ w ↦ x₋₁ · w ⊗ x₀`, the braiding of left-left Yetter–Drinfeld
modules.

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

variable {k G V W : Type*} [CommSemiring k] [Group G] [DecidableEq G] [AddCommMonoid V]
  [Module k V] [AddCommMonoid W] [Module k W]

/-- **The braiding of a graded module past a representation**: for a module `V` graded by the group
`G` and a representation `σ` of `G` on `W`, the linear equivalence `V ⊗ W ≃ W ⊗ V` that sends
`x ⊗ w` to `σ g w ⊗ x` for `x` of degree `g`. -/
noncomputable def gradedBraiding (σ : Representation k G W) (𝒜 : G → Submodule k V)
    [DirectSum.Decomposition 𝒜] : V ⊗[k] W ≃ₗ[k] W ⊗[k] V :=
  letI := (DirectSum.Decomposition.isInternal 𝒜).monoidAlgebraComodule
  (TauCeti.Comodule.twistEquiv (M := V) σ.asAlgebraHom).trans (_root_.TensorProduct.comm k V W)

variable (σ : Representation k G W) (𝒜 : G → Submodule k V) [DirectSum.Decomposition 𝒜]

/-- The braiding on `x ⊗ w` for `x` of degree `g`. -/
theorem gradedBraiding_tmul_of_mem {g : G} {x : V} (hx : x ∈ 𝒜 g) (w : W) :
    σ.gradedBraiding 𝒜 (x ⊗ₜ w) = σ g w ⊗ₜ x := by
  have h𝒜 := DirectSum.Decomposition.isInternal 𝒜
  simp [gradedBraiding, DirectSum.IsInternal.coact_monoidAlgebraComodule_of_mem h𝒜 hx]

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
  suffices H : (σ.gradedBraiding 𝒜).toLinearMap ∘ₗ TensorProduct.map (ρ h) (σ h) =
      TensorProduct.map (σ h) (ρ h) ∘ₗ (σ.gradedBraiding 𝒜).toLinearMap from
    LinearMap.congr_fun H z
  refine TensorProduct.ext <| DirectSum.decompose_lhom_ext 𝒜 fun g ↦
    LinearMap.ext fun x ↦ LinearMap.ext fun w ↦ ?_
  simp [gradedBraiding_tmul_of_mem _ _ (h𝒜 h g x x.property),
    gradedBraiding_tmul_of_mem _ _ x.property, ← mul_apply_eq_comp, ← map_mul]

/-- The braiding with a representation detects the components of the grading, given a vector `w` and
a linear form `φ` that is one at `σ g w` and zero at the other translates of `w`. -/
theorem lid_rTensor_gradedBraiding_tmul {g : G} {w : W} {φ : W →ₗ[k] k}
    (hφ : ∀ h, φ (σ h w) = if h = g then 1 else 0) (x : V) :
    _root_.TensorProduct.lid k V (φ.rTensor V (σ.gradedBraiding 𝒜 (x ⊗ₜ w))) =
      (DirectSum.decompose 𝒜 x g : V) := by
  suffices H : (_root_.TensorProduct.lid k V).toLinearMap ∘ₗ φ.rTensor V ∘ₗ
      (σ.gradedBraiding 𝒜).toLinearMap ∘ₗ (TensorProduct.mk k V W).flip w =
        (𝒜 g).subtype ∘ₗ DirectSum.component k G (fun g ↦ 𝒜 g) g ∘ₗ
          (DirectSum.decomposeLinearEquiv 𝒜).toLinearMap from LinearMap.congr_fun H x
  refine DirectSum.decompose_lhom_ext 𝒜 fun h ↦ LinearMap.ext fun x ↦ ?_
  by_cases hh : h = g
  · subst hh
    simp [gradedBraiding_tmul_of_mem _ _ x.property, hφ]
  · simp [gradedBraiding_tmul_of_mem _ _ x.property, hφ, DirectSum.component.of, hh]

end Representation
