/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.LocallyConstant.Kunneth

/-!
# Iterated evaluation on locally constant functions

For compact spaces, the Künneth isomorphism reduces iterated evaluation to multiplication
on pure tensors. This gives both the interchange law and local constancy in two parameters.

For profinite spaces and lifted integer coefficients, the functionals are the measures
in the description of the free solid abelian group by locally constant duality.

## Main results

Let `R` be a semiring and `S` and `T` topological spaces. The functionals
are `R`-linear maps from locally constant `R`-valued tests to `R`. The results on pure
tensors, interchange and local constancy assume that `R` is commutative.

* For compact `T`, `LinearMap.iteratedIntegral` first evaluates in `T` and then in `S`.
  `LinearMap.iteratedIntegral_apply` expresses this operation by currying.
* For compact `S` and `T`, `LinearMap.iteratedIntegral_tmul` computes the value on pure
  tensors and `LinearMap.iteratedIntegral_swap` interchanges the two evaluations.
* For compact `S` and `T`, `TauCeti.isLocallyConstant_linearMapIteratedIntegral` gives local
  constancy on the product of two topological parameter spaces when each family
  evaluates locally constantly on every fixed test.

## References

* P. Scholze, *Lectures on Condensed Mathematics*, Definitions 7.1 and 7.4 and
  Proposition 7.5, pp. 45–47, for analytic measures and complete modules.
* P. Scholze, *Lectures on Analytic Geometry*, Definition 6.12 and Proposition 6.14,
  pp. 39–40, for the analytic ring setting.
* `LocallyConstant.curryLinearEquiv` and `LocallyConstant.mapₗ` give the inner evaluation.
* `TauCeti.locallyConstantTensorAlgEquiv`, the Künneth formula for locally constant functions
  ([#71996](https://github.com/TauCetiProject/TauCeti/pull/71996)).
* `TauCeti.locallyConstantDualSectionsEquiv`, the description of sections of the locally
  constant dual by linear maps on test functions.
-/

public section

open scoped TensorProduct

open LocallyConstant

namespace LinearMap

variable {R S T : Type*} [TopologicalSpace S] [TopologicalSpace T] [CompactSpace T]

section Semiring

variable [Semiring R]

/-- First apply the functional on the second factor and then the one on the first. -/
def iteratedIntegral (μ : LocallyConstant S R →ₗ[R] R) (ν : LocallyConstant T R →ₗ[R] R) :
    LocallyConstant (S × T) R →ₗ[R] R :=
  μ.comp ((mapₗ R ν).comp (curryLinearEquiv R).toLinearMap)

/-- The inner evaluation is locally constant by currying and linear postcomposition. -/
theorem iteratedIntegral_apply (μ : LocallyConstant S R →ₗ[R] R)
    (ν : LocallyConstant T R →ₗ[R] R) (f : LocallyConstant (S × T) R) :
    iteratedIntegral μ ν f = μ (mapₗ R ν (curryLinearEquiv R f)) := by
  simp only [iteratedIntegral, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]

end Semiring

section CommSemiring

variable [CommSemiring R] [CompactSpace S]

/-- On a product of two tests, iterated evaluation multiplies the separate evaluations. -/
@[simp]
theorem iteratedIntegral_tmul (μ : LocallyConstant S R →ₗ[R] R)
    (ν : LocallyConstant T R →ₗ[R] R) (a : LocallyConstant S R) (b : LocallyConstant T R) :
    iteratedIntegral μ ν (TauCeti.locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b)) =
      μ a * ν b := by
  rw [iteratedIntegral_apply]
  have h : curryLinearEquiv R (TauCeti.locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b)) =
      a.map (fun r => r • b) := by
    ext s t
    simp
  rw [h]
  have h' : mapₗ R ν (a.map (fun r => r • b)) = ν b • a := by
    ext s
    simp [mul_comm]
  rw [h', map_smul, smul_eq_mul, mul_comm]

/-- Interchanging the order of the two evaluations gives the same linear functional. -/
theorem iteratedIntegral_swap (μ : LocallyConstant S R →ₗ[R] R)
    (ν : LocallyConstant T R →ₗ[R] R) :
    iteratedIntegral μ ν =
      (iteratedIntegral ν μ).comp (comapₗ R ⟨Prod.swap, continuous_swap⟩) := by
  apply LinearMap.ext
  intro f
  obtain ⟨z, rfl⟩ := (TauCeti.locallyConstantTensorAlgEquiv R S T).surjective f
  induction z using TensorProduct.inductionOn with
  | add z w hz hw => simp only [map_add, hz, hw]
  | tmul a b =>
    have h : comapₗ R ⟨Prod.swap, continuous_swap⟩
        (TauCeti.locallyConstantTensorAlgEquiv R S T (a ⊗ₜ[R] b)) =
        TauCeti.locallyConstantTensorAlgEquiv R T S (b ⊗ₜ[R] a) := by
      ext p
      simp [mul_comm]
    rw [LinearMap.comp_apply, h, iteratedIntegral_tmul, iteratedIntegral_tmul, mul_comm]

end CommSemiring

end LinearMap

namespace TauCeti

/-- Local constancy of each evaluation in each family gives local constancy on the product
of the parameter spaces. -/
theorem isLocallyConstant_linearMapIteratedIntegral {R S T X Y : Type*} [CommSemiring R]
    [TopologicalSpace S] [TopologicalSpace T] [CompactSpace S] [CompactSpace T]
    [TopologicalSpace X] [TopologicalSpace Y]
    (μ : X → LocallyConstant S R →ₗ[R] R) (ν : Y → LocallyConstant T R →ₗ[R] R)
    (hμ : ∀ a, IsLocallyConstant (fun x => μ x a))
    (hν : ∀ b, IsLocallyConstant (fun y => ν y b)) (f : LocallyConstant (S × T) R) :
    IsLocallyConstant (fun p : X × Y => LinearMap.iteratedIntegral (μ p.1) (ν p.2) f) := by
  obtain ⟨z, rfl⟩ := (TauCeti.locallyConstantTensorAlgEquiv R S T).surjective f
  induction z using TensorProduct.inductionOn with
  | add z w hz hw =>
    simp only [map_add]
    exact hz.add hw
  | tmul a b =>
    simp only [LinearMap.iteratedIntegral_tmul]
    exact ((hμ a).comp_continuous continuous_fst).mul ((hν b).comp_continuous continuous_snd)

end TauCeti
