/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bilinear
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Discrete

/-!
# Outer products and two-variable functionals on discrete model spaces

For discrete indices `I` and `J`, the outer product `ZeroAtInftyContinuousMap.prodMul` sends
coordinate vectors to coordinate vectors (`prodMul_single`), so the product functional
`ZeroAtInftyContinuousMap.prodFunctional` is determined by its values on unit coordinate vectors
(`prodFunctional_single`). Because coordinate vectors span a dense submodule of `C₀(I × J, R)`,
two-variable functionals satisfy Fubini symmetry under `Homeomorph.prodComm`
(`prodFunctional_comp_congrLeft_prodComm`) over any Hausdorff seminormed commutative ring, with no
completeness or ultrametric hypothesis.

For finitely many discrete index types `X i`, the outer product
`ZeroAtInftyContinuousMap.piProdMul` of scalar null families, `c ↦ (x ↦ ∏ i, c i (x i))`, again
sends coordinate vectors to coordinate vectors (`piProdMul_single`).

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §§10 and 17.
-/

public section

open Filter Topology
open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

variable {I J R : Type*} [TopologicalSpace I] [TopologicalSpace J]

section SeminormedRing

variable [SeminormedRing R]

/-- The outer product of two coordinate vectors is a coordinate vector on the product index. -/
@[simp]
theorem prodMul_single [DiscreteTopology I] [DiscreteTopology J] [DecidableEq I] [DecidableEq J]
    (i : I) (j : J) (r s : R) :
    prodMul (single i r) (single j s) = single (i, j) (r * s) := by
  ext ⟨i', j'⟩
  by_cases hi : i' = i <;> by_cases hj : j' = j <;> simp [single_apply, hi, hj]

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- On a coordinate vector, `prodFunctional u v hv` multiplies the values on the unit coordinate
vectors. -/
@[simp]
theorem prodFunctional_single [DiscreteTopology I] [DiscreteTopology J]
    [DecidableEq I] [DecidableEq J]
    (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R) (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖)
    (i : I) (j : J) (r : R) :
    prodFunctional u v hv (single (i, j) r) = r * (u (single i 1) * v (single j 1)) := by
  have hsingle : single (i, j) r = prodMul (single i r) (single j (1 : R)) := by
    rw [prodMul_single, mul_one]
  rw [hsingle, prodFunctional_prodMul, ← smul_single_one i r, map_smul, smul_eq_mul, mul_assoc]

/-- **Fubini symmetry for bounded model-space functionals.** Swapping the two indices exchanges
the two factors of `prodFunctional`. -/
theorem prodFunctional_comp_congrLeft_prodComm [DiscreteTopology I] [DiscreteTopology J] [T2Space R]
    (u : C₀(I, R) →L[R] R) (hu : ∃ C, ∀ x, ‖u x‖ ≤ C * ‖x‖)
    (v : C₀(J, R) →L[R] R) (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    (prodFunctional v u hu).comp
        (congrLeft R R (Homeomorph.prodComm I J)).toLinearIsometry.toContinuousLinearMap =
      prodFunctional u v hv := by
  classical
  refine continuousLinearMap_ext_single_one fun ij ↦ ?_
  rcases ij with ⟨i, j⟩
  simp [mul_comm]

end SeminormedCommRing

section PiProdMul

variable {ι 𝕜 : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, DiscreteTopology (X i)] [NontriviallyNormedField 𝕜]

/-- The outer product of coordinate vectors is a coordinate vector on the product index. -/
@[simp]
theorem piProdMul_single [∀ i, DecidableEq (X i)] (x : Π i, X i) (r : ι → 𝕜) :
    piProdMul 𝕜 X (fun i ↦ single (x i) (r i)) = single x (∏ i, r i) := by
  ext y
  by_cases hy : y = x
  · simp [hy]
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp hy
    simp only [piProdMul_apply, single_apply, hy, ite_false]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

end PiProdMul

end ZeroAtInftyContinuousMap
