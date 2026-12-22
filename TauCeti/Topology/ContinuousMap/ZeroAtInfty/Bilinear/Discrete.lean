/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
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

For finitely many discrete index types `X i`, the outer product of null families
`ZeroAtInftyContinuousMap.piProd`, `c ↦ (x ↦ ∏ i, c i (x i))`, sends `Π i, C₀(X i, R)` to
`C₀(Π i, X i, R)` over any seminormed commutative ring `R`, with `‖piProd c‖ ≤ ∏ i, ‖c i‖` when
`‖1‖ = 1`. Over a nontrivially normed field `𝕜` it is a continuous multilinear map
`ZeroAtInftyContinuousMap.piProdMul`, and it again sends coordinate vectors to coordinate vectors
(`piProdMul_single`).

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

section PiProd

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, DiscreteTopology (X i)] [SeminormedCommRing R]

/-- The values `∏ i, c i (x i)` of finitely many null families on discrete index types tend to
zero: along the tuples whose `i`-th entry leaves every finite set, the factor `c i (x i)` tends to
zero and the others are bounded. -/
theorem tendsto_prod_apply_cofinite (c : Π i, C₀(X i, R)) :
    Tendsto (fun x : Π i, X i ↦ ∏ i, c i (x i)) cofinite (𝓝 0) := by
  classical
  rw [← coprodᵢ_cofinite, Filter.coprodᵢ, tendsto_iSup]
  intro i
  simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  refine ((c i).tendsto_cofinite.comp tendsto_comap).zero_mul_isBoundedUnder_le
    (isBoundedUnder_of ⟨‖(1 : R)‖ + ∏ j ∈ Finset.univ.erase i, ‖c j‖, fun x ↦ ?_⟩)
  rcases (Finset.univ.erase i).eq_empty_or_nonempty with hs | hs
  · simp [hs]
  · refine (Finset.norm_prod_le' _ hs _).trans (le_add_of_nonneg_of_le (norm_nonneg _) ?_)
    gcongr with j
    exact (c j).norm_coe_le_norm _

/-- **Outer product of finitely many null families.** For discrete index types `X i`, the family
`x ↦ ∏ i, c i (x i)` on `Π i, X i` vanishes at infinity. -/
noncomputable def piProd (c : Π i, C₀(X i, R)) : C₀(Π i, X i, R) :=
  mkOfDiscrete _ (tendsto_prod_apply_cofinite c)

/-- `piProd c` evaluates at `x` to `∏ i, c i (x i)`. -/
@[simp]
theorem piProd_apply (c : Π i, C₀(X i, R)) (x : Π i, X i) : piProd c x = ∏ i, c i (x i) := by
  simp [piProd]

/-- The sup norm of an outer product is at most the product of the sup norms of its factors. -/
theorem norm_piProd_le [NormOneClass R] (c : Π i, C₀(X i, R)) : ‖piProd c‖ ≤ ∏ i, ‖c i‖ := by
  refine (norm_le (by positivity)).mpr fun x ↦ ?_
  rw [piProd_apply]
  refine (Finset.norm_prod_le _ _).trans ?_
  gcongr with i
  exact (c i).norm_coe_le_norm _

end PiProd

section PiProdMul

variable {ι 𝕜 : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, DiscreteTopology (X i)] [NontriviallyNormedField 𝕜]

/-- The value `∏ i, c i (x i)` of an outer product at `x`, as a multilinear function of the
factors. -/
private noncomputable def piProdMulCoeff (x : Π i, X i) : (Π i, C₀(X i, 𝕜)) →ₘₗ[𝕜] 𝕜 :=
  (MultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compLinearMap fun i ↦ (evalCLM 𝕜 (x i)).toLinearMap

omit [∀ i, DiscreteTopology (X i)] in
private theorem piProdMulCoeff_apply (x : Π i, X i) (c : Π i, C₀(X i, 𝕜)) :
    piProdMulCoeff x c = ∏ i, c i (x i) := by
  simp [piProdMulCoeff]

/-- The outer product of finitely many scalar null families, as a multilinear map before its norm
bound. -/
private noncomputable def piProdMulAux : (Π i, C₀(X i, 𝕜)) →ₘₗ[𝕜] C₀(Π i, X i, 𝕜) where
  toFun := piProd
  map_update_add' c i a b := by
    ext x
    rw [_root_.add_apply, piProd_apply, piProd_apply, piProd_apply, ← piProdMulCoeff_apply,
      ← piProdMulCoeff_apply, ← piProdMulCoeff_apply]
    exact (piProdMulCoeff x).map_update_add c i a b
  map_update_smul' c i r a := by
    ext x
    rw [_root_.smul_apply, piProd_apply, piProd_apply, ← piProdMulCoeff_apply,
      ← piProdMulCoeff_apply]
    exact (piProdMulCoeff x).map_update_smul c i r a

variable (𝕜 X) in
/-- **Outer product of finitely many scalar null families.** For discrete index types `X i`, the
family `x ↦ ∏ i, c i (x i)` vanishes at infinity on `Π i, X i`, and it is continuous and
multilinear in the factors `c i ∈ C₀(X i, 𝕜)`, with `‖piProdMul 𝕜 X c‖ ≤ ∏ i, ‖c i‖`. -/
noncomputable def piProdMul : ContinuousMultilinearMap 𝕜 (fun i ↦ C₀(X i, 𝕜)) C₀(Π i, X i, 𝕜) :=
  piProdMulAux.mkContinuous 1 fun c ↦ (norm_piProd_le c).trans_eq (one_mul _).symm

/-- `piProdMul 𝕜 X c` evaluates at `x` to `∏ i, c i (x i)`. -/
@[simp]
theorem piProdMul_apply (c : Π i, C₀(X i, 𝕜)) (x : Π i, X i) :
    piProdMul 𝕜 X c x = ∏ i, c i (x i) := by
  simp [piProdMul, piProdMulAux]

/-- The sup norm of an outer product is at most the product of the sup norms of its factors. -/
theorem norm_piProdMul_apply_le (c : Π i, C₀(X i, 𝕜)) : ‖piProdMul 𝕜 X c‖ ≤ ∏ i, ‖c i‖ :=
  norm_piProd_le c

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
