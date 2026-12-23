/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Module.Multilinear.Basic
public import TauCeti.Analysis.Normed.Operator.Basic
public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Curry

/-!
# Outer products and two-variable functionals on `C₀`

The currying isometry
`ZeroAtInftyContinuousMap.curryEquiv : C₀(I × J, E) ≃ₗᵢ[R] C₀(I, C₀(J, E))` turns operations in
one variable at a time into two-variable operations on the product space without auxiliary
topological tensor products. The constructions below work for any topological spaces `I` and `J`:

* `ZeroAtInftyContinuousMap.prodMul`: the outer product `(a, b) ↦ ((i, j) ↦ a i * b j)` of two
  scalar functions vanishing at infinity, satisfying `‖prodMul a b‖ ≤ ‖a‖ * ‖b‖`;
* `ZeroAtInftyContinuousMap.prodFunctional`: the continuous linear functional
  `C₀(I × J, R) →L[R] R` built from `u : C₀(I, R) →L[R] R` and a bounded
  `v : C₀(J, R) →L[R] R` by applying `v` to the rows and `u` to the resulting column;
* `ZeroAtInftyContinuousMap.piProd`: the outer product `c ↦ (x ↦ ∏ i, c i (x i))` of finitely many
  functions `c i ∈ C₀(X i, R)` vanishing at infinity, an element of `C₀(Π i, X i, R)` with
  `‖piProd c‖ ≤ ∏ i, ‖c i‖` when `‖1‖ = 1`; over a nontrivially normed field `𝕜` it is the
  continuous multilinear map `ZeroAtInftyContinuousMap.piProdMul`.

On outer products `prodFunctional u v hv (prodMul a b) = u a * v b`. Over a nontrivially normed
field, the operator norm is multiplicative: `‖prodFunctional u v hv‖ = ‖u‖ * ‖v‖`. The results
about coordinate vectors on discrete indices, including Fubini symmetry, are in
`TauCeti.Topology.ContinuousMap.ZeroAtInfty.Bilinear.Discrete`.

## References

* P. Schneider, *Nonarchimedean Functional Analysis*, Springer, 2002, §§10 and 17.
-/

public section

open scoped ZeroAtInfty

namespace ZeroAtInftyContinuousMap

section OuterProduct

variable {I J R : Type*} [TopologicalSpace I] [TopologicalSpace J]

section SeminormedRing

variable [SeminormedRing R]

/-- **Outer product of scalar null families.** Given `a ∈ C₀(I, R)` and `b ∈ C₀(J, R)`, the
two-variable family `(i, j) ↦ a i * b j` vanishes at infinity on `I × J`. -/
noncomputable def prodMul (a : C₀(I, R)) (b : C₀(J, R)) : C₀(I × J, R) :=
  (curryEquiv R R).symm
    (compLeft (ContinuousLinearMap.toSpanSingleton R b)
      (ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le R b) a)

/-- `prodMul a b` evaluates at `(i, j)` to `a i * b j`. -/
@[simp]
theorem prodMul_apply (a : C₀(I, R)) (b : C₀(J, R)) (p : I × J) :
    prodMul a b p = a p.1 * b p.2 := by
  simp [prodMul]

/-- The sup norm of an outer product is at most the product of the sup norms. -/
theorem norm_prodMul_le (a : C₀(I, R)) (b : C₀(J, R)) :
    ‖prodMul a b‖ ≤ ‖a‖ * ‖b‖ :=
  (norm_le (by positivity)).2 fun p ↦ by
    rw [prodMul_apply]
    exact (norm_mul_le _ _).trans
      (mul_le_mul (norm_coe_le_norm a p.1) (norm_coe_le_norm b p.2)
        (norm_nonneg _) (norm_nonneg _))

/-- An outer product with `0` on the left is `0`. -/
@[simp]
theorem prodMul_zero_left (b : C₀(J, R)) : prodMul (0 : C₀(I, R)) b = 0 := by
  ext; simp

/-- An outer product with `0` on the right is `0`. -/
@[simp]
theorem prodMul_zero_right (a : C₀(I, R)) : prodMul a (0 : C₀(J, R)) = 0 := by
  ext; simp

/-- `prodMul` is additive in its first argument. -/
theorem prodMul_add_left (a₁ a₂ : C₀(I, R)) (b : C₀(J, R)) :
    prodMul (a₁ + a₂) b = prodMul a₁ b + prodMul a₂ b := by
  ext; simp [add_mul]

/-- `prodMul` is additive in its second argument. -/
theorem prodMul_add_right (a : C₀(I, R)) (b₁ b₂ : C₀(J, R)) :
    prodMul a (b₁ + b₂) = prodMul a b₁ + prodMul a b₂ := by
  ext; simp [mul_add]

/-- `prodMul` commutes with left scalar multiplication in its first argument. -/
theorem prodMul_smul_left (r : R) (a : C₀(I, R)) (b : C₀(J, R)) :
    prodMul (r • a) b = r • prodMul a b := by
  ext; simp [mul_assoc]

/-- Currying an outer product scales the second factor by the coordinates of the first. -/
@[simp]
theorem curryEquiv_prodMul (a : C₀(I, R)) (b : C₀(J, R)) (i : I) :
    curryEquiv R R (prodMul a b) i = a i • b := by
  ext j; simp

/-- Currying an outer product applies coordinatewise right scalar multiplication by `b` to `a`. -/
theorem curryEquiv_prodMul_eq_compLeft (a : C₀(I, R)) (b : C₀(J, R)) :
    curryEquiv R R (prodMul a b) =
      compLeft (ContinuousLinearMap.toSpanSingleton R b)
        (ContinuousLinearMap.exists_norm_toSpanSingleton_apply_le R b) a :=
  (curryEquiv R R).apply_symm_apply _

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- Over a commutative seminormed ring, `prodMul` commutes with scalar multiplication in its
second argument. -/
theorem prodMul_smul_right (r : R) (a : C₀(I, R)) (b : C₀(J, R)) :
    prodMul a (r • b) = r • prodMul a b := by
  ext; simp [mul_left_comm]

/-- Swapping the two indices swaps the factors of an outer product. -/
@[simp]
theorem congrLeft_prodComm_prodMul (a : C₀(I, R)) (b : C₀(J, R)) :
    congrLeft R R (Homeomorph.prodComm I J) (prodMul a b) = prodMul b a := by
  ext ⟨j, i⟩; simp [mul_comm]

end SeminormedCommRing

end OuterProduct

section PiProd

variable {ι R : Type*} [Fintype ι] {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [SeminormedCommRing R]

/-- **Outer product of finitely many null families.** Given `c i ∈ C₀(X i, R)`, the family
`x ↦ ∏ i, c i (x i)` on `Π i, X i` vanishes at infinity: along the tuples whose `i`-th entry
leaves every compact set, the factor `c i (x i)` tends to zero and the others are bounded. -/
noncomputable def piProd (c : Π i, C₀(X i, R)) : C₀(Π i, X i, R) where
  toFun x := ∏ i, c i (x i)
  continuous_toFun := continuous_finsetProd _ fun i _ ↦ (c i).continuous.comp (continuous_apply i)
  zero_at_infty' := by
    classical
    rw [← Filter.coprodᵢ_cocompact, Filter.coprodᵢ, Filter.tendsto_iSup]
    intro i
    simp_rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    refine ((zero_at_infty (c i)).comp Filter.tendsto_comap).zero_mul_isBoundedUnder_le
      (Filter.isBoundedUnder_of ⟨‖(1 : R)‖ + ∏ j ∈ Finset.univ.erase i, ‖c j‖, fun x ↦ ?_⟩)
    rcases (Finset.univ.erase i).eq_empty_or_nonempty with hs | hs
    · simp [hs]
    · refine (Finset.norm_prod_le' _ hs _).trans (le_add_of_nonneg_of_le (norm_nonneg _) ?_)
      gcongr with j
      exact (c j).norm_coe_le_norm _

/-- `piProd c` evaluates at `x` to `∏ i, c i (x i)`. -/
@[simp]
theorem piProd_apply (c : Π i, C₀(X i, R)) (x : Π i, X i) : piProd c x = ∏ i, c i (x i) :=
  (rfl)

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
  [NontriviallyNormedField 𝕜]

/-- The value `∏ i, c i (x i)` of an outer product at `x`, as a multilinear function of the
factors. -/
private noncomputable def piProdMulCoeff (x : Π i, X i) : (Π i, C₀(X i, 𝕜)) →ₘₗ[𝕜] 𝕜 :=
  (MultilinearMap.mkPiAlgebra 𝕜 ι 𝕜).compLinearMap fun i ↦ (evalCLM 𝕜 (x i)).toLinearMap

private theorem piProdMulCoeff_apply (x : Π i, X i) (c : Π i, C₀(X i, 𝕜)) :
    piProdMulCoeff x c = ∏ i, c i (x i) := by
  simp [piProdMulCoeff]

/-- The outer product of finitely many scalar null families, as a multilinear map before its norm
bound. -/
private noncomputable def piProdMulAux : (Π i, C₀(X i, 𝕜)) →ₘₗ[𝕜] C₀(Π i, X i, 𝕜) where
  toFun := piProd
  map_update_add' c i a b := by
    ext x
    simpa only [_root_.add_apply, piProd_apply, piProdMulCoeff_apply] using
      (piProdMulCoeff x).map_update_add c i a b
  map_update_smul' c i r a := by
    ext x
    simpa only [_root_.smul_apply, piProd_apply, piProdMulCoeff_apply, smul_eq_mul] using
      (piProdMulCoeff x).map_update_smul c i r a

variable (𝕜 X) in
/-- **Outer product of finitely many scalar null families.** The family `x ↦ ∏ i, c i (x i)`
vanishes at infinity on `Π i, X i`, and it is continuous and multilinear in the factors
`c i ∈ C₀(X i, 𝕜)`, with `‖piProdMul 𝕜 X c‖ ≤ ∏ i, ‖c i‖`. -/
noncomputable def piProdMul : ContinuousMultilinearMap 𝕜 (fun i ↦ C₀(X i, 𝕜)) C₀(Π i, X i, 𝕜) :=
  piProdMulAux.mkContinuous 1 fun c ↦ by
    rw [one_mul]
    exact norm_piProd_le c

/-- `piProdMul 𝕜 X c` evaluates at `x` to `∏ i, c i (x i)`. -/
@[simp]
theorem piProdMul_apply (c : Π i, C₀(X i, 𝕜)) (x : Π i, X i) :
    piProdMul 𝕜 X c x = ∏ i, c i (x i) := by
  simp [piProdMul, piProdMulAux]

/-- The sup norm of an outer product is at most the product of the sup norms of its factors. -/
theorem norm_piProdMul_apply_le (c : Π i, C₀(X i, 𝕜)) : ‖piProdMul 𝕜 X c‖ ≤ ∏ i, ‖c i‖ :=
  norm_piProd_le c

end PiProdMul

section ProdFunctional

variable {I J R : Type*} [TopologicalSpace I] [TopologicalSpace J]

section SeminormedRing

variable [SeminormedRing R]

/-- **Product of two continuous linear functionals.** Given
`u : C₀(I, R) →L[R] R` and a uniformly bounded `v : C₀(J, R) →L[R] R`, `prodFunctional u v hv`
applies `v` to each row `j ↦ f (i, j)` via `curryEquiv` and then applies `u` to the resulting
family on `I`. -/
noncomputable def prodFunctional (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) : C₀(I × J, R) →L[R] R :=
  u ∘L compLeft v hv ∘L (curryEquiv (X := I) (Y := J) R R).toLinearIsometry.toContinuousLinearMap

/-- `prodFunctional u v hv` evaluates `v` on the curried rows and `u` on the result. -/
theorem prodFunctional_apply (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) (f : C₀(I × J, R)) :
    prodFunctional u v hv f = u (compLeft v hv (curryEquiv R R f)) := (rfl)

/-- A product functional does not depend on the witness of boundedness of its second factor. -/
theorem prodFunctional_congr_bound (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv₁ hv₂ : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional u v hv₁ = prodFunctional u v hv₂ := (rfl)

/-- A product functional with `0` on the left is `0`. -/
@[simp]
theorem prodFunctional_zero_left (v : C₀(J, R) →L[R] R) (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional (0 : C₀(I, R) →L[R] R) v hv = 0 := by
  ext; simp [prodFunctional_apply]

/-- A product functional with `0` on the right is `0`. -/
@[simp]
theorem prodFunctional_zero_right (u : C₀(I, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖(0 : C₀(J, R) →L[R] R) y‖ ≤ C * ‖y‖) :
    prodFunctional u (0 : C₀(J, R) →L[R] R) hv = 0 := by
  ext f
  simp [prodFunctional_apply]

/-- `prodFunctional` is additive in its first factor. -/
theorem prodFunctional_add_left (u₁ u₂ : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional (u₁ + u₂) v hv = prodFunctional u₁ v hv + prodFunctional u₂ v hv := by
  ext; simp [prodFunctional_apply]

/-- `prodFunctional` is additive in its second factor. -/
theorem prodFunctional_add_right (u : C₀(I, R) →L[R] R) (v₁ v₂ : C₀(J, R) →L[R] R)
    (hv₁ : ∃ C, ∀ y, ‖v₁ y‖ ≤ C * ‖y‖) (hv₂ : ∃ C, ∀ y, ‖v₂ y‖ ≤ C * ‖y‖)
    (hv : ∃ C, ∀ y, ‖(v₁ + v₂) y‖ ≤ C * ‖y‖) :
    prodFunctional u (v₁ + v₂) hv = prodFunctional u v₁ hv₁ + prodFunctional u v₂ hv₂ := by
  ext f
  simp [prodFunctional_apply, compLeft_add v₁ v₂ hv₁ hv₂ hv]

/-- If `u` is bounded by `C₁ ≥ 0` and `v` is bounded by `C₂`, then `prodFunctional u v hv` is
bounded by `C₁ * C₂`. -/
theorem norm_prodFunctional_apply_le (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) {C₁ C₂ : ℝ} (hC₁₀ : 0 ≤ C₁)
    (hC₁ : ∀ x, ‖u x‖ ≤ C₁ * ‖x‖) (hC₂ : ∀ y, ‖v y‖ ≤ C₂ * ‖y‖) (f : C₀(I × J, R)) :
    ‖prodFunctional u v hv f‖ ≤ (C₁ * C₂) * ‖f‖ := by
  rw [prodFunctional_apply, mul_assoc]
  refine (hC₁ _).trans (mul_le_mul_of_nonneg_left ?_ hC₁₀)
  exact (norm_compLeft_apply_le v hC₂ (curryEquiv R R f)).trans_eq
    (by rw [(curryEquiv R R).norm_map])

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- On an outer product, `prodFunctional u v hv` multiplies the values of `u` and `v`. -/
@[simp]
theorem prodFunctional_prodMul (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) (a : C₀(I, R)) (b : C₀(J, R)) :
    prodFunctional u v hv (prodMul a b) = u a * v b := by
  have hrow : compLeft v hv (curryEquiv R R (prodMul a b)) = v b • a := by
    ext i
    simp [mul_comm]
  rw [prodFunctional_apply, hrow, map_smul, smul_eq_mul, mul_comm]

/-- `prodFunctional` commutes with scalar multiplication in its first factor. -/
theorem prodFunctional_smul_left (r : R) (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    prodFunctional (r • u) v hv = r • prodFunctional u v hv := by
  ext; simp [prodFunctional_apply]

/-- `prodFunctional` commutes with scalar multiplication in its second factor. -/
theorem prodFunctional_smul_right (r : R) (u : C₀(I, R) →L[R] R) (v : C₀(J, R) →L[R] R)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) (hrv : ∃ C, ∀ y, ‖(r • v) y‖ ≤ C * ‖y‖) :
    prodFunctional u (r • v) hrv = r • prodFunctional u v hv := by
  ext f
  simp [prodFunctional_apply, compLeft_smul r v hv hrv]

end SeminormedCommRing

section NontriviallyNormedField

variable {K : Type*} [NontriviallyNormedField K]

/-- Over a nontrivially normed field, the operator norm of `prodFunctional u v` equals the product
of the operator norms `‖u‖ * ‖v‖`. -/
@[simp]
theorem opNorm_prodFunctional (u : C₀(I, K) →L[K] K) (v : C₀(J, K) →L[K] K)
    (hv : ∃ C, ∀ y, ‖v y‖ ≤ C * ‖y‖) :
    ‖prodFunctional u v hv‖ = ‖u‖ * ‖v‖ := by
  apply le_antisymm
  · exact ContinuousLinearMap.opNorm_le_bound _ (by positivity)
      (norm_prodFunctional_apply_le u v hv (norm_nonneg u) u.le_opNorm v.le_opNorm)
  · rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hu0
    · rw [← hu0, zero_mul]
      exact norm_nonneg (prodFunctional u v hv)
    · have hvb (b : C₀(J, K)) : ‖u‖ * ‖v b‖ ≤ ‖prodFunctional u v hv‖ * ‖b‖ := by
        rcases eq_or_lt_of_le (norm_nonneg (v b)) with hvb0 | hvb0
        · rw [← hvb0, mul_zero]
          exact mul_nonneg (norm_nonneg (prodFunctional u v hv)) (norm_nonneg b)
        · rw [← le_div_iff₀ hvb0]
          refine ContinuousLinearMap.opNorm_le_bound u
            (div_nonneg (mul_nonneg (norm_nonneg (prodFunctional u v hv)) (norm_nonneg b))
              hvb0.le) fun a ↦ ?_
          rw [div_mul_eq_mul_div, le_div_iff₀ hvb0]
          calc
            ‖u a‖ * ‖v b‖ = ‖u a * v b‖ := (norm_mul (u a) (v b)).symm
            _ = ‖prodFunctional u v hv (prodMul a b)‖ := by rw [prodFunctional_prodMul]
            _ ≤ ‖prodFunctional u v hv‖ * ‖prodMul a b‖ :=
              (prodFunctional u v hv).le_opNorm (prodMul a b)
            _ ≤ ‖prodFunctional u v hv‖ * (‖a‖ * ‖b‖) :=
              mul_le_mul_of_nonneg_left (norm_prodMul_le a b)
                (norm_nonneg (prodFunctional u v hv))
            _ = ‖prodFunctional u v hv‖ * ‖b‖ * ‖a‖ := by ring
      rw [← le_div_iff₀' hu0]
      refine ContinuousLinearMap.opNorm_le_bound v
        (div_nonneg (norm_nonneg (prodFunctional u v hv)) hu0.le) fun b ↦ ?_
      rw [div_mul_eq_mul_div, le_div_iff₀' hu0]
      exact hvb b

end NontriviallyNormedField

end ProdFunctional

end ZeroAtInftyContinuousMap
