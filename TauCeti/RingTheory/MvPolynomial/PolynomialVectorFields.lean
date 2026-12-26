/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
import Mathlib.Tactic.FinCases
import TauCeti.Algebra.MvPolynomial.Degrees
import TauCeti.Algebra.MvPolynomial.PDeriv
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
import TauCeti.RingTheory.MvPolynomial.PoincareLemma

/-!
# Polynomial vector fields

`TauCeti.polyFieldsTotalDegreeLE` uses `MvPolynomial.restrictTotalDegree` to bound the degree of
each component. The divergence `TauCeti.polyDivergence` sums the diagonal partial derivatives, and
`TauCeti.xMul q` has components `X i * q` for any polynomial `q`. These are building blocks for
the Raviart–Thomas space `P_k^d + x·H_k`, where `H_k` consists of homogeneous polynomials of
degree `k`. For such a polynomial `q`, `MvPolynomial.IsHomogeneous.polyDivergence_xMul` gives
`(k + Fintype.card σ) • q` by `MvPolynomial.IsHomogeneous.sum_X_mul_pderiv` and the product rule.
This identity is used in the dimension and divergence arguments for Raviart–Thomas spaces.

The gradient `TauCeti.polyGradient`, the product `TauCeti.xDot v = ∑ i, X i * v i` with the
coordinate field, and, in three variables, the curl `TauCeti.polyCurl` complete the polynomial
vector calculus: the curl of a gradient and the divergence of a curl vanish.

## Main definitions

* `TauCeti.polyFieldsTotalDegreeLE`: the fields `P_k^d` with components of total degree at most
  `k`.
* `TauCeti.polyDivergence`, `TauCeti.xMul`: the divergence and the field `x q`.
* `TauCeti.polyGradient`: the gradient `p ↦ (∂ᵢ p)ᵢ` of a polynomial.
* `TauCeti.polyFlux`: the flux `D ∇p` of a polynomial for a constant matrix `D`.
* `TauCeti.xDot`: the product `v ↦ x · v = ∑ i, X i * v i` with the coordinate field.
* `TauCeti.polyCurl`: the curl of a polynomial vector field in three variables.

## Main results

* `TauCeti.finrank_polyFieldsTotalDegreeLE`: `P_k^d` has dimension `d C(k + d, d)`.
* `TauCeti.map_polyDivergence_polyFieldsTotalDegreeLE`: the divergence lowers the total degree.
* `TauCeti.homogeneousComponent_polyDivergence_eq_zero`: the divergence of a field of total
  degree at most `k` has no homogeneous component of degree `k`.
* `TauCeti.xMul_injective`: with at least one variable, `q ↦ x q` is injective.
* `MvPolynomial.IsHomogeneous.polyDivergence_xMul`: the Euler identity
  `div (x q) = (k + d) q` for `q` homogeneous of degree `k`.
* `MvPolynomial.IsHomogeneous.xDot_polyGradient`: Euler's identity `x · ∇q = k q` for `q`
  homogeneous of degree `k`.
* `TauCeti.map_xDot_pi_homogeneousSubmodule`: `x ·` maps the homogeneous fields of degree `n`
  onto the homogeneous polynomials of degree `n + 1`.
* `MvPolynomial.polyCurl_polyGradient`, `TauCeti.polyDivergence_polyCurl`: `curl ∘ grad = 0` and
  `div ∘ curl = 0`.
* `TauCeti.restrictTotalDegree_inf_ker_polyGradient`: the polynomials with vanishing gradient
  are the constants, over a ring without additive torsion.
-/

public section

namespace TauCeti

open MvPolynomial

/-- The submodule of polynomial vector fields whose components have total degree at most `k`. -/
noncomputable def polyFieldsTotalDegreeLE (σ R : Type*) [CommSemiring R] (k : ℕ) :
    Submodule R (σ → MvPolynomial σ R) :=
  Submodule.pi Set.univ fun _ ↦ MvPolynomial.restrictTotalDegree σ R k

section Semiring

variable {σ R : Type*} [CommSemiring R]

/-- Membership in `polyFieldsTotalDegreeLE` is the total-degree bound in every component. -/
@[simp] theorem mem_polyFieldsTotalDegreeLE {v : σ → MvPolynomial σ R} {k : ℕ} :
    v ∈ polyFieldsTotalDegreeLE σ R k ↔ ∀ i, (v i).totalDegree ≤ k := by
  rw [polyFieldsTotalDegreeLE, Submodule.mem_pi]
  simp only [Set.mem_univ, mem_restrictTotalDegree, true_implies]

/-- The total-degree bound on polynomial vector fields is monotone in the degree. -/
theorem polyFieldsTotalDegreeLE_mono {k l : ℕ} (h : k ≤ l) :
    polyFieldsTotalDegreeLE σ R k ≤ polyFieldsTotalDegreeLE σ R l :=
  fun _ hv ↦ mem_polyFieldsTotalDegreeLE.2 fun i ↦ (mem_polyFieldsTotalDegreeLE.1 hv i).trans h

/-- With finitely many variables, `P_k^d` is a finite module. -/
instance [Finite σ] (k : ℕ) : Module.Finite R (polyFieldsTotalDegreeLE σ R k) := by
  have := Fintype.ofFinite σ
  rw [polyFieldsTotalDegreeLE]
  exact Module.Finite.equiv (Submodule.piEquiv _).symm

/-- `P_k^d` has dimension `d C(k + d, d)` with `d = card σ`: each of the `d` components ranges
over the polynomials of total degree at most `k`. -/
theorem finrank_polyFieldsTotalDegreeLE [Fintype σ] [StrongRankCondition R] (k : ℕ) :
    Module.finrank R (polyFieldsTotalDegreeLE σ R k) =
      Fintype.card σ * (k + Fintype.card σ).choose (Fintype.card σ) := by
  have : Module.Free R (restrictTotalDegree σ R k) :=
    Module.Free.of_basis (basisRestrictSupport R _)
  rw [polyFieldsTotalDegreeLE, Submodule.finrank_pi_univ, Finset.sum_const, Finset.card_univ,
    finrank_restrictTotalDegree, smul_eq_mul]

/-- The divergence of a polynomial vector field, the sum of its diagonal partial derivatives. -/
noncomputable def polyDivergence [Fintype σ] : (σ → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R :=
  ∑ i : σ, (pderiv i).toLinearMap ∘ₗ LinearMap.proj i

/-- Send a polynomial `q` to the vector field whose `i`-th component is `X i * q`. -/
noncomputable def xMul : MvPolynomial σ R →ₗ[R] (σ → MvPolynomial σ R) :=
  LinearMap.pi fun i ↦ LinearMap.mulLeft R (X i)

/-- The divergence of `v` is the sum of the derivatives of `v i` with respect to `i`. -/
@[simp] theorem polyDivergence_apply [Fintype σ] (v : σ → MvPolynomial σ R) :
    polyDivergence v = ∑ i : σ, pderiv i (v i) := by
  rw [polyDivergence, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, Derivation.coeFn_coe]

/-- The `i`-th component of `xMul q` is `X i * q`. -/
@[simp] theorem xMul_apply (q : MvPolynomial σ R) (i : σ) :
    xMul q i = X i * q := by
  rw [xMul, LinearMap.pi_apply, LinearMap.mulLeft_apply]

/-- With at least one variable, `q ↦ x q` is injective: each `X i` is a non-zero-divisor. -/
theorem xMul_injective [Nonempty σ] :
    Function.Injective (xMul : MvPolynomial σ R →ₗ[R] σ → MvPolynomial σ R) := by
  intro p q h
  obtain ⟨i⟩ := ‹Nonempty σ›
  have := congrFun h i
  rwa [xMul_apply, xMul_apply, X_mul_cancel_left_iff] at this

/-- Divergence takes fields of total degree at most `k + 1` to polynomials of total degree at
most `k`. -/
theorem map_polyDivergence_polyFieldsTotalDegreeLE [Fintype σ] (k : ℕ) :
    (polyFieldsTotalDegreeLE σ R (k + 1)).map polyDivergence ≤ restrictTotalDegree σ R k := by
  rw [Submodule.map_le_iff_le_comap]
  intro v hv
  rw [Submodule.mem_comap, polyDivergence_apply]
  refine Submodule.sum_mem _ fun i _ ↦ (mem_restrictTotalDegree σ k _).mpr ?_
  exact (totalDegree_pderiv_le i (v i)).trans
    (Nat.sub_le_iff_le_add.mpr (mem_polyFieldsTotalDegreeLE.mp hv i))

/-- The divergence of a field of total degree at most `k` has no homogeneous component of
degree `k`. -/
theorem homogeneousComponent_polyDivergence_eq_zero [Fintype σ] {k : ℕ}
    {p : σ → MvPolynomial σ R} (hp : p ∈ polyFieldsTotalDegreeLE σ R k) :
    homogeneousComponent k (polyDivergence p) = 0 := by
  rw [polyDivergence_apply, map_sum]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [homogeneousComponent_pderiv, homogeneousComponent_eq_zero _ _
      (Nat.lt_succ_of_le (mem_polyFieldsTotalDegreeLE.1 hp i)), map_zero]

/-- Multiplication by the coordinate field takes polynomials of total degree at most `k` to
fields of total degree at most `k + 1`. -/
theorem map_xMul_restrictTotalDegree (k : ℕ) :
    (restrictTotalDegree σ R k).map xMul ≤ polyFieldsTotalDegreeLE σ R (k + 1) := by
  rw [Submodule.map_le_iff_le_comap]
  intro q hq
  rw [Submodule.mem_comap, mem_polyFieldsTotalDegreeLE]
  intro i
  rw [xMul_apply, mul_comm]
  exact (totalDegree_mul _ _).trans
    (Nat.add_le_add ((mem_restrictTotalDegree σ k q).mp hq) (totalDegree_X_le i))

/-- Each component of `xMul q` is homogeneous of degree `k + 1` when `q` is homogeneous of
degree `k`. -/
theorem _root_.MvPolynomial.IsHomogeneous.xMul {q : MvPolynomial σ R} {k : ℕ}
    (hq : q.IsHomogeneous k) (i : σ) : (xMul q i).IsHomogeneous (k + 1) := by
  rw [xMul_apply, mul_comm]
  exact hq.mul (isHomogeneous_X R i)

/-- For a homogeneous polynomial `q` of degree `k`, the divergence of `xMul q` is
`(k + Fintype.card σ) • q` (Ern–Guermond, *Finite Elements I*, Lemma 14.3). -/
theorem _root_.MvPolynomial.IsHomogeneous.polyDivergence_xMul [Fintype σ]
    {q : MvPolynomial σ R} {k : ℕ}
    (hq : q.IsHomogeneous k) : polyDivergence (xMul q) = (k + Fintype.card σ) • q := by
  have hdiv : polyDivergence (xMul q) = (∑ _ : σ, q) + ∑ i : σ, X i * pderiv i q := by
    simp only [polyDivergence_apply, xMul_apply, pderiv_mul, pderiv_X_self, one_mul,
      Finset.sum_add_distrib]
  have hconst : (∑ _ : σ, q) = Fintype.card σ • q := by
    rw [Finset.sum_const, Finset.card_univ]
  rw [hdiv, hconst, hq.sum_X_mul_pderiv, add_comm, add_nsmul]

/-! ### Gradient and the product with the coordinate field -/

/-- The gradient of a polynomial, the vector field of its partial derivatives. -/
noncomputable def polyGradient : MvPolynomial σ R →ₗ[R] (σ → MvPolynomial σ R) :=
  LinearMap.pi fun i ↦ (pderiv i).toLinearMap

/-- The `i`-th component of the gradient of `p` is the partial derivative `pderiv i p`. -/
@[simp] theorem _root_.MvPolynomial.polyGradient_apply (p : MvPolynomial σ R) (i : σ) :
    polyGradient p i = pderiv i p := by
  rw [polyGradient, LinearMap.pi_apply, Derivation.coeFn_coe]

/-- The flux `D ∇q` of a polynomial `q` for a constant coefficient matrix `D`. -/
noncomputable def polyFlux [Fintype σ] (D : Matrix σ σ R) :
    MvPolynomial σ R →ₗ[R] (σ → MvPolynomial σ R) :=
  LinearMap.pi fun i ↦ ∑ j, D i j • (pderiv j).toLinearMap

/-- The `i`-th component of the flux `D ∇q` is `∑ j, D i j ∂ⱼ q`. -/
@[simp] theorem polyFlux_apply [Fintype σ] (D : Matrix σ σ R) (q : MvPolynomial σ R) (i : σ) :
    polyFlux D q i = ∑ j, C (D i j) * pderiv j q := by
  simp [polyFlux, LinearMap.sum_apply, smul_eq_C_mul]

/-- For the identity matrix the flux is the gradient. -/
@[simp] theorem polyFlux_one [Fintype σ] [DecidableEq σ] :
    polyFlux (1 : Matrix σ σ R) = polyGradient := by
  refine LinearMap.ext fun q ↦ funext fun i ↦ ?_
  simp [Matrix.one_apply]

/-- The flux takes polynomials of total degree at most `k + 1` to fields of total degree at
most `k`. -/
theorem map_polyFlux_restrictTotalDegree [Fintype σ] (D : Matrix σ σ R) (k : ℕ) :
    (restrictTotalDegree σ R (k + 1)).map (polyFlux D) ≤ polyFieldsTotalDegreeLE σ R k := by
  rintro _ ⟨p, hp, rfl⟩
  refine mem_polyFieldsTotalDegreeLE.2 fun i ↦ ?_
  rw [polyFlux_apply]
  refine totalDegree_finsetSum_le fun j _ ↦ (totalDegree_mul _ _).trans ?_
  rw [totalDegree_C, zero_add]
  exact (totalDegree_pderiv_le j p).trans
    (Nat.sub_le_iff_le_add.2 ((mem_restrictTotalDegree σ (k + 1) p).1 hp))

/-- The product `x · v = ∑ i, X i * v i` of a polynomial vector field `v` with the coordinate
field. -/
noncomputable def xDot [Fintype σ] : (σ → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R :=
  dotProductBilin R R X

/-- `xDot v` is the sum of the products `X i * v i`. -/
@[simp] theorem xDot_apply [Fintype σ] (v : σ → MvPolynomial σ R) :
    xDot v = ∑ i : σ, X i * v i := by
  rw [xDot, dotProductBilin_apply_apply, dotProduct]

/-- **Euler's identity**: `x · ∇q = k q` for `q` homogeneous of degree `k`. -/
theorem _root_.MvPolynomial.IsHomogeneous.xDot_polyGradient [Fintype σ] {q : MvPolynomial σ R}
    {k : ℕ} (hq : q.IsHomogeneous k) : xDot (polyGradient q) = k • q := by
  simpa only [xDot_apply, polyGradient_apply] using hq.sum_X_mul_pderiv

/-- The gradient takes polynomials of total degree at most `k + 1` to fields of total degree at
most `k`. -/
theorem map_polyGradient_restrictTotalDegree (k : ℕ) :
    (restrictTotalDegree σ R (k + 1)).map polyGradient ≤ polyFieldsTotalDegreeLE σ R k := by
  rintro _ ⟨p, hp, rfl⟩
  refine mem_polyFieldsTotalDegreeLE.2 fun i ↦ ?_
  rw [polyGradient_apply]
  exact (totalDegree_pderiv_le i p).trans
    (Nat.sub_le_iff_le_add.2 ((mem_restrictTotalDegree σ (k + 1) p).1 hp))

/-- The product with the coordinate field maps the fields with components homogeneous of degree
`n` onto the homogeneous polynomials of degree `n + 1`: every monomial of degree `n + 1` is
`X i` times a monomial of degree `n`, for some `i`. -/
theorem map_xDot_pi_homogeneousSubmodule [Fintype σ] (n : ℕ) :
    (Submodule.pi Set.univ fun _ : σ ↦ homogeneousSubmodule σ R n).map xDot =
      homogeneousSubmodule σ R (n + 1) := by
  classical
  refine le_antisymm ?_ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [xDot_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [mem_homogeneousSubmodule, add_comm]
    exact (isHomogeneous_X R i).mul ((mem_homogeneousSubmodule _ _).1 (hv i (Set.mem_univ i)))
  · rw [← homogeneousSubmodule_one_pow, pow_succ', homogeneousSubmodule_one_pow,
      homogeneousSubmodule_one_eq_span_X]
    nth_rw 1 [← Submodule.span_eq (homogeneousSubmodule σ R n)]
    rw [Submodule.span_mul_span, Submodule.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, p, hp, rfl⟩
    refine ⟨Pi.single i p, Submodule.le_comap_single_pi _ hp, ?_⟩
    exact dotProduct_single _ _ _

end Semiring

section Curl

variable {R : Type*} [CommRing R]

/-- The curl of a polynomial vector field in three variables, with `i`-th component
`∂ᵢ₊₁ vᵢ₊₂ - ∂ᵢ₊₂ vᵢ₊₁` (indices in `Fin 3`). -/
noncomputable def polyCurl :
    (Fin 3 → MvPolynomial (Fin 3) R) →ₗ[R] (Fin 3 → MvPolynomial (Fin 3) R) :=
  LinearMap.pi fun i ↦ (pderiv (i + 1)).toLinearMap ∘ₗ LinearMap.proj (i + 2) -
    (pderiv (i + 2)).toLinearMap ∘ₗ LinearMap.proj (i + 1)

/-- The `i`-th component of the curl of `v` is `∂ᵢ₊₁ vᵢ₊₂ - ∂ᵢ₊₂ vᵢ₊₁`. -/
@[simp] theorem polyCurl_apply (v : Fin 3 → MvPolynomial (Fin 3) R) (i : Fin 3) :
    polyCurl v i = pderiv (i + 1) (v (i + 2)) - pderiv (i + 2) (v (i + 1)) := by
  rw [polyCurl, LinearMap.pi_apply]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.proj_apply, Derivation.coeFn_coe]

/-- A field in three variables is curl-free exactly when its derivatives are symmetric. -/
theorem polyCurl_eq_zero_iff {v : Fin 3 → MvPolynomial (Fin 3) R} :
    polyCurl v = 0 ↔ ∀ i j, pderiv j (v i) = pderiv i (v j) := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ funext fun i ↦ ?_⟩
  · have h' (l : Fin 3) : pderiv (l + 1) (v (l + 2)) = pderiv (l + 2) (v (l + 1)) := by
      rw [← sub_eq_zero, ← polyCurl_apply, h, Pi.zero_apply]
    -- The three components of the curl give the three symmetry relations.
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    simp only [Fin.isValue, Fin.reduceAdd] at h0 h1 h2
    fin_cases i <;> fin_cases j <;> first | rfl | assumption | (symm; assumption)
  · rw [polyCurl_apply, Pi.zero_apply, sub_eq_zero]
    exact h _ _

/-- The curl of a gradient vanishes. -/
@[simp] theorem _root_.MvPolynomial.polyCurl_polyGradient (p : MvPolynomial (Fin 3) R) :
    polyCurl (polyGradient p) = 0 :=
  polyCurl_eq_zero_iff.2 fun i j ↦ by
    simp only [polyGradient_apply]
    exact pderiv_comm j i p

/-- The divergence of a curl vanishes. -/
-- Simplify the composition before polyDivergence_apply expands it into a sum.
@[simp high] theorem polyDivergence_polyCurl (v : Fin 3 → MvPolynomial (Fin 3) R) :
    polyDivergence (polyCurl v) = 0 := by
  simp only [polyDivergence_apply, polyCurl_apply, Fin.sum_univ_three, map_sub, Fin.isValue,
    Fin.reduceAdd, zero_add]
  rw [pderiv_comm 0 1, pderiv_comm 0 2, pderiv_comm 1 2]
  abel

/-- The curl takes fields of total degree at most `k + 1` to fields of total degree at most
`k`. -/
theorem map_polyCurl_polyFieldsTotalDegreeLE (k : ℕ) :
    (polyFieldsTotalDegreeLE (Fin 3) R (k + 1)).map polyCurl ≤
      polyFieldsTotalDegreeLE (Fin 3) R k := by
  rintro _ ⟨v, hv, rfl⟩
  have h (i j : Fin 3) : pderiv i (v j) ∈ restrictTotalDegree (Fin 3) R k :=
    (mem_restrictTotalDegree _ _ _).2 ((totalDegree_pderiv_le i (v j)).trans
      (Nat.sub_le_iff_le_add.2 (mem_polyFieldsTotalDegreeLE.1 hv j)))
  refine mem_polyFieldsTotalDegreeLE.2 fun i ↦ ?_
  rw [polyCurl_apply]
  exact (mem_restrictTotalDegree _ _ _).1 (Submodule.sub_mem _ (h _ _) (h _ _))

end Curl

section UniqueDiv

variable {σ R : Type*} [CommRing R] [HasUniqueDiv R]

/-- The polynomials of total degree at most `k + 1` with vanishing gradient are the constants. -/
theorem restrictTotalDegree_inf_ker_polyGradient (k : ℕ) :
    restrictTotalDegree σ R (k + 1) ⊓ LinearMap.ker polyGradient = restrictTotalDegree σ R 0 := by
  ext p
  simp only [Submodule.mem_inf, LinearMap.mem_ker, mem_restrictTotalDegree, Nat.le_zero,
    totalDegree_eq_zero_iff_eq_C]
  refine ⟨fun ⟨_, h⟩ ↦ ?_, fun h ↦ ?_⟩
  · have h' := eq_C_constantCoeff_of_forall_pderiv_eq_zero fun i ↦
      (polyGradient_apply p i).symm.trans (congrFun h i)
    rw [constantCoeff_eq] at h'
    exact h'
  · rw [h]
    exact ⟨by simp, funext fun i ↦ by simp⟩

end UniqueDiv

end TauCeti
