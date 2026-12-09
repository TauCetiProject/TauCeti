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

## Main results

* `TauCeti.finrank_polyFieldsTotalDegreeLE`: `P_k^d` has dimension `d C(k + d, d)`.
* `TauCeti.map_polyDivergence_polyFieldsTotalDegreeLE`: the divergence lowers the total degree.
* `TauCeti.homogeneousComponent_polyDivergence_eq_zero`: the divergence of a field of total
  degree at most `k` has no homogeneous component of degree `k`.
* `TauCeti.xMul_injective`: with at least one variable, `q ↦ x q` is injective.
* `MvPolynomial.IsHomogeneous.polyDivergence_xMul`: the Euler identity
  `div (x q) = (k + d) q` for `q` homogeneous of degree `k`.
-/

public section

namespace TauCeti

open MvPolynomial

/-- The submodule of polynomial vector fields whose components have total degree at most `k`. -/
noncomputable def polyFieldsTotalDegreeLE (σ R : Type*) [CommSemiring R] (k : ℕ) :
    Submodule R (σ → MvPolynomial σ R) :=
  Submodule.pi Set.univ fun _ ↦ MvPolynomial.restrictTotalDegree σ R k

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

end TauCeti
