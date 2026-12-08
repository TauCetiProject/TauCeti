/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MvPolynomial.PDeriv
public import TauCeti.RingTheory.MvPolynomial.RaviartThomas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.PoincareLemma

/-!
# The Nédélec space and the polynomial de Rham complex

For variables indexed by a finite type `σ` (`d = card σ` of them) and `k : ℕ`, the **Nédélec
space** `TauCeti.nedelec σ R k` is `N_k = P_k^d + S_{k+1}`, the sum of the polynomial vector
fields `P_k^d = TauCeti.polyFieldsTotalDegreeLE σ R k` with components of total degree at most
`k` and the space `S_{k+1} = TauCeti.nedelecHomogeneous σ R (k + 1)` of the fields `q` with
components homogeneous of degree `k + 1` and `x · q = ∑ i, X i * q i = 0` (Ern and Guermond,
Definition 15.5, p. 176).

In three variables the gradient `TauCeti.polyGradient`, the curl `TauCeti.polyCurl` and the
divergence `TauCeti.polyDivergence` form the polynomial de Rham complex
`P_{k+1} → N_k → RT_k → P_k → 0`, with `RT_k = TauCeti.raviartThomas (Fin 3) K k` the
Raviart–Thomas space. Over a field of characteristic zero it is exact, and the kernel of the
gradient on `P_{k+1}` is the constants.

## Main definitions

* `TauCeti.polyGradient`: the gradient `p ↦ (∂ᵢ p)ᵢ` of a polynomial.
* `TauCeti.xDot`: the product `v ↦ x · v = ∑ i, X i * v i` with the coordinate field.
* `TauCeti.polyCurl`: the curl of a polynomial vector field in three variables.
* `TauCeti.nedelecHomogeneous`, `TauCeti.nedelec`: the spaces `S_n` and `N_k`.

## Main results

* `TauCeti.finrank_nedelec_add`: with `d` variables over a field,
  `dim N_k + dim H_{k+2} = dim P_k^d + d dim H_{k+1}`, with `H_n` the homogeneous polynomials of
  degree `n`.
* `TauCeti.finrank_nedelec`: in three variables, `dim N_k = (k + 1) (k + 3) (k + 4) / 2`
  (Ern and Guermond, Lemma 15.7, p. 176).
* `TauCeti.map_polyGradient_restrictTotalDegree_eq`: the gradients of `P_{k+1}` are the
  curl-free fields of `N_k` (Ern and Guermond, Lemma 15.10, p. 177).
* `TauCeti.map_polyCurl_nedelec`: the curl maps `N_k` onto the divergence-free fields of `RT_k`.
* `TauCeti.polynomial_deRham_exact`: exactness of the polynomial de Rham complex.

## Implementation notes

The sum `P_k^d + S_{k+1}` is direct because the components of a field of `S_{k+1}` are
homogeneous of degree `k + 1`. The map `x ·` takes the homogeneous fields of degree `n` onto the
homogeneous polynomials of degree `n + 1` (`TauCeti.map_xDot_pi_homogeneousSubmodule`), which
gives the dimension of `S_n` by the rank–nullity theorem; the dimension formulas hold over every
field.

A curl-free field `p + q` of `N_k` is the gradient of a polynomial `Q` of total degree at most
`k + 2` by the polynomial Poincaré lemma (`MvPolynomial.exists_pderiv_eq`). The component
`Q_{k+2}` of degree `k + 2` has gradient `q`, so `(k + 2) Q_{k+2} = x · q = 0` by Euler's
identity `x · ∇q = n q` (`MvPolynomial.IsHomogeneous.xDot_polyGradient`), and `Q` has total
degree at most `k + 1`. The curl of `N_k` consists of divergence-free fields of `P_k^3`, and it
is all of the divergence-free part of `RT_k` by a dimension count: the alternating sum of the
dimensions of the complex is `1`.

## References

* A. Ern and J.-L. Guermond, *Finite Elements I: Approximation and Interpolation*, Springer,
  2021, Chapter 15, pp. 176–177.
-/

public section

namespace TauCeti

open MvPolynomial

section Semiring

variable {σ R : Type*} [CommSemiring R]

/-- The gradient of a polynomial, the vector field of its partial derivatives. -/
noncomputable def polyGradient : MvPolynomial σ R →ₗ[R] (σ → MvPolynomial σ R) :=
  LinearMap.pi fun i ↦ (pderiv i).toLinearMap

/-- The `i`-th component of the gradient of `p` is the partial derivative `pderiv i p`. -/
@[simp] theorem polyGradient_apply (p : MvPolynomial σ R) (i : σ) :
    polyGradient p i = pderiv i p := by
  rw [polyGradient, LinearMap.pi_apply, Derivation.coeFn_coe]

/-- The product `x · v = ∑ i, X i * v i` of a polynomial vector field `v` with the coordinate
field. -/
noncomputable def xDot [Fintype σ] : (σ → MvPolynomial σ R) →ₗ[R] MvPolynomial σ R :=
  ∑ i : σ, LinearMap.mulLeft R (X i) ∘ₗ LinearMap.proj i

/-- `xDot v` is the sum of the products `X i * v i`. -/
@[simp] theorem xDot_apply [Fintype σ] (v : σ → MvPolynomial σ R) :
    xDot v = ∑ i : σ, X i * v i := by
  rw [xDot, LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply, LinearMap.mulLeft_apply]

/-- **Euler's identity**: `x · ∇q = k q` for `q` homogeneous of degree `k`. -/
theorem _root_.MvPolynomial.IsHomogeneous.xDot_polyGradient [Fintype σ] {q : MvPolynomial σ R}
    {k : ℕ} (hq : q.IsHomogeneous k) : xDot (polyGradient q) = k • q := by
  rw [xDot_apply]
  exact hq.sum_X_mul_pderiv

/-- The gradient takes polynomials of total degree at most `k + 1` to fields of total degree at
most `k`. -/
theorem map_polyGradient_restrictTotalDegree (k : ℕ) :
    (restrictTotalDegree σ R (k + 1)).map polyGradient ≤ polyFieldsTotalDegreeLE σ R k := by
  rintro _ ⟨p, hp, rfl⟩
  exact mem_polyFieldsTotalDegreeLE.2 fun i ↦ (totalDegree_pderiv_le i p).trans
    (Nat.sub_le_iff_le_add.2 ((mem_restrictTotalDegree σ (k + 1) p).1 hp))

end Semiring

section Space

variable (σ R : Type*) [CommSemiring R]

/-- The homogeneous polynomial vector fields `q` of degree `n` with `x · q = 0`: the space
`S_n` of Nédélec. -/
noncomputable def nedelecHomogeneous [Fintype σ] (n : ℕ) : Submodule R (σ → MvPolynomial σ R) :=
  Submodule.pi Set.univ (fun _ ↦ homogeneousSubmodule σ R n) ⊓ LinearMap.ker xDot

/-- The **Nédélec space** `N_k = P_k^d + S_{k+1}` of polynomial vector fields: the sum of the
fields with components of total degree at most `k` and the homogeneous fields `q` of degree
`k + 1` with `x · q = 0`. -/
noncomputable def nedelec [Fintype σ] (k : ℕ) : Submodule R (σ → MvPolynomial σ R) :=
  polyFieldsTotalDegreeLE σ R k ⊔ nedelecHomogeneous σ R (k + 1)

variable {σ R} [Fintype σ]

/-- A field lies in `S_n` if and only if its components are homogeneous of degree `n` and its
product with the coordinate field vanishes. -/
theorem mem_nedelecHomogeneous {n : ℕ} {v : σ → MvPolynomial σ R} :
    v ∈ nedelecHomogeneous σ R n ↔ (∀ i, (v i).IsHomogeneous n) ∧ xDot v = 0 := by
  simp [nedelecHomogeneous, Submodule.mem_pi]

/-- The Nédélec space `N_k` is the sum of `P_k^d` and `S_{k+1}`. -/
theorem nedelec_def (k : ℕ) :
    nedelec σ R k = polyFieldsTotalDegreeLE σ R k ⊔ nedelecHomogeneous σ R (k + 1) :=
  (rfl)

/-- `P_k^d ⊆ N_k`. -/
theorem polyFieldsTotalDegreeLE_le_nedelec (k : ℕ) :
    polyFieldsTotalDegreeLE σ R k ≤ nedelec σ R k :=
  le_sup_left

/-- `S_{k+1} ⊆ N_k`. -/
theorem nedelecHomogeneous_le_nedelec (k : ℕ) :
    nedelecHomogeneous σ R (k + 1) ≤ nedelec σ R k :=
  le_sup_right

/-- `S_n ⊆ P_n^d`. -/
theorem nedelecHomogeneous_le_polyFieldsTotalDegreeLE (n : ℕ) :
    nedelecHomogeneous σ R n ≤ polyFieldsTotalDegreeLE σ R n := fun _ hv ↦
  mem_polyFieldsTotalDegreeLE.2 fun i ↦ ((mem_nedelecHomogeneous.1 hv).1 i).totalDegree_le

/-- `N_k ⊆ P_{k+1}^d`: the Nédélec space has total degree at most `k + 1`. -/
theorem nedelec_le_polyFieldsTotalDegreeLE_succ (k : ℕ) :
    nedelec σ R k ≤ polyFieldsTotalDegreeLE σ R (k + 1) :=
  sup_le (polyFieldsTotalDegreeLE_mono k.le_succ)
    (nedelecHomogeneous_le_polyFieldsTotalDegreeLE (k + 1))

/-- The sum `P_k^d + S_{k+1}` is direct: a field with components homogeneous of degree `k + 1`
has total degree at most `k` only if it is `0`. -/
theorem disjoint_polyFieldsTotalDegreeLE_nedelecHomogeneous (k : ℕ) :
    Disjoint (polyFieldsTotalDegreeLE σ R k) (nedelecHomogeneous σ R (k + 1)) := by
  rw [Submodule.disjoint_def]
  intro v hp hv
  funext i
  by_contra h
  have := ((mem_nedelecHomogeneous.1 hv).1 i).totalDegree h
  have := mem_polyFieldsTotalDegreeLE.1 hp i
  omega

/-- The degree-`k + 1` homogeneous components of a field `p + q` of `N_k`, with `p ∈ P_k^d` and
`q ∈ S_{k+1}`, are the components of `q`. -/
theorem homogeneousComponent_add_of_mem_nedelecHomogeneous {k : ℕ} {p q : σ → MvPolynomial σ R}
    (hp : p ∈ polyFieldsTotalDegreeLE σ R k) (hq : q ∈ nedelecHomogeneous σ R (k + 1)) (i : σ) :
    homogeneousComponent (k + 1) ((p + q) i) = q i := by
  rw [Pi.add_apply, map_add, homogeneousComponent_eq_zero _ _
    (Nat.lt_succ_of_le (mem_polyFieldsTotalDegreeLE.1 hp i)), zero_add,
    homogeneousComponent_of_mem ((mem_homogeneousSubmodule _ _).2
      ((mem_nedelecHomogeneous.1 hq).1 i)), ite_eq_left rfl]

/-- The product with the coordinate field maps the fields with components homogeneous of degree
`n` onto the homogeneous polynomials of degree `n + 1`: every monomial of degree `n + 1` is
`X i` times a monomial of degree `n`, for some `i`. -/
theorem map_xDot_pi_homogeneousSubmodule (n : ℕ) :
    (Submodule.pi Set.univ fun _ : σ ↦ homogeneousSubmodule σ R n).map xDot =
      homogeneousSubmodule σ R (n + 1) := by
  classical
  refine le_antisymm ?_ fun q hq ↦ ?_
  · rintro _ ⟨v, hv, rfl⟩
    rw [xDot_apply]
    refine Submodule.sum_mem _ fun i _ ↦ ?_
    rw [mem_homogeneousSubmodule, add_comm]
    exact (isHomogeneous_X R i).mul ((mem_homogeneousSubmodule _ _).1 (hv i (Set.mem_univ i)))
  · rw [← support_sum_monomial_coeff q]
    refine Submodule.sum_mem _ fun m hm ↦ ?_
    have hdeg : m.degree = n + 1 := by
      rw [Finsupp.degree_eq_weight_one]
      exact hq (mem_support_iff.1 hm)
    -- A monomial of positive degree is `X i` times a monomial, for some `i`.
    obtain ⟨i, hi⟩ : ∃ i, m i ≠ 0 := by
      by_contra! h
      rw [show m = 0 from Finsupp.ext h, map_zero] at hdeg
      omega
    have hm' : Finsupp.single i 1 + (m - Finsupp.single i 1) = m :=
      add_tsub_cancel_of_le (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 hi))
    have hdeg' : (m - Finsupp.single i 1).degree = n := by
      rw [← hm', map_add, Finsupp.degree_single] at hdeg
      omega
    refine ⟨Pi.single i (monomial (m - Finsupp.single i 1) (q.coeff m)), fun j _ ↦ ?_, ?_⟩
    · rcases eq_or_ne j i with rfl | hj
      · rw [Pi.single_eq_same]
        exact isHomogeneous_monomial _ hdeg'
      · rw [Pi.single_eq_of_ne hj]
        exact zero_mem _
    · rw [xDot_apply, Finset.sum_eq_single i (fun j _ hj ↦ by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun h ↦ (h (Finset.mem_univ i)).elim), Pi.single_eq_same, ← pow_one (X i),
        ← monomial_single_add, hm']

end Space

section Field

variable {σ K : Type*} [Fintype σ] [Field K]

/-- With finitely many variables over a field, `S_n` is finite-dimensional. -/
instance (n : ℕ) : Module.Finite K (nedelecHomogeneous σ K n) :=
  Module.Finite.of_injective (Submodule.inclusion
    (nedelecHomogeneous_le_polyFieldsTotalDegreeLE n)) (Submodule.inclusion_injective _)

/-- With finitely many variables over a field, the Nédélec space is finite-dimensional. -/
instance (k : ℕ) : Module.Finite K (nedelec σ K k) :=
  Module.Finite.of_injective (Submodule.inclusion
    (nedelec_le_polyFieldsTotalDegreeLE_succ k)) (Submodule.inclusion_injective _)

/-- The dimensions of `S_n` and of the homogeneous polynomials of degree `n + 1` add up to the
dimension of the homogeneous fields of degree `n`. -/
theorem finrank_nedelecHomogeneous_add (n : ℕ) :
    Module.finrank K (nedelecHomogeneous σ K n) + (Fintype.card σ).multichoose (n + 1) =
      Fintype.card σ * (Fintype.card σ).multichoose n := by
  have : Module.Finite K (Submodule.pi Set.univ fun _ : σ ↦ homogeneousSubmodule σ K n) :=
    Module.Finite.equiv (Submodule.piEquiv _).symm
  have h := xDot.finrank_map_add_finrank_inf_ker
    (Submodule.pi Set.univ fun _ : σ ↦ homogeneousSubmodule σ K n)
  rw [map_xDot_pi_homogeneousSubmodule, Submodule.finrank_pi_univ, Finset.sum_const,
    Finset.card_univ, smul_eq_mul, finrank_homogeneousSubmodule_eq_multichoose,
    finrank_homogeneousSubmodule_eq_multichoose] at h
  rw [nedelecHomogeneous, ← h, add_comm]

/-- **Dimension of the Nédélec space**, with `d` variables over a field:
`dim N_k + dim H_{k+2} = dim P_k^d + d dim H_{k+1}`. -/
theorem finrank_nedelec_add (k : ℕ) :
    Module.finrank K (nedelec σ K k) + (Fintype.card σ).multichoose (k + 2) =
      Fintype.card σ * (k + Fintype.card σ).choose (Fintype.card σ) +
        Fintype.card σ * (Fintype.card σ).multichoose (k + 1) := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (polyFieldsTotalDegreeLE σ K k)
    (nedelecHomogeneous σ K (k + 1))
  rw [(disjoint_polyFieldsTotalDegreeLE_nedelecHomogeneous k).eq_bot, finrank_bot, add_zero,
    finrank_polyFieldsTotalDegreeLE] at h
  rw [nedelec_def, h, add_assoc, finrank_nedelecHomogeneous_add]

private theorem multichoose_three (n : ℕ) : Nat.multichoose 3 n = (n + 2).choose 2 := by
  rw [Nat.multichoose_eq, show 3 + n - 1 = n + 2 by omega, Nat.choose_symm_add]

/-- **Dimension of the Nédélec space in three variables** (Ern and Guermond, Lemma 15.7):
`dim N_k = (k + 1) (k + 3) (k + 4) / 2`. -/
theorem finrank_nedelec (k : ℕ) :
    Module.finrank K (nedelec (Fin 3) K k) = (k + 1) * (k + 3) * (k + 4) / 2 := by
  have h := finrank_nedelec_add (σ := Fin 3) (K := K) k
  have h3 : 6 * (k + 3).choose 3 = (k + 1) * (k + 2) * (k + 3) := by
    have := Nat.descFactorial_eq_factorial_mul_choose (k + 3) 3
    simp [Nat.descFactorial, Nat.factorial] at this
    linarith
  have h2 (m : ℕ) : 2 * (m + 2).choose 2 = (m + 1) * (m + 2) := by
    have := Nat.descFactorial_eq_factorial_mul_choose (m + 2) 2
    simp [Nat.descFactorial, Nat.factorial] at this
    linarith
  have h2a := h2 (k + 1)
  have h2b := h2 (k + 2)
  rw [Fintype.card_fin, multichoose_three, multichoose_three] at h
  refine (Nat.div_eq_of_eq_mul_right two_pos ?_).symm
  zify at h h2a h2b h3 ⊢
  linear_combination h2b - h3 - 3 * h2a - 2 * h

end Field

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
    fin_cases i <;> fin_cases j <;> first | rfl | assumption | (symm; assumption)
  · rw [polyCurl_apply, Pi.zero_apply, sub_eq_zero]
    exact h _ _

/-- The curl of a gradient vanishes. -/
@[simp] theorem polyCurl_polyGradient (p : MvPolynomial (Fin 3) R) :
    polyCurl (polyGradient p) = 0 :=
  polyCurl_eq_zero_iff.2 fun i j ↦ pderiv_comm j i p

/-- The divergence of a curl vanishes. -/
theorem polyDivergence_polyCurl (v : Fin 3 → MvPolynomial (Fin 3) R) :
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

/-- The curl maps the Nédélec space `N_k` into the divergence-free fields of the
Raviart–Thomas space `RT_k`. -/
theorem map_polyCurl_nedelec_le (k : ℕ) :
    (nedelec (Fin 3) R k).map polyCurl ≤
      raviartThomas (Fin 3) R k ⊓ LinearMap.ker polyDivergence := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨polyFieldsTotalDegreeLE_le_raviartThomas k (map_polyCurl_polyFieldsTotalDegreeLE k
    ⟨v, nedelec_le_polyFieldsTotalDegreeLE_succ k hv, rfl⟩), polyDivergence_polyCurl v⟩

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
  · have h' := eq_C_constantCoeff_of_forall_pderiv_eq_zero fun i ↦ congrFun h i
    rw [constantCoeff_eq] at h'
    exact h'
  · rw [h]
    exact ⟨by simp, funext fun i ↦ by simp⟩

end UniqueDiv

section Exact

variable {K : Type*} [Field K] [CharZero K]

/-- The gradients of the polynomials of total degree at most `k + 1` in three variables are the
curl-free fields of the Nédélec space `N_k` (Ern and Guermond, Lemma 15.10). -/
theorem map_polyGradient_restrictTotalDegree_eq (k : ℕ) :
    (restrictTotalDegree (Fin 3) K (k + 1)).map polyGradient =
      nedelec (Fin 3) K k ⊓ LinearMap.ker polyCurl := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨polyFieldsTotalDegreeLE_le_nedelec k
      (map_polyGradient_restrictTotalDegree k ⟨p, hp, rfl⟩), polyCurl_polyGradient p⟩
  rintro v ⟨hv, hcurl⟩
  obtain ⟨Q, hQ, hQv⟩ := exists_pderiv_eq v (fun i ↦ (mem_restrictTotalDegree _ _ _).2
    (mem_polyFieldsTotalDegreeLE.1 (nedelec_le_polyFieldsTotalDegreeLE_succ k hv) i))
    (polyCurl_eq_zero_iff.1 hcurl)
  obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.1 hv
  -- The component of `Q` of degree `k + 2` has gradient `q`, so it vanishes by Euler's identity.
  have hgrad : polyGradient (homogeneousComponent (k + 2) Q) = q := funext fun i ↦ by
    rw [polyGradient_apply, ← homogeneousComponent_pderiv, hQv,
      homogeneousComponent_add_of_mem_nedelecHomogeneous hp hq]
  have htop : homogeneousComponent (k + 2) Q = 0 := by
    have h := (homogeneousComponent_isHomogeneous (k + 2) Q).xDot_polyGradient
    rw [hgrad, (mem_nedelecHomogeneous.1 hq).2, ← Nat.cast_smul_eq_nsmul K] at h
    exact (smul_eq_zero.1 h.symm).resolve_left (Nat.cast_ne_zero.2 (k + 1).succ_ne_zero)
  refine ⟨Q, (mem_restrictTotalDegree _ _ _).2 ?_, funext hQv⟩
  rw [← sum_homogeneousComponent_of_totalDegree_le ((mem_restrictTotalDegree _ _ _).1 hQ),
    Finset.sum_range_succ, htop, add_zero]
  exact (mem_restrictTotalDegree _ _ _).1 (Submodule.sum_mem _ fun j hj ↦
    (mem_restrictTotalDegree _ _ _).2 ((homogeneousComponent_isHomogeneous j Q).totalDegree_le.trans
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))))

/-- The curl maps the Nédélec space `N_k` onto the divergence-free fields of the
Raviart–Thomas space `RT_k`, by a dimension count. -/
theorem map_polyCurl_nedelec (k : ℕ) :
    (nedelec (Fin 3) K k).map polyCurl =
      raviartThomas (Fin 3) K k ⊓ LinearMap.ker polyDivergence := by
  refine Submodule.eq_of_le_of_finrank_eq (map_polyCurl_nedelec_le k) ?_
  have : HasUniqueDiv K := .of_module_rat K
  have h1 := polyCurl.finrank_map_add_finrank_inf_ker (nedelec (Fin 3) K k)
  have h2 := polyGradient.finrank_map_add_finrank_inf_ker (restrictTotalDegree (Fin 3) K (k + 1))
  have h3 := polyDivergence.finrank_map_add_finrank_inf_ker (raviartThomas (Fin 3) K k)
  have h4 := finrank_nedelec_add (σ := Fin 3) (K := K) k
  rw [← map_polyGradient_restrictTotalDegree_eq] at h1
  rw [restrictTotalDegree_inf_ker_polyGradient, finrank_restrictTotalDegree,
    finrank_restrictTotalDegree] at h2
  rw [(map_polyDivergence_raviartThomas k).1, finrank_restrictTotalDegree,
    finrank_raviartThomas] at h3
  rw [Fintype.card_fin, multichoose_three, multichoose_three] at h4
  rw [Fintype.card_fin, zero_add, Nat.choose_self] at h2
  rw [Fintype.card_fin, show k + 3 - 1 = k + 2 from rfl, show 3 - 1 = 2 from rfl] at h3
  -- Pascal's rule, three times.
  have hp₁ : (k + 1 + 3).choose 3 = (k + 1 + 2).choose 2 + (k + 3).choose 3 :=
    Nat.choose_succ_succ' (k + 3) 2
  have hp₂ : (k + 2 + 2).choose 2 = (k + 3).choose 1 + (k + 1 + 2).choose 2 :=
    Nat.choose_succ_succ' (k + 3) 1
  have hp₃ : (k + 1 + 2).choose 2 = (k + 2).choose 1 + (k + 2).choose 2 :=
    Nat.choose_succ_succ' (k + 2) 1
  rw [Nat.choose_one_right] at hp₂ hp₃
  omega

/-- **Exactness of the polynomial de Rham complex** `P_{k+1} → N_k → RT_k → P_k → 0` in three
variables, under gradient, curl and divergence, over a field of characteristic zero; the kernel
of the gradient on `P_{k+1}` is the constants. -/
theorem polynomial_deRham_exact (k : ℕ) :
    (restrictTotalDegree (Fin 3) K (k + 1)).map polyGradient =
        nedelec (Fin 3) K k ⊓ LinearMap.ker polyCurl ∧
      (nedelec (Fin 3) K k).map polyCurl =
        raviartThomas (Fin 3) K k ⊓ LinearMap.ker polyDivergence ∧
      (raviartThomas (Fin 3) K k).map polyDivergence = restrictTotalDegree (Fin 3) K k ∧
      restrictTotalDegree (Fin 3) K (k + 1) ⊓ LinearMap.ker polyGradient =
        restrictTotalDegree (Fin 3) K 0 := by
  have : HasUniqueDiv K := .of_module_rat K
  exact ⟨map_polyGradient_restrictTotalDegree_eq k, map_polyCurl_nedelec k,
    (map_polyDivergence_raviartThomas k).1, restrictTotalDegree_inf_ker_polyGradient k⟩

end Exact

end TauCeti
