/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.RaviartThomas
import Mathlib.Algebra.Algebra.Rat
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import TauCeti.Data.Nat.Choose.Basic
import TauCeti.LinearAlgebra.Dimension.RankNullity
import TauCeti.LinearAlgebra.Pi
import TauCeti.RingTheory.MvPolynomial.Finrank
import TauCeti.RingTheory.MvPolynomial.Homogeneous.PDeriv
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
divergence `TauCeti.polyDivergence` (defined in
`TauCeti.RingTheory.MvPolynomial.PolynomialVectorFields`) form the polynomial de Rham complex
`P_{k+1} → N_k → RT_k → P_k → 0`, with `RT_k = TauCeti.raviartThomas (Fin 3) K k` the
Raviart–Thomas space. Over a field of characteristic zero it is exact, and the kernel of the
gradient on `P_{k+1}` is the constants.

## Main definitions

* `TauCeti.nedelecHomogeneous`, `TauCeti.nedelec`: the spaces `S_n` and `N_k`.

## Main results

* `TauCeti.mem_nedelec_iff`: the fields of `N_k` are the sums `p + q` with `p ∈ P_k^d` and
  `q ∈ S_{k+1}`.
* `TauCeti.finrank_nedelec_add`: with `d` variables over a field,
  `dim N_k + dim H_{k+2} = dim P_k^d + d dim H_{k+1}`, with `H_n` the homogeneous polynomials of
  degree `n`.
* `TauCeti.two_mul_finrank_nedelec`: in three variables, `2 dim N_k = (k + 1) (k + 3) (k + 4)`.
* `TauCeti.finrank_nedelec`: in three variables, `dim N_k = (k + 1) (k + 3) (k + 4) / 2`
  (Ern and Guermond, Lemma 15.7, p. 176).
* `TauCeti.map_polyGradient_restrictTotalDegree_eq`: the gradients of `P_{k+1}` are the
  curl-free fields of `N_k` (Ern and Guermond, Lemma 15.10, p. 177), over every commutative
  `ℚ`-algebra.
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

/-- The homogeneous Nédélec summand is the intersection of the homogeneous fields with the
kernel of the product with the coordinate field. -/
theorem nedelecHomogeneous_def (n : ℕ) :
    nedelecHomogeneous σ R n =
      Submodule.pi Set.univ (fun _ ↦ homogeneousSubmodule σ R n) ⊓ LinearMap.ker xDot :=
  (rfl)

/-- A field lies in `S_n` if and only if its components are homogeneous of degree `n` and its
product with the coordinate field vanishes. -/
@[simp] theorem mem_nedelecHomogeneous {n : ℕ} {v : σ → MvPolynomial σ R} :
    v ∈ nedelecHomogeneous σ R n ↔ (∀ i, (v i).IsHomogeneous n) ∧ xDot v = 0 := by
  simp [nedelecHomogeneous, Submodule.mem_pi]

/-- The Nédélec space `N_k` is the sum of `P_k^d` and `S_{k+1}`. -/
theorem nedelec_def (k : ℕ) :
    nedelec σ R k = polyFieldsTotalDegreeLE σ R k ⊔ nedelecHomogeneous σ R (k + 1) :=
  (rfl)

/-- A field lies in the Nédélec space `N_k` if and only if it is a sum `p + q` with `p ∈ P_k^d`
and `q ∈ S_{k+1}`. -/
theorem mem_nedelec_iff {k : ℕ} {v : σ → MvPolynomial σ R} :
    v ∈ nedelec σ R k ↔
      ∃ p ∈ polyFieldsTotalDegreeLE σ R k, ∃ q ∈ nedelecHomogeneous σ R (k + 1), p + q = v :=
  Submodule.mem_sup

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
  have h1 : (p i).totalDegree < k + 1 := Nat.lt_succ_of_le (mem_polyFieldsTotalDegreeLE.1 hp i)
  have h2 : q i ∈ homogeneousSubmodule σ R (k + 1) :=
    (mem_homogeneousSubmodule _ _).2 ((mem_nedelecHomogeneous.1 hq).1 i)
  simp [homogeneousComponent_eq_zero _ _ h1, homogeneousComponent_of_mem h2]

end Space

section NoetherianRing

variable {σ R : Type*} [Fintype σ] [CommRing R] [IsNoetherianRing R]

/-- With finitely many variables over a Noetherian ring, `S_n` is a finite module. -/
instance (n : ℕ) : Module.Finite R (nedelecHomogeneous σ R n) :=
  Module.Finite.of_injective (Submodule.inclusion
    (nedelecHomogeneous_le_polyFieldsTotalDegreeLE n)) (Submodule.inclusion_injective _)

/-- With finitely many variables over a Noetherian ring, the Nédélec space is a finite module. -/
instance (k : ℕ) : Module.Finite R (nedelec σ R k) :=
  Module.Finite.of_injective (Submodule.inclusion
    (nedelec_le_polyFieldsTotalDegreeLE_succ k)) (Submodule.inclusion_injective _)

end NoetherianRing

section Field

variable {σ K : Type*} [Fintype σ] [Field K]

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
  rw [nedelecHomogeneous_def, ← h, add_comm]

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

/-- Twice the dimension of the Nédélec space in three variables:
`2 dim N_k = (k + 1) (k + 3) (k + 4)`. -/
theorem two_mul_finrank_nedelec (k : ℕ) :
    2 * Module.finrank K (nedelec (Fin 3) K k) = (k + 1) * (k + 3) * (k + 4) := by
  have h := finrank_nedelec_add (σ := Fin 3) (K := K) k
  have h3 := Nat.six_mul_choose_three k
  have h2a := Nat.two_mul_choose_two (k + 1 + 2)
  have h2b := Nat.two_mul_choose_two (k + 2 + 2)
  simp only [Nat.add_succ_sub_one] at h2a h2b
  rw [Fintype.card_fin, Nat.multichoose_three, Nat.multichoose_three] at h
  zify at h h2a h2b h3 ⊢
  linear_combination 2 * h + h3 + 3 * h2a - h2b

/-- **Dimension of the Nédélec space in three variables** (Ern and Guermond, Lemma 15.7):
`dim N_k = (k + 1) (k + 3) (k + 4) / 2`. -/
theorem finrank_nedelec (k : ℕ) :
    Module.finrank K (nedelec (Fin 3) K k) = (k + 1) * (k + 3) * (k + 4) / 2 := by
  rw [← two_mul_finrank_nedelec (K := K), Nat.mul_div_cancel_left _ two_pos]

end Field

section Curl

variable {R : Type*} [CommRing R]

/-- The curl maps the Nédélec space `N_k` into the divergence-free fields of the
Raviart–Thomas space `RT_k`. -/
theorem map_polyCurl_nedelec_le (k : ℕ) :
    (nedelec (Fin 3) R k).map polyCurl ≤
      raviartThomas (Fin 3) R k ⊓ LinearMap.ker polyDivergence := by
  rintro _ ⟨v, hv, rfl⟩
  exact ⟨polyFieldsTotalDegreeLE_le_raviartThomas k (map_polyCurl_polyFieldsTotalDegreeLE k
    ⟨v, nedelec_le_polyFieldsTotalDegreeLE_succ k hv, rfl⟩), polyDivergence_polyCurl v⟩

end Curl

section RatAlgebra

variable {R : Type*} [CommRing R] [Algebra ℚ R]

/-- The gradients of the polynomials of total degree at most `k + 1` in three variables are the
curl-free fields of the Nédélec space `N_k`, over a commutative `ℚ`-algebra (Ern and Guermond,
Lemma 15.10). -/
theorem map_polyGradient_restrictTotalDegree_eq (k : ℕ) :
    (restrictTotalDegree (Fin 3) R (k + 1)).map polyGradient =
      nedelec (Fin 3) R k ⊓ LinearMap.ker polyCurl := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    exact ⟨polyFieldsTotalDegreeLE_le_nedelec k
      (map_polyGradient_restrictTotalDegree k ⟨p, hp, rfl⟩), polyCurl_polyGradient p⟩
  rintro v ⟨hv, hcurl⟩
  obtain ⟨Q, hQ, hQv⟩ := exists_pderiv_eq v (fun i ↦ (mem_restrictTotalDegree _ _ _).2
    (mem_polyFieldsTotalDegreeLE.1 (nedelec_le_polyFieldsTotalDegreeLE_succ k hv) i))
    (polyCurl_eq_zero_iff.1 hcurl)
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_nedelec_iff.1 hv
  -- The component of `Q` of degree `k + 2` has gradient `q`, so it vanishes by Euler's identity.
  have hgrad : polyGradient (homogeneousComponent (k + 2) Q) = q := funext fun i ↦ by
    rw [polyGradient_apply, ← homogeneousComponent_pderiv, hQv,
      homogeneousComponent_add_of_mem_nedelecHomogeneous hp hq]
  have htop : homogeneousComponent (k + 2) Q = 0 := by
    have h := (homogeneousComponent_isHomogeneous (k + 2) Q).xDot_polyGradient
    rw [hgrad, (mem_nedelecHomogeneous.1 hq).2] at h
    -- A `ℚ`-module has no additive torsion, so `(k + 2) • Q_{k+2} = 0` forces `Q_{k+2} = 0`.
    have : HasUniqueDiv (MvPolynomial (Fin 3) R) := .of_module_rat _
    exact (nsmul_eq_zero_iff_right (by omega)).1 h.symm
  refine ⟨Q, (mem_restrictTotalDegree _ _ _).2 ?_,
    funext fun i ↦ (polyGradient_apply Q i).trans (hQv i)⟩
  exact totalDegree_le_of_homogeneousComponent_eq_zero
    ((mem_restrictTotalDegree _ _ _).1 hQ) htop

end RatAlgebra

section Exact

variable {K : Type*} [Field K] [CharZero K]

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
  have h4 := two_mul_finrank_nedelec (K := K) k
  rw [← map_polyGradient_restrictTotalDegree_eq] at h1
  rw [restrictTotalDegree_inf_ker_polyGradient, finrank_restrictTotalDegree,
    finrank_restrictTotalDegree] at h2
  rw [(map_polyDivergence_raviartThomas k).1, finrank_restrictTotalDegree,
    finrank_raviartThomas] at h3
  simp only [Fintype.card_fin, zero_add, Nat.choose_self,
    Nat.add_succ_sub_one, Nat.reduceSub] at h2 h3
  -- The alternating sum dim P_{k+1} - dim N_k + dim RT_k - dim P_k is 1.
  -- Clear the binomial denominators to check this as a polynomial identity.
  have hc := Nat.six_mul_choose_three k
  have hcSucc := Nat.six_mul_choose_three (k + 1)
  have hq := Nat.two_mul_choose_two (k + 2)
  simp only [Nat.add_succ_sub_one] at hq
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  zify at h1 h2 h3 h4 hc hcSucc hq ⊢
  linear_combination 6 * (h1 - h2 - h3) + 3 * h4 - hcSucc - 2 * hc - 3 * hq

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
