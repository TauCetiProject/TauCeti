/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Adams.Basic
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.HallInner
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.Omega
import TauCeti.Algebra.BigOperators.NatAntidiagonal
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.MultiplicativeBasis
import TauCeti.RingTheory.MvPolynomial.Symmetric.Stable.PowerSum

/-!
# The Verschiebung operators on the symmetric functions

Over a commutative ring `R`, the complete homogeneous symmetric functions `h₁, h₂, …` are free
polynomial generators of the ring `Λ_R` of symmetric functions, so for every `n` there is a unique
algebra endomorphism `V_n` of `Λ_R`, the **Verschiebung operator**, with `V_n(h_m) = h_(m / n)` when
`n` divides `m` and `V_n(h_m) = 0` otherwise.

For `n ≠ 0` it is the adjoint of the Adams operation `ψ_n` of
`TauCeti.SymmetricFunction.adams` for the Hall inner product: `⟨V_n f, g⟩ = ⟨f, ψ_n g⟩`. Pairing
with a product `∏ᵢ h_(aᵢ)` reads off the coefficient of `x^a` in any finite alphabet, and the
coefficient of `x^a` in `g(x₀ⁿ, x₁ⁿ, …)` is the coefficient of `x^(a / n)` in `g` when `n` divides
every `aᵢ`, and `0` otherwise. Since the Hall inner product is nondegenerate, `V_n` is the only
linear map with this property.

On the power sums, `V_n(p_(n m)) = n p_m` and `V_n(p_m) = 0` when `n` does not divide `m`. Newton's
identities `m h_m = ∑_{j = 1}^{m} h_(m - j) p_j` determine `p_m` from the `h_i` and the `p_j` with
`j < m`, without division, and `V_n` carries the identity for `h_m` to `n` times the identity for
`h_(m / n)` when `n ∣ m`; so these values hold over every commutative ring.

The definition makes sense for `n = 0` too, with `V_0(h_m) = 0` for every `m ≠ 0`; the statements
about the Adams operations and the power sums `p_(n m)` assume `n ≠ 0`, as the Adams operations
do.

## Main definitions

* `TauCeti.SymmetricFunction.verschiebung R n`: the Verschiebung operator `V_n`, an algebra
  endomorphism of `Λ_R`.

## Main results

* `TauCeti.SymmetricFunction.verschiebung_of_stableHsymm`: `V_n(h_m)` is `h_(m / n)` when `n`
  divides `m` and `0` otherwise; in `simp` normal form,
  `TauCeti.SymmetricFunction.verschiebung_of_stableHsymm_mul` and
  `TauCeti.SymmetricFunction.verschiebung_of_stableHsymm_of_not_dvd`.
* `TauCeti.SymmetricFunction.isAdjointPair_verschiebung_adams`: `V_n` is adjoint to `ψ_n` for the
  Hall inner product.
* `TauCeti.SymmetricFunction.eq_verschiebung_of_isAdjointPair`: `V_n` is the only linear map
  adjoint to `ψ_n`.
* `TauCeti.SymmetricFunction.verschiebung_of_stablePsum_mul`,
  `TauCeti.SymmetricFunction.verschiebung_of_stablePsum_of_not_dvd`: `V_n(p_(n m)) = n p_m`, and
  `V_n(p_m) = 0` when `n` does not divide `m`.
* `TauCeti.SymmetricFunction.verschiebung_one`,
  `TauCeti.SymmetricFunction.verschiebung_verschiebung`: `V_1 = id` and `V_n ∘ V_m = V_(nm)`.
* `TauCeti.SymmetricFunction.map_verschiebung`: `V_n` commutes with changing the coefficients.

## References

* D. Grinberg and V. Reiner, *Hopf algebras in combinatorics*, arXiv:1409.8356, Exercises 2.9.9
  and 2.9.10: the Verschiebung endomorphisms `V_n` of `Λ`, adjoint to the Frobenius endomorphisms
  `f ↦ f(x₀ⁿ, x₁ⁿ, …)`.
-/

public section

namespace TauCeti

open _root_.MvPolynomial DirectSum Finset

namespace SymmetricFunction

variable (R : Type*) [CommRing R] (n : ℕ)

/-- **The Verschiebung operator `V_n`** on the symmetric functions: the algebra endomorphism of
`Λ_R` sending the complete homogeneous symmetric function `h_m` to `h_(m / n)` when `n` divides `m`
and to `0` otherwise (`TauCeti.SymmetricFunction.verschiebung_of_stableHsymm`). For `n ≠ 0` it is
the adjoint of the Adams operation `ψ_n` for the Hall inner product
(`TauCeti.SymmetricFunction.isAdjointPair_verschiebung_adams`). -/
noncomputable def verschiebung : SymmetricFunction R →ₐ[R] SymmetricFunction R :=
  (aeval fun r => if n ∣ r + 1 then of _ ((r + 1) / n) (stableHsymm R ((r + 1) / n)) else 0).comp
    (hsymmAlgEquiv R).symm.toAlgHom

/-- **`V_n(h_m)` is `h_(m / n)` when `n` divides `m`, and `0` otherwise.** The `simp` normal forms
are `TauCeti.SymmetricFunction.verschiebung_of_stableHsymm_mul` and
`TauCeti.SymmetricFunction.verschiebung_of_stableHsymm_of_not_dvd`. -/
theorem verschiebung_of_stableHsymm (m : ℕ) :
    verschiebung R n (of _ m (stableHsymm R m)) =
      if n ∣ m then of _ (m / n) (stableHsymm R (m / n)) else 0 := by
  cases m with
  | zero => rw [Nat.zero_div, ite_eq_left (dvd_zero n), of_stableHsymm_zero, map_one]
  | succ r => simp [verschiebung, hsymmAlgEquiv_symm_of_stableHsymm]

/-- **`V_n(h_(n m)) = h_m`** for `n ≠ 0`. -/
@[simp]
theorem verschiebung_of_stableHsymm_mul [NeZero n] (m : ℕ) :
    verschiebung R n (of _ (n * m) (stableHsymm R (n * m))) = of _ m (stableHsymm R m) := by
  rw [verschiebung_of_stableHsymm, ite_eq_left (dvd_mul_right n m),
    Nat.mul_div_cancel_left m (NeZero.pos n)]

/-- **`V_n(h_m) = 0` when `n` does not divide `m`.** -/
@[simp]
theorem verschiebung_of_stableHsymm_of_not_dvd {m : ℕ} (h : ¬n ∣ m) :
    verschiebung R n (of _ m (stableHsymm R m)) = 0 := by
  rw [verschiebung_of_stableHsymm, ite_eq_right h]

/-- **`V_1` is the identity.** -/
@[simp]
theorem verschiebung_one : verschiebung R 1 = AlgHom.id R (SymmetricFunction R) :=
  algHom_ext_of_stableHsymm fun r => by
    rw [verschiebung_of_stableHsymm, ite_eq_left (one_dvd _), Nat.div_one, AlgHom.id_apply]

/-- **`V_n ∘ V_m = V_(nm)`**, as algebra homomorphisms. -/
@[simp]
theorem verschiebung_comp_verschiebung (m : ℕ) :
    (verschiebung R n).comp (verschiebung R m) = verschiebung R (n * m) := by
  refine algHom_ext_of_stableHsymm fun r => ?_
  by_cases hm : m ∣ r + 1
  · rw [AlgHom.comp_apply, verschiebung_of_stableHsymm, ite_eq_left hm,
      verschiebung_of_stableHsymm, verschiebung_of_stableHsymm, Nat.div_div_eq_div_mul,
      mul_comm m n]
    exact if_congr (by rw [Nat.dvd_div_iff_mul_dvd hm, mul_comm]) rfl rfl
  · have hnm : ¬n * m ∣ r + 1 := fun h => hm ((dvd_mul_left m n).trans h)
    simp [hm, hnm]

/-- **`V_n ∘ V_m = V_(nm)`.** -/
@[simp]
theorem verschiebung_verschiebung (m : ℕ) (x : SymmetricFunction R) :
    verschiebung R n (verschiebung R m x) = verschiebung R (n * m) x :=
  DFunLike.congr_fun (verschiebung_comp_verschiebung R n m) x

/-- **The Verschiebung operator commutes with changing the coefficients.** -/
@[simp]
theorem map_verschiebung {S : Type*} [CommRing S] (f : R →+* S) (x : SymmetricFunction R) :
    map f (verschiebung R n x) = verschiebung S n (map f x) := by
  simp only [verschiebung, AlgHom.comp_apply]
  rw [SymmetricFunction.map_aeval]
  simp only [AlgEquiv.coe_toAlgHom, hsymmAlgEquiv_symm_map, apply_ite, map_zero, map_of,
    stableSymmetricMap_stableHsymm]

/-! ### The power sums -/

/-- The power sum `p_m` for `m ≠ 0`, and `0` for `m = 0`, so that Newton's identities can be summed
over a whole antidiagonal. -/
private noncomputable def psumOrZero (m : ℕ) : SymmetricFunction R :=
  if hm : m = 0 then 0 else of _ m (stablePsum R hm)

/-- Newton's identities `m h_m = ∑_{i + j = m} hᵢ pⱼ`, with `p₀ = 0`. -/
private theorem sum_antidiagonal_of_stableHsymm_mul_psumOrZero (m : ℕ) :
    ∑ a ∈ antidiagonal m, of _ a.1 (stableHsymm R a.1) * psumOrZero R a.2 =
      (m : SymmetricFunction R) * of _ m (stableHsymm R m) := by
  cases m with
  | zero => simp [psumOrZero]
  | succ k =>
    rw [Nat.sum_antidiagonal_succ', Nat.cast_add_one, mul_of_stableHsymm_eq_sum]
    simp [psumOrZero]

/-- `V_n` applied to Newton's identities for `h_m`, with `V_n(pⱼ)` replaced by its expected value:
the terms with `n ∤ i` vanish, and the others are `n` times Newton's identities for
`h_(m / n)`. -/
private theorem sum_antidiagonal_verschiebung_mul_ite (m : ℕ) :
    ∑ a ∈ antidiagonal m, verschiebung R n (of _ a.1 (stableHsymm R a.1)) *
        (if n ∣ a.2 then (n : SymmetricFunction R) * psumOrZero R (a.2 / n) else 0) =
      (m : SymmetricFunction R) * verschiebung R n (of _ m (stableHsymm R m)) := by
  by_cases hdvd : n ∣ m
  · obtain ⟨j, rfl⟩ := hdvd
    obtain rfl | hn := eq_or_ne n 0
    · simp
    have hpos := Nat.pos_of_ne_zero hn
    have hterm (b : ℕ × ℕ) : verschiebung R n (of _ (n * b.1) (stableHsymm R (n * b.1))) *
        (if n ∣ n * b.2 then (n : SymmetricFunction R) * psumOrZero R (n * b.2 / n) else 0) =
          (n : SymmetricFunction R) * (of _ b.1 (stableHsymm R b.1) * psumOrZero R b.2) := by
      rw [verschiebung_of_stableHsymm, ite_eq_left (dvd_mul_right n _),
        ite_eq_left (dvd_mul_right n _), Nat.mul_div_cancel_left _ hpos,
        Nat.mul_div_cancel_left _ hpos, mul_left_comm]
    rw [Nat.sum_antidiagonal_mul hn j fun a _ ha => by simp [ha], sum_congr rfl fun b _ => hterm b,
      ← mul_sum, sum_antidiagonal_of_stableHsymm_mul_psumOrZero, verschiebung_of_stableHsymm,
      ite_eq_left (dvd_mul_right n j), Nat.mul_div_cancel_left _ hpos, Nat.cast_mul, mul_assoc]
  · rw [verschiebung_of_stableHsymm_of_not_dvd R n hdvd, mul_zero]
    refine sum_eq_zero fun a ha => ?_
    rw [mem_antidiagonal] at ha
    by_cases h1 : n ∣ a.1
    · rw [ite_eq_right fun h2 => hdvd (ha ▸ dvd_add h1 h2), mul_zero]
    · rw [verschiebung_of_stableHsymm_of_not_dvd R n h1, zero_mul]

/-- `V_n(p_m) = n p_(m / n)` when `n ∣ m`, and `0` otherwise, with `p₀ = 0`. -/
private theorem verschiebung_psumOrZero (m : ℕ) :
    verschiebung R n (psumOrZero R m) =
      if n ∣ m then (n : SymmetricFunction R) * psumOrZero R (m / n) else 0 := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  -- Apply `V_n` to Newton's identities for `h_m` and compare with
  -- `sum_antidiagonal_verschiebung_mul_ite`: by induction, the two sums agree except in the term
  -- `V_n(h₀) V_n(p_m)`.
  have h := congrArg (verschiebung R n) (sum_antidiagonal_of_stableHsymm_mul_psumOrZero R m)
  simp only [map_sum, map_mul, map_natCast] at h
  rw [← sum_antidiagonal_verschiebung_mul_ite R n m, ← sub_eq_zero, ← sum_sub_distrib,
    sum_eq_single_of_mem (0, m) (mem_antidiagonal.2 (zero_add m)) fun a ha hne => ?_] at h
  · rwa [← mul_sub, of_stableHsymm_zero, map_one, one_mul, sub_eq_zero] at h
  · rw [mem_antidiagonal] at ha
    have h1 : a.1 ≠ 0 := fun h1 => hne (Prod.ext h1 (by omega))
    rw [ih a.2 (by omega), sub_self]

/-- **`V_n(p_(n m)) = n p_m`** for `m ≠ 0`. -/
@[simp]
theorem verschiebung_of_stablePsum_mul [NeZero n] {m : ℕ} (hm : m ≠ 0) :
    verschiebung R n (of _ (n * m) (stablePsum R (mul_ne_zero (NeZero.ne n) hm))) =
      (n : SymmetricFunction R) * of _ m (stablePsum R hm) := by
  have h := verschiebung_psumOrZero R n (n * m)
  rw [ite_eq_left (dvd_mul_right n m), Nat.mul_div_cancel_left m (NeZero.pos n)] at h
  simpa [psumOrZero, hm, NeZero.ne n] using h

/-- **`V_n(p_m) = 0` when `n` does not divide `m`.** -/
@[simp]
theorem verschiebung_of_stablePsum_of_not_dvd {m : ℕ} (hm : m ≠ 0) (h : ¬n ∣ m) :
    verschiebung R n (of _ m (stablePsum R hm)) = 0 := by
  simpa [psumOrZero, hm, h] using verschiebung_psumOrZero R n m

/-! ### Adjointness to the Adams operations -/

variable [NeZero n]

/-- Adjointness on a product `∏ᵢ h_(aᵢ)` over an exponent vector `a`: both sides are the
coefficient of `x^(a / n)` when `n` divides every `aᵢ`, and `0` otherwise. -/
private theorem hallInner_verschiebung_prod {d : ℕ} (a : Fin d →₀ ℕ) (y : SymmetricFunction R) :
    hallInner R (verschiebung R n (∏ i, of _ (a i) (stableHsymm R (a i)))) y =
      hallInner R (∏ i, of _ (a i) (stableHsymm R (a i))) (adams R n y) := by
  rw [hallInner_prod_of_stableHsymm, specialization_adams, map_prod]
  by_cases h : ∀ i, n ∣ a i
  · let b : Fin d →₀ ℕ := a.mapRange (· / n) (Nat.zero_div n)
    have hab : n • b = a := Finsupp.ext fun i => by simp [b, Nat.mul_div_cancel' (h i)]
    have hV (i : Fin d) : verschiebung R n (of _ (a i) (stableHsymm R (a i))) =
        of _ (b i) (stableHsymm R (b i)) := by
      rw [verschiebung_of_stableHsymm, ite_eq_left (h i), Finsupp.mapRange_apply]
    rw [prod_congr rfl fun i _ => hV i, hallInner_prod_of_stableHsymm, ← hab,
      coeff_expand_smul n (NeZero.ne n)]
  · obtain ⟨i, hi⟩ := not_forall.1 h
    rw [prod_eq_zero (mem_univ i) (by simp [hi]), map_zero, LinearMap.zero_apply,
      coeff_expand_of_not_dvd (h := hi)]

/-- **`V_n` is the adjoint of the Adams operation `ψ_n`** for the Hall inner product:
`⟨V_n f, g⟩ = ⟨f, ψ_n g⟩`. -/
theorem isAdjointPair_verschiebung_adams :
    (hallInner R).IsAdjointPair (hallInner R) (verschiebung R n) (adams R n) := by
  have h : hallInner R ∘ₗ (verschiebung R n).toLinearMap =
      (hallInner R).compl₂ (adams R n).toLinearMap := by
    refine (hsymmPartBasis R).ext fun μ => LinearMap.ext fun y => ?_
    obtain ⟨m, μ⟩ := μ
    have hd := degree_partWeight (σ := Fin m) μ (by simpa using μ.card_parts_le)
    rw [LinearMap.comp_apply, LinearMap.compl₂_apply, AlgHom.toLinearMap_apply,
      AlgHom.toLinearMap_apply, hsymmPartBasis_apply, ← weightPartition_partWeight μ hd,
      ← prod_of_stableHsymm R _ hd]
    exact hallInner_verschiebung_prod R n _ y
  have hpair := LinearMap.isAdjointPair_iff_comp_eq_compl₂.2 h
  rwa [AlgHom.coe_toLinearMap, AlgHom.coe_toLinearMap] at hpair

/-- **`V_n` is the only adjoint of `ψ_n`**: a linear endomorphism `f` of `Λ_R` with
`⟨f x, y⟩ = ⟨x, ψ_n y⟩` for all `x` and `y` is `V_n`. -/
theorem eq_verschiebung_of_isAdjointPair {f : SymmetricFunction R →ₗ[R] SymmetricFunction R}
    (hf : (hallInner R).IsAdjointPair (hallInner R) f (adams R n)) :
    f = (verschiebung R n).toLinearMap :=
  (hallInner R).isAdjointPair_unique_of_nondegenerate nondegenerate_hallInner
    (adams R n).toLinearMap f _ hf (isAdjointPair_verschiebung_adams R n)

end SymmetricFunction

end TauCeti
