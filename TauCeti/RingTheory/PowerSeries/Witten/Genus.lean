/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPowerSeries.BaseChange
public import TauCeti.RingTheory.PowerSeries.Cartier
public import TauCeti.RingTheory.PowerSeries.MultiplicativeSequence
public import TauCeti.RingTheory.PowerSeries.Witten.Series

import TauCeti.RingTheory.PowerSeries.Basic

/-!
# The Witten genus in terms of Pontryagin classes

Let `Q(x, q)` be the characteristic series of the Witten genus (`TauCeti.wittenSeries`). It is even
in `x`, so `Q(x, q) = P(x², q)`, and for formal Pontryagin roots `xⱼ` the degree-`4k` part of
`∏ⱼ Q(xⱼ, q)` is a polynomial `W_k(p₁, …, pₙ)` in the Pontryagin classes `pᵢ = eᵢ(x₁², x₂², …)` with
coefficients in `ℚ⟦q⟧`. This is the `k`-th polynomial of the multiplicative sequence of `P`
(`PowerSeries.multiplicativeSequence`). The first two are

* `W₁ = G₂ p₁`,
* `W₂ = (G₂² / 2 + G₄ / 12) p₁² - (G₄ / 6) p₂`.

The Witten genus of a closed oriented manifold `M` of dimension `4k` is the value of
`W_k(p₁(M), …, pₙ(M))` on the fundamental class, coefficient by coefficient in `q`. This file
defines that power series for arbitrary elements `p : Fin n → S` of a commutative `ℚ`-algebra and an
arbitrary `ℚ`-linear functional `μ` on `S`, with values in any `ℚ`-module. For a manifold, `S` is
the even rational cohomology and `μ` is the evaluation on the fundamental class. Since `W_k` is
homogeneous, the grading of `S` does not have to be mentioned.

## Main definitions

* `LinearMap.wittenGenus μ p k`: the value of `μ` on `W_k(p₁, …, pₙ)`, where `p j` stands for
  `p_{j+1}`.

## Main results

* `LinearMap.constantCoeff_wittenGenus`: at `q = 0` the Witten genus is the Â-genus.
* `LinearMap.coeff_wittenGenus_esymm_sq`: the description by formal roots.
* `LinearMap.wittenGenus_eq_sum`: the expansion into the numbers `μ (∏ⱼ pⱼ ^ dⱼ)`, with coefficients
  in `ℚ⟦q⟧`.
* `LinearMap.wittenGenus_zero`, `LinearMap.wittenGenus_add`, `LinearMap.wittenGenus_smul`: the
  Witten genus is linear in `μ`.
* `LinearMap.mapLinearMap_wittenGenus`, `LinearMap.map_wittenGenus`,
  `LinearMap.wittenGenus_comp_algHom`: the Witten genus is natural in the target of `μ` and in the
  algebra of the classes.
* `LinearMap.wittenGenus_snoc_zero`: the Witten genus does not depend on the number of classes.
* `LinearMap.wittenGenus_one_right`, `LinearMap.wittenGenus_two_right`: the formulas for `W₁`
  and `W₂`.

## References

* E. Witten, *The index of the Dirac operator in loop space*, in *Elliptic Curves and Modular
  Forms in Algebraic Topology*, Lecture Notes in Math. 1326, Springer (1988), 161–181.
* F. Hirzebruch, *Topological Methods in Algebraic Geometry*, Springer (1966), §1.
-/

public section

open PowerSeries TauCeti

namespace LinearMap

variable {S E : Type*} [CommRing S] [Algebra ℚ S] {n : ℕ}

section Module

variable [AddCommMonoid E] [Module ℚ E]

/-- The **Witten genus** in degree `4k`, as a characteristic number: the value of the linear
functional `μ`, coefficient by coefficient in `q`, on the `k`-th Witten polynomial
`W_k(p₁, …, pₙ)`, where `p j` stands for the Pontryagin class `p_{j+1}`. For a closed oriented
manifold `M` of dimension `4k`, take the Pontryagin classes of `M` and the evaluation on its
fundamental class. -/
noncomputable def wittenGenus (μ : S →ₗ[ℚ] E) (p : Fin n → S) (k : ℕ) : E⟦X⟧ :=
  MvPowerSeries.mapLinearMap Unit μ (MvPolynomial.eval (fun j ↦ C (p j))
    ((cartier S⟦X⟧ 2 0 (wittenSeries S)).multiplicativeSequence n k))

variable (μ : S →ₗ[ℚ] E) (p : Fin n → S) (k : ℕ)

/-- The Witten genus is the coefficientwise image under `μ` of the value of the `k`-th Witten
polynomial at the constants `p j`. -/
theorem wittenGenus_def :
    μ.wittenGenus p k = MvPowerSeries.mapLinearMap Unit μ (MvPolynomial.eval (fun j ↦ C (p j))
      ((cartier S⟦X⟧ 2 0 (wittenSeries S)).multiplicativeSequence n k)) :=
  (rfl)

/-- Adjoining a zero Pontryagin class does not change the Witten genus. -/
@[simp]
theorem wittenGenus_snoc_zero :
    wittenGenus μ (Fin.snoc p 0 : Fin (n + 1) → S) k = wittenGenus μ p k := by
  have h := aeval_snoc_zero_multiplicativeSequence (S := S⟦X⟧)
    (Q := cartier S⟦X⟧ 2 0 (wittenSeries S)) n k fun j ↦ C (p j)
  rw [constantCoeff_cartier_wittenSeries, map_one, one_mul] at h
  have hp : (fun j ↦ C ((Fin.snoc p 0 : Fin (n + 1) → S) j) : Fin (n + 1) → S⟦X⟧) =
      Fin.snoc (fun j ↦ C (p j)) 0 := by
    simpa only [Function.comp_def, map_zero] using Fin.comp_snoc (C (R := S)) p 0
  rw [wittenGenus_def, wittenGenus_def, hp, ← MvPolynomial.coe_aeval_eq_eval,
    ← MvPolynomial.coe_aeval_eq_eval]
  exact congrArg (MvPowerSeries.mapLinearMap Unit μ) h

end Module

section Semiring

variable [Semiring E] [Module ℚ E] (μ : S →ₗ[ℚ] E) (p : Fin n → S) (k : ℕ)

/-- The coefficients of the Witten genus. -/
theorem coeff_wittenGenus (m : ℕ) :
    coeff m (wittenGenus μ p k) = μ (coeff m (MvPolynomial.eval (fun j ↦ C (p j))
      ((cartier S⟦X⟧ 2 0 (wittenSeries S)).multiplicativeSequence n k))) := by
  rw [wittenGenus_def, PowerSeries.coeff_mapLinearMap]

/-- **At `q = 0` the Witten genus is the Â-genus**: the constant term is the value of `μ` on the
`k`-th Â polynomial. -/
@[simp]
theorem constantCoeff_wittenGenus :
    constantCoeff (wittenGenus μ p k) =
      μ (MvPolynomial.eval p ((cartier S 2 0 (aHatSeries S)).multiplicativeSequence n k)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_wittenGenus, coeff_zero_eq_constantCoeff_apply,
    MvPolynomial.map_eval, map_multiplicativeSequence, map_cartier, map_constantCoeff_wittenSeries]
  simp [Function.comp_def]

/-- In degree zero the Witten genus is `μ 1`, since `W₀ = 1`. -/
@[simp]
theorem wittenGenus_zero_right : wittenGenus μ p 0 = C (μ 1) := by
  ext m
  rw [coeff_wittenGenus]
  rcases eq_or_ne m 0 with rfl | hm <;> simp [coeff_one, coeff_C, *]

/-- **The Witten genus in terms of roots**: if the `pᵢ` are the elementary symmetric functions of
the squares of `n` elements `xⱼ`, then the Witten genus in degree `4k` is the value of `μ` on the
coefficient of `t²ᵏ` in `∏ⱼ Q(xⱼ t, q)`. -/
theorem coeff_wittenGenus_esymm_sq (s : Multiset S) (hs : s.card = n) (m : ℕ) :
    coeff m (wittenGenus μ (fun j : Fin n ↦ (s.map (· ^ 2)).esymm (j + 1)) k) =
      μ (coeff m (coeff (2 * k) (s.map fun x ↦ rescale (C x) (wittenSeries S)).prod)) := by
  have h := aeval_multiset_esymm_sq_multiplicativeSequence (R := S⟦X⟧) (S := S⟦X⟧)
    (cartier S⟦X⟧ 2 0 (wittenSeries S)) n k (s.map C) (by simpa using hs)
  have hp : (fun j : Fin n ↦ ((s.map (C (R := S))).map (· ^ 2)).esymm (j + 1)) =
      fun j : Fin n ↦ C ((s.map (· ^ 2)).esymm (j + 1)) := by
    ext1 j
    simp only [← Multiset.esymm_map, Multiset.map_map, Function.comp_def, map_pow]
  rw [hp, expand_cartier_wittenSeries, Algebra.algebraMap_self, PowerSeries.map_id,
    Multiset.map_map] at h
  rw [coeff_wittenGenus, ← MvPolynomial.coe_aeval_eq_eval]
  exact congrArg (fun x ↦ μ (coeff m x)) h

end Semiring

/-- **The Witten genus in terms of Pontryagin numbers**: it is the combination of the numbers
`μ (∏ⱼ pⱼ ^ dⱼ)` whose coefficients are those of the `k`-th Witten polynomial over `ℚ`. -/
theorem wittenGenus_eq_sum [Semiring E] [Algebra ℚ E] (μ : S →ₗ[ℚ] E) (p : Fin n → S) (k : ℕ) :
    wittenGenus μ p k =
      ∑ d ∈ ((cartier ℚ⟦X⟧ 2 0 (wittenSeries ℚ)).multiplicativeSequence n k).support,
        C (μ (∏ j, p j ^ d j)) * map (algebraMap ℚ E)
          (((cartier ℚ⟦X⟧ 2 0 (wittenSeries ℚ)).multiplicativeSequence n k).coeff d) := by
  ext m
  rw [coeff_wittenGenus, ← (algebraMap ℚ S).map_wittenSeries, ← map_cartier,
    ← map_multiplicativeSequence, MvPolynomial.eval_map, MvPolynomial.eval₂_eq', map_sum, map_sum,
    map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [← map_pow, ← map_prod]
  rw [mul_comm, map_coeff_C_mul_map_algebraMap]

/-- **The first Witten polynomial** is `W₁ = G₂ p₁`. -/
theorem wittenGenus_one_right [Semiring E] [Algebra ℚ E] (μ : S →ₗ[ℚ] E)
    (p : Fin (n + 1) → S) : μ.wittenGenus p 1 = C (μ (p 0)) * eisensteinGSeries E 2 := by
  ext m
  rw [coeff_wittenGenus, multiplicativeSequence_one_right n (constantCoeff_cartier_wittenSeries S),
    map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, coeff_one_cartier_wittenSeries, mul_comm,
    ← (algebraMap ℚ S).map_eisensteinGSeries, map_coeff_C_mul_map_algebraMap,
    RingHom.map_eisensteinGSeries]

/-- **The second Witten polynomial** is `W₂ = (G₂² / 2 + G₄ / 12) p₁² - (G₄ / 6) p₂`. At `q = 0` it
is `Â₂ = (7p₁² - 4p₂) / 5760`. -/
theorem wittenGenus_two_right [Ring E] [Algebra ℚ E] (μ : S →ₗ[ℚ] E) (p : Fin (n + 2) → S) :
    μ.wittenGenus p 2 =
      C (μ (p 0 ^ 2)) *
          ((1 / 2 : ℚ) • eisensteinGSeries E 2 ^ 2 + (1 / 12 : ℚ) • eisensteinGSeries E 4) -
        C (μ (p 1)) * ((1 / 6 : ℚ) • eisensteinGSeries E 4) := by
  have hP := constantCoeff_cartier_wittenSeries S
  have h₁ := coeff_one_cartier_wittenSeries S
  have h₂ : coeff 2 (cartier S⟦X⟧ 2 0 (wittenSeries S)) =
      (1 / 2 : ℚ) • eisensteinGSeries S 2 ^ 2 + (1 / 12 : ℚ) • eisensteinGSeries S 4 := by
    have h := coeff_two_logOf hP
    rw [coeff_logOf_cartier_wittenSeries S two_ne_zero, h₁, eq_sub_iff_add_eq] at h
    rw [← h, add_comm]
    norm_num [Nat.factorial]
  have h₃ : eisensteinGSeries S 2 ^ 2 - 2 * coeff 2 (cartier S⟦X⟧ 2 0 (wittenSeries S)) =
      -((1 / 6 : ℚ) • eisensteinGSeries S 4) := by
    rw [h₂, two_mul]
    module
  ext m
  have hG₂ (x : S) : μ (coeff m (eisensteinGSeries S 2 ^ 2 * C x)) =
      coeff m (C (μ x) * eisensteinGSeries E 2 ^ 2) := by
    rw [mul_comm, ← (algebraMap ℚ S).map_eisensteinGSeries,
      ← (algebraMap ℚ E).map_eisensteinGSeries, ← _root_.map_pow, ← _root_.map_pow,
      map_coeff_C_mul_map_algebraMap]
  have hG₄ (x : S) : μ (coeff m (eisensteinGSeries S 4 * C x)) =
      coeff m (C (μ x) * eisensteinGSeries E 4) := by
    rw [mul_comm, ← (algebraMap ℚ S).map_eisensteinGSeries,
      ← (algebraMap ℚ E).map_eisensteinGSeries, map_coeff_C_mul_map_algebraMap]
  rw [coeff_wittenGenus, multiplicativeSequence_two_right n hP, h₁, h₃, h₂]
  simp only [map_add, map_mul, map_pow, MvPolynomial.eval_C, MvPolynomial.eval_X]
  simp only [← map_pow C, neg_mul, ← sub_eq_add_neg, add_mul, mul_add, smul_mul_assoc,
    mul_smul_comm, map_add, map_sub, map_neg, coeff_smul, map_smul, hG₂, hG₄]

/-! ### Linearity and naturality -/

section Module

variable [AddCommMonoid E] [Module ℚ E] (μ : S →ₗ[ℚ] E) (p : Fin n → S) (k : ℕ)

/-- The Witten genus of the zero functional vanishes. -/
@[simp]
theorem wittenGenus_zero : wittenGenus (0 : S →ₗ[ℚ] E) p k = 0 := by
  simp [wittenGenus_def]

/-- The Witten genus is additive in the functional. For manifolds this is additivity in the
fundamental class. -/
@[simp]
theorem wittenGenus_add (ν : S →ₗ[ℚ] E) :
    wittenGenus (μ + ν) p k = wittenGenus μ p k + wittenGenus ν p k := by
  simp [wittenGenus_def]

/-- The Witten genus is compatible with scalar multiplication of the functional. -/
@[simp]
theorem wittenGenus_smul {R : Type*} [Semiring R] [Module R E] [SMulCommClass ℚ R E] (c : R) :
    wittenGenus (c • μ) p k = c • wittenGenus μ p k := by
  rw [wittenGenus_def, wittenGenus_def, MvPowerSeries.mapLinearMap_smul]

/-- **Naturality of the Witten genus**: for a homomorphism `f : S → S'` of `ℚ`-algebras, the Witten
genus of the classes `f (p j)` with respect to `μ` is that of the classes `p j` with respect to
`μ ∘ f`. For a map of manifolds, `f` is the pullback in cohomology and `μ ∘ f` is the evaluation on
the image of the fundamental class. -/
@[simp]
theorem wittenGenus_comp_algHom {S' : Type*} [CommRing S'] [Algebra ℚ S'] (f : S →ₐ[ℚ] S')
    (μ : S' →ₗ[ℚ] E) : wittenGenus μ (f ∘ p) k = wittenGenus (μ ∘ₗ f.toLinearMap) p k := by
  have hf (F : S⟦X⟧) : MvPowerSeries.mapLinearMap Unit f.toLinearMap F = map (f : S →+* S') F := by
    ext m
    rw [PowerSeries.coeff_mapLinearMap, PowerSeries.coeff_map, AlgHom.toLinearMap_apply,
      RingHom.coe_coe]
  rw [wittenGenus_def, wittenGenus_def, MvPowerSeries.mapLinearMap_comp, LinearMap.comp_apply, hf,
    MvPolynomial.map_eval, map_multiplicativeSequence, map_cartier, RingHom.map_wittenSeries]
  simp [Function.comp_def]

/-- **Naturality in the target**: applying a `ℚ`-linear map `g` to every coefficient of the Witten
genus with respect to `μ` gives the Witten genus with respect to `g ∘ μ`. -/
@[simp]
theorem mapLinearMap_wittenGenus {F : Type*} [AddCommMonoid F] [Module ℚ F] (g : E →ₗ[ℚ] F) :
    MvPowerSeries.mapLinearMap Unit g (wittenGenus μ p k) = wittenGenus (g ∘ₗ μ) p k := by
  rw [wittenGenus_def, wittenGenus_def, MvPowerSeries.mapLinearMap_comp, LinearMap.comp_apply]

end Module

/-- The Witten genus is compatible with change of coefficients in the target of `μ`. -/
@[simp]
theorem map_wittenGenus [Semiring E] [Algebra ℚ E] {F : Type*} [Semiring F] [Algebra ℚ F]
    (μ : S →ₗ[ℚ] E) (p : Fin n → S) (k : ℕ) (f : E →ₐ[ℚ] F) :
    map (f : E →+* F) (wittenGenus μ p k) = wittenGenus (f.toLinearMap ∘ₗ μ) p k := by
  ext m
  simp [coeff_wittenGenus]

end LinearMap
