/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Normalizer
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.RepresentationTheory.Smooth.Iwahori.ExponentAction

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation

/-!
# Transvection invariance and diagonal weights on permutation translates

Let `K` be a field with valuation subring `A` (or a valued field with valuation subring `𝒪`), `m`
a finite linear order, and `I₁ ⊆ GL_m(K)` the image of `TauCeti.iwahoriOne m A`. For an `R`-linear
representation `ρ` of `GL_m(K)` on `V`, this file proves transvection invariance and diagonal-weight
compatibility on permutation translates `ρ (permutationGL σ⁻¹) x` and diagonal-translated averages
`ρ (diagGL t) (e_C z)` used when exchanging adjacent roots of pro-`p` Iwahori exponents:

* `Representation.apply_transvectionUnit_permutationGL_inv_eq`: for `x ∈ V^{I₁}` and `σ i < σ j`,
  every integral transvection `x_{ij}(a)` (`a ∈ A`) fixes `ρ (permutationGL σ⁻¹) x`.
* `Representation.apply_transvectionUnit_permutationGL_mul_swap_inv_eq`: if in addition
  `permutationGL (swap (σ i) (σ j))` scales `x`, then `ρ (permutationGL (σ * swap i j)⁻¹) x` is
  fixed by `x_{ab}(d)` (`d ∈ A`) whenever `σ a < σ b` or `(σ * swap i j) a < (σ * swap i j) b`.
* `Representation.apply_transvectionUnit_diagGL_smoothAverage_eq`: over any commutative ring `K`
  and compact subgroup `C ≤ GL_m(K)` of invertible pro-order, `x_{ij}(c)` fixes
  `ρ (diagGL t) (e_C z)` whenever `x_{ij}((t i)⁻¹ * c * t j) ∈ C`.
* `Representation.IsExponent.smul_map_permutationGL_inv_eq`,
  `Representation.IsExponent.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero`, and
  `Representation.IsExponent.apply_unitDiag_mulSingle_eq_or_map_permutationGL_inv_eq_zero`:
  for an exponent `ℓ` at `I₁` with character `ξ` and a vector `x` on which `𝒪.unitDiag d` acts by
  `τ d`, either the characters match after permutation by `σ` or `ℓ (ρ (permutationGL σ⁻¹) x) = 0`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
  `src/Lib/LocalGL/Iwahori/QuadraticRelation.lean` (`New.transvectionGL_apply_permGL_inv`) and
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` (`New.transvectionGL_apply_diagGL_compactMean`,
  `New.IsExponent.apply_mulSingle_eq_or_apply_permGL_inv_eq_zero`,
  `New.transvectionGL_apply_permGL_swap_inv_eq`), generalized to arbitrary commutative coefficient
  rings `R`, finite linear orders `m`, and valuation subrings / compact subgroups.
-/

public section

open Matrix TauCeti

namespace Representation

section TransvectionInvariance

variable {R K V : Type*} [CommRing R] [Field K] {A : ValuationSubring K}
  {m : Type*} [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]
  {ρ : Representation R (GL m K) V}

/-- If `x ∈ V^{I₁}` and `σ i < σ j`, then every integral transvection `x_{ij}(a)` (`a ∈ A`) fixes
`ρ (permutationGL σ⁻¹) x`. -/
theorem apply_transvectionUnit_permutationGL_inv_eq {x : V}
    (hx : x ∈ invariants (ρ.comp ((iwahoriOne m A).map
      (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {i j : m} (hij : i ≠ j) {σ : Equiv.Perm m} (hσ : σ i < σ j) (a : A) :
    ρ (transvectionUnit hij (a : K)) (ρ (permutationGL σ⁻¹) x) = ρ (permutationGL σ⁻¹) x := by
  have hconj : transvectionUnit hij (a : K) * permutationGL σ⁻¹ =
      permutationGL σ⁻¹ * transvectionUnit (σ.injective.ne hij) (a : K) := by
    have h := permutationGL_inv_mul_transvectionUnit_mul_permutationGL (A := K) σ⁻¹ hij a
    rw [← map_inv, inv_inv, mul_assoc, map_inv] at h
    rw [map_inv]
    exact eq_inv_mul_iff_mul_eq.mpr h
  have hmem : transvectionUnit (σ.injective.ne hij) (a : K) ∈
      (iwahoriOne m A).map (GeneralLinearGroup.map (algebraMap A K)) :=
    transvectionUnit_mem_map_iwahoriOne (A := A) (σ.injective.ne hij)
      (Or.inr ⟨(A.valuation_le_one_iff (a : K)).mpr a.property, hσ⟩)
  rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp]
  exact congrArg _ (hx ⟨_, hmem⟩)

/-- If `x ∈ V^{I₁}` and `permutationGL (swap (σ i) (σ j))` scales `x` by `c`, then
`ρ (permutationGL (σ * swap i j)⁻¹) x` is fixed by `x_{ab}(d)` (`d ∈ A`) whenever `σ a < σ b` or
`(σ * swap i j) a < (σ * swap i j) b`. -/
theorem apply_transvectionUnit_permutationGL_mul_swap_inv_eq {x : V}
    (hx : x ∈ invariants (ρ.comp ((iwahoriOne m A).map
      (GeneralLinearGroup.map (algebraMap A K))).subtype))
    {i j a b : m} (hab : a ≠ b) {σ : Equiv.Perm m} {c : R}
    (hc : ρ (permutationGL (Equiv.swap (σ i) (σ j))) x = c • x)
    (hσ : σ a < σ b ∨ (σ * Equiv.swap i j) a < (σ * Equiv.swap i j) b) (d : A) :
    ρ (transvectionUnit hab (d : K)) (ρ (permutationGL (σ * Equiv.swap i j)⁻¹) x) =
      ρ (permutationGL (σ * Equiv.swap i j)⁻¹) x := by
  rcases hσ with h₁ | h₂
  · have hperm : (σ * Equiv.swap i j)⁻¹ = σ⁻¹ * Equiv.swap (σ i) (σ j) := by
      rw [Equiv.mul_swap_eq_swap_mul, _root_.mul_inv_rev, Equiv.swap_inv]
    rw [hperm, map_mul, map_mul, mul_apply_eq_comp, hc, map_smul, map_smul,
      apply_transvectionUnit_permutationGL_inv_eq hx hab h₁ d]
  · exact apply_transvectionUnit_permutationGL_inv_eq hx hab h₂ d

end TransvectionInvariance

section SmoothAverage

variable {R K V : Type*} [CommRing R] [CommRing K] {m : Type*} [Fintype m] [DecidableEq m]
  [TopologicalSpace (GL m K)] [SeparatelyContinuousMul (GL m K)]
  [AddCommGroup V] [Module R V] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  {C : Subgroup (GL m K)} [CompactSpace C] {hC : HasUnitProOrder R C}

/-- A transvection `x_{ij}(c)` whose `diagGL t`-conjugate `x_{ij}((t i)⁻¹ * c * t j)` lies in a
compact subgroup `C ≤ GL_m(K)` of invertible pro-order is absorbed by the `C`-average `e_C`. -/
theorem apply_transvectionUnit_diagGL_smoothAverage_eq {i j : m} (hij : i ≠ j) {t : m → Kˣ} {c : K}
    (hc : transvectionUnit hij (((t i)⁻¹ : Kˣ) * c * (t j : K)) ∈ C) (z : V) :
    ρ (transvectionUnit hij c) (ρ (diagGL t) (smoothAverage (ρ.comp C.subtype) hC z)) =
      ρ (diagGL t) (smoothAverage (ρ.comp C.subtype) hC z) := by
  have hcomm : transvectionUnit hij c * diagGL t =
      diagGL t * transvectionUnit hij (((t i)⁻¹ : Kˣ) * c * (t j : K)) := by
    have h := diagGL_mul_transvectionUnit_mul_inv hij t (((t i)⁻¹ : Kˣ) * c * (t j : K))
    have hparam : (t i : K) * (((t i)⁻¹ : Kˣ) * c * (t j : K)) * ((t j)⁻¹ : Kˣ) = c := by
      calc (t i : K) * (((t i)⁻¹ : Kˣ) * c * (t j : K)) * ((t j)⁻¹ : Kˣ)
          = ((t i : K) * ((t i)⁻¹ : Kˣ)) * c * ((t j : K) * ((t j)⁻¹ : Kˣ)) := by ring
        _ = c := by simp
    rw [hparam, mul_inv_eq_iff_eq_mul] at h
    exact h.symm
  rw [← mul_apply_eq_comp, ← map_mul, hcomm, map_mul, mul_apply_eq_comp]
  exact congrArg _ (apply_smoothAverage_apply (ρ.comp C.subtype) hC ⟨_, hc⟩ z)

end SmoothAverage

section DiagonalWeight

variable {R K Γ₀ V W : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  {m : Type*} [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : HasUnitProOrder R ((iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R} {ℓ : V →ₗ[R] W}
  {x : V} {τ : (m → (Valued.v (R := K)).valuationSubringˣ) → R}

/-- Moving `𝒪.unitDiag d` past `permutationGL σ⁻¹` relates the action of an exponent `ℓ` at `I₁`
with the diagonal-unit character `τ` on `x`. -/
theorem IsExponent.smul_map_permutationGL_inv_eq (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    (hτ : ∀ d, ρ ((Valued.v (R := K)).valuationSubring.unitDiag d : GL m K) x = τ d • x)
    (d : m → (Valued.v (R := K)).valuationSubringˣ) (σ : Equiv.Perm m) :
    ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) =
      τ (d ∘ ⇑σ⁻¹) • ℓ (ρ (permutationGL σ⁻¹) x) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hcomm : (𝒪.unitDiag d : GL m K) * permutationGL σ⁻¹ =
      permutationGL σ⁻¹ * (𝒪.unitDiag (d ∘ ⇑σ⁻¹) : GL m K) := by
    simpa [ValuationSubring.unitDiag_coe] using
      diagGL_mul_permutationGL (k := K) σ⁻¹ (fun i ↦ Units.map (algebraMap 𝒪 K) (d i))
  have hleft : ℓ (ρ ((𝒪.unitDiag d : GL m K) * permutationGL σ⁻¹) x) =
      ξ (𝒪.unitDiag d) • ℓ (ρ (permutationGL σ⁻¹) x) := by
    rw [map_mul, mul_apply_eq_comp]
    exact hℓ.map_apply_of_mem_map_iwahori ⟨diagGL d, diagGL_mem_upperTriangularCongruenceSubgroup d,
      by rw [map_diagGL, ValuationSubring.unitDiag_coe]⟩ (fun _ ↦ by simp) _
  rw [← hleft, hcomm, map_mul, mul_apply_eq_comp, hτ (d ∘ ⇑σ⁻¹), map_smul, map_smul]

/-- Under `[NoZeroSMulDivisors R W]`, either `ξ (𝒪.unitDiag d) = τ (d ∘ ⇑σ⁻¹)` or
`ℓ (ρ (permutationGL σ⁻¹) x) = 0`. -/
theorem IsExponent.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero [NoZeroSMulDivisors R W]
    (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    (hτ : ∀ d, ρ ((Valued.v (R := K)).valuationSubring.unitDiag d : GL m K) x = τ d • x)
    (d : m → (Valued.v (R := K)).valuationSubringˣ) (σ : Equiv.Perm m) :
    ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) = τ (d ∘ ⇑σ⁻¹) ∨
      ℓ (ρ (permutationGL σ⁻¹) x) = 0 := by
  have hsub : (ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) - τ (d ∘ ⇑σ⁻¹)) •
      ℓ (ρ (permutationGL σ⁻¹) x) = 0 := by
    rw [sub_smul, sub_eq_zero]; exact hℓ.smul_map_permutationGL_inv_eq hτ d σ
  simpa [sub_eq_zero] using eq_zero_or_eq_zero_of_smul_eq_zero hsub

/-- Single-coordinate specialization of
`Representation.IsExponent.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero`. -/
theorem IsExponent.apply_unitDiag_mulSingle_eq_or_map_permutationGL_inv_eq_zero
    [NoZeroSMulDivisors R W] (hℓ : ρ.IsExponent _ hI _ ξ ℓ)
    (hτ : ∀ d, ρ ((Valued.v (R := K)).valuationSubring.unitDiag d : GL m K) x = τ d • x)
    (b : m) (ε : (Valued.v (R := K)).valuationSubringˣ) (σ : Equiv.Perm m) :
    ξ ((Valued.v (R := K)).valuationSubring.unitDiag (Pi.mulSingle b ε)) =
        τ (Pi.mulSingle (σ b) ε) ∨ ℓ (ρ (permutationGL σ⁻¹) x) = 0 := by
  simpa [Pi.mulSingle_comp_equiv] using
    hℓ.apply_unitDiag_eq_or_map_permutationGL_inv_eq_zero hτ (Pi.mulSingle b ε) σ

end DiagonalWeight

end Representation
