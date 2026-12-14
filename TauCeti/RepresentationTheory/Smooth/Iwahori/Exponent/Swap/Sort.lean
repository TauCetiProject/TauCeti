/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
import TauCeti.RepresentationTheory.Iwahori.Basic
import TauCeti.RepresentationTheory.Smooth.Exponent.SwapSort
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Action
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Swap.Basic
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Swap.Kernel
import TauCeti.RepresentationTheory.Smooth.Iwahori.SwapAverage
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Sorting pro-`p` Iwahori exponents by adjacent swaps

Let `K` be a discretely valued field (`Valued K ℤᵐ⁰`) with valuation subring `𝒪`, uniformizer `ϖ`,
and finite residue field of cardinality `q`. Given a smooth representation `ρ` of `GL_m(K)` and a
pro-`p` Iwahori exponent `ℓ` for a modulus-normalized torus character `normalizedTorusChar δ θ`
which does not vanish on an `I₁`-fixed diagonal-weight vector `x` stabilized (up to scalars) by
unit-weight-preserving permutations, we sort the characters `θ` by adjacent swaps into an antitone
order with respect to any scoring function `f : m → α` separating equal values and `q`-multiples.
Over `ℂ` with `f i = ‖(θ i ϖ : ℂ)‖`, this yields `Antitone (fun i ↦ ‖(θ (σ i) ϖ : ℂ)‖)`.

## Main results

* `Representation.IsExponent.exists_antitone_normalizedTorusChar`: general sorting theorem for
  pro-`p` Iwahori exponents with respect to any score `f : m → α` separating `θ i ϖ = θ j ϖ` and
  `θ i ϖ = q * θ j ϖ`.
* `Representation.IsExponent.exists_antitone_normalizedTorusChar_norm`: specialization over `ℂ`
  sorting `‖(θ i ϖ : ℂ)‖` into non-increasing order.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*,
  arXiv:math/0309168, §1.
* Adapted and generalized from `New.IsExponent.exists_sorted` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix WithZero

namespace Representation

section SwapSort

variable {R K V W m α : Type*} [CommRing R] [Field K] [Valued K ℤᵐ⁰]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] [LinearOrder α]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}

/-- If unit diagonal matrices act on `x` by `τ`, `ξ'` extends `ξ` via `hξ`, and a pro-`p` Iwahori
exponent `ℓ` for `ξ` does not vanish at `ρ (permutationGL ρ'⁻¹) x`, then `ξ'` at
`Pi.mulSingle (ρ'⁻¹ a) ε`, for a unit `ε` (`Valued.v ε = 1`), equals `τ (Pi.mulSingle a ε)`. -/
private theorem IsExponent.apply_mulSingle_eq_of_map_apply_permutationGL_inv_ne_zero
    [NoZeroSMulDivisors R W]
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {x : V} {τ : (m → Kˣ) → R}
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (GeneralLinearGroup.diagonal t) x =
        τ t • x)
    {a : m} {ε : Kˣ} (hε : Valued.v (ε : K) = 1)
    {ρ' : Equiv.Perm m} (hne : ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) ≠ 0) :
    ξ' (Pi.mulSingle (ρ'⁻¹ a) ε) = τ (Pi.mulSingle a ε) := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hval (b : m) (k : m) : Valued.v ((Pi.mulSingle (M := fun _ : m ↦ Kˣ) b ε k : Kˣ) : K) = 1 :=
    by by_cases h : k = b <;> simp [h, hε]
  have hconj : GeneralLinearGroup.diagonal (Pi.mulSingle (ρ'⁻¹ a) ε) * TauCeti.permutationGL ρ'⁻¹ =
      TauCeti.permutationGL ρ'⁻¹ * GeneralLinearGroup.diagonal (Pi.mulSingle a ε) := by
    rw [TauCeti.diagGL_mul_permutationGL]
    congr 2; ext k
    simp only [Pi.mulSingle_apply, (Equiv.injective ρ'⁻¹).eq_iff]
  have h_lhs : ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle (ρ'⁻¹ a) ε))
      (ρ (TauCeti.permutationGL ρ'⁻¹) x)) =
      ξ' (Pi.mulSingle (ρ'⁻¹ a) ε) • ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) := by
    rw [hℓ.map_apply_diagGL_of_valuation_eq (fun k l ↦ (hval _ k).trans (hval _ l).symm),
      hξ _ (fun k l _ ↦ by
        dsimp only
        rw [heq.eq_one_iff_eq_one.mp (hval _ k), heq.eq_one_iff_eq_one.mp (hval _ l)])]
  have h_rhs : ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle (ρ'⁻¹ a) ε))
      (ρ (TauCeti.permutationGL ρ'⁻¹) x)) =
      τ (Pi.mulSingle a ε) • ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) := by
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp, hτ _ (hval a),
      map_smul, map_smul]
  have hsub : (ξ' (Pi.mulSingle (ρ'⁻¹ a) ε) - τ (Pi.mulSingle a ε)) •
      ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) = 0 := by
    rw [sub_smul, ← h_lhs, h_rhs, sub_self]
  exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero hsub).resolve_right hne)

/-- If `permutationGL (swap (σ i) (σ j))` does not scale `x` (under `hτ` and `hP`), then any
exponent `ℓ` nonzero at `ρ (permutationGL σ⁻¹) x` vanishes at
`ρ (permutationGL (σ * swap i j)⁻¹) x`. -/
private theorem IsExponent.map_apply_permutationGL_mul_swap_inv_eq_zero
    [NoZeroSMulDivisors R W]
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {x : V} {τ : (m → Kˣ) → R}
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (GeneralLinearGroup.diagonal t) x =
        τ t • x)
    (hP : ∀ σ : Equiv.Perm m,
      (∀ (a : m) (ε : Kˣ), Valued.v (ε : K) = 1 →
        τ (Pi.mulSingle a ε) = τ (Pi.mulSingle (σ a) ε)) →
      ∃ c : R, ρ (TauCeti.permutationGL σ) x = c • x)
    {σ : Equiv.Perm m} {i j : m}
    (hℓσ : ℓ (ρ (TauCeti.permutationGL σ⁻¹) x) ≠ 0)
    (hno : ¬ ∃ c : R, ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) :
    ℓ (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x) = 0 := by
  by_contra hly_ne
  refine hno (hP (Equiv.swap (σ i) (σ j)) fun a ε hε ↦ ?_)
  have h1 := hℓ.apply_mulSingle_eq_of_map_apply_permutationGL_inv_ne_zero
    (a := a) hξ hτ hε hℓσ
  have h2 := hℓ.apply_mulSingle_eq_of_map_apply_permutationGL_inv_ne_zero
    (a := Equiv.swap (σ i) (σ j) a) hξ hτ hε hly_ne
  have hinv : (σ * Equiv.swap i j)⁻¹ (Equiv.swap (σ i) (σ j) a) = σ⁻¹ a := by
    rw [Equiv.Perm.mul_swap_inv, Equiv.Perm.mul_apply, Equiv.swap_apply_self]
  rw [← h1, ← hinv]; exact h2

/-- Unit-diagonal action on `ρ (GeneralLinearGroup.diagonal (stepTorus ϖ j)) (eI y)` for
`y = ρ (permutationGL (σ * swap i j)⁻¹) x` when `permutationGL (swap (σ i) (σ j))` scales `x`. -/
private theorem IsExponent.map_apply_diagGL_mulSingle_neg_inv_mul_mulSingle_diagGL_stepTorus_of_smul
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {σ : Equiv.Perm m} {i j : m} (hcov : i ⋖ j)
    {c : R} (hc : ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x)
    {u : Kˣ} (hu : Valued.v (u : K) = 1) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    let y : V := ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x
    ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u))
        (ρ (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ j)) (eI y))) =
      ξ' (TauCeti.stepTorus ϖ j) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j)) y) := by
  intro eI y
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hw_mono := (Valued.v (R := K)).monotone_valuationSubring_valuation_stepTorus
    (TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le).le j
  let w_dom : 𝒪.valuation.dominantDiagSubmonoid m :=
    ⟨GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ j),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hw_mono⟩
  have hunit (a : m) : Valued.v (((Pi.mulSingle (M := fun _ : m ↦ Kˣ) i (-u⁻¹) *
      Pi.mulSingle (M := fun _ : m ↦ Kˣ) j u) a : Kˣ) : K) = 1 :=
    heq.eq_one_iff_eq_one.mpr
      (𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one i j
        (heq.eq_one_iff_eq_one.mp hu) a)
  have hu_mem : (u : K) ∈ 𝒪 := (Valuation.mem_valuationSubring_iff _ _).mpr hu.le
  have hu_inv_mem : ((u⁻¹ : Kˣ) : K) ∈ 𝒪 :=
    (Valuation.mem_valuationSubring_iff _ _).mpr (by simp [hu])
  have hℓd : ℓ (ρ (GeneralLinearGroup.diagonal (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)) y) =
      ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j)) y) := by
    have h1 : ρ (TauCeti.permutationGL (Equiv.swap i j)) y =
        ρ (TauCeti.permutationGL (Equiv.swap i j) * TauCeti.transvectionUnit hcov.ne (u : K))
          y := by
      rw [map_mul, mul_apply_eq_comp,
        transvectionUnit_apply_permutationGL_mul_swap_inv_eq ρ hx hc hcov.ne (r := (u : K))
          (.inr ⟨𝒪.valuation_le_one ⟨_, hu_mem⟩, σ.lt_or_mul_swap_lt hcov.ne⟩)]
    rw [h1, TauCeti.permutationGL_swap_mul_transvectionUnit (A := K) hcov.ne u]
    simp only [map_mul, mul_apply_eq_comp]
    rw [transvectionUnit_apply_permutationGL_mul_swap_inv_eq ρ hx hc hcov.ne'
        (r := ((u⁻¹ : Kˣ) : K)) (.inr ⟨𝒪.valuation_le_one ⟨_, hu_inv_mem⟩,
          Equiv.swap_comm j i ▸ σ.lt_or_mul_swap_lt hcov.ne'⟩),
      hℓ.map_apply_of_mem (TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hcov.ne
        (.inr ⟨𝒪.valuation_le_one ⟨_, hu_inv_mem⟩, hcov.lt⟩))]
  rw [hℓ.map_apply_diagGL_of_valuation_eq (fun a b ↦ (hunit a).trans (hunit b).symm),
    hℓ.apply w_dom y, smul_comm,
    ← hℓ.map_apply_diagGL_of_valuation_eq (fun a b ↦ (hunit a).trans (hunit b).symm),
    hℓd, hξ _ hw_mono]

/-- When `permutationGL (swap (σ i) (σ j))` scales `x`, the `I₁`-average drops out of the swapped
functional `S` at `y = ρ (permutationGL (σ * swap i j)⁻¹) x`. -/
private theorem IsExponent.map_apply_permutationGL_swap_smoothAverage_of_smul
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {σ : Equiv.Perm m} {i j : m} (hcov : i ⋖ j)
    {c : R} (hc : ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) :
    ((ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap i j))) ∘ₗ
        smoothAverage (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI)
        (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x) =
      ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j))
        (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x)) :=
  map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit ρ hI hcov ℓ
    (fun _ hg v ↦ hℓ.map_apply_of_mem hg v)
    (fun r ↦ transvectionUnit_apply_permutationGL_mul_swap_inv_eq ρ hx hc hcov.ne (r := (r : K))
      (.inr ⟨ValuationSubring.valuation_le_one _ r, σ.lt_or_mul_swap_lt hcov.ne⟩))

/-- Quadratic-relation identity at `y = ρ (permutationGL (σ * swap i j)⁻¹) x` when
`permutationGL (swap (σ i) (σ j))` scales `x`. -/
private theorem IsExponent.card_residueField_nsmul_apply_permutationGL_swap_stepTorus_of_smul
    [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
          ht⟩ = ξ' t)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {σ : Equiv.Perm m} {i j : m} (hcov : i ⋖ j)
    {c : R} (hc : ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    let y : V := ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x
    let S : V →ₗ[R] W := (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap i j))) ∘ₗ eI
    (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : R) •
        S (ρ (GeneralLinearGroup.diagonal (TauCeti.stepTorus ϖ j)) (eI y)) =
      ξ' (TauCeti.stepTorus ϖ j ∘ Equiv.swap i j) • S y +
        ((Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : R) - 1) •
          (ξ' (TauCeti.stepTorus ϖ j) • S y) := by
  intro eI y S
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hSy_eq := hℓ.map_apply_permutationGL_swap_smoothAverage_of_smul hx hcov hc
  have hquad := hℓ.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step hξ hϖ hcov
    (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI y)
    (ξ' (TauCeti.stepTorus ϖ j) • S y)
    (fun u hu ↦ by
      rw [hSy_eq]
      exact hℓ.map_apply_diagGL_mulSingle_neg_inv_mul_mulSingle_diagGL_stepTorus_of_smul
        hξ hϖ hx hcov hc hu)
  have hpos : 1 ≤ Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) :=
    Nat.succ_le_of_lt Nat.card_pos
  simpa only [S, LinearMap.comp_apply, uOperator_apply, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_sub hpos, Nat.cast_one, eI, I₁, 𝒪] using hquad

/-- **Sorting pro-`p` Iwahori exponents along adjacent swaps.** Given an `I₁`-fixed vector `x` on
which unit diagonal matrices act by `τ` and `τ`-preserving permutations act by scalars, and a
nonzero exponent `ℓ` at `x` for `normalizedTorusChar δ θ`, there exists a permutation `σ` with
`Antitone (f ∘ σ)` and an exponent `ℓ'` for `normalizedTorusChar δ (θ ∘ σ)` not vanishing at
`ρ (permutationGL σ⁻¹) x`, for any score `f : m → α` separating `θ i ϖ = θ j ϖ` and
`θ i ϖ = q * θ j ϖ`. -/
theorem IsExponent.exists_antitone_normalizedTorusChar
    [NoZeroSMulDivisors R W]
    [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
    (ξ : Equiv.Perm m →
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R))
    (hξ : ∀ (σ : Equiv.Perm m) (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ σ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff
          _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ σ) t)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (τ : (m → Kˣ) → R)
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (GeneralLinearGroup.diagonal t) x =
        τ t • x)
    (hP : ∀ σ : Equiv.Perm m,
      (∀ (a : m) (ε : Kˣ), Valued.v (ε : K) = 1 →
        τ (Pi.mulSingle a ε) = τ (Pi.mulSingle (σ a) ε)) →
      ∃ c : R, ρ (TauCeti.permutationGL σ) x = c • x)
    (f : m → α)
    (hf_ne : ∀ i j : m, f i < f j → (θ i ϖ : R) ≠ θ j ϖ)
    (hf_q : ∀ i j : m, f i < f j →
      (θ i ϖ : R) ≠
        (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : R) * θ j ϖ)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) (ξ 1) ℓ)
    (hℓx : ℓ x ≠ 0) :
    ∃ σ : Equiv.Perm m, Antitone (f ∘ σ) ∧
      ∃ ℓ' : V →ₗ[R] W,
        IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) (ξ σ) ℓ' ∧
          ℓ' (ρ (TauCeti.permutationGL σ⁻¹) x) ≠ 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  refine exists_antitone_isExponent_ne_zero f ξ (fun σ ↦ ρ (TauCeti.permutationGL σ⁻¹) x)
    ⟨1, ℓ, hℓ, by simpa using hℓx⟩ fun σ i j hcov hlt ℓ hℓ hℓσ ↦ ?_
  let w : m → Kˣ := TauCeti.stepTorus ϖ j
  have hw' := (Valued.v (R := K)).monotone_valuationSubring_valuation_stepTorus
    (TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le).le j
  have hsy : ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j))
      (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x)) ≠ 0 := by
    simpa [← mul_apply_eq_comp, ← map_mul, mul_assoc] using hℓσ
  refine ⟨⟨GeneralLinearGroup.diagonal w, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
      hw'⟩,
    (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap i j))) ∘ₗ smoothAverage (ρ.comp I₁.subtype) hI,
    fun t _ hv ↦ uOperator_comm_iwahori ρ hI _ t hv,
    fun t _ hz ↦ hℓ.map_apply_permutationGL_swap_smoothAverage_normalizedTorusChar
      δ (θ ∘ σ) (hξ σ) hϖ hcov hδ_one hδ_unif (ξ (σ * Equiv.swap i j))
      (fun s hs ↦ hξ (σ * Equiv.swap i j) s hs) t hz, ?_⟩
  rcases em (∃ c : R, ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) with
    ⟨c, hc⟩ | hP_case
  · have hSy_eq := hℓ.map_apply_permutationGL_swap_smoothAverage_of_smul hx hcov hc
    have hquad := hℓ.card_residueField_nsmul_apply_permutationGL_swap_stepTorus_of_smul
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ)))
      (hξ σ) hϖ hx hcov hc
    exact Or.inr ⟨(Nat.card (IsLocalRing.ResidueField 𝒪) : R),
      (TauCeti.normalizedTorusChar δ (θ ∘ σ) (w ∘ Equiv.swap i j) : R),
      by simpa only [MonoidHom.comp_apply, Units.coeHom_apply, hξ σ w hw', I₁, 𝒪] using hquad,
      fun h0 ↦ (eq_zero_or_eq_zero_of_smul_eq_zero h0).elim
        (fun hcoeff ↦ TauCeti.normalizedTorusChar_stepTorus_comp_swap_ne δ (θ ∘ σ) hcov ϖ
          (Nat.card (IsLocalRing.ResidueField 𝒪) : R) hδ_unif (hf_q (σ i) (σ j) hlt)
          (by simpa only [sub_eq_zero, hξ σ w hw'] using hcoeff))
        (fun hSy0 ↦ hsy (hSy_eq ▸ hSy0))⟩
  · have hly := hℓ.map_apply_permutationGL_mul_swap_inv_eq_zero
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ)))
      (hξ σ) hτ hP hℓσ hP_case
    exact Or.inl ⟨hly, fun h0 ↦ (eq_zero_or_eq_zero_of_smul_eq_zero h0).elim
      (fun hcoeff ↦ TauCeti.normalizedTorusChar_comp_swap_stepTorus_ne δ (θ ∘ σ) hcov ϖ
        (hf_ne (σ i) (σ j) hlt)
        (by simpa only [sub_eq_zero, hξ (σ * Equiv.swap i j) w hw', hξ σ w hw', w,
          Equiv.Perm.coe_mul, ← Function.comp_assoc] using hcoeff))
      (hℓ.map_apply_permutationGL_swap_smoothAverage_ne_zero hx hcov hly hsy)⟩

end SwapSort

/-- Over `ℂ`, given an `I₁`-fixed vector `x` (`hx`) on which unit diagonal matrices act by `τ`
(`hτ`) and `τ`-preserving permutations act by scalars (`hP`), a base character `δ` trivial on units
(`hδ_one`) with `q * δ ϖ = 1` (`hδ_unif`), and a nonzero pro-`p` Iwahori exponent `ℓ` at `x` for
`normalizedTorusChar δ θ`, there exists `σ : Equiv.Perm m` with `i ↦ ‖(θ (σ i) ϖ : ℂ)‖`
non-increasing and a pro-`p` Iwahori exponent `ℓ'` for `normalizedTorusChar δ (θ ∘ σ)` not
vanishing at `ρ (permutationGL σ⁻¹) x`. -/
theorem IsExponent.exists_antitone_normalizedTorusChar_norm
    {K V W m : Type*} [Field K] [Valued K ℤᵐ⁰]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] [NoZeroSMulDivisors ℂ W]
    [Fintype m] [LinearOrder m]
    [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    {ρ : Representation ℂ (GL m K) V} [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    {hI : TauCeti.HasUnitProOrder ℂ
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))}
    (δ : Kˣ →* ℂˣ) (θ : m → Kˣ →* ℂˣ)
    (ξ : Equiv.Perm m →
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* ℂ))
    (hξ : ∀ (σ : Equiv.Perm m) (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ σ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff
          _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ σ) t)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : ℂ) * (δ ϖ : ℂ) = 1)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (τ : (m → Kˣ) → ℂ)
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (GeneralLinearGroup.diagonal t) x =
        τ t • x)
    (hP : ∀ σ : Equiv.Perm m,
      (∀ (a : m) (ε : Kˣ), Valued.v (ε : K) = 1 →
        τ (Pi.mulSingle a ε) = τ (Pi.mulSingle (σ a) ε)) →
      ∃ c : ℂ, ρ (TauCeti.permutationGL σ) x = c • x)
    {ℓ : V →ₗ[ℂ] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) (ξ 1) ℓ)
    (hℓx : ℓ x ≠ 0) :
    ∃ σ : Equiv.Perm m, Antitone (fun i ↦ ‖(θ (σ i) ϖ : ℂ)‖) ∧
      ∃ ℓ' : V →ₗ[ℂ] W,
        IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))) hI
          ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) (ξ σ) ℓ' ∧
          ℓ' (ρ (TauCeti.permutationGL σ⁻¹) x) ≠ 0 := by
  refine hℓ.exists_antitone_normalizedTorusChar δ θ ξ hξ hϖ hδ_one hδ_unif hx τ hτ hP
    (fun i ↦ ‖(θ i ϖ : ℂ)‖) (fun i j hlt heq ↦ hlt.ne (congrArg (fun z : ℂ ↦ ‖z‖) heq))
    (fun i j hlt heq ↦ ?_) hℓx
  have hnorm : ‖(θ i ϖ : ℂ)‖ =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : ℝ) *
        ‖(θ j ϖ : ℂ)‖ := by
    rw [heq, norm_mul, Complex.norm_natCast]
  have hq : (1 : ℝ) ≤ Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) := by
    exact_mod_cast Nat.succ_le_of_lt
      (Nat.card_pos (α := IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring))
  exact hlt.not_ge (hnorm ▸ le_mul_of_one_le_left (norm_nonneg _) hq)

end Representation
