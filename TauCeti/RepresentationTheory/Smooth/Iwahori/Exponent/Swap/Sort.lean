/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Step
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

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

* `TauCeti.normalizedTorusChar_comp_swap_stepTorus`: evaluating
  `normalizedTorusChar δ (θ ∘ swap i j)` at `stepTorus ϖ j` (`i ⋖ j`) multiplies
  `normalizedTorusChar δ θ (stepTorus ϖ j)` by `θ j ϖ / θ i ϖ`.
* `TauCeti.normalizedTorusChar_comp_swap_stepTorus_ne` and
  `TauCeti.normalizedTorusChar_stepTorus_comp_swap_ne`: algebraic non-equality criteria for
  `normalizedTorusChar δ θ` at `stepTorus ϖ j` under `i ⋖ j`.
* `Representation.transvectionUnit_apply_permutationGL_mul_swap_inv_eq`: integral transvections
  whose root is inverted by neither `σ` nor `σ * swap i j` fix
  `ρ (permutationGL (σ * swap i j)⁻¹) x` when `permutationGL (swap (σ i) (σ j))` scales `x`.
* `Representation.IsExponent.normalizedTorusChar_mulSingle_eq_of_permutationGL_inv_ne_zero` and
  `Representation.IsExponent.map_apply_permutationGL_mul_swap_inv_eq_zero`: unit-diagonal weight
  compatibility and vanishing of `ℓ` at `ρ (permutationGL (σ * swap i j)⁻¹) x`.
* `Representation.IsExponent.map_apply_diagGL_neg_inv_mul_stepTorus_of_smul` and
  `Representation.IsExponent.card_residueField_nsmul_permutationGL_swap_stepTorus_of_smul`: the
  quadratic-relation identity on `eI (ρ (permutationGL (σ * swap i j)⁻¹) x)` when
  `permutationGL (swap (σ i) (σ j))` scales `x`.
* `Representation.IsExponent.map_apply_permutationGL_swap_uOperator_normalizedTorusChar`:
  `U`-operator eigenvalue property of the swapped functional on `ker ℓ` for `normalizedTorusChar`.
* `Representation.IsExponent.exists_antitone_normalizedTorusChar`: general sorting theorem for
  pro-`p` Iwahori exponents with respect to any score `f : m → α` separating `θ i ϖ = θ j ϖ` and
  `θ i ϖ = q * θ j ϖ`.
* `Representation.IsExponent.exists_antitone_normalizedTorusChar_norm`: specialization over `ℂ`
  sorting `‖(θ i ϖ : ℂ)‖` into non-increasing order.

## References

* J. Bernstein and A. Zelevinsky, *Induced representations of reductive `𝔭`-adic groups I*,
  Ann. Sci. ÉNS **10** (1977), 441–472.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted and generalized from `New.IsExponent.exists_sorted` in
  `src/Lib/LocalGL/Iwahori/SortedExponents.lean` of `grh-lean`
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix WithZero

namespace TauCeti

/-- Evaluating `normalizedTorusChar δ (θ ∘ Equiv.swap i j)` at `stepTorus ϖ j` for a covering pair
`i ⋖ j` multiplies `normalizedTorusChar δ θ (stepTorus ϖ j)` by `θ j ϖ / θ i ϖ` (written
fraction-free). -/
theorem normalizedTorusChar_comp_swap_stepTorus {m G A : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommGroup A] (δ : G →* A) (θ : m → G →* A) {i j : m} (hcov : i ⋖ j) (ϖ : G) :
    normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) * θ i ϖ =
      normalizedTorusChar δ θ (stepTorus ϖ j) * θ j ϖ := by
  have hw_swap : stepTorus ϖ j ∘ Equiv.swap i j =
      stepTorus ϖ j * Pi.mulSingle j ϖ * Pi.mulSingle i ϖ⁻¹ := by
    ext a
    simp only [Function.comp_apply, Pi.mul_apply, stepTorus_apply, Pi.mulSingle_apply]
    by_cases hai : a = i
    · subst hai; simp [hcov.lt, hcov.ne]
    · by_cases haj : a = j
      · subst haj; simp [hcov.lt, hcov.ne']
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj]; simp [hai, haj]
  have hcard : (Finset.univ.filter (i < ·)).card = (Finset.univ.filter (j < ·)).card + 1 := by
    have hf : Finset.univ.filter (i < ·) = insert j (Finset.univ.filter (j < ·)) := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
      exact ⟨fun h ↦ (hcov.ge_of_gt h).eq_or_lt.imp Eq.symm id,
        fun h ↦ h.elim (· ▸ hcov.lt) (hcov.lt.trans ·)⟩
    rw [hf, Finset.card_insert_of_notMem (by simp)]
  have h2 : normalizedTorusChar δ θ (stepTorus ϖ j ∘ Equiv.swap i j) * (θ i ϖ * δ ϖ) =
      normalizedTorusChar δ θ (stepTorus ϖ j) * θ j ϖ := by
    have hcancel (a b c d e : A) :
        a * (b * c) * (d⁻¹ * (c⁻¹ * e⁻¹)) * (d * e) = a * b := by
      calc a * (b * c) * (d⁻¹ * (c⁻¹ * e⁻¹)) * (d * e)
          = (a * b) * (c * c⁻¹) * (d⁻¹ * d) * (e⁻¹ * e) := by ac_rfl
        _ = a * b := by simp
    rw [hw_swap, map_mul, map_mul, normalizedTorusChar_mulSingle, normalizedTorusChar_mulSingle,
      map_inv, map_inv, hcard, pow_succ, inv_pow]
    exact hcancel _ _ _ _ _
  have hwi : stepTorus ϖ j i = ϖ := by simp [hcov.lt]
  have hwj : stepTorus ϖ j j = 1 := by simp
  rw [normalizedTorusChar_comp_swap δ θ hcov, hwi, hwj, map_one, div_one, mul_right_comm, ← h2]
  simp [mul_assoc, mul_comm]

/-- If `(θ i ϖ : R) ≠ θ j ϖ` for a covering pair `i ⋖ j`, then the swapped normalized torus
character differs from the original one at `stepTorus ϖ j`. -/
theorem normalizedTorusChar_comp_swap_stepTorus_ne {m G R : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m} (hcov : i ⋖ j) (ϖ : G)
    (hne : (θ i ϖ : R) ≠ θ j ϖ) :
    (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) ≠
      normalizedTorusChar δ θ (stepTorus ϖ j) := by
  intro heq
  have hmul : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) * (θ i ϖ : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (θ j ϖ : R) := by
    exact_mod_cast congrArg Units.val (normalizedTorusChar_comp_swap_stepTorus δ θ hcov ϖ)
  rw [heq] at hmul
  have h0 : (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * ((θ i ϖ : R) - θ j ϖ) = 0 := by
    linear_combination hmul
  exact hne (sub_eq_zero.mp
    ((normalizedTorusChar δ θ (stepTorus ϖ j)).isUnit.mul_right_eq_zero.mp h0))

/-- If `q * (δ ϖ : R) = 1` and `(θ i ϖ : R) ≠ q * θ j ϖ` for a covering pair `i ⋖ j`, then
`normalizedTorusChar δ θ` takes distinct values at `stepTorus ϖ j ∘ swap i j` and
`stepTorus ϖ j`. -/
theorem normalizedTorusChar_stepTorus_comp_swap_ne {m G R : Type*} [Fintype m] [LinearOrder m]
    [CommGroup G] [CommRing R] (δ : G →* Rˣ) (θ : m → G →* Rˣ) {i j : m} (hcov : i ⋖ j)
    (ϖ : G) (q : R) (hδ : q * (δ ϖ : R) = 1) (hne : (θ i ϖ : R) ≠ q * θ j ϖ) :
    (normalizedTorusChar δ θ (stepTorus ϖ j ∘ Equiv.swap i j) : R) ≠
      normalizedTorusChar δ θ (stepTorus ϖ j) := by
  intro heq
  have h1 : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (δ ϖ : R) := by
    have h := congrArg Units.val (normalizedTorusChar_comp_swap δ θ hcov (stepTorus ϖ j))
    have hwi : stepTorus ϖ j i = ϖ := by simp [hcov.lt]
    have hwj : stepTorus ϖ j j = 1 := by simp
    simpa only [hwi, hwj, map_one, div_one, Units.val_mul, heq] using h
  have hmul : (normalizedTorusChar δ (θ ∘ Equiv.swap i j) (stepTorus ϖ j) : R) * (θ i ϖ : R) =
      (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (θ j ϖ : R) := by
    exact_mod_cast congrArg Units.val (normalizedTorusChar_comp_swap_stepTorus δ θ hcov ϖ)
  have h2 : (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * ((θ i ϖ : R) - q * θ j ϖ) = 0 := by
    have h3 := congrArg (q * ·) hmul
    rw [h1] at h3
    linear_combination h3 - (normalizedTorusChar δ θ (stepTorus ϖ j) : R) * (θ i ϖ : R) * hδ
  exact hne (sub_eq_zero.mp
    ((normalizedTorusChar δ θ (stepTorus ϖ j)).isUnit.mul_right_eq_zero.mp h2))

end TauCeti

namespace Representation

/-- If `x` is `I₁`-fixed and `permutationGL (swap (σ i) (σ j))` scales `x`, then
`y = ρ (permutationGL (σ * swap i j)⁻¹) x` is fixed by every integral transvection
`transvectionUnit hab r` whose root is inverted by neither `σ` nor `σ * swap i j`. -/
theorem transvectionUnit_apply_permutationGL_mul_swap_inv_eq
    {R K V m : Type*} [CommRing R] [Field K] [Valued K ℤᵐ⁰]
    [AddCommGroup V] [Module R V] [Fintype m] [LinearOrder m]
    {ρ : Representation R (GL m K) V}
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    {σ : Equiv.Perm m} {i j : m} {c : R}
    (hc : ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x)
    {a b : m} (hab : a ≠ b) (r : (Valued.v (R := K)).valuationSubring)
    (hlt : σ a < σ b ∨ (σ * Equiv.swap i j) a < (σ * Equiv.swap i j) b) :
    ρ (TauCeti.transvectionUnit hab (r : K))
      (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x) =
      ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  rcases hlt with hσlt | hπlt
  · have hcomm_p : TauCeti.permutationGL (k := K) (σ * Equiv.swap i j)⁻¹ =
        TauCeti.permutationGL σ⁻¹ * TauCeti.permutationGL (Equiv.swap (σ i) (σ j)) := by
      rw [← map_mul]; congr 1
      ext k
      simp only [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul, Function.comp_apply]
      by_cases hki : k = σ i
      · subst hki; simp
      · by_cases hkj : k = σ j
        · subst hkj; simp
        · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, Equiv.swap_apply_of_ne_of_ne
            (fun h ↦ hki (by simp [← h])) (fun h ↦ hkj (by simp [← h]))]
    rw [hcomm_p, map_mul, mul_apply_eq_comp, hc, map_smul, map_smul,
      transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (.inr ⟨𝒪.valuation_le_one r, hσlt⟩)]
  · exact transvectionUnit_apply_permutationGL_inv_eq ρ hx hab (.inr ⟨𝒪.valuation_le_one r, hπlt⟩)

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

/-- If unit diagonal matrices act on `x` by `τ` and a pro-`p` Iwahori exponent `ℓ` for `ξ` does not
vanish at `ρ (permutationGL ρ'⁻¹) x`, then `ξ` at `Pi.mulSingle (ρ'⁻¹ a) ε` equals
`τ (Pi.mulSingle a ε)`. -/
theorem IsExponent.normalizedTorusChar_mulSingle_eq_of_permutationGL_inv_ne_zero
    [NoZeroSMulDivisors R W]
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {x : V} {τ : (m → Kˣ) → R}
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (TauCeti.diagGL t) x = τ t • x)
    {a : m} {ε : Kˣ} (hε : Valued.v (ε : K) = 1) {ρ' : Equiv.Perm m}
    (hne : ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) ≠ 0) :
    ξ' (Pi.mulSingle (ρ'⁻¹ a) ε) = τ (Pi.mulSingle a ε) := by
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hval (c : m) (k : m) :
      Valued.v ((Pi.mulSingle (M := fun _ : m ↦ Kˣ) c ε k : Kˣ) : K) = 1 := by
    by_cases hk : k = c
    · subst hk; simp [hε]
    · simp [Pi.mulSingle_eq_of_ne hk]
  have hconj : TauCeti.diagGL (Pi.mulSingle (ρ'⁻¹ a) ε) * TauCeti.permutationGL ρ'⁻¹ =
      TauCeti.permutationGL ρ'⁻¹ * TauCeti.diagGL (Pi.mulSingle a ε) := by
    rw [TauCeti.diagGL_mul_permutationGL]
    congr 2; ext k
    simp only [Pi.mulSingle_apply, (Equiv.injective ρ'⁻¹).eq_iff]
  have h_lhs : ℓ (ρ (TauCeti.diagGL (Pi.mulSingle (ρ'⁻¹ a) ε))
      (ρ (TauCeti.permutationGL ρ'⁻¹) x)) =
      ξ' (Pi.mulSingle (ρ'⁻¹ a) ε) • ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) := by
    rw [hℓ.map_apply_diagGL_of_valuation_eq (fun k l ↦ (hval _ k).trans (hval _ l).symm),
      hξ _ (fun k l _ ↦ by
        dsimp only
        rw [heq.eq_one_iff_eq_one.mp (hval _ k), heq.eq_one_iff_eq_one.mp (hval _ l)])]
  have h_rhs : ℓ (ρ (TauCeti.diagGL (Pi.mulSingle (ρ'⁻¹ a) ε))
      (ρ (TauCeti.permutationGL ρ'⁻¹) x)) =
      τ (Pi.mulSingle a ε) • ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) := by
    rw [← mul_apply_eq_comp, ← map_mul, hconj, map_mul, mul_apply_eq_comp, hτ _ (hval a),
      map_smul, map_smul]
  have hsub : (ξ' (Pi.mulSingle (ρ'⁻¹ a) ε) - τ (Pi.mulSingle a ε)) •
      ℓ (ρ (TauCeti.permutationGL ρ'⁻¹) x) = 0 := by
    rw [sub_smul, ← h_lhs, h_rhs, sub_self]
  exact sub_eq_zero.mp ((eq_zero_or_eq_zero_of_smul_eq_zero hsub).resolve_right hne)

/-- Unit-diagonal action on `ρ (diagGL (stepTorus ϖ j)) (eI y)` for
`y = ρ (permutationGL (σ * swap i j)⁻¹) x` when `permutationGL (swap (σ i) (σ j))` scales `x`. -/
theorem IsExponent.map_apply_diagGL_neg_inv_mul_stepTorus_of_smul
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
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
    ℓ (ρ (TauCeti.diagGL (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u))
        (ρ (TauCeti.diagGL (TauCeti.stepTorus ϖ j)) (eI y))) =
      ξ' (TauCeti.stepTorus ϖ j) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j)) y) := by
  intro eI y
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hw_mono : Monotone fun a ↦ 𝒪.valuation ((TauCeti.stepTorus ϖ j a : Kˣ) : K) :=
    (Valuation.monotone_iff_valuationSubring (Valued.v (R := K))
      (fun a ↦ ((TauCeti.stepTorus ϖ j a : Kˣ) : K))).mp
      ((TauCeti.mem_dominantTorus_iff m (Valued.v (R := K))).mp
        (Valuation.stepTorus_mem_dominantTorus (Valued.v (R := K))
          (u := ϖ) (by rw [hϖ]; exact WithZero.coe_le_coe.mpr (by decide)) j))
  let w_dom : 𝒪.valuation.dominantDiagSubmonoid m :=
    ⟨TauCeti.diagGL (TauCeti.stepTorus ϖ j),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hw_mono⟩
  have hunit (a : m) : Valued.v (((Pi.mulSingle (M := fun _ : m ↦ Kˣ) i (-u⁻¹) *
      Pi.mulSingle (M := fun _ : m ↦ Kˣ) j u) a : Kˣ) : K) = 1 :=
    heq.eq_one_iff_eq_one.mpr
      (𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one i j
        (heq.eq_one_iff_eq_one.mp hu) a)
  have hu_mem : (u : K) ∈ 𝒪 := (Valuation.mem_valuationSubring_iff _ _).mpr hu.le
  have hu_inv_mem : ((u⁻¹ : Kˣ) : K) ∈ 𝒪 :=
    (Valuation.mem_valuationSubring_iff _ _).mpr (by simp [hu])
  have hℓd : ℓ (ρ (TauCeti.diagGL (Pi.mulSingle i (-u⁻¹) * Pi.mulSingle j u)) y) =
      ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j)) y) := by
    have h1 : ρ (TauCeti.permutationGL (Equiv.swap i j)) y =
        ρ (TauCeti.permutationGL (Equiv.swap i j) * TauCeti.transvectionUnit hcov.ne (u : K))
          y := by
      rw [map_mul, mul_apply_eq_comp,
        transvectionUnit_apply_permutationGL_mul_swap_inv_eq hx hc hcov.ne ⟨(u : K), hu_mem⟩
          ((σ.injective.ne hcov.ne).lt_or_gt.imp id fun h ↦ by simpa using h)]
    rw [h1, TauCeti.permutationGL_swap_mul_transvectionUnit (A := K) hcov.ne u]
    simp only [map_mul, mul_apply_eq_comp]
    rw [transvectionUnit_apply_permutationGL_mul_swap_inv_eq hx hc hcov.ne'
        ⟨((u⁻¹ : Kˣ) : K), hu_inv_mem⟩
        ((σ.injective.ne hcov.ne').lt_or_gt.imp id fun h ↦ by simpa using h),
      hℓ.map_apply_of_mem (TauCeti.transvectionUnit_mem_map_iwahoriOne (A := 𝒪) hcov.ne
        (.inr ⟨𝒪.valuation_le_one ⟨_, hu_inv_mem⟩, hcov.lt⟩))]
  rw [hℓ.map_apply_diagGL_of_valuation_eq (fun a b ↦ (hunit a).trans (hunit b).symm),
    hℓ.apply w_dom y, smul_comm,
    ← hℓ.map_apply_diagGL_of_valuation_eq (fun a b ↦ (hunit a).trans (hunit b).symm),
    hℓd, hξ _ hw_mono]

/-- Quadratic-relation identity at `y = ρ (permutationGL (σ * swap i j)⁻¹) x` when
`permutationGL (swap (σ i) (σ j))` scales `x`. -/
theorem IsExponent.card_residueField_nsmul_permutationGL_swap_stepTorus_of_smul
    [Finite (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring)]
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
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
    S y = ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j)) y) ∧
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : R) •
          S (ρ (TauCeti.diagGL (TauCeti.stepTorus ϖ j)) (eI y)) =
        ξ' (TauCeti.stepTorus ϖ j ∘ Equiv.swap i j) • S y +
          ((Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : R) - 1) •
            (ξ' (TauCeti.stepTorus ϖ j) • S y) := by
  intro eI y S
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hSy_eq : S y = ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j)) y) :=
    map_apply_permutationGL_swap_smoothAverage_of_forall_transvectionUnit ρ hI hcov ℓ
      (fun g hg v ↦ hℓ.map_apply_of_mem hg v)
      (fun r ↦ transvectionUnit_apply_permutationGL_mul_swap_inv_eq hx hc hcov.ne r
        ((σ.injective.ne hcov.ne).lt_or_gt.imp id fun h ↦ by simpa using h))
  refine ⟨hSy_eq, ?_⟩
  have hquad := hℓ.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step hξ hϖ hcov
    (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI y)
    (ξ' (TauCeti.stepTorus ϖ j) • S y)
    (fun u hu ↦ by
      rw [hSy_eq]
      exact hℓ.map_apply_diagGL_neg_inv_mul_stepTorus_of_smul hξ hϖ hx hcov hc hu)
  have hpos : 1 ≤ Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) :=
    Nat.succ_le_of_lt Nat.card_pos
  simpa only [S, LinearMap.comp_apply, uOperator_apply, ← Nat.cast_smul_eq_nsmul R,
    Nat.cast_sub hpos, Nat.cast_one, eI, I₁, 𝒪] using hquad

/-- If `permutationGL (swap (σ i) (σ j))` does not scale `x` (under the unit-diagonal weight
hypothesis `hτ` and scalar-action hypothesis `hP`), then any exponent `ℓ` nonzero at
`ρ (permutationGL σ⁻¹) x` must vanish at `ρ (permutationGL (σ * swap i j)⁻¹) x`. -/
theorem IsExponent.map_apply_permutationGL_mul_swap_inv_eq_zero
    [NoZeroSMulDivisors R W]
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {x : V} {τ : (m → Kˣ) → R}
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (TauCeti.diagGL t) x = τ t • x)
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
  have h1 := hℓ.normalizedTorusChar_mulSingle_eq_of_permutationGL_inv_ne_zero
    (a := a) hξ hτ hε hℓσ
  have h2 := hℓ.normalizedTorusChar_mulSingle_eq_of_permutationGL_inv_ne_zero
    (a := Equiv.swap (σ i) (σ j) a) hξ hτ hε hly_ne
  have hinv : (σ * Equiv.swap i j)⁻¹ (Equiv.swap (σ i) (σ j) a) = σ⁻¹ a := by
    simp only [_root_.mul_inv_rev, Equiv.swap_inv, Equiv.Perm.coe_mul, Function.comp_apply]
    by_cases h1 : a = σ i
    · subst h1; simp
    · by_cases h2 : a = σ j
      · subst h2; simp
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2, Equiv.swap_apply_of_ne_of_ne
          (fun h ↦ h1 (by simp [← h])) (fun h ↦ h2 (by simp [← h]))]
  rw [← h1, ← hinv]; exact h2

/-- Kernel `U`-operator eigenvalue identity for the swapped functional
`S = (ℓ ∘ₗ ρ (permutationGL (swap i j))) ∘ₗ eI` with `normalizedTorusChar`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_normalizedTorusChar
    (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
    {σ : Equiv.Perm m} {i j : m} (hcov : i ⋖ j)
    {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    {ξ_swap : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun a ↦ (Valued.v (R := K)).valuationSubring.valuation (t a : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ σ) t)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun a ↦ (Valued.v (R := K)).valuationSubring.valuation (t a : K)),
      ξ_swap ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ ⇑(σ * Equiv.swap i j)) t)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    {ℓ : V →ₗ[R] W}
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    (t : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m)
    {z : V} (hz : ℓ z = 0) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    let S : V →ₗ[R] W := (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap i j))) ∘ₗ eI
    S (ρ t.val (eI z)) = ξ_swap t • S z := by
  intro eI S
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  obtain ⟨t', ht', ht_eq⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp t.prop
  have hd_eq :
      t = ⟨TauCeti.diagGL t', (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht'⟩ :=
    Subtype.ext ht_eq.symm
  simpa only [hd_eq, hξ_swap t' ht', MonoidHom.comp_apply, Units.coeHom_apply,
    LinearMap.comp_apply, uOperator_apply, S, eI, I₁, 𝒪] using
    hℓ.map_apply_permutationGL_swap_uOperator_of_map_eq_zero
      (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ (θ ∘ σ)))
      (ξ_swap := (Units.coeHom R).comp
        (TauCeti.normalizedTorusChar δ (θ ∘ ⇑(σ * Equiv.swap i j))))
      (δ := (Units.coeHom R).comp δ) hξ hϖ hcov
      (fun s ↦ by
        have hcomp : θ ∘ ⇑(σ * Equiv.swap i j) = (θ ∘ σ) ∘ Equiv.swap i j := rfl
        simp only [MonoidHom.comp_apply, Units.coeHom_apply, hcomp,
          TauCeti.normalizedTorusChar_comp_swap δ (θ ∘ σ) hcov s, Units.val_mul, map_div])
      (fun u hu ↦ by simp [hδ_one u hu]) hδ_unif
      ((Valuation.monotone_iff_valuationSubring (Valued.v (R := K)) (fun a ↦ (t' a : K))).mpr ht')
      (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI z)
      (by rw [hℓ.map_smoothAverage, hz])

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
      ξ σ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ σ) t)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (τ : (m → Kˣ) → R)
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (TauCeti.diagGL t) x = τ t • x)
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
  have hw' : Monotone fun a ↦ 𝒪.valuation (w a : K) :=
    (Valuation.monotone_iff_valuationSubring (Valued.v (R := K)) (fun a ↦ (w a : K))).mp
      ((TauCeti.mem_dominantTorus_iff m (Valued.v (R := K))).mp
        (Valuation.stepTorus_mem_dominantTorus (Valued.v (R := K))
          (by rw [hϖ]; exact WithZero.coe_le_coe.mpr (by decide)) j))
  have hsy : ℓ (ρ (TauCeti.permutationGL (Equiv.swap i j))
      (ρ (TauCeti.permutationGL (σ * Equiv.swap i j)⁻¹) x)) ≠ 0 := by
    rwa [← mul_apply_eq_comp, ← map_mul, ← map_mul, _root_.mul_inv_rev, Equiv.swap_inv,
      ← mul_assoc, Equiv.swap_mul_self, one_mul]
  refine ⟨⟨TauCeti.diagGL w, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hw'⟩,
    (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap i j))) ∘ₗ smoothAverage (ρ.comp I₁.subtype) hI,
    fun t v hv ↦ ?_, fun t z hz ↦ hℓ.map_apply_permutationGL_swap_uOperator_normalizedTorusChar
      δ θ hcov (hξ σ) (hξ (σ * Equiv.swap i j)) hϖ hδ_one hδ_unif t hz, ?_⟩
  · obtain ⟨t', ht', ht_eq⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp t.prop
    rw [← ht_eq, uOperator_diagGL_uOperator_diagGL_apply ρ hI hw' ht' hv, mul_comm w t',
      ← uOperator_diagGL_uOperator_diagGL_apply ρ hI ht' hw' hv]
  · rcases em (∃ c : R, ρ (TauCeti.permutationGL (Equiv.swap (σ i) (σ j))) x = c • x) with
      ⟨c, hc⟩ | hP_case
    · obtain ⟨hSy_eq, hquad⟩ := hℓ.card_residueField_nsmul_permutationGL_swap_stepTorus_of_smul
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

/-- Over `ℂ`, any nonzero pro-`p` Iwahori exponent at `x` for `normalizedTorusChar δ θ` can be
permuted so that `i ↦ ‖(θ (σ i) ϖ : ℂ)‖` is non-increasing. -/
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
      ξ σ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ σ) t)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : ℂ) * (δ ϖ : ℂ) = 1)
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
    (τ : (m → Kˣ) → ℂ)
    (hτ : ∀ t : m → Kˣ, (∀ i, Valued.v (t i : K) = 1) → ρ (TauCeti.diagGL t) x = τ t • x)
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
          ℓ' (ρ (TauCeti.permutationGL σ⁻¹) x) ≠ 0 :=
  hℓ.exists_antitone_normalizedTorusChar δ θ ξ hξ hϖ hδ_one hδ_unif hx τ hτ hP
    (fun i ↦ ‖(θ i ϖ : ℂ)‖)
    (fun _ _ hlt heq ↦ hlt.ne (congrArg (fun z : ℂ ↦ ‖z‖) heq))
    (fun i j hlt heq ↦ by
      have hq : (1 : ℝ) ≤ Nat.card (IsLocalRing.ResidueField
          (Valued.v (R := K)).valuationSubring) := by
        exact_mod_cast Nat.succ_le_of_lt Nat.card_pos
      have hnorm : ‖(θ i ϖ : ℂ)‖ =
          (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : ℝ) *
            ‖(θ j ϖ : ℂ)‖ := by
        simpa [norm_mul] using congrArg (fun z : ℂ ↦ ‖z‖) heq
      nlinarith [norm_nonneg (θ j ϖ : ℂ)])
    hℓx

end SwapSort

end Representation
