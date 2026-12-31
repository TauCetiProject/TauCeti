/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Defs
public import Mathlib.RingTheory.Valuation.ValuationRing
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import TauCeti.Algebra.Algebra.Hom

/-!
# Scaling into a valuation ring with algebraically closed fraction field

Let `V` be a valuation ring with algebraically closed fraction field `L`. Finitely many elements
`aᵢ` of `L` with positive weights `nᵢ`, not all in `V`, can be scaled by a nonzero `t` in the
maximal ideal, so that all `aᵢ t ^ nᵢ` lie in `V` and one of them is `1`.

Let `E : H → L[X]` be a family of points of a finitely generated algebra `H` that is integral at
`X = 0` and not integral at `X = 1`. Applied to the coefficients of `E`, the scaling gives a
substitution `X ↦ t X` after which the family is defined over `V` and its reduction is not constant.

## Main statements

* `ValuationRing.exists_forall_mul_pow_mem_range`: weighted scaling of finitely many elements.
* `ValuationRing.exists_algHom_coeff_eq_mul_pow`: scaling of a family of points.
-/

public section

open Polynomial IsLocalRing

namespace ValuationRing

variable {V L : Type*} [CommRing V] [IsDomain V] [ValuationRing V] [Field L] [Algebra V L]
  [IsFractionRing V L]

/-- **Weighted scaling into a valuation ring.** Let `V` be a valuation ring with algebraically
closed fraction field `L`, and let `aᵢ` be finitely many elements of `L`, not all in `V`, with
positive weights `nᵢ`. There is a nonzero `t` in the maximal ideal of `V` such that all the elements
`aᵢ t ^ nᵢ` lie in `V` and one of them is `1`. -/
theorem exists_forall_mul_pow_mem_range [IsAlgClosed L] {ι : Type*} (I : Finset ι) (a : ι → L)
    (n : ι → ℕ) (hn : ∀ i ∈ I, 0 < n i) (h : ∃ i ∈ I, a i ∉ Set.range (algebraMap V L)) :
    ∃ t ∈ maximalIdeal V, t ≠ 0 ∧
      (∀ i ∈ I, a i * algebraMap V L t ^ n i ∈ Set.range (algebraMap V L)) ∧
      ∃ i ∈ I, a i * algebraMap V L t ^ n i = 1 := by
  let v := valuation V L
  have hv : v.Integers V := integers V L
  -- Choose `nᵢ`-th roots of the `aᵢ` and among them one of largest valuation.
  have hroot (i : ι) : ∃ r : L, i ∈ I → r ^ n i = a i := by
    by_cases hi : i ∈ I
    · exact (IsAlgClosed.exists_pow_nat_eq _ (hn i hi)).imp fun _ h _ ↦ h
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose r hr using hroot
  obtain ⟨j, hj, hj1⟩ := h
  obtain ⟨i, hi, hmax⟩ := I.exists_max_image (fun i ↦ v (r i)) ⟨j, hj⟩
  have hi1 : 1 < v (r i) := by
    refine lt_of_lt_of_le (not_le.mp fun hle ↦ hj1 ?_) (hmax j hj)
    rw [← hr j hj]
    exact hv.exists_of_le_one (by rw [map_pow]; exact pow_le_one₀ zero_le hle)
  have hi0 : r i ≠ 0 := fun h ↦ by simp [h] at hi1
  obtain ⟨t, ht⟩ := hv.exists_of_le_one (r := (r i)⁻¹) (by
    rw [map_inv₀]; exact inv_le_one_of_one_le₀ hi1.le)
  refine ⟨t, ?_, ?_, fun k hk ↦ hv.exists_of_le_one ?_, i, hi, ?_⟩
  · rw [mem_maximalIdeal, mem_nonunits_iff, hv.isUnit_iff_valuation_eq_one, ht, map_inv₀,
      inv_eq_one]
    exact hi1.ne'
  · rintro rfl
    exact inv_ne_zero hi0 (by rw [← ht, map_zero])
  · rw [ht, ← hr k hk, ← mul_pow, map_pow, map_mul, map_inv₀]
    exact pow_le_one₀ zero_le (mul_inv_le_one_of_le₀ (hmax k hk) zero_le)
  · rw [ht, ← hr i hi, ← mul_pow, mul_inv_cancel₀ hi0, one_pow]

/-- **Scaling a family of points.** Let `V` be a valuation ring over `R` with algebraically closed
fraction field `L`, and let `E` be an `R`-algebra homomorphism from a finitely generated algebra `H`
to `L[X]`, such that `E(0)` has values in `V` and `E(1)` does not. There is a nonzero `t` in the
maximal ideal of `V` such that `E(t X)` is a homomorphism `F` to `V[X]`, and some value of `F` has a
coefficient of positive degree equal to `1`. -/
theorem exists_algHom_coeff_eq_mul_pow [IsAlgClosed L] {R H : Type*} [CommRing R]
    [CommRing H] [Algebra R H] [Algebra.FiniteType R H] [Algebra R V] [Algebra R L]
    [IsScalarTower R V L] (E : H →ₐ[R] L[X])
    (hE : ∀ h, (E h).coeff 0 ∈ Set.range (algebraMap V L))
    (hE' : ∃ h, (E h).eval 1 ∉ Set.range (algebraMap V L)) :
    ∃ t ∈ maximalIdeal V, t ≠ 0 ∧ ∃ F : H →ₐ[R] V[X],
      (∀ h n, algebraMap V L ((F h).coeff n) = (E h).coeff n * algebraMap V L t ^ n) ∧
      ∃ h, ∃ n > 0, (F h).coeff n = 1 := by
  classical
  let ψ : V[X] →ₐ[R] L[X] := mapAlgHom (IsScalarTower.toAlgHom R V L)
  have hψc : ⇑ψ = Polynomial.map (algebraMap V L) := by
    ext1 p
    simp [ψ]
  have hψ : Function.Injective ψ := by
    rw [hψc]
    exact map_injective _ (FaithfulSMul.algebraMap_injective V L)
  have hψr (p : L[X]) : p ∈ Set.range ψ ↔ ∀ n, p.coeff n ∈ Set.range (algebraMap V L) := by
    rw [hψc, ← lifts_iff_set_range, lifts_iff_coeff_lifts]
  obtain ⟨S, hS⟩ := Algebra.FiniteType.out (R := R) (A := H)
  -- Integrality can be tested on the coefficients of finitely many generators.
  have hlift (E' : H →ₐ[R] L[X])
      (h' : ∀ h ∈ S, ∀ n, (E' h).coeff n ∈ Set.range (algebraMap V L)) :
      ∃ F : H →ₐ[R] V[X], ψ.comp F = E' := by
    refine (AlgHom.range_comp_left_eq_of_adjoin_eq_top (A := H) (a := ((↑) : S → H)) ψ hψ
      (by simpa using hS)).ge fun i ↦ (hψr _).mpr (h' i i.property)
  let I := (S.biUnion fun h ↦ (E h).support.image (h, ·)).filter fun i ↦ 0 < i.2
  have hI {h : H} (hh : h ∈ S) {n : ℕ} (hn : 0 < n) (h0 : (E h).coeff n ≠ 0) : (h, n) ∈ I := by
    simp [I, hh, hn, h0]
  obtain ⟨t, ht, ht0, htI, i, hi, hi1⟩ :=
    exists_forall_mul_pow_mem_range (V := V) I (fun i ↦ (E i.1).coeff i.2) Prod.snd
      (fun i hi ↦ (Finset.mem_filter.mp hi).2) <| by
    by_contra! hcon
    obtain ⟨F, hF⟩ := hlift E fun h hh n ↦ by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact hE h
      · by_cases h0 : (E h).coeff n = 0
        · exact ⟨0, by rw [h0, map_zero]⟩
        · exact hcon _ (hI hh hn h0)
    obtain ⟨h, hh⟩ := hE'
    refine hh ⟨(F h).eval 1, ?_⟩
    rw [← hF]
    simp [ψ, aeval_def]
  obtain ⟨F, hF⟩ := hlift (((aeval (C (algebraMap V L t) * X)).restrictScalars R).comp E)
    fun h hh n ↦ by
      simp only [AlgHom.comp_apply, AlgHom.restrictScalars_apply, ← comp_eq_aeval,
        comp_C_mul_X_coeff]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simpa using hE h
      · by_cases h0 : (E h).coeff n = 0
        · exact ⟨0, by rw [h0, map_zero, zero_mul]⟩
        · exact htI _ (hI hh hn h0)
  have hFc (h : H) (n : ℕ) :
      algebraMap V L ((F h).coeff n) = (E h).coeff n * algebraMap V L t ^ n := by
    have := congrArg (fun p : L[X] ↦ p.coeff n) (AlgHom.congr_fun hF h)
    simpa [ψ, ← comp_eq_aeval, comp_C_mul_X_coeff] using this
  refine ⟨t, ht, ht0, F, hFc, i.1, i.2, (Finset.mem_filter.mp hi).2, ?_⟩
  exact FaithfulSMul.algebraMap_injective V L (by rw [hFc, hi1, map_one])

end ValuationRing
