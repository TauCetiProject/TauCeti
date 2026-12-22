/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.Algebra.QuadraticAlgebra.Basic
import Mathlib.RingTheory.Etale.Pi
import Mathlib.Tactic.LinearCombination
import TauCeti.Algebra.QuadraticAlgebra.Etale
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Unit roots of `X² + X + c`, étale locally

Let `c` be an element of a commutative ring `S` such that the discriminant `1 - 4c` of
`X² + X + c` is a unit. The quadratic algebra `T₀ = S[ω]` with `ω² = -c - ω`
(`QuadraticAlgebra S (-c) (-1)`) is free of rank two, hence faithfully flat, and étale because its
discriminant is `1 - 4c` (`QuadraticAlgebra.etale_iff_isUnit_discr`). Its root `ω` need not be a
unit (for `c = 0` it may vanish at some points), but `ω` and `ω + 1` generate the unit ideal of
`T₀`, and `-1 - ω` is the other root. So `X² + X + c` has a unit root on the faithfully flat étale
`S`-algebra `T₀[1/ω] × T₀[1/(ω + 1)]`: the root `ω` on the first factor and `-1 - ω` on the
second. Nothing is assumed about `2`.

Iterating, finitely many such polynomials acquire unit roots on a single faithfully flat étale
`S`-algebra. This is the input on the base ring for splitting a binary quadratic form
`a x² + x y + b y²` of unit discriminant `1 - 4ab` into a hyperbolic plane, the step of the
étale-local normal form of a nondegenerate quadratic form of even rank (Conrad, Lemma C.2.1).

## Main results

* `TauCeti.exists_faithfullyFlat_etale_isUnit_root_X_sq_add_X_add_C`: a faithfully flat étale
  `S`-algebra on which `X² + X + c` has a unit root.
* `TauCeti.exists_faithfullyFlat_etale_forall_isUnit_root_X_sq_add_X_add_C`: the same for finitely
  many such polynomials at once.

## References

* B. Conrad, *Reductive group schemes*, Appendix C, Lemma C.2.1 (p. 309).
-/

public section

universe u

namespace TauCeti

/-- **`X² + X + c` has a unit root étale locally.** If `1 - 4c` is a unit in `S`, there is a
faithfully flat étale `S`-algebra `T` and a unit `r` of `T` with `r² + r + c = 0`. -/
theorem exists_faithfullyFlat_etale_isUnit_root_X_sq_add_X_add_C {S : Type u} [CommRing S]
    {c : S} (hc : IsUnit (1 - 4 * c)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Module.FaithfullyFlat S T)
      (_ : Algebra.Etale S T), ∃ r : T, IsUnit r ∧ r ^ 2 + r + algebraMap S T c = 0 := by
  cases subsingleton_or_nontrivial S
  · exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, 0,
      isUnit_of_subsingleton _, Subsingleton.elim _ _⟩
  -- `T₀ = S[ω]` with `ω² = -c - ω` is free of rank two, so faithfully flat, and étale since its
  -- discriminant is `1 - 4c`.
  let T₀ := QuadraticAlgebra S (-c) (-1)
  have : Algebra.Etale S T₀ := QuadraticAlgebra.etale_iff_isUnit_discr.mpr <| by
    rw [QuadraticAlgebra.discr_def]
    convert hc using 1
    ring
  let ρ : T₀ := QuadraticAlgebra.omega
  have hρ : ρ ^ 2 + ρ + algebraMap S T₀ c = 0 := by
    rw [sq, QuadraticAlgebra.omega_mul_omega_eq_algebraMap, map_neg, map_neg, map_one]
    ring
  -- `ρ` and `ρ + 1` generate the unit ideal, so `T₀[1/ρ] × T₀[1/(ρ + 1)]` is faithfully flat.
  let s : Fin 2 → T₀ := ![ρ, ρ + 1]
  have hs : Ideal.span (Set.range s) = ⊤ := by
    rw [Ideal.eq_top_iff_one]
    simpa [s] using sub_mem (Ideal.subset_span ⟨1, rfl⟩ : s 1 ∈ Ideal.span (Set.range s))
      (Ideal.subset_span ⟨0, rfl⟩)
  let T := ∀ i, Localization.Away (s i)
  have : Module.FaithfullyFlat T₀ T := by
    rw [← RingHom.faithfullyFlat_algebraMap_iff]
    exact RingHom.FaithfullyFlat.pi_algebraMap_localizationAway s hs
  -- The roots `ρ` and `-1 - ρ` are units on the two factors.
  let t : Fin 2 → T₀ := ![ρ, -1 - ρ]
  refine ⟨T, inferInstance, inferInstance, .trans S T₀ T, inferInstance,
    fun i ↦ algebraMap T₀ _ (t i), ?_, ?_⟩
  · rw [Pi.isUnit_iff, Fin.forall_fin_two]
    refine ⟨IsLocalization.Away.algebraMap_isUnit (s 0), ?_⟩
    have h := (IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (s 1)) (s 1)).neg
    rwa [← map_neg, show -s 1 = t 1 by simp [s, t]; ring] at h
  · have ht : ∀ i, t i ^ 2 + t i + algebraMap S T₀ c = 0 := by
      rw [Fin.forall_fin_two]
      simp only [t, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact ⟨hρ, by linear_combination hρ⟩
    have hroot (i : Fin 2) : algebraMap T₀ (Localization.Away (s i)) (t i) ^ 2 +
        algebraMap T₀ _ (t i) + algebraMap S _ c = 0 := by
      simpa [IsScalarTower.algebraMap_apply S T₀ (Localization.Away (s i))] using
        congrArg (algebraMap T₀ (Localization.Away (s i))) (ht i)
    exact funext hroot

/-- **Finitely many `X² + X + cᵢ` have unit roots étale locally.** If every `1 - 4cᵢ` is a unit
in `S`, there is a faithfully flat étale `S`-algebra `T` and units `rᵢ` of `T` with
`rᵢ² + rᵢ + cᵢ = 0`. -/
theorem exists_faithfullyFlat_etale_forall_isUnit_root_X_sq_add_X_add_C {S : Type u}
    [CommRing S] {ι : Type*} [Finite ι] {c : ι → S} (hc : ∀ i, IsUnit (1 - 4 * c i)) :
    ∃ (T : Type u) (_ : CommRing T) (_ : Algebra S T) (_ : Module.FaithfullyFlat S T)
      (_ : Algebra.Etale S T), ∃ r : ι → T,
        ∀ i, IsUnit (r i) ∧ r i ^ 2 + r i + algebraMap S T (c i) = 0 := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    obtain ⟨T, _, _, _, _, r, hr⟩ := ih (c := c ∘ e) fun i ↦ hc (e i)
    exact ⟨T, inferInstance, inferInstance, inferInstance, inferInstance, r ∘ e.symm,
      fun i ↦ by simpa using hr (e.symm i)⟩
  | h_empty =>
    exact ⟨S, inferInstance, inferInstance, inferInstance, inferInstance, PEmpty.elim,
      fun i ↦ i.elim⟩
  | h_option ih =>
    -- Split the polynomials indexed by `some i`, then the remaining one over the resulting algebra.
    obtain ⟨T, _, _, _, _, r, hr⟩ := ih (c := fun i ↦ c (some i)) fun i ↦ hc (some i)
    have hc0 : IsUnit (1 - 4 * algebraMap S T (c none)) := by
      have h := (hc none).map (algebraMap S T)
      rwa [map_sub, map_one, map_mul, map_ofNat] at h
    obtain ⟨T', _, _, _, _, r', hr', hroot'⟩ :=
      exists_faithfullyFlat_etale_isUnit_root_X_sq_add_X_add_C hc0
    let : Algebra S T' := ((algebraMap T T').comp (algebraMap S T)).toAlgebra
    have : IsScalarTower S T T' := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
    have : Module.FaithfullyFlat S T' := .trans S T T'
    have : Algebra.Etale S T' := Algebra.Etale.comp S T T'
    refine ⟨T', inferInstance, inferInstance, inferInstance, inferInstance,
      fun i ↦ i.elim r' fun j ↦ algebraMap T T' (r j), Option.forall.mpr
        ⟨⟨hr', ?_⟩, fun i ↦ ⟨(hr i).1.map _, ?_⟩⟩⟩
    · simpa [IsScalarTower.algebraMap_apply S T T'] using hroot'
    · simpa [IsScalarTower.algebraMap_apply S T T'] using congrArg (algebraMap T T') (hr i).2

end TauCeti
