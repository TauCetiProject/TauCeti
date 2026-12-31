/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.ParahoricLift
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat

/-!
# General linear groups over localizations and completions of Dedekind domains

Let `R` be a Dedekind domain with fraction field `K`, and let `v` be a height-one prime of `R`.
Write `R_v = Localization.AtPrime v.asIdeal` and `𝒪_v = v.adicCompletionIntegers K` for the local
ring and the ring of integers of the completion `K_v`, connected by the local homomorphism
`v.localizationToCompletionIntegers : R_v →+* 𝒪_v`.

This file lifts general linear matrices and parahoric cosets from `𝒪_v` to `R_v`:
* the natural map on parahoric coset spaces `GL_n(R_v) / P_τ(R_v) → GL_n(𝒪_v) / P_τ(𝒪_v)` is a
  bijection (`IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquivCompletion`), and
* a matrix in `GL_n(K)` whose image in `GL_n(K_v)` lies in `GL_n(𝒪_v)` descends to `GL_n(R_v)`
  (`IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_of_map_eq`).

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquivCompletion`: the bijection between
  parahoric cosets over `R_v` and over `𝒪_v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquivCompletion_mk`: value of
  `parahoricCosetsEquivCompletion` on a coset representative.
* `IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_of_map_eq`: descending a matrix in
  `GL_n(K)` that is integral in `GL_n(K_v)` to `GL_n(R_v)`.
-/

public noncomputable section

open IsLocalRing Matrix TauCeti

namespace IsDedekindDomain.HeightOneSpectrum

variable {R K : Type*} [CommRing R] [IsDedekindDomain R]
  [Field K] [Algebra R K] [IsFractionRing R K]

private theorem residue_comp_algebraMap_localization_surjective (v : HeightOneSpectrum R) :
    Function.Surjective ((residue (v.adicCompletionIntegers K)).comp
      (algebraMap (Localization.AtPrime v.asIdeal) (v.adicCompletionIntegers K))) := fun y ↦ by
  obtain ⟨r, hr⟩ := v.residue_algebraMap_adicCompletionIntegers_surjective (K := K) y
  exact ⟨algebraMap R _ r, by rwa [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]⟩

/-- The natural map on parahoric cosets induced by `R_v → 𝒪_v` is a bijection. -/
def parahoricCosetsEquivCompletion (v : HeightOneSpectrum R)
    {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] (τ : n → α) :
    GL n (Localization.AtPrime v.asIdeal) ⧸
        parahoricSubgroup τ (maximalIdeal (Localization.AtPrime v.asIdeal)) ≃
      GL n (v.adicCompletionIntegers K) ⧸
        parahoricSubgroup τ (maximalIdeal (v.adicCompletionIntegers K)) :=
  parahoricCosetsEquivOfIsLocalHom
    (algebraMap (Localization.AtPrime v.asIdeal) (v.adicCompletionIntegers K))
    v.residue_comp_algebraMap_localization_surjective τ

/-- `parahoricCosetsEquivCompletion` sends the coset of `g` to the coset of its image in
`GL n 𝒪_v`. -/
@[simp]
theorem parahoricCosetsEquivCompletion_mk (v : HeightOneSpectrum R)
    {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] (τ : n → α)
    (g : GL n (Localization.AtPrime v.asIdeal)) :
    v.parahoricCosetsEquivCompletion (K := K) τ (QuotientGroup.mk g) =
      QuotientGroup.mk
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := K)) g) := by
  rw [parahoricCosetsEquivCompletion, parahoricCosetsEquivOfIsLocalHom_mk,
    v.algebraMap_localization_adicCompletionIntegers (K := K)]

/-- If a matrix in `GL n K` has completion image lying in `GL n 𝒪_v`, it lifts to `GL n R_v`. -/
theorem exists_gl_localization_of_map_eq (v : HeightOneSpectrum R)
    {n : Type*} [Fintype n] [DecidableEq n]
    (M : GL n K) (M' : GL n (v.adicCompletionIntegers K))
    (hM : GeneralLinearGroup.map (algebraMap K (v.adicCompletion K)) M =
      GeneralLinearGroup.map (algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) M') :
    ∃ L : GL n (Localization.AtPrime v.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime v.asIdeal) K) L = M ∧
      GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := K)) L = M' := by
  have hmem : M ∈ (GeneralLinearGroup.map (n := n)
      (algebraMap (Localization.AtPrime v.asIdeal) K)).range :=
    (GeneralLinearGroup.mem_range_map_iff_of_injective
      (FaithfulSMul.algebraMap_injective (Localization.AtPrime v.asIdeal) K)).mpr
      ⟨fun a c ↦ (v.isInteger_adicCompletionIntegers_algebraMap_iff (M.val a c)).mp
          ⟨M'.val a c,
            (congrArg (fun u : GL n (v.adicCompletion K) ↦ u.val a c) hM).symm⟩,
       fun a c ↦ (v.isInteger_adicCompletionIntegers_algebraMap_iff (M⁻¹.val a c)).mp
          ⟨M'⁻¹.val a c, by
            have hinv := congrArg (fun u : GL n (v.adicCompletion K) ↦ (u⁻¹).val a c) hM
            rw [← map_inv, ← map_inv, GeneralLinearGroup.val_map_apply,
              GeneralLinearGroup.val_map_apply, Matrix.map_apply, Matrix.map_apply] at hinv
            exact hinv.symm⟩⟩
  obtain ⟨L, hL⟩ := hmem
  refine ⟨L, hL, GeneralLinearGroup.map_injective
    (f := algebraMap (v.adicCompletionIntegers K) (v.adicCompletion K)) Subtype.val_injective ?_⟩
  rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    v.algebraMap_comp_localizationToCompletionIntegers, GeneralLinearGroup.map_comp,
    MonoidHom.comp_apply, hL, hM]

end IsDedekindDomain.HeightOneSpectrum
