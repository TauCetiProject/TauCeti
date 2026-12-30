/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization

import TauCeti.Algebra.Group.Subgroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat

/-!
# General linear groups over localizations and completions of Dedekind domains

Let `R` be a Dedekind domain with fraction field `K`, and let `v` be a height-one prime of `R`.
Write `R_v = Localization.AtPrime v.asIdeal` and `𝒪_v = v.adicCompletionIntegers K` for the local
ring and the ring of integers of the completion `K_v`, connected by the local homomorphism
`v.localizationToCompletionIntegers : R_v →+* 𝒪_v`.

This file lifts general linear matrices and parahoric cosets from `𝒪_v` to `R_v`:
* every matrix in `GL_n(𝒪_v)` lifts to `GL_n(R_v)` with the same residue-field reduction
  (`IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_residue_eq`),
* the natural map on parahoric coset spaces `GL_n(R_v) / P_τ(R_v) → GL_n(𝒪_v) / P_τ(𝒪_v)` is a
  bijection (`IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquivCompletion`), and
* a matrix in `GL_n(K)` whose image in `GL_n(K_v)` lies in `GL_n(𝒪_v)` descends to `GL_n(R_v)`
  (`IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_of_map_eq`).

## Main definitions

* `IsDedekindDomain.HeightOneSpectrum.parahoricCosetsEquivCompletion`: the bijection between
  parahoric cosets over `R_v` and over `𝒪_v`.

## Main results

* `IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_residue_eq`: lifting from `GL_n(𝒪_v)`
  to `GL_n(R_v)` modulo the maximal ideal.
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

/-- Every element of `GL n 𝒪_v` has a lift to `GL n R_v` with the same residue-field reduction. -/
theorem exists_gl_localization_residue_eq (v : HeightOneSpectrum R)
    {n : Type*} [Fintype n] [DecidableEq n]
    (g' : GL n (v.adicCompletionIntegers K)) :
    ∃ g : GL n (Localization.AtPrime v.asIdeal),
      (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := K)) g).val.map
        (residue _) = g'.val.map (residue _) := by
  let φ := v.localizationToCompletionIntegers (K := K)
  have : IsLocalHom φ := by
    dsimp only [φ]
    rw [← v.algebraMap_localization_adicCompletionIntegers (K := K)]
    infer_instance
  have hsurj : Function.Surjective ((residue (v.adicCompletionIntegers K)).comp φ) := fun y ↦ by
    obtain ⟨r, hr⟩ := v.residue_algebraMap_adicCompletionIntegers_surjective (K := K) y
    exact ⟨algebraMap R _ r, by simpa [φ] using hr⟩
  have : IsLocalHom ((residue (v.adicCompletionIntegers K)).comp φ) :=
    RingHom.isLocalHom_comp _ _
  obtain ⟨g, hg⟩ := GeneralLinearGroup.map_surjective
    ((residue (v.adicCompletionIntegers K)).comp φ) hsurj (GeneralLinearGroup.map (residue _) g')
  rw [GeneralLinearGroup.map_comp, MonoidHom.comp_apply] at hg
  exact ⟨g, by simpa only [GeneralLinearGroup.val_map_apply] using congrArg Units.val hg⟩

/-- The natural map on parahoric cosets induced by `R_v → 𝒪_v` is a bijection. -/
def parahoricCosetsEquivCompletion (v : HeightOneSpectrum R)
    {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] (τ : n → α) :
    GL n (Localization.AtPrime v.asIdeal) ⧸
        parahoricSubgroup τ (maximalIdeal (Localization.AtPrime v.asIdeal)) ≃
      GL n (v.adicCompletionIntegers K) ⧸
        parahoricSubgroup τ (maximalIdeal (v.adicCompletionIntegers K)) :=
  let φ := v.localizationToCompletionIntegers (K := K)
  have : IsLocalHom φ := by
    dsimp only [φ]
    rw [← v.algebraMap_localization_adicCompletionIntegers (K := K)]
    infer_instance
  let f : GL n (Localization.AtPrime v.asIdeal) →* GL n (v.adicCompletionIntegers K) :=
    GeneralLinearGroup.map φ
  have hcomap :
      parahoricSubgroup τ (maximalIdeal (Localization.AtPrime v.asIdeal)) =
        (parahoricSubgroup τ (maximalIdeal (v.adicCompletionIntegers K))).comap f := by
    ext g
    simp only [Subgroup.mem_comap, mem_parahoricSubgroup, f, GeneralLinearGroup.val_map_apply,
      Matrix.map_apply, mem_maximalIdeal, mem_nonunits_iff, _root_.isUnit_map_iff]
  have hsurj : Function.Surjective fun g : GL n (Localization.AtPrime v.asIdeal) ↦
      (QuotientGroup.mk (f g) : GL n (v.adicCompletionIntegers K) ⧸
        parahoricSubgroup τ (maximalIdeal (v.adicCompletionIntegers K))) := by
    intro b
    obtain ⟨g', rfl⟩ := QuotientGroup.mk_surjective b
    obtain ⟨g, hfg⟩ := v.exists_gl_localization_residue_eq (K := K) g'
    refine ⟨g, QuotientGroup.eq.mpr ((mem_parahoricSubgroup _ _).mpr ?_)⟩
    intro a c hac
    rw [← residue_eq_zero_iff]
    have hres_inv : (((f g)⁻¹ * g').val).map (residue _) = 1 := by
      rw [Units.val_mul, Matrix.map_mul, ← hfg, ← Matrix.map_mul, ← Units.val_mul, inv_mul_cancel,
        Units.val_one, Matrix.map_one _ (map_zero _) (map_one _)]
    have := congrFun (congrFun hres_inv a) c
    simpa only [Matrix.map_apply, Matrix.one_apply,
      show a ≠ c from fun h ↦ by subst h; exact hac.ne rfl, ↓reduceIte] using this
  (Subgroup.quotientEquivOfEq hcomap).trans
    (TauCeti.QuotientGroup.congrComapOfSurjectiveMk f _ hsurj)

/-- `parahoricCosetsEquivCompletion` sends the coset of `g` to the coset of its image in
`GL n 𝒪_v`. -/
@[simp]
theorem parahoricCosetsEquivCompletion_mk (v : HeightOneSpectrum R)
    {n α : Type*} [Fintype n] [DecidableEq n] [LinearOrder α] (τ : n → α)
    (g : GL n (Localization.AtPrime v.asIdeal)) :
    v.parahoricCosetsEquivCompletion (K := K) τ (QuotientGroup.mk g) =
      QuotientGroup.mk
        (GeneralLinearGroup.map (v.localizationToCompletionIntegers (K := K)) g) := by
  simp only [parahoricCosetsEquivCompletion, Equiv.trans_apply, Subgroup.quotientEquivOfEq_mk]
  exact TauCeti.QuotientGroup.congrComapOfSurjectiveMk_mk _ _ _ g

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
