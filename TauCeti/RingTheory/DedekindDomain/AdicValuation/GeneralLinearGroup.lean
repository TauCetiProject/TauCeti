/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.AdicValuation.Localization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.RingTheory.DedekindDomain.AdicValuation.FaithfullyFlat

/-!
# General linear groups over localizations and completions of Dedekind domains

Let `R` be a Dedekind domain with fraction field `K`, and let `w` be a height-one prime of `R`.
This file provides two comparison results between `GL_ι(R_w)` and `GL_ι(𝒪_w)`:

* `IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_map_residue_eq`: every matrix in
  `GL_ι(𝒪_w)` has the same reduction modulo the maximal ideal of `𝒪_w` as the image of a matrix in
  `GL_ι(R_w)`.
* `IsDedekindDomain.HeightOneSpectrum.exists_gl_localization_of_map_eq`: an invertible matrix over
  `K` whose image in `GL_ι(K_w)` lies in `GL_ι(𝒪_w)` descends to `GL_ι(R_w)`.
-/

public section
noncomputable section

open IsLocalRing Matrix

namespace IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
  {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]
  (w : HeightOneSpectrum R) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Every matrix in `GL_ι(𝒪_w)` has the same reduction modulo the maximal ideal of `𝒪_w` as the
image of some matrix in `GL_ι(R_w)`. -/
theorem exists_gl_localization_map_residue_eq (u : GL ι (w.adicCompletionIntegers K)) :
    ∃ g : GL ι (Localization.AtPrime w.asIdeal),
      (GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g).val.map
        (residue (w.adicCompletionIntegers K)) =
        u.val.map (residue (w.adicCompletionIntegers K)) := by
  let φ := (residue (w.adicCompletionIntegers K)).comp
    (algebraMap (Localization.AtPrime w.asIdeal) (w.adicCompletionIntegers K))
  have hφ : Function.Surjective φ := fun y ↦ by
    obtain ⟨m, hm⟩ := w.residue_algebraMap_adicCompletionIntegers_surjective (K := K) y
    exact ⟨algebraMap R _ m, by
      simpa [φ, w.algebraMap_localization_adicCompletionIntegers,
        w.localizationToCompletionIntegers_algebraMap] using hm⟩
  obtain ⟨g, hg⟩ := GeneralLinearGroup.map_surjective φ hφ (GeneralLinearGroup.map (residue _) u)
  refine ⟨g, ?_⟩
  have hval := congrArg Units.val hg
  simpa [φ, GeneralLinearGroup.val_map_apply, Matrix.map_map,
    w.algebraMap_localization_adicCompletionIntegers] using hval

/-- An invertible matrix over `K` whose image in `GL_ι(K_w)` lies in `GL_ι(𝒪_w)` descends to a
matrix in `GL_ι(R_w)`. -/
theorem exists_gl_localization_of_map_eq (γ : GL ι K)
    (u : GL ι (w.adicCompletionIntegers K))
    (hu : GeneralLinearGroup.map (algebraMap K (w.adicCompletion K)) γ =
      GeneralLinearGroup.map (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) u) :
    ∃ g : GL ι (Localization.AtPrime w.asIdeal),
      GeneralLinearGroup.map (algebraMap (Localization.AtPrime w.asIdeal) K) g = γ ∧
      GeneralLinearGroup.map (w.localizationToCompletionIntegers (K := K)) g = u := by
  have hint (γ' : GL ι K) (u' : GL ι (w.adicCompletionIntegers K))
      (hu' : GeneralLinearGroup.map (algebraMap K (w.adicCompletion K)) γ' =
        GeneralLinearGroup.map
          (algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) u') :
      ∀ a b, (γ' : Matrix ι ι K) a b ∈ (algebraMap (Localization.AtPrime w.asIdeal) K).range :=
    fun a b ↦ (w.isInteger_adicCompletionIntegers_algebraMap_iff ((γ' : Matrix ι ι K) a b)).mp
      ⟨(u' : Matrix ι ι (w.adicCompletionIntegers K)) a b, by
        have h := congrArg (fun M : GL ι (w.adicCompletion K) ↦ M.val a b) hu'
        simpa [GeneralLinearGroup.map_apply] using h.symm⟩
  have hrange : γ ∈ (GeneralLinearGroup.map (n := ι)
      (algebraMap (Localization.AtPrime w.asIdeal) K)).range :=
    (GeneralLinearGroup.mem_range_map_iff_of_injective
      (IsFractionRing.injective (Localization.AtPrime w.asIdeal) K)).mpr
      ⟨hint γ u hu, hint γ⁻¹ u⁻¹ (by rw [map_inv, map_inv, hu])⟩
  obtain ⟨g, hg⟩ := hrange
  refine ⟨g, hg, ?_⟩
  apply GeneralLinearGroup.map_injective
    (f := algebraMap (w.adicCompletionIntegers K) (w.adicCompletion K)) Subtype.val_injective
  rw [← MonoidHom.comp_apply, ← GeneralLinearGroup.map_comp,
    w.algebraMap_comp_localizationToCompletionIntegers (K := K),
    GeneralLinearGroup.map_comp, MonoidHom.comp_apply, hg, hu]

end IsDedekindDomain.HeightOneSpectrum
