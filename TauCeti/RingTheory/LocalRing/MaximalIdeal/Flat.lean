/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Ideal.Cotangent.Basic
import TauCeti.RingTheory.Ideal.Cotangent.BaseChange
import TauCeti.RingTheory.TensorProduct.IsBaseChange

/-!
# Generators of the maximal ideal along flat local homomorphisms

Let `R → S` be a flat homomorphism of local rings under which the maximal ideal `𝔪_R` of `R`
generates the maximal ideal `𝔪_S` of `S`. Then `𝔪_R` and `𝔪_S` have the same minimal number of
generators (`spanFinrank`). When `𝔪_R` is finitely generated, so is `𝔪_S`, one inequality holds
without flatness since images of generators of `𝔪_R` generate `𝔪_S`, and for the other the images
of elements of `𝔪_R` that are linearly independent in `𝔪_R / 𝔪_R²` remain linearly independent in
`𝔪_S / 𝔪_S²`. This follows from base change of cotangent spaces (`Ideal.isBaseChange_mapCotangent`,
`AlgHom.sum_tmul_toCotangent_eq_zero_iff`): a relation modulo `𝔪_S² = (𝔪_R S)²` among them gives a
vanishing element of `S ⊗[R] 𝔪_R / 𝔪_R²`, whose coefficients all lie in `𝔪_R S = 𝔪_S`. When `𝔪_R`
is not finitely generated, faithful flatness implies `𝔪_S` is not finitely generated either, so
both `spanFinrank` values are `0`.

The basic example is the completion of a Noetherian local ring at its maximal ideal, where Mathlib
proves the same equality as `AdicCompletion.spanFinrank_maximalIdeal_eq`.

## Main results

* `TauCeti.IsLocalRing.spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq`: the maximal
  ideals of `R` and `S` have the same minimal number of generators.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing TensorProduct

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [IsLocalRing S]

/-- Along a flat homomorphism of local rings under which the maximal ideal of `R` generates the
maximal ideal of `S`, the two maximal ideals have the same minimal number of generators. -/
theorem spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq [Module.Flat R S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
  have : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_tfae (algebraMap R S)).out 1 3).mpr h.le
  by_cases hfg : (maximalIdeal R).FG
  · have hfgS : (maximalIdeal S).FG := h ▸ hfg.map _
    refine le_antisymm (h ▸ Ideal.spanFinrank_map_le_of_fg _ hfg) ?_
    rw [spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg hfgS,
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace_of_fg hfg]
    have : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.2 hfg
    have : Module.Finite S (maximalIdeal S) := Module.Finite.iff_fg.2 hfgS
    have : Module.Finite (ResidueField R) (CotangentSpace R) := .of_restrictScalars_finite R _ _
    have : Module.Finite (ResidueField S) (CotangentSpace S) := .of_restrictScalars_finite S _ _
    -- Lift a basis of `𝔪_R / 𝔪_R²` to elements `xᵢ ∈ 𝔪_R`.
    let b := Module.finBasis (ResidueField R) (CotangentSpace R)
    choose x hx using fun i ↦ (maximalIdeal R).toCotangent_surjective (b i)
    have hxS (i) : algebraMap R S (x i) ∈ maximalIdeal S :=
      h ▸ Ideal.mem_map_of_mem _ (x i).property
    -- The images of the `xᵢ` in `𝔪_S / 𝔪_S²` are linearly independent.
    suffices LinearIndependent (ResidueField S)
        fun i ↦ (maximalIdeal S).toCotangent ⟨_, hxS i⟩ by
      simpa using this.fintype_card_le_finrank
    refine Fintype.linearIndependent_iff.mpr fun g hg i ↦ ?_
    choose s hs using fun i ↦ residue_surjective (g i)
    have hsum : ∑ i, s i * algebraMap R S (x i) ∈ maximalIdeal S ^ 2 := by
      simp only [← hs, ← ResidueField.algebraMap_eq, algebraMap_smul, ← map_smul, ← map_sum,
        Ideal.toCotangent_eq_zero] at hg
      simpa using hg
    -- By flat base change of cotangent spaces, `∑ sᵢ ⊗ xᵢ` vanishes in `S ⊗[R] 𝔪_R / 𝔪_R²`.
    have hbc := (maximalIdeal R).isBaseChange_mapCotangent S
      (Module.Flat.lTensor_preserves_injective_linearMap _ (maximalIdeal R).injective_subtype)
    have ht := ((Algebra.ofId R S).sum_tmul_toCotangent_eq_zero_iff
      hbc.liftBaseChange_injective .univ s x).mpr (h ▸ hsum)
    -- Its `i`-th coordinate is the residue of `sᵢ`.
    let φ : CotangentSpace R →ₗ[R] ResidueField S :=
      ((Algebra.linearMap (ResidueField R) (ResidueField S)) ∘ₗ b.coord i).restrictScalars R
    rw [← hs]
    simpa [φ, hx, Finsupp.single_apply, Algebra.smul_def] using
      congr(LinearMap.liftBaseChange S φ $ht)
  · have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
    have hfgS : ¬ (maximalIdeal S).FG := fun hS ↦
      hfg (Ideal.FG.of_FG_map_of_faithfullyFlat (S := S) (h.symm ▸ hS))
    rw [Submodule.spanFinrank, Submodule.spanFinrank,
      Cardinal.toNat_eq_zero.2 (.inr (not_lt.1 (Submodule.spanRank_finite_iff_fg.not.2 hfgS))),
      Cardinal.toNat_eq_zero.2 (.inr (not_lt.1 (Submodule.spanRank_finite_iff_fg.not.2 hfg)))]

end TauCeti.IsLocalRing
