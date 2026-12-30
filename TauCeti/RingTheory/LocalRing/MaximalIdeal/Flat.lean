/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRankOperations
public import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension

/-!
# Generators of the maximal ideal along flat local homomorphisms

Let `R → S` be a flat homomorphism of local rings under which the maximal ideal `𝔪_R` of `R`
generates the maximal ideal `𝔪_S` of `S`. Then `𝔪_R` and `𝔪_S` have the same minimal number of
generators (`spanFinrank`). When `𝔪_R` is finitely generated, so is `𝔪_S`, and by Nakayama's lemma
(`Module.spanFinrank_top_eq_finrank_tensorProduct`) their minimal numbers of generators are the
dimensions of their fibres at the residue field of `S`. These agree, since by flatness `𝔪_S = 𝔪_R S`
is the base change of `𝔪_R` (`Ideal.finrank_tensor_map_of_flat`). When `𝔪_R` is not finitely
generated, faithful flatness implies `𝔪_S` is not finitely generated either, so both `spanFinrank`
values are `0`.

The basic example is the completion of a Noetherian local ring at its maximal ideal, where Mathlib
proves the same equality as `AdicCompletion.spanFinrank_maximalIdeal_eq`.

## Main results

* `TauCeti.IsLocalRing.spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq`: the maximal
  ideals of `R` and `S` have the same minimal number of generators.
-/

public section

namespace TauCeti.IsLocalRing

open _root_.IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R] [IsLocalRing S]

/-- Along a flat homomorphism of local rings under which the maximal ideal of `R` generates the
maximal ideal of `S`, the two maximal ideals have the same minimal number of generators. -/
theorem spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq [Module.Flat R S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
  have : IsLocalHom (algebraMap R S) :=
    ((IsLocalRing.local_hom_tfae (algebraMap R S)).out 1 3).mpr h.le
  by_cases hfg : (maximalIdeal R).FG
  · have : Module.Finite R (maximalIdeal R) := Module.Finite.iff_fg.2 hfg
    have : Module.Finite S (maximalIdeal S) := Module.Finite.iff_fg.2 (h ▸ hfg.map _)
    have : IsLocalHom (algebraMap S (ResidueField S)) := inferInstanceAs (IsLocalHom (residue S))
    have : IsLocalHom (algebraMap R (ResidueField S)) := by
      rw [IsScalarTower.algebraMap_eq R S (ResidueField S)]
      exact RingHom.isLocalHom_comp _ _
    have hfib := Ideal.finrank_tensor_map_of_flat (S := S) (F := ResidueField S) (maximalIdeal R)
    rw [h] at hfib
    rw [← Submodule.spanFinrank_top, ← Submodule.spanFinrank_top (maximalIdeal R),
      Module.spanFinrank_top_eq_finrank_tensorProduct _ (ResidueField S),
      Module.spanFinrank_top_eq_finrank_tensorProduct _ (ResidueField S), hfib]
  · have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
    have hfgS : ¬ (maximalIdeal S).FG := fun hS ↦
      hfg (Ideal.FG.of_FG_map_of_faithfullyFlat (S := S) (h.symm ▸ hS))
    rw [Submodule.spanFinrank_of_not_fg hfg, Submodule.spanFinrank_of_not_fg hfgS]

end TauCeti.IsLocalRing
