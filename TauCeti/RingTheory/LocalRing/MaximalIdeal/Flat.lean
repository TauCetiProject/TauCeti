/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.SpanRank
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.Algebra.Module.SpanRankOperations
import Mathlib.RingTheory.Finiteness.Descent
import TauCeti.RingTheory.Ideal.TensorProduct
import TauCeti.RingTheory.Spectrum.Prime.FiberDimension

/-!
# Generators of ideals along faithfully flat extensions of local rings

Let `R` be a local ring and `S` a faithfully flat `R`-algebra, for instance a flat local
homomorphism `R → S` of local rings. Then an ideal `I` of `R` and its extension `I S` have the same
minimal number of generators (`Submodule.spanFinrank`). When `I` is finitely generated, images of
generators of `I` generate `I S`. Conversely, let `K` be the residue field of `S` at a maximal ideal
containing `𝔪_R S`, which is a proper ideal by faithful flatness. By flatness, the fibres of `I` and
`I S` at `K` have the same dimension (`Ideal.finrank_tensor_map_of_flat`), which is the minimal
number of generators of `I` by Nakayama's lemma (`Module.spanFinrank_top_eq_finrank_tensorProduct`)
and at most that of `I S`. When `I` is not finitely generated, neither is `I S`, so both
`spanFinrank` values are `0`.

In particular, if `R → S` is a flat homomorphism of local rings under which the maximal ideal `𝔪_R`
of `R` generates the maximal ideal `𝔪_S` of `S`, then `𝔪_R` and `𝔪_S` have the same minimal number
of generators. The basic example is the completion of a Noetherian local ring at its maximal ideal,
where Mathlib proves the same equality as `AdicCompletion.spanFinrank_maximalIdeal_eq`.

## Main results

* `Ideal.spanFinrank_map_eq_of_faithfullyFlat`: an ideal of a local ring `R` and its extension to a
  faithfully flat `R`-algebra have the same minimal number of generators.
* `TauCeti.IsLocalRing.spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq`: the maximal
  ideals of `R` and `S` have the same minimal number of generators.
-/

public section

open IsLocalRing

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing R]

variable (S) in
/-- An ideal of a local ring `R` and its extension to a faithfully flat `R`-algebra `S` have the
same minimal number of generators. -/
theorem Ideal.spanFinrank_map_eq_of_faithfullyFlat [Module.FaithfullyFlat R S] (I : Ideal R) :
    (I.map (algebraMap R S)).spanFinrank = I.spanFinrank := by
  by_cases hI : I.FG
  · refine le_antisymm (Ideal.spanFinrank_map_le_of_fg _ hI) ?_
    -- Compare the fibres at the residue field of a maximal ideal of `S` containing `𝔪_R S`.
    have hne : (maximalIdeal R).map (algebraMap R S) ≠ ⊤ := fun h ↦
      (maximalIdeal.isMaximal R).ne_top <| by
        rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) (maximalIdeal R), h, comap_top]
    obtain ⟨n, _, hn⟩ := Ideal.exists_le_maximal _ hne
    let : Field (S ⧸ n) := Ideal.Quotient.field n
    have : IsLocalHom (algebraMap R (S ⧸ n)) := ⟨fun r hr ↦ by_contra fun h ↦ hr.ne_zero <|
      Ideal.Quotient.eq_zero_iff_mem.2 (hn (Ideal.mem_map_of_mem _ ((mem_maximalIdeal r).2 h)))⟩
    have : Module.Finite R I := Module.Finite.iff_fg.2 hI
    rw [← Submodule.spanFinrank_top I, Module.spanFinrank_top_eq_finrank_tensorProduct I (S ⧸ n),
      ← I.finrank_tensor_map_of_flat (S := S), Module.finrank_eq_spanFinrank_of_free]
    exact TensorProduct.spanFinrank_top_le_of_fg _ (hI.map _)
  · rw [Submodule.spanFinrank_of_not_fg hI,
      Submodule.spanFinrank_of_not_fg fun h ↦ hI (Ideal.FG.of_FG_map_of_faithfullyFlat h)]

namespace TauCeti.IsLocalRing

/-- Along a flat homomorphism of local rings under which the maximal ideal of `R` generates the
maximal ideal of `S`, the two maximal ideals have the same minimal number of generators. -/
theorem spanFinrank_maximalIdeal_eq_of_flat_of_map_maximalIdeal_eq [IsLocalRing S] [Module.Flat R S]
    (h : (maximalIdeal R).map (algebraMap R S) = maximalIdeal S) :
    (maximalIdeal S).spanFinrank = (maximalIdeal R).spanFinrank := by
  have : IsLocalHom (algebraMap R S) := ((local_hom_tfae (algebraMap R S)).out 1 3).mpr h.le
  have : Module.FaithfullyFlat R S := .of_flat_of_isLocalHom
  rw [← h, Ideal.spanFinrank_map_eq_of_faithfullyFlat]

end TauCeti.IsLocalRing
