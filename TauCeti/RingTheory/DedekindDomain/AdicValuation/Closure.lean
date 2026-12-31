/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.Topology.Algebra.Valued.WithVal

/-!
# The image of an adic completion in a valued field of rank one

When an embedding of a completed field restricts to a local map of valuation rings, the
completed field identifies with the closure of the original field in the target. In particular
this identifies the subfield of a splitting modular system obtained by completing a cyclotomic
field. The target need not be algebraic over the completed field, or even complete.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

variable {A E R K : Type*} [CommRing A] [IsDedekindDomain A]
  [Field E] [Algebra A E] [IsFractionRing A E]
  [CommRing R] [Field K] [Algebra R K]
  {Λ₀ : Type*} [LinearOrderedCommGroupWithZero Λ₀]
  {w : Valuation K Λ₀} [MulArchimedean w.ValueGroup₀] (hw : w.Integers R)
  (v : HeightOneSpectrum A) {f : v.adicCompletion E →+* K}
  {g : v.adicCompletionIntegers E →+* R} [IsLocalHom g]
  (h : (algebraMap R K).comp g = f.comp (algebraMap (v.adicCompletionIntegers E) _))

include hw h

/-- A field embedding compatible with a local map on the valuation rings is a uniform
embedding for the valuation topologies. -/
theorem isUniformEmbedding_of_isLocalHom :
    IsUniformEmbedding (WithVal.toVal w ∘ f) :=
  Valuation.isUniformEmbedding_toVal_comp_of_isEquiv w f <|
    (adicCompletionIntegers.integers E v).isEquiv_comap_of_isLocalHom hw h

/-- The closure of the original field in the target is precisely the image of its completion. -/
theorem closure_range_eq_range_adicCompletion :
    closure (Set.range (WithVal.toVal w ∘ f ∘ algebraMap E (v.adicCompletion E))) =
      Set.range (WithVal.toVal w ∘ f) := by
  have hc := (v.isUniformEmbedding_of_isLocalHom hw h).isClosedEmbedding
  rw [← Function.comp_assoc, Set.range_comp, hc.closure_image_eq,
    (v.denseRange_algebraMap E).closure_range, Set.image_univ]

/-- Intersecting the closure with the target valuation ring recovers exactly the image of the
completed valuation ring. This preimage formulation lets one test membership in the
image of the local map without choosing a lift to the completed field. -/
theorem preimage_closure_range_eq_range_adicCompletionIntegers :
    (WithVal.toVal w ∘ algebraMap R K) ⁻¹'
      closure (Set.range (WithVal.toVal w ∘ f ∘ algebraMap E (v.adicCompletion E))) =
        Set.range g := by
  rw [v.closure_range_eq_range_adicCompletion hw h]
  ext r
  simp only [Set.mem_preimage, Set.mem_range, Function.comp_apply,
    (WithVal.toVal_injective w).eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    have he := (adicCompletionIntegers.integers E v).isEquiv_comap_of_isLocalHom hw h
    have hx' : Valued.v x ≤ 1 := he.le_one_iff_le_one.mp
      (by rw [Valuation.comap_apply, hx]; exact hw.map_le_one r)
    obtain ⟨a, rfl⟩ := (adicCompletionIntegers.integers E v).exists_of_le_one hx'
    refine ⟨a, hw.hom_inj ?_⟩
    exact (DFunLike.congr_fun h a).trans hx
  · rintro ⟨a, rfl⟩
    exact ⟨algebraMap _ _ a, (DFunLike.congr_fun h a).symm⟩

end IsDedekindDomain.HeightOneSpectrum
