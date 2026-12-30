/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Completion
public import Mathlib.RingTheory.Valuation.Discrete.IsDiscreteValuationRing
import Mathlib.GroupTheory.ArchimedeanDensely
import Mathlib.Topology.UniformSpace.CompleteSeparated
import TauCeti.RingTheory.Valuation.ValuationRing.Basic
import TauCeti.Topology.Algebra.Valued.WithVal

/-!
# The image of an adic completion in a discretely valued field

When an embedding of a completed field restricts to a local map of valuation rings, the
completed field identifies with the closure of the original field in the target. In particular
this identifies the subfield of a splitting modular system obtained by completing a cyclotomic
field. The target need not be algebraic over the completed field, or even complete.
-/

public section

namespace IsDedekindDomain.HeightOneSpectrum

open IsDiscreteValuationRing WithZero

variable {A E R K : Type*} [CommRing A] [IsDedekindDomain A]
  [Field E] [Algebra A E] [IsFractionRing A E]
  [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  (v : HeightOneSpectrum A) {f : v.adicCompletion E →+* K}
  {g : v.adicCompletionIntegers E →+* R} [IsLocalHom g]
  (h : (algebraMap R K).comp g = f.comp (algebraMap (v.adicCompletionIntegers E) _))

local notation "w" => valuation K (maximalIdeal R)

include h

/-- The target valuation restricts to a valuation equivalent to the completed valuation.
In particular the inverse image of the target valuation ring is the valuation ring of the
completion, even for a ramified embedding. -/
theorem isEquiv_comap_of_isLocalHom :
    ((w).comap f).IsEquiv (Valued.v : Valuation (v.adicCompletion E) ℤᵐ⁰) := by
  let : Algebra (v.adicCompletion E) K := f.toAlgebra
  let : Algebra (v.adicCompletionIntegers E) R := g.toAlgebra
  have : IsLocalHom (algebraMap (v.adicCompletionIntegers E) R) := ‹IsLocalHom g›
  refine Valuation.isEquiv_of_val_le_one fun x ↦ ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · obtain ⟨a, rfl⟩ := TauCeti.ValuationRing.isInteger_of_isInteger_algebraMap
      (R := v.adicCompletionIntegers E) (K := v.adicCompletion E)
      (IsFractionRing.injective R K) h (exists_lift_of_le_one hx)
    exact a.property
  · let a : v.adicCompletionIntegers E := ⟨x, hx⟩
    have ha := DFunLike.congr_fun h a
    rw [RingHom.comp_apply, RingHom.comp_apply, ValuationSubring.algebraMap_apply] at ha
    rw [Valuation.comap_apply, ← ha]
    exact valuation_le_one _ _

/-- A field embedding compatible with a local map on the valuation rings is a uniform
embedding for the valuation topologies. -/
theorem isUniformEmbedding_of_isLocalHom :
    IsUniformEmbedding (WithVal.toVal w ∘ f) := by
  have he := v.isEquiv_comap_of_isLocalHom h
  have hu := Valuation.isUniformInducing_withValMap Valued.v w f he
  have hc : ∀ r : K, r ≠ 0 → ∃ a, a ≠ 0 ∧ (w) (f a) ≤ (w) r := by
    intro r hr
    obtain ⟨a, ha⟩ := v.valuedAdicCompletion_surjective E (WithZero.exp (-1))
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp [exp_ne_zero.symm] at ha
    have hlt : (w) (f a) < 1 := he.lt_one_iff_lt_one.mpr (by rw [ha]; simp)
    obtain ⟨n, hn⟩ := exists_pow_lt₀ hlt (Units.mk0 ((w) r) ((w).ne_zero_iff.mpr hr))
    exact ⟨a ^ n, pow_ne_zero _ ha0, by rw [map_pow, map_pow]; exact hn.le⟩
  exact IsUniformInducing.isUniformEmbedding <| (hu hc).comp
    (WithVal.uniformEquiv rfl Valuation.IsEquiv.refl).symm.isUniformInducing

/-- The closure of the original field in the target is precisely the image of its completion. -/
theorem closure_range_eq_range_adicCompletion :
    closure (Set.range (WithVal.toVal w ∘ f ∘ algebraMap E (v.adicCompletion E))) =
      Set.range (WithVal.toVal w ∘ f) := by
  have hc := (v.isUniformEmbedding_of_isLocalHom h).isClosedEmbedding
  rw [← Function.comp_assoc, Set.range_comp, hc.closure_image_eq,
    (v.denseRange_algebraMap E).closure_range, Set.image_univ]

/-- Intersecting the closure with the target DVR recovers exactly the image of the
completed valuation ring. This preimage formulation lets one test membership in the
image of the local map without choosing a lift to the completed field. -/
theorem preimage_closure_range_eq_range_adicCompletionIntegers :
    (WithVal.toVal w ∘ algebraMap R K) ⁻¹'
      closure (Set.range (WithVal.toVal w ∘ f ∘ algebraMap E (v.adicCompletion E))) =
        Set.range g := by
  rw [v.closure_range_eq_range_adicCompletion h]
  ext r
  simp only [Set.mem_preimage, Set.mem_range, Function.comp_apply,
    (WithVal.toVal_injective w).eq_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hx' : Valued.v x ≤ 1 := (v.isEquiv_comap_of_isLocalHom h).le_one_iff_le_one.mp
      (by rw [Valuation.comap_apply, hx]; exact valuation_le_one _ _)
    let a : v.adicCompletionIntegers E := ⟨x, hx'⟩
    refine ⟨a, IsFractionRing.injective R K ?_⟩
    exact (DFunLike.congr_fun h a).trans hx
  · rintro ⟨a, rfl⟩
    exact ⟨a, (DFunLike.congr_fun h a).symm⟩

end IsDedekindDomain.HeightOneSpectrum
