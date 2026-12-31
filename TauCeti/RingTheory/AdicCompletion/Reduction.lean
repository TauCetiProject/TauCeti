/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.QuotSMulTop
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Reduction modulo the parameter of a principal-adic completion

The canonical map from a module to its principal-adic completion gives a natural bijection
after reduction modulo the parameter. This lets us transfer statements about a complex
reduced modulo `w` to the reduction of its `(w)`-adic completion.

## Main results

* `QuotSMulTop.map_adicCompletionOf_bijective` gives the bijection for any module.
* `QuotSMulTop.map_adicCompletionOf_naturality` gives compatibility with linear maps for
  any completion ideal and any reduction parameter.

## References

* The bijectivity proof adapts the argument in
  `IsSMulRegular.bijective_smul_quotient_range_adicCompletionOf` in
  `TauCeti.RingTheory.AdicCompletion.Regular.Reduction`.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

namespace QuotSMulTop

open LinearMap Submodule
open scoped Pointwise

/-- The map from a module to its `(w)`-adic completion is bijective modulo `w`. -/
theorem map_adicCompletionOf_bijective {V : Type*} [CommRing V] (w : V)
    (M : Type*) [AddCommGroup M] [Module V M] :
    Function.Bijective (map w (AdicCompletion.of (Ideal.span {w}) M)) := by
  refine ⟨map_injective_iff_comap_smul_top_le.mpr ?_,
    map_surjective_iff_range_sup_smul_top_eq_top.mpr ?_⟩
  · simpa only [ideal_span_singleton_smul] using
      AdicCompletion.comap_of_smul_top_le (fg_span_singleton w) M
  · simpa only [ideal_span_singleton_smul] using
      AdicCompletion.range_of_sup_smul_top_eq_top (fg_span_singleton w) M

/-- Reduction modulo `w` of the map to the `J`-adic completion commutes with every linear map
and its completion, with scalars restricted to the original ring. -/
theorem map_adicCompletionOf_naturality {V : Type*} [CommRing V] (J : Ideal V) (w : V)
    {M : Type*} {N : Type*} [AddCommGroup M] [Module V M]
    [AddCommGroup N] [Module V N] (u : M →ₗ[V] N) :
    map w ((AdicCompletion.map J u).restrictScalars V) ∘ₗ
      map w (AdicCompletion.of J M) =
        map w (AdicCompletion.of J N) ∘ₗ map w u := by
  rw [← QuotSMulTop.map_comp, ← QuotSMulTop.map_comp]
  apply congrArg (QuotSMulTop.map w)
  apply LinearMap.ext
  intro x
  rw [comp_apply, restrictScalars_apply, AdicCompletion.map_of, comp_apply]

end QuotSMulTop
