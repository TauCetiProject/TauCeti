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
after reduction modulo the parameter, and more generally modulo any generator of a power of a
finitely generated completion ideal. This lets us transfer statements about a complex
reduced modulo `w` to the reduction of its `(w)`-adic completion.

## Main results

* `QuotSMulTop.map_adicCompletionOf_bijective` gives the bijection for any module.
* `QuotSMulTop.map_adicCompletionOf_naturality` gives compatibility with linear maps for
  any completion ideal and any reduction parameter.
* `AdicCompletion.evalQuotSMulTopEquiv`: for a finitely generated ideal `I` and a generator `s` of
  `I ^ n`, such as `ϖ ^ n` for `I = (ϖ)`, the reduction of the `I`-adic completion modulo `s` is
  that of the module.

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

namespace AdicCompletion

open Submodule

variable {R : Type*} [CommRing R] {I : Ideal R}

/-- **Reduction of an adic completion modulo a generator of a power of the ideal.** For a finitely
generated ideal `I` and `s` generating `I ^ n`, evaluation identifies `M̂ ⧸ s M̂` with `M ⧸ s M`,
where `M̂` is the `I`-adic completion. This is `AdicCompletion.evalQuotientEquiv` for a principal
power of `I`, such as `(ϖ) ^ n = (ϖ ^ n)`. -/
noncomputable def evalQuotSMulTopEquiv (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    {s : R} {n : ℕ} (hs : Ideal.span {s} = I ^ n) :
    QuotSMulTop s (AdicCompletion I M) ≃ₗ[R] QuotSMulTop s M :=
  quotEquivOfEq _ _ (by rw [← hs, ideal_span_singleton_smul]) ≪≫ₗ evalQuotientEquiv hI M n ≪≫ₗ
    quotEquivOfEq _ _ (by rw [← hs, ideal_span_singleton_smul])

/-- On representatives `AdicCompletion.evalQuotSMulTopEquiv` is evaluation at level `n`. -/
@[simp]
theorem evalQuotSMulTopEquiv_mk (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    {s : R} {n : ℕ} (hs : Ideal.span {s} = I ^ n) (x : AdicCompletion I M) :
    evalQuotSMulTopEquiv hI M hs (Submodule.Quotient.mk x) =
      quotEquivOfEq _ _ (by rw [← hs, ideal_span_singleton_smul]) (eval I M n x) := by
  rw [evalQuotSMulTopEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, quotEquivOfEq_mk,
    evalQuotientEquiv_mk]

/-- The inverse of `AdicCompletion.evalQuotSMulTopEquiv` sends the class of `m` to the class of its
image in the completion. -/
@[simp]
theorem evalQuotSMulTopEquiv_symm_mk (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    {s : R} {n : ℕ} (hs : Ideal.span {s} = I ^ n) (m : M) :
    (evalQuotSMulTopEquiv hI M hs).symm (Submodule.Quotient.mk m) =
      Submodule.Quotient.mk (of I M m) := by
  rw [LinearEquiv.symm_apply_eq, evalQuotSMulTopEquiv_mk, eval_of, mkQ_apply, quotEquivOfEq_mk]

/-- `AdicCompletion.evalQuotSMulTopEquiv` sends the class of the image of `m` in the completion to
the class of `m`. -/
theorem evalQuotSMulTopEquiv_mk_of (hI : I.FG) (M : Type*) [AddCommGroup M] [Module R M]
    {s : R} {n : ℕ} (hs : Ideal.span {s} = I ^ n) (m : M) :
    evalQuotSMulTopEquiv hI M hs (Submodule.Quotient.mk (of I M m)) = Submodule.Quotient.mk m := by
  rw [evalQuotSMulTopEquiv_mk, eval_of, mkQ_apply, quotEquivOfEq_mk]

end AdicCompletion
