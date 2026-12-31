/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Functoriality
import Mathlib.RingTheory.AdicCompletion.Completeness
import TauCeti.RingTheory.AdicCompletion.Reduction
import TauCeti.RingTheory.Almost.Reduction
import TauCeti.RingTheory.AdicCompletion.Regular.Basic

/-!
# Almost exactness after principal-adic completion

This file passes almost exactness at a term of a complex to its `(w)`-adic completion.
The result applies to the study of Čech complexes of completed perfections and needs no
finiteness or Noetherian hypotheses. For `A → B → C` with maps `f` and `g`, the condition
`I • ker g ≤ range f` says that the ideal `I` kills the homology at `B`.

## Main result

* `TauCeti.Almost.smul_ker_le_range_adicCompletion_map`: if an idempotent ideal kills the
  homology at both middle terms of a four-term complex and the parameter acts injectively
  on the last two terms, the ideal kills the homology at the first middle term after
  completion at the parameter.

## References

* P. Scholze, *Perfectoid spaces*, §6, proof of Proposition 6.11.
* For comparison modulo the parameter, see
  `QuotSMulTop.map_adicCompletionOf_bijective` and
  `QuotSMulTop.map_adicCompletionOf_naturality` in
  `TauCeti.RingTheory.AdicCompletion.Reduction`.
* AI assistance: OpenAI Codex (gpt-6.2-sol, medium).
-/

public section

namespace TauCeti.Almost

open LinearMap Submodule
open scoped Pointwise

/-- Let `A → B → C → D` be a complex of modules over a commutative ring `V` and let `I` be an
idempotent ideal. If `I` kills the homology at `B` and `C` and `w` is regular on `C` and `D`,
then `I` kills the homology at the completion of `B` in the `(w)`-adic completion of the complex. -/
theorem smul_ker_le_range_adicCompletion_map {V : Type*} [CommRing V] {I : Ideal V}
    {A : Type*} {B : Type*} {C : Type*} {D : Type*}
    [AddCommGroup A] [Module V A] [AddCommGroup B] [Module V B]
    [AddCommGroup C] [Module V C] [AddCommGroup D] [Module V D]
    (hI : IsIdempotentElem I) (w : V) (hwC : IsSMulRegular C w) (hwD : IsSMulRegular D w)
    {f : A →ₗ[V] B} {g : B →ₗ[V] C} {k : C →ₗ[V] D}
    (hgf : g ∘ₗ f = 0) (hkg : k ∘ₗ g = 0)
    (hB : I • ker g ≤ range f) (hC : I • ker k ≤ range g) :
    I • ker ((AdicCompletion.map (Ideal.span {w}) g).restrictScalars V) ≤
      range ((AdicCompletion.map (Ideal.span {w}) f).restrictScalars V) := by
  have hJ : (Ideal.span {w}).FG := fg_span_singleton w
  have : IsAdicComplete (Ideal.span {w}) (AdicCompletion (Ideal.span {w}) A) :=
    AdicCompletion.isAdicComplete hJ
  have : IsAdicComplete (Ideal.span {w}) (AdicCompletion (Ideal.span {w}) B) :=
    AdicCompletion.isAdicComplete hJ
  refine smul_ker_le_range_of_quotSMulTop hI w hwC.adicCompletion ?_ ?_
  · rw [← restrictScalars_comp, AdicCompletion.map_comp, hgf, AdicCompletion.map_zero,
      restrictScalars_zero]
  have hred := smul_ker_quotSMulTop_le_range hI w hwD hkg hB hC
  refine smul_le.2 fun r hr x hx ↦ ?_
  obtain ⟨y, rfl⟩ := (QuotSMulTop.map_adicCompletionOf_bijective w B).2 x
  have hy : y ∈ ker (QuotSMulTop.map w g) := by
    rw [mem_ker] at hx ⊢
    apply (QuotSMulTop.map_adicCompletionOf_bijective w C).1
    rw [map_zero, ← comp_apply,
      ← QuotSMulTop.map_adicCompletionOf_naturality (Ideal.span {w}) w g, comp_apply]
    exact hx
  obtain ⟨z, hz⟩ := hred (smul_mem_smul hr hy)
  refine ⟨QuotSMulTop.map w (AdicCompletion.of (Ideal.span {w}) A) z, ?_⟩
  rw [← comp_apply,
    QuotSMulTop.map_adicCompletionOf_naturality (Ideal.span {w}) w f, comp_apply, hz, map_smul]

end TauCeti.Almost
