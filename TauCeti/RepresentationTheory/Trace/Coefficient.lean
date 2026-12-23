/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.Algebra.ConstMulAction
import TauCeti.LinearAlgebra.Finsupp.LinearCombination
import TauCeti.RepresentationTheory.Semisimple.TraceForm

/-!
# Matrix coefficients as combinations of translates of the character

Let `ρ` be a semisimple representation of a monoid `G` on a finite-dimensional vector space over a
field `k` of characteristic zero. This file proves that each matrix coefficient of `ρ` is a finite
linear combination of right translates of the character: there are `h₁, …, hₙ` in `G` and
`c₁, …, cₙ` in `k` with

  `φ (ρ g) = c₁ χ(g h₁) + ⋯ + cₙ χ(g hₙ)` for all `g`.

The reason is that the trace pairing on the span of the operators `ρ g` is nondegenerate
(`Representation.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero`). Thus each property of functions
that is stable under linear combinations and right translations passes from the character to the
matrix coefficients. For continuity, this is
`Representation.continuous_linearMap_apply_of_continuous_character`, which uses this file.

The application in this file is to finitely generated submodules. Let `k` be an algebra over a ring
`R`, for example an algebraic closure of `ℚ_ℓ` over `ℤ_ℓ`. Assume that right translations on `G`
are continuous. If the character takes values locally in finitely generated
`R`-submodules of `k`, then the matrix coefficients do so as well. This gives the
finite-generation part of the relatively discrete coefficient condition. One must separately
check ℓ-adic continuity in the finite submodule.

## Main results

* `Representation.exists_forall_apply_eq_sum_character_of_nondegenerate` and
  `Representation.exists_forall_apply_eq_sum_character`: the formula for the matrix coefficients.
* `Representation.mem_of_character_mem`: a space of functions that is stable under right
  translations and contains the character contains the matrix coefficients.
* `Representation.exists_fg_eventually_apply_mem` and
  `Representation.exists_fg_eventually_nhds_apply_mem`: values in finitely generated submodules,
  along a filter and locally.

## Provenance

The proof of `Representation.exists_forall_apply_eq_sum_character_of_nondegenerate` is
extracted from the original Tau Ceti proof of
`Representation.continuous_linearMap_apply_of_continuous_character_of_nondegenerate`,
adapted from `New.IsTraceNondeg.continuous_of_trace` (file
`src/Lib/GaloisRep/Pseudocharacter/SemisimpleRepresentations.lean`) in grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Section VIII.1.1 and Proposition VIII.3.8](https://arxiv.org/abs/2102.13459)
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Proposition 11.7.
-/

public section

open Filter Topology

namespace Representation

variable {k G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V)

/-- **The matrix coefficients are linear combinations of translates of the character**, for a
representation with nondegenerate trace pairing on the span of its operators. The characteristic is
arbitrary. -/
theorem exists_forall_apply_eq_sum_character_of_nondegenerate
    (hρ : ∀ f ∈ Submodule.span k (Set.range ρ), (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0)
    (φ : Module.End k V →ₗ[k] k) :
    ∃ c : G →₀ k, ∀ g, φ (ρ g) = c.sum fun h r ↦ r * ρ.character (g * h) := by
  have := finiteDimensional_of_nondegenerate ρ hρ
  let S := Submodule.span k (Set.range ρ)
  let L (h : G) : S →ₗ[k] k := (LinearMap.trace k V ∘ₗ LinearMap.mulRight k (ρ h)).domRestrict S
  have hφ : φ.domRestrict S ∈ Submodule.span k (Set.range L) :=
    FiniteDimensional.mem_span_of_iInf_ker_le_ker fun x hx ↦ by
      simp only [Submodule.mem_iInf, LinearMap.mem_ker] at hx
      simp [hρ x x.property fun g ↦ by simpa [L] using hx g]
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hφ
  refine ⟨c, fun g ↦ ?_⟩
  have h := LinearMap.congr_fun hc ⟨ρ g, Submodule.subset_span ⟨g, rfl⟩⟩
  simpa [LinearMap.finsupp_sum_apply, L, character] using h.symm

section

variable (hn : ∀ f ∈ Submodule.span k (Set.range ρ),
    (∀ g, LinearMap.trace k V (f * ρ g) = 0) → f = 0)

include hn

/-- A subspace containing all right translates of the character contains every matrix
coefficient when the trace pairing is nondegenerate. -/
theorem mem_of_character_mul_mem_of_nondegenerate {S : Submodule k (G → k)}
    (hs : ∀ h, (fun g ↦ ρ.character (g * h)) ∈ S)
    (φ : Module.End k V →ₗ[k] k) : (fun g ↦ φ (ρ g)) ∈ S := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_character_of_nondegenerate hn φ
  have he : (fun g ↦ φ (ρ g)) =
      Finsupp.linearCombination k (fun h g ↦ ρ.character (g * h)) c := by
    funext g
    rw [hc, Finsupp.linearCombination_pi_apply, Finsupp.linearCombination_apply]
    simp only [smul_eq_mul]
  rw [he]
  exact S.linearCombination_mem hs c

/-- **Values in finitely generated submodules, along a filter.** Assume the
trace pairing is nondegenerate. Let `k` be an algebra over `R`. If
each right translate of the character takes values in a finitely generated `R`-submodule of `k`
along the filter `l`, then each matrix coefficient does so. -/
theorem exists_fg_eventually_apply_mem_of_nondegenerate
    (R : Type*) [CommSemiring R] [Algebra R k] {l : Filter G}
    (hl : ∀ h, ∃ M : Submodule R k, M.FG ∧ ∀ᶠ g in l, ρ.character (g * h) ∈ M)
    (φ : Module.End k V →ₗ[k] k) : ∃ N : Submodule R k, N.FG ∧ ∀ᶠ g in l, φ (ρ g) ∈ N := by
  obtain ⟨c, hc⟩ := ρ.exists_forall_apply_eq_sum_character_of_nondegenerate hn φ
  choose M hM hlM using hl
  refine ⟨⨆ h ∈ c.support, Submodule.span R {c h} * M h,
    Submodule.fg_biSup _ _ fun h _ ↦ (Submodule.fg_span_singleton (c h)).mul (hM h), ?_⟩
  filter_upwards [(eventually_all_finset c.support).mpr fun h _ ↦ hlM h] with g hg
  rw [hc, Finsupp.sum]
  exact Submodule.sum_mem_biSup fun h hh ↦
    Submodule.mul_mem_mul (Submodule.mem_span_singleton_self _) (hg h hh)

/-- **Values in finitely generated submodules, locally.** Assume that right translations
on `G` are continuous. If the character of a representation
with nondegenerate trace pairing takes values locally in finitely generated `R`-submodules of `k`,
then each matrix coefficient does so. No topology on `k` is necessary. -/
theorem exists_fg_eventually_nhds_apply_mem_of_nondegenerate
    [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G]
    (R : Type*) [CommSemiring R] [Algebra R k]
    (hρ : ∀ g, ∃ M : Submodule R k, M.FG ∧ ∀ᶠ x in 𝓝 g, ρ.character x ∈ M)
    (φ : Module.End k V →ₗ[k] k) (g : G) :
    ∃ N : Submodule R k, N.FG ∧ ∀ᶠ x in 𝓝 g, φ (ρ x) ∈ N := by
  refine ρ.exists_fg_eventually_apply_mem_of_nondegenerate hn R (fun h ↦ ?_) φ
  obtain ⟨M, hM, hgM⟩ := hρ (g * h)
  have ht : Continuous (fun x : G ↦ x * h) := by
    simpa only [op_smul_eq_mul] using
      (continuous_const_smul (MulOpposite.op h) : Continuous (fun x : G ↦ MulOpposite.op h • x))
  exact ⟨M, hM, ht.continuousAt.eventually hgM⟩

end

variable [CharZero k] [FiniteDimensional k V] [ρ.IsSemisimpleRepresentation]

/-- **The matrix coefficients are linear combinations of translates of the character**, for a
semisimple representation in characteristic zero. -/
theorem exists_forall_apply_eq_sum_character (φ : Module.End k V →ₗ[k] k) :
    ∃ c : G →₀ k, ∀ g, φ (ρ g) = c.sum fun h r ↦ r * ρ.character (g * h) :=
  ρ.exists_forall_apply_eq_sum_character_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) φ

/-- A space of functions on `G` that is stable under right translations and contains the character
of a semisimple representation contains each matrix coefficient of the representation. -/
theorem mem_of_character_mem {S : Submodule k (G → k)}
    (hS : ∀ f ∈ S, ∀ h, (fun g ↦ f (g * h)) ∈ S) (hρ : ρ.character ∈ S)
    (φ : Module.End k V →ₗ[k] k) : (fun g ↦ φ (ρ g)) ∈ S :=
  ρ.mem_of_character_mul_mem_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) (hS _ hρ) φ

/-- **Values in finitely generated submodules, along a filter.** Let `k` be an algebra over `R`. If
each right translate of the character takes values in a finitely generated `R`-submodule of `k`
along the filter `l`, then each matrix coefficient does so. -/
theorem exists_fg_eventually_apply_mem (R : Type*) [CommSemiring R] [Algebra R k] {l : Filter G}
    (hl : ∀ h, ∃ M : Submodule R k, M.FG ∧ ∀ᶠ g in l, ρ.character (g * h) ∈ M)
    (φ : Module.End k V →ₗ[k] k) : ∃ N : Submodule R k, N.FG ∧ ∀ᶠ g in l, φ (ρ g) ∈ N :=
  ρ.exists_fg_eventually_apply_mem_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) R hl φ

/-- **Values in finitely generated submodules, locally.** Assume that right translations
on `G` are continuous. If the character of a semisimple
representation takes values locally in finitely generated `R`-submodules of `k`,
then each matrix coefficient does so. No topology on `k` is necessary. -/
theorem exists_fg_eventually_nhds_apply_mem [TopologicalSpace G] [ContinuousConstSMul Gᵐᵒᵖ G]
    (R : Type*) [CommSemiring R] [Algebra R k]
    (hρ : ∀ g, ∃ M : Submodule R k, M.FG ∧ ∀ᶠ x in 𝓝 g, ρ.character x ∈ M)
    (φ : Module.End k V →ₗ[k] k) (g : G) :
    ∃ N : Submodule R k, N.FG ∧ ∀ᶠ x in 𝓝 g, φ (ρ x) ∈ N :=
  ρ.exists_fg_eventually_nhds_apply_mem_of_nondegenerate
    (fun _ hf h ↦ ρ.eq_zero_of_mem_span_of_forall_trace_mul_eq_zero hf h) R hρ φ g

end Representation
