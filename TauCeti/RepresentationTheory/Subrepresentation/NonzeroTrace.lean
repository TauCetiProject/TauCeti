/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace

/-!
# Nonzero-trace hypotheses around a vector on subrepresentations

For a representation `ρ` of a monoid `G` on an `R`-module `V`, we define
`Representation.HasNonzeroTraceAround ρ T Y f` requiring `T` to have nonzero trace on `Y ⊓ W` for
every subrepresentation `W ∋ f` with `Y ⊓ W` finitely generated and `T`-invariant. Assuming
`HasNonzeroTraceAround ρ T Y f`, a subrepresentation `V₀ ∋ f` with `Y ⊓ V₀` Noetherian, and
`T`-invariance of the resulting intersection, we deduce that `T` has nonzero trace on
`Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)` for any family `S` of `ρ`-commuting operators
with `f ∈ (S i).genEigenspace (ev i) (k i)`.

## Main definitions & results

* `Representation.HasNonzeroTraceAround`, `Representation.hasNonzeroTraceAround_iff`,
  `Representation.HasNonzeroTraceAround.trace_restrict_ne_zero`: nonzero-trace hypothesis around
  `f` on `Y` and its characterizing lemmas.
* `Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero`: assuming
  `HasNonzeroTraceAround ρ T Y f`, a subrepresentation `V₀ ∋ f` with `Y ⊓ V₀` Noetherian, and
  `T`-invariance of `Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)`, deduces nonzero trace of `T`
  on that intersection.

## Provenance

Adapted and generalized from `New.HasNonzeroTraceAround` and
`New.trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround` in
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Representation

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- `T` has nonzero trace around `f` on `Y` for `ρ` if for every subrepresentation `W ∋ f` with
`Y ⊓ W` finitely generated and `T`-invariant, `T` restricted to `Y ⊓ W` has nonzero trace. -/
def HasNonzeroTraceAround (ρ : Representation R G V) (T : Module.End R V)
    (Y : Submodule R V) (f : V) : Prop :=
  ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite R ↥(Y ⊓ W.toSubmodule) →
    ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
      LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0

/-- Characterization of `Representation.HasNonzeroTraceAround`. -/
theorem hasNonzeroTraceAround_iff {ρ : Representation R G V} {T : Module.End R V}
    {Y : Submodule R V} {f : V} :
    ρ.HasNonzeroTraceAround T Y f ↔
      ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite R ↥(Y ⊓ W.toSubmodule) →
        ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
          LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0 :=
  Iff.rfl

/-- Applying `HasNonzeroTraceAround` to a specific subrepresentation `W ∋ f` with `Y ⊓ W` finitely
generated and `T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_ne_zero {ρ : Representation R G V}
    {T : Module.End R V} {Y : Submodule R V} {f : V} (h : ρ.HasNonzeroTraceAround T Y f)
    (W : Subrepresentation ρ) (hf : f ∈ W) [hfin : Module.Finite R ↥(Y ⊓ W.toSubmodule)]
    (h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule) :
    LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0 :=
  h W hf hfin h_maps

/-- If `T` has nonzero trace around `f` on `Y`, `V₀ ∋ f` is a subrepresentation with `Y ⊓ V₀`
Noetherian, and `S` is a family of `ρ`-commuting endomorphisms with
`f ∈ (S i).genEigenspace (ev i) (k i)`, then `T` has nonzero trace on
`Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)` whenever this submodule is `T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero
    {ρ : Representation R G V} {T : Module.End R V} {Y : Submodule R V} {f : V}
    (h_trace : ρ.HasNonzeroTraceAround T Y f) {V₀ : Subrepresentation ρ} (hf₀ : f ∈ V₀)
    [IsNoetherian R ↥(Y ⊓ V₀.toSubmodule)] {ι : Type*} {S : ι → Module.End R V}
    (hS : ∀ i g, Commute (S i) (ρ g)) {ev : ι → R} {k : ι → ℕ∞}
    (hf : ∀ i, f ∈ (S i).genEigenspace (ev i) (k i))
    (h_maps : ∀ x ∈ Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i),
      T x ∈ Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)) :
    LinearMap.trace R ↥(Y ⊓ V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i))
      (T.restrict h_maps) ≠ 0 := by
  let W : Subrepresentation ρ :=
    { toSubmodule := V₀.toSubmodule ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)
      apply_mem_toSubmodule := fun g _ hx ↦
        ⟨V₀.apply_mem_toSubmodule g hx.left, (Submodule.mem_iInf _).mpr fun i ↦ by
          have hi := (Submodule.mem_iInf _).mp hx.right i
          rw [← toSubmodule_genEigenspaceSubrepresentation ρ (hS i) (ev i) (k i)] at hi ⊢
          exact (ρ.genEigenspaceSubrepresentation (hS i) (ev i) (k i)).apply_mem_toSubmodule g hi⟩ }
  have hle : Y ⊓ W.toSubmodule ≤ Y ⊓ V₀.toSubmodule := inf_le_inf_left Y inf_le_left
  have : Module.Finite R ↥(Y ⊓ W.toSubmodule) := (isNoetherian_of_le hle).finite
  revert h_maps
  rw [inf_assoc Y V₀.toSubmodule _]
  exact h_trace.trace_restrict_ne_zero W ⟨hf₀, (Submodule.mem_iInf _).mpr hf⟩

end Representation
