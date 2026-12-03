/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RepresentationTheory.HeckeOperator
public import TauCeti.RepresentationTheory.Subrepresentation
import TauCeti.RepresentationTheory.Subrepresentation.GenEigenspace

/-!
# Generalized eigenspaces and nonzero-trace hypotheses for Hecke operators

For a representation `ρ` of a monoid `G` on an `R`-module `V`, we define
`Representation.HasNonzeroTraceAround ρ T Y f` requiring `T` to have nonzero trace on `Y ⊓ W` for
every subrepresentation `W ∋ f` with `Y ⊓ W` finitely generated and `T`-invariant, and show that
when `Y ⊓ V₀` is Noetherian, `T` has nonzero trace on
`Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)` for any family `S` of `ρ`-commuting operators
with `f ∈ (S i).genEigenspace (ev i) (k i)`. For a group `G` and subgroup `K`, we define
`Representation.heckeMaxGenEigenspace` and `Representation.HasHeckeEigenvector` and apply this
result to combined families of Hecke and `ρ`-commuting operators.

## Main definitions & results

* `Representation.HasNonzeroTraceAround`, `Representation.hasNonzeroTraceAround_iff`,
  `Representation.HasNonzeroTraceAround.trace_restrict_ne_zero`: nonzero-trace hypothesis around
  `f` on `Y` and its characterizing lemmas.
* `Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero`: deduces
  nonzero trace of `T` on `Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)` when `Y ⊓ V₀` is
  Noetherian.
* `Representation.heckeMaxGenEigenspace`, `Representation.mem_heckeMaxGenEigenspace`,
  `Representation.HasHeckeEigenvector`,
  `Representation.HasHeckeEigenvector.mem_heckeMaxGenEigenspace`: joint maximal generalized Hecke
  eigenspaces and nonzero joint Hecke eigenvectors.
* `Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_maxGenEigenspace_sum_ne_zero`:
  deduces nonzero trace of `T` on the combined joint maximal generalized eigenspace of Hecke and
  `ρ`-commuting operators inside `weightSpace (ρ.comp K.subtype) 1 ⊓ V₀`.

## Provenance

Adapted and generalized from `New.heckeGenEigenspace`, `New.mem_heckeGenEigenspace`,
`New.HasNonzeroTraceAround`, `New.IsHeckeEigenvector`, and
`New.trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround` in
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Representation

section Monoid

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
        ⟨V₀.apply_mem_toSubmodule g hx.left, (Submodule.mem_iInf _).mpr fun i ↦
          Subrepresentation.mem_genEigenspace.mp
            ((Subrepresentation.genEigenspace ρ (hS i) (ev i) (k i)).apply_mem_toSubmodule g
              (Subrepresentation.mem_genEigenspace.mpr ((Submodule.mem_iInf _).mp hx.right i)))⟩ }
  have hle : Y ⊓ W.toSubmodule ≤ Y ⊓ V₀.toSubmodule := inf_le_inf_left Y inf_le_left
  have : Module.Finite R ↥(Y ⊓ W.toSubmodule) := (isNoetherian_of_le hle).finite
  revert h_maps
  rw [inf_assoc Y V₀.toSubmodule _]
  exact h_trace.trace_restrict_ne_zero W ⟨hf₀, (Submodule.mem_iInf _).mpr hf⟩

end Monoid

section Group

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The joint maximal generalized eigenspace of Hecke operators `F` with eigenvalues `θ` inside
the `K`-invariants of `ρ`. -/
noncomputable def heckeMaxGenEigenspace (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) : Submodule R V :=
  weightSpace (ρ.comp K.subtype) 1 ⊓ ⨅ i, (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i)

/-- Membership in `Representation.heckeMaxGenEigenspace`. -/
@[simp] theorem mem_heckeMaxGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} :
    v ∈ ρ.heckeMaxGenEigenspace K F θ ↔ v ∈ weightSpace (ρ.comp K.subtype) 1 ∧
      ∀ i, v ∈ (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i) := by
  simp only [heckeMaxGenEigenspace, Submodule.mem_inf, Submodule.mem_iInf]

/-- A nonzero `K`-invariant joint eigenvector of the Hecke operators of `F` with eigenvalues `θ`. -/
structure HasHeckeEigenvector (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) (v : V) : Prop where
  /-- `v` is nonzero. -/
  ne_zero : v ≠ 0
  /-- `v` is fixed by `K`. -/
  mem_weightSpace : v ∈ weightSpace (ρ.comp K.subtype) 1
  /-- The Hecke operator of `F i` scales `v` by `θ i`. -/
  heckeOperator_apply (i : ι) : ρ.heckeOperator K (F i) v = θ i • v

/-- Every joint Hecke eigenvector lies in the corresponding joint maximal generalized Hecke
eigenspace. -/
theorem HasHeckeEigenvector.mem_heckeMaxGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} (hv : ρ.HasHeckeEigenvector K F θ v) :
    v ∈ ρ.heckeMaxGenEigenspace K F θ :=
  Representation.mem_heckeMaxGenEigenspace.mpr
    ⟨hv.mem_weightSpace, fun i ↦ Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.mpr (hv.heckeOperator_apply i))⟩

/-- If `T` has nonzero trace around `f` on `ρ.heckeMaxGenEigenspace K F θ`, `V₀ ∋ f` is a
subrepresentation with `ρ.heckeMaxGenEigenspace K F θ ⊓ V₀` Noetherian, and `S` is a family of
`ρ`-commuting endomorphisms with `f ∈ (S y).maxGenEigenspace (ev y)`, then `T` has nonzero trace on
`weightSpace (ρ.comp K.subtype) 1 ⊓ V₀ ⊓ ⨅ i : ι ⊕ κ, ...` (the combined joint maximal generalized
eigenspace of the Hecke operators of `F` and the operators `S`), whenever this submodule is
`T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_inf_iInf_maxGenEigenspace_sum_ne_zero
    {ρ : Representation R G V} {K : Subgroup G} {ι κ : Type*} {F : ι → G → R} {θ : ι → R}
    {T : Module.End R V} {f : V}
    (h_trace : ρ.HasNonzeroTraceAround T (ρ.heckeMaxGenEigenspace K F θ) f)
    {V₀ : Subrepresentation ρ} (hf₀ : f ∈ V₀)
    [IsNoetherian R ↥(ρ.heckeMaxGenEigenspace K F θ ⊓ V₀.toSubmodule)]
    {S : κ → Module.End R V} (hS : ∀ y g, Commute (S y) (ρ g)) {ev : κ → R}
    (hf : ∀ y, f ∈ (S y).maxGenEigenspace (ev y))
    (h_maps : ∀ x ∈ weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i),
      T x ∈ weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i)) :
    LinearMap.trace R ↥(weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i))
      (T.restrict h_maps) ≠ 0 := by
  have h_space : weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
      (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i) =
      ρ.heckeMaxGenEigenspace K F θ ⊓ V₀.toSubmodule ⊓ ⨅ y : κ, (S y).genEigenspace (ev y) ⊤ := by
    rw [iInf_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, heckeMaxGenEigenspace, Module.End.maxGenEigenspace]
    ac_rfl
  revert h_maps
  rw [h_space]
  exact h_trace.trace_restrict_inf_iInf_genEigenspace_ne_zero hf₀ hS hf

end Group

end Representation
