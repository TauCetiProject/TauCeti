/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.Noetherian.Defs
public import TauCeti.RepresentationTheory.HeckeOperator.Basic
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Subrepresentation.NonzeroTrace

/-!
# Generalized eigenspaces and nonzero-trace transfer for Hecke operators

For a representation `ρ` of a group `G` on an `R`-module `V` and a subgroup `K`, we define the
joint maximal generalized Hecke eigenspace `Representation.heckeMaxGenEigenspace` and nonzero joint
Hecke eigenvectors `Representation.HasHeckeEigenvector`, and apply
`Representation.HasNonzeroTraceAround` to combined families of Hecke and `ρ`-commuting operators.

## Main definitions & results

* `Representation.heckeMaxGenEigenspace`, `Representation.heckeMaxGenEigenspace_def`,
  `Representation.mem_heckeMaxGenEigenspace`, `Representation.HasHeckeEigenvector`,
  `Representation.HasHeckeEigenvector.mem_heckeMaxGenEigenspace`: joint maximal generalized Hecke
  eigenspaces and nonzero joint Hecke eigenvectors.
* `Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_maxGenEigenspace_sum_ne_zero`:
  deduces nonzero trace of `T` on the combined joint maximal generalized eigenspace of Hecke and
  `ρ`-commuting operators inside `weightSpace (ρ.comp K.subtype) 1 ⊓ V₀`.

## Provenance

Adapted and generalized from `New.heckeGenEigenspace`, `New.mem_heckeGenEigenspace`,
`New.IsHeckeEigenvector`, and `New.trace_restrict_heckeFamily_ne_zero_of_hasNonzeroTraceAround` in
`src/Lib/GaloisRep/BaseChange/PrimeDegreeTransfer.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `647eeedb4f0aad9f7b0068b7d46818b5e505f4fe`,
Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Module

namespace Representation

/-- A nonzero `K`-invariant joint eigenvector of the Hecke operators of `F` with eigenvalues `θ`. -/
structure HasHeckeEigenvector {R G V : Type*} [CommSemiring R] [Group G] [AddCommMonoid V]
    [Module R V] (ρ : Representation R G V) (K : Subgroup G) {ι : Type*} (F : ι → G → R)
    (θ : ι → R) (v : V) : Prop where
  /-- `v` is nonzero. -/
  ne_zero : v ≠ 0
  /-- `v` is fixed by `K`. -/
  mem_weightSpace : v ∈ weightSpace (ρ.comp K.subtype) 1
  /-- The Hecke operator of `F i` scales `v` by `θ i`. -/
  heckeOperator_apply (i : ι) : ρ.heckeOperator K (F i) v = θ i • v

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The joint maximal generalized eigenspace of Hecke operators `F` with eigenvalues `θ` inside
the `K`-invariants of `ρ`. -/
noncomputable def heckeMaxGenEigenspace (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) : Submodule R V :=
  weightSpace (ρ.comp K.subtype) 1 ⊓ ⨅ i, (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i)

/-- Defining intersection of `Representation.heckeMaxGenEigenspace`. -/
theorem heckeMaxGenEigenspace_def (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) :
    ρ.heckeMaxGenEigenspace K F θ =
      weightSpace (ρ.comp K.subtype) 1 ⊓ ⨅ i, (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i) :=
  (rfl)

/-- Membership in `Representation.heckeMaxGenEigenspace`. -/
@[simp] theorem mem_heckeMaxGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} :
    v ∈ ρ.heckeMaxGenEigenspace K F θ ↔ v ∈ weightSpace (ρ.comp K.subtype) 1 ∧
      ∀ i, v ∈ (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i) := by
  simp only [heckeMaxGenEigenspace_def, Submodule.mem_inf, Submodule.mem_iInf]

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
    simp only [Sum.elim_inl, Sum.elim_inr, heckeMaxGenEigenspace_def, Module.End.maxGenEigenspace]
    ac_rfl
  revert h_maps
  rw [h_space]
  exact h_trace.trace_restrict_inf_iInf_genEigenspace_ne_zero hf₀ hS hf

end Representation
