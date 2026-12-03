/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Trace
public import TauCeti.RepresentationTheory.HeckeOperator
public import TauCeti.RepresentationTheory.Subrepresentation
import Mathlib.RingTheory.Noetherian.Defs

/-!
# Generalized eigenspaces and nonzero-trace hypotheses for Hecke operators

For a representation `ρ` of a monoid `G` on an `R`-module `V`, an endomorphism `S` commuting with
every `ρ g` yields a subrepresentation `Subrepresentation.genEigenspace` on each generalized
eigenspace. We define `Representation.HasNonzeroTraceAround ρ T Y f` requiring `T` to have nonzero
trace on `Y ⊓ W` for every subrepresentation `W ∋ f` with `Y ⊓ W` finitely generated and
`T`-invariant, and prove over a Noetherian ring `R` that it transfers to intersections with
generalized eigenspaces of `ρ`-commuting operators containing `f`. For a group `G` and subgroup
`K`, we define `Representation.heckeGenEigenspace` and `Representation.IsHeckeEigenvector` and
apply this transfer to combined families of Hecke and `ρ`-commuting operators.

## Main definitions & results

* `Subrepresentation.genEigenspace`, `Subrepresentation.toSubmodule_genEigenspace`,
  `Subrepresentation.mem_genEigenspace`: generalized eigenspace of a `ρ`-commuting endomorphism.
* `Representation.HasNonzeroTraceAround`,
  `Representation.HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero`:
  nonzero-trace hypothesis around `f` and its transfer to `Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace`.
* `Representation.heckeGenEigenspace`, `Representation.mem_heckeGenEigenspace`,
  `Representation.IsHeckeEigenvector`, `Representation.IsHeckeEigenvector.mem_heckeGenEigenspace`:
  joint generalized Hecke eigenspaces and joint Hecke eigenvectors.
* `Representation.HasNonzeroTraceAround.trace_restrict_heckeGenEigenspace_ne_zero`: transfers
  `HasNonzeroTraceAround` on `heckeGenEigenspace` to combined Hecke and `ρ`-commuting families.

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

section Monoid

variable {R G V : Type*} [CommRing R] [Monoid G] [AddCommGroup V] [Module R V]

/-- The generalized eigenspace of an endomorphism commuting with `ρ`, as a subrepresentation. -/
def Subrepresentation.genEigenspace (ρ : Representation R G V) {S : Module.End R V}
    (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) : Subrepresentation ρ where
  toSubmodule := S.genEigenspace μ k
  apply_mem_toSubmodule g _ hv := Module.End.mapsTo_genEigenspace_of_comm (hS g) μ k hv

@[simp] theorem Subrepresentation.toSubmodule_genEigenspace (ρ : Representation R G V)
    {S : Module.End R V} (hS : ∀ g, Commute S (ρ g)) (μ : R) (k : ℕ∞) :
    (Subrepresentation.genEigenspace ρ hS μ k).toSubmodule = S.genEigenspace μ k := (rfl)

@[simp] theorem Subrepresentation.mem_genEigenspace {ρ : Representation R G V} {S : Module.End R V}
    {hS : ∀ g, Commute S (ρ g)} {μ : R} {k : ℕ∞} {v : V} :
    v ∈ Subrepresentation.genEigenspace ρ hS μ k ↔ v ∈ S.genEigenspace μ k := by
  rw [← Subrepresentation.mem_toSubmodule, toSubmodule_genEigenspace]

namespace Representation

/-- `T` has nonzero trace around `f` on `Y` for `ρ` if for every subrepresentation `W ∋ f` with
`Y ⊓ W` finitely generated and `T`-invariant, `T` restricted to `Y ⊓ W` has nonzero trace. -/
def HasNonzeroTraceAround (ρ : Representation R G V) (T : Module.End R V)
    (Y : Submodule R V) (f : V) : Prop :=
  ∀ W : Subrepresentation ρ, f ∈ W → Module.Finite R ↥(Y ⊓ W.toSubmodule) →
    ∀ h_maps : ∀ x ∈ Y ⊓ W.toSubmodule, T x ∈ Y ⊓ W.toSubmodule,
      LinearMap.trace R ↥(Y ⊓ W.toSubmodule) (T.restrict h_maps) ≠ 0

/-- Over a Noetherian ring `R`, if `T` has nonzero trace around `f` on `Y`, `V₀ ∋ f` is a
subrepresentation with `Y ⊓ V₀` finitely generated, and `S` is a family of `ρ`-commuting
endomorphisms with `f ∈ (S i).genEigenspace (ev i) (k i)`, then `T` has nonzero trace on
`Y ⊓ V₀ ⊓ ⨅ i, (S i).genEigenspace (ev i) (k i)` whenever this submodule is `T`-invariant. -/
theorem HasNonzeroTraceAround.trace_restrict_inf_iInf_genEigenspace_ne_zero [IsNoetherianRing R]
    {ρ : Representation R G V} {T : Module.End R V} {Y : Submodule R V} {f : V}
    (h_trace : ρ.HasNonzeroTraceAround T Y f) {V₀ : Subrepresentation ρ} (hf₀ : f ∈ V₀)
    [Module.Finite R ↥(Y ⊓ V₀.toSubmodule)] {ι : Type*} {S : ι → Module.End R V}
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
          Module.End.mapsTo_genEigenspace_of_comm (hS i g) (ev i) (k i)
            ((Submodule.mem_iInf _).mp hx.right i)⟩ }
  have hle : Y ⊓ W.toSubmodule ≤ Y ⊓ V₀.toSubmodule := inf_le_inf_left Y inf_le_left
  have : IsNoetherian R ↥(Y ⊓ V₀.toSubmodule) := isNoetherian_of_isNoetherianRing_of_finite R _
  have hfin : Module.Finite R ↥(Y ⊓ W.toSubmodule) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  revert h_maps
  rw [inf_assoc Y V₀.toSubmodule _]
  exact h_trace W ⟨hf₀, (Submodule.mem_iInf _).mpr hf⟩ hfin

end Representation

end Monoid

namespace Representation

variable {R G V : Type*} [CommRing R] [Group G] [AddCommGroup V] [Module R V]

/-- The joint maximal generalized eigenspace of Hecke operators `F` with eigenvalues `θ` inside
the `K`-invariants of `ρ`. -/
noncomputable def heckeGenEigenspace (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) : Submodule R V :=
  weightSpace (ρ.comp K.subtype) 1 ⊓ ⨅ i, (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i)

@[simp] theorem mem_heckeGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} :
    v ∈ ρ.heckeGenEigenspace K F θ ↔ v ∈ weightSpace (ρ.comp K.subtype) 1 ∧
      ∀ i, v ∈ (ρ.heckeOperator K (F i)).maxGenEigenspace (θ i) := by
  simp only [heckeGenEigenspace, Submodule.mem_inf, Submodule.mem_iInf]

/-- A `K`-invariant joint eigenvector of the Hecke operators of `F` with eigenvalues `θ`. -/
structure IsHeckeEigenvector (ρ : Representation R G V) (K : Subgroup G)
    {ι : Type*} (F : ι → G → R) (θ : ι → R) (v : V) : Prop where
  /-- `v` is fixed by `K`. -/
  mem_weightSpace : v ∈ weightSpace (ρ.comp K.subtype) 1
  /-- The Hecke operator of `F i` scales `v` by `θ i`. -/
  heckeOperator_apply (i : ι) : ρ.heckeOperator K (F i) v = θ i • v

/-- Every joint Hecke eigenvector lies in the corresponding joint generalized Hecke eigenspace. -/
theorem IsHeckeEigenvector.mem_heckeGenEigenspace {ρ : Representation R G V} {K : Subgroup G}
    {ι : Type*} {F : ι → G → R} {θ : ι → R} {v : V} (hv : ρ.IsHeckeEigenvector K F θ v) :
    v ∈ ρ.heckeGenEigenspace K F θ :=
  Representation.mem_heckeGenEigenspace.mpr
    ⟨hv.mem_weightSpace, fun i ↦ Module.End.eigenspace_le_maxGenEigenspace
      (Module.End.mem_eigenspace_iff.mpr (hv.heckeOperator_apply i))⟩

/-- Over a Noetherian ring `R`, transfers `HasNonzeroTraceAround` on `heckeGenEigenspace` to the
combined joint maximal generalized eigenspace of `F` and `ρ`-commuting operators `S` inside
`weightSpace (ρ.comp K.subtype) 1 ⊓ V₀`. -/
theorem HasNonzeroTraceAround.trace_restrict_heckeGenEigenspace_ne_zero [IsNoetherianRing R]
    {ρ : Representation R G V} {K : Subgroup G} {ι κ : Type*} {F : ι → G → R} {θ : ι → R}
    {T : Module.End R V} {f : V}
    (h_trace : ρ.HasNonzeroTraceAround T (ρ.heckeGenEigenspace K F θ) f)
    {V₀ : Subrepresentation ρ} (hf₀ : f ∈ V₀)
    [Module.Finite R ↥(weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule)]
    {S : κ → Module.End R V} (hS : ∀ y g, Commute (S y) (ρ g)) {ev : κ → R}
    (hf : ∀ y, f ∈ (S y).maxGenEigenspace (ev y))
    (h_maps : ∀ x ∈ weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i),
      T x ∈ weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i)) :
    LinearMap.trace R ↥(weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
        (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i))
      (T.restrict h_maps) ≠ 0 := by
  have hle : ρ.heckeGenEigenspace K F θ ⊓ V₀.toSubmodule ≤
      weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule := inf_le_inf_right _ inf_le_left
  have : IsNoetherian R ↥(weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule) :=
    isNoetherian_of_isNoetherianRing_of_finite R _
  have : Module.Finite R ↥(ρ.heckeGenEigenspace K F θ ⊓ V₀.toSubmodule) :=
    Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle)
  have h_space : weightSpace (ρ.comp K.subtype) 1 ⊓ V₀.toSubmodule ⊓ ⨅ i : ι ⊕ κ,
      (Sum.elim (fun a ↦ ρ.heckeOperator K (F a)) S i).maxGenEigenspace (Sum.elim θ ev i) =
      ρ.heckeGenEigenspace K F θ ⊓ V₀.toSubmodule ⊓ ⨅ y : κ, (S y).genEigenspace (ev y) ⊤ := by
    rw [iInf_sum]
    simp only [Sum.elim_inl, Sum.elim_inr, heckeGenEigenspace, Module.End.maxGenEigenspace]
    ac_rfl
  revert h_maps
  rw [h_space]
  exact h_trace.trace_restrict_inf_iInf_genEigenspace_ne_zero hf₀ hS hf

end Representation
