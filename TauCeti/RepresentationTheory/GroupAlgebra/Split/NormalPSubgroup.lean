/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.AsModule
public import TauCeti.RepresentationTheory.PGroupInvariants
public import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists
public import TauCeti.LinearAlgebra.Eigenspace.Split
public import TauCeti.RepresentationTheory.Subrepresentation
public import TauCeti.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.Simple.Basic
public import Mathlib.GroupTheory.Commutator.Basic
public import Mathlib.RepresentationTheory.FDRep

/-!
# Splitting fields for groups with a normal `p`-subgroup and abelian quotient

Let `k` be a field of characteristic `p` and `Q` a finite normal `p`-subgroup of `G`. Then `Q`
acts trivially on every irreducible representation of `G`
(`Representation.IsIrreducible.comp_eq_trivial_of_isPGroup`). If moreover `G / Q` is
abelian and `k` has a primitive `e`-th root of unity with `g ^ e ∈ Q` for every `g`, the operators
`ρ g` commute and are diagonalizable, so they have a common eigenvector and the representation is
a line (`Representation.IsIrreducible.finrank_eq_one_of_isPGroup_of_normal`). In particular `k`
splits `G` in the scalar-Schur form used for blocks over a splitting field
(`TauCeti.finrank_end_eq_one_of_isPGroup_of_normal`): for instance `𝔽₃` splits `S₃`, with
`Q = A₃` and `e = 2`.

## Main results

* `Representation.IsIrreducible.finrank_eq_one_of_isPGroup_of_normal`: if the quotient by a
  finite normal `p`-subgroup is abelian of exponent dividing `e` and `k` has a primitive `e`-th
  root of unity, every finite-dimensional irreducible representation is a line.
* `TauCeti.finrank_end_eq_one_of_isPGroup_of_normal`: under the same hypotheses `k` splits `G`.
-/

public section

open Module

namespace Representation

variable {k G V : Type*} [Field k] [Group G] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {p : ℕ} [Fact p.Prime] [CharP k p] {ρ : Representation k G V} {Q : Subgroup G} [Finite Q]

/-- **Irreducible representations are lines when the quotient by a normal `p`-subgroup is abelian
and split.** Let `Q` be a finite normal `p`-subgroup of `G` containing the commutator subgroup
and every `e`-th power, and let `k`, of characteristic `p`, contain a primitive `e`-th root of
unity. Then every finite-dimensional irreducible representation of `G` over `k` is a line: `Q`
acts trivially, so the operators `ρ g` commute and satisfy `(ρ g) ^ e = 1`, and they have a common
eigenvector. -/
theorem IsIrreducible.finrank_eq_one_of_isPGroup_of_normal (h : ρ.IsIrreducible)
    (hQ : IsPGroup p Q) [Q.Normal] (hcomm : commutator G ≤ Q) {e : ℕ} [NeZero e] {ζ : k}
    (hζ : IsPrimitiveRoot ζ e) (he : ∀ g : G, g ^ e ∈ Q) : finrank k V = 1 := by
  have := h.nontrivial
  have hQ1 {q : G} (hq : q ∈ Q) : ρ q = 1 :=
    congr($(h.comp_eq_trivial_of_isPGroup p Q hQ) ⟨q, hq⟩)
  have hc : Pairwise fun g g' : G ↦ Commute (ρ g) (ρ g') := fun g g' _ ↦ by
    have hmem : g * g' * g⁻¹ * g'⁻¹ ∈ Q := by
      refine hcomm ?_
      rw [commutator_def, ← commutatorElement_def]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top g')
    have hgg' : g * g' = (g * g' * g⁻¹ * g'⁻¹) * (g' * g) := by group
    change ρ g * ρ g' = ρ g' * ρ g
    rw [← map_mul, ← map_mul, hgg', map_mul, hQ1 hmem, one_mul]
  have htri (g : G) : ⨆ μ, Module.End.maxGenEigenspace (ρ g) μ = ⊤ := by
    have hpow : ρ g ^ e = 1 := by rw [← map_pow, hQ1 (he g)]
    refine eq_top_iff.2 ((Module.End.iSup_eigenspace_eq_top_of_pow_eq_one hζ hpow).ge.trans ?_)
    exact iSup_mono fun _ ↦ Module.End.eigenspace_le_maxGenEigenspace
  obtain ⟨χ, v, hv, hχ⟩ := TauCeti.exists_unitHom_jointEigenvector_of_pairwise_commute ρ hc htri
  let L : Subrepresentation ρ := Subrepresentation.spanSingleton v fun g ↦ ⟨χ g, hχ g⟩
  have hL : L ≠ ⊥ := fun h' ↦ hv <| by
    have : v ∈ L.toSubmodule := by
      rw [Subrepresentation.toSubmodule_spanSingleton]
      exact Submodule.mem_span_singleton_self v
    rw [h'] at this
    exact (Submodule.mem_bot k).1 this
  have htop := (eq_bot_or_eq_top L).resolve_left hL
  have hspan : (k ∙ v) = ⊤ := by
    simpa [L] using congrArg Subrepresentation.toSubmodule htop
  rw [← finrank_top k V, ← hspan, finrank_span_singleton hv]

end Representation

namespace TauCeti

open CategoryTheory
open scoped MonoidAlgebra

variable {k G : Type*} [Field k] [Group G] {p : ℕ} [Fact p.Prime] [CharP k p] {Q : Subgroup G}
  [Finite Q]

/-- **A field splits a group whose quotient by a normal `p`-subgroup is abelian and split.**
Under the hypotheses of `Representation.IsIrreducible.finrank_eq_one_of_isPGroup_of_normal`,
every simple finite-dimensional representation of `G` over `k` has a one-dimensional endomorphism
space: it is a line. This is the scalar-Schur hypothesis of blocks over a splitting field. -/
theorem finrank_end_eq_one_of_isPGroup_of_normal (hQ : IsPGroup p Q) [Q.Normal]
    (hcomm : commutator G ≤ Q) {e : ℕ} [NeZero e] {ζ : k} (hζ : IsPrimitiveRoot ζ e)
    (he : ∀ g : G, g ^ e ∈ Q) (V : FDRep k G) (hV : Simple V) :
    finrank k (V ⟶ V) = 1 := by
  have hirr : _root_.Representation.IsIrreducible V.ρ := (FDRep.simple_iff_isIrreducible V).1 hV
  have hV1 : finrank k V = 1 := hirr.finrank_eq_one_of_isPGroup_of_normal hQ hcomm hζ he
  let M := _root_.Representation.asModule V.ρ
  have hM1 : finrank k M = 1 := (_root_.Representation.asModuleEquiv V.ρ).finrank_eq.trans hV1
  have : Nontrivial M := Module.nontrivial_of_finrank_eq_succ hM1
  have : FiniteDimensional k M := Module.finite_of_finrank_eq_succ hM1
  let f : Module.End k[G] M →ₗ[k] Module.End k M := LinearMap.restrictScalarsₗ k k[G] M M k
  have hf : Function.Injective f := LinearMap.restrictScalars_injective k
  have : FiniteDimensional k (Module.End k[G] M) := .of_injective f hf
  rw [FDRep.finrank_end_eq_finrank_moduleEnd]
  refine le_antisymm ?_ Module.finrank_pos
  calc finrank k (Module.End k[G] M) ≤ finrank k (Module.End k M) :=
        LinearMap.finrank_le_finrank_of_injective hf
    _ = 1 := by rw [Module.finrank_linearMap, hM1]

end TauCeti
