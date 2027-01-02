/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.PointwiseTopology.Basic

/-!
# Open and closed subgroups of representation spaces

Let `H` be a topological group, `Γ` a finitely generated group with generating family
`s : S → Γ`, and `K ≤ H` a subgroup which is both open and closed. Then the set of
homomorphisms `ρ : Γ →* H` whose image lies in `K` is both open and closed in the topology of
pointwise convergence on `Γ →* H` (`isOpen_setOf_forall_mem_subgroup`,
`isClosed_setOf_forall_mem_subgroup`).

Indeed, because `s` generates `Γ`, `ρ(Γ) ⊆ K` exactly when `ρ(s i) ∈ K` for every `i ∈ S`
(`forall_mem_iff_forall_mem_generators`); each condition `ρ(s i) ∈ K` is the preimage of the open
and closed set `K` under the continuous evaluation `ρ ↦ ρ(s i)`, and a finite intersection of open
sets is open. No assumption on `H` is needed beyond a topology, and no compactness or
Hausdorffness is used.

This is the open-and-closed-subgroup clause of the real-points discussion in
`SurfaceGroupCharacterVarieties` §4.2: for an open subgroup `G^ℝ` of the real points of a group
scheme, `Hom(Γ, G^ℝ)` is an open and closed subset of `Hom(Γ, 𝐆(ℝ))`, cut out by finitely many
evaluation conditions.

## Main results

* `TauCeti.PointwiseTopology.forall_mem_iff_forall_mem_generators`: membership in a subgroup for
  every element is detected on a generating family.
* `TauCeti.PointwiseTopology.isOpen_setOf_forall_mem_subgroup`: the set of homomorphisms with
  image in an open subgroup is open.
* `TauCeti.PointwiseTopology.isClosed_setOf_forall_mem_subgroup`: the set of homomorphisms with
  image in a closed subgroup is closed.
-/

public section

noncomputable section

open Topology
open scoped TauCeti.PointwiseTopology

namespace TauCeti.PointwiseTopology

variable {Γ H S : Type*} [Group Γ] [Group H]

/-- A subgroup contains the image of a homomorphism `ρ` if and only if it contains the images of a
generating family. -/
theorem forall_mem_iff_forall_mem_generators (s : S → Γ)
    (hs : Subgroup.closure (Set.range s) = ⊤) (K : Subgroup H) (ρ : Γ →* H) :
    (∀ γ : Γ, ρ γ ∈ K) ↔ ∀ i : S, ρ (s i) ∈ K := by
  constructor
  · intro h i
    exact h (s i)
  · intro h γ
    let N : Subgroup Γ := K.comap ρ
    have hN : Subgroup.closure (Set.range s) ≤ N := by
      rw [Subgroup.closure_le]
      rintro x ⟨i, rfl⟩
      exact h i
    have hγ : γ ∈ Subgroup.closure (Set.range s) := by
      rw [hs]
      exact Subgroup.mem_top γ
    exact hN hγ

/-- The set of homomorphisms whose image lies in a fixed subgroup is an intersection of
evaluation conditions on a generating family. -/
theorem setOf_forall_mem_eq_iInter (s : S → Γ)
    (hs : Subgroup.closure (Set.range s) = ⊤) (K : Subgroup H) :
    {ρ : Γ →* H | ∀ γ : Γ, ρ γ ∈ K} = ⋂ i : S, {ρ : Γ →* H | ρ (s i) ∈ K} := by
  ext ρ
  simp only [Set.mem_ofPred_eq, Set.mem_iInter]
  exact forall_mem_iff_forall_mem_generators s hs K ρ

section Topological

variable [TopologicalSpace H]

section Finite

variable [Finite S]

/-- **The preimage of an open subgroup is open in the space of homomorphisms.** -/
theorem isOpen_setOf_forall_mem_subgroup (s : S → Γ)
    (hs : Subgroup.closure (Set.range s) = ⊤) (K : Subgroup H)
    (hK : IsOpen (K : Set H)) :
    IsOpen {ρ : Γ →* H | ∀ γ : Γ, ρ γ ∈ K} := by
  rw [setOf_forall_mem_eq_iInter s hs K]
  exact isOpen_iInter_of_finite fun i => hK.preimage (continuous_eval (s i))

end Finite

/-- **The preimage of a closed subgroup is closed in the space of homomorphisms.** -/
theorem isClosed_setOf_forall_mem_subgroup (s : S → Γ)
    (hs : Subgroup.closure (Set.range s) = ⊤) (K : Subgroup H)
    (hK : IsClosed (K : Set H)) :
    IsClosed {ρ : Γ →* H | ∀ γ : Γ, ρ γ ∈ K} := by
  rw [setOf_forall_mem_eq_iInter s hs K]
  exact isClosed_iInter fun i => hK.preimage (continuous_eval (s i))

end Topological

end TauCeti.PointwiseTopology
