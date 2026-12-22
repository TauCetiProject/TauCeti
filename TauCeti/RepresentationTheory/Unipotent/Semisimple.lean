/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Semisimple
public import TauCeti.RepresentationTheory.Unipotent.PowerOrder
-- Non-public: `IsPGroup.exists_pow_pow_eq_one_map` gives the `p`-group forms of the results.
import TauCeti.GroupTheory.PGroup.Basic
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Kolchin
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# Semisimple unipotent representations are trivial

A finite-dimensional semisimple representation of a group over a field in which every element acts
by a unipotent operator is trivial
(`Representation.IsSemisimpleRepresentation.eq_trivial_of_isUnipotent`): an invariant complement of
the invariants `V^G` would be a unipotent representation without nonzero invariant vectors. The
rest of the file is about the main source of unipotent representations in positive characteristic.

Let `k` be a field of exponential characteristic `p` and `ρ` a finite-dimensional representation of
a group `G` over `k` in which every element acts with `p`-power order, for instance any
representation of a `p`-group. A nonzero such representation fixes a nonzero vector
(`Representation.exists_common_fixed_vector_of_forall_pow_expChar_pow_eq_one`). Hence:

* every irreducible subrepresentation of `V` lies in the invariants `V^G`
  (`Subrepresentation.toSubmodule_le_invariants_of_forall_pow_expChar_pow_eq_one`);
* every nonzero invariant vector lies in an irreducible subrepresentation
  (`Representation.exists_isIrreducible_mem_of_mem_invariants`), so `V^G` is the sum of the
  irreducible subrepresentations of `V`, its socle;
* a semisimple such representation is trivial
  (`Representation.IsSemisimpleRepresentation.eq_trivial_of_forall_pow_expChar_pow_eq_one`).

Each result is then specialized to a `p`-group, where every element acts with `p`-power order.

## Main results

* `Representation.IsSemisimpleRepresentation.eq_trivial_of_isUnipotent`
* `Subrepresentation.toSubmodule_le_invariants_of_forall_pow_expChar_pow_eq_one`
* `Subrepresentation.toSubmodule_le_invariants_of_isPGroup`
* `Representation.IsSemisimpleRepresentation.eq_trivial_of_forall_pow_expChar_pow_eq_one`
* `Representation.IsSemisimpleRepresentation.eq_trivial_of_isPGroup`
-/

public section

namespace Subrepresentation

open Representation

universe u v w

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {p : ℕ} {ρ : Representation k G V}

variable [ExpChar k p] [FiniteDimensional k V]

/-- **Irreducible subrepresentations lie in the invariants when every element acts with `p`-power
order.** In exponential characteristic `p`, an irreducible subrepresentation of such a
finite-dimensional representation is trivial, so it lies in `V^G`. -/
theorem toSubmodule_le_invariants_of_forall_pow_expChar_pow_eq_one
    (hρ : ∀ g : G, ∃ n : ℕ, ρ g ^ p ^ n = 1) (U : Subrepresentation ρ)
    (hU : U.toRepresentation.IsIrreducible) : U.toSubmodule ≤ ρ.invariants := by
  intro v hv g
  have h : U.toRepresentation g ⟨v, hv⟩ = ⟨v, hv⟩ := by
    rw [hU.eq_trivial_of_forall_pow_expChar_pow_eq_one
      fun g ↦ (hρ g).imp fun _ ↦ U.toRepresentation_pow_eq_one, Representation.trivial_apply]
  exact Subrepresentation.toRepresentation_apply_coe.1 h

/-- **Irreducible subrepresentations of a `p`-group lie in the invariants.** The specialization of
`Subrepresentation.toSubmodule_le_invariants_of_forall_pow_expChar_pow_eq_one` to a
`p`-group: in exponential characteristic `p`, an irreducible subrepresentation of a
finite-dimensional representation of a `p`-group is trivial, so it lies in `V^G`. -/
theorem toSubmodule_le_invariants_of_isPGroup (hG : IsPGroup p G)
    (U : Subrepresentation ρ) (hU : U.toRepresentation.IsIrreducible) :
    U.toSubmodule ≤ ρ.invariants :=
  toSubmodule_le_invariants_of_forall_pow_expChar_pow_eq_one (hG.exists_pow_pow_eq_one_map ρ)
    U hU

end Subrepresentation

namespace Representation

universe u v w

variable {k : Type u} {G : Type v} {V : Type w} [Field k] [Group G] [AddCommGroup V] [Module k V]
  {p : ℕ} {ρ : Representation k G V}

/-- If an element acts by a unipotent operator on `ρ`, then it does so on every representation with
an injective intertwining map to `ρ`, in particular on every subrepresentation. -/
theorem IntertwiningMap.isNilpotent_sub_one_of_injective {W : Type*} [AddCommGroup W] [Module k W]
    {σ : Representation k G W} (f : σ.IntertwiningMap ρ) (hf : Function.Injective f) {g : G}
    (hg : IsNilpotent (ρ g - 1)) : IsNilpotent (σ g - 1) := by
  obtain ⟨n, hn⟩ := hg
  refine ⟨n, LinearMap.ext fun w ↦ hf ?_⟩
  have hcomm : (ρ g - 1 : V →ₗ[k] V) ∘ₗ f.toLinearMap = f.toLinearMap ∘ₗ (σ g - 1) := by
    rw [LinearMap.sub_comp, LinearMap.comp_sub, ← f.isIntertwining' g]
    rfl
  have h := LinearMap.congr_fun (Module.End.commute_pow_left_of_commute hcomm n) w
  rw [hn] at h
  exact h.symm.trans (map_zero f).symm

variable [FiniteDimensional k V]

/-- **Semisimple unipotent representations are trivial**, over every field: if every element acts
by a unipotent operator, an invariant complement of `V^G` would be a unipotent representation
without nonzero invariant vectors, so it vanishes by Kolchin's theorem. -/
theorem IsSemisimpleRepresentation.eq_trivial_of_isUnipotent
    (h : ρ.IsSemisimpleRepresentation) (hρ : ∀ g : G, IsNilpotent (ρ g - 1)) :
    ρ = trivial k G V := by
  obtain ⟨C, hC⟩ := exists_isCompl ρ.invariantsSubrepresentation
  have hCbot : C = ⊥ := by
    by_contra hne
    have : Nontrivial C.toSubmodule := by
      rw [Submodule.nontrivial_iff_ne_bot]
      exact fun h ↦ hne (Subrepresentation.toSubmodule_injective h)
    obtain ⟨c, hc0, hc⟩ := exists_common_fixed_vector_of_isUnipotent C.toRepresentation
      fun g ↦ C.subtype.isNilpotent_sub_one_of_injective
        (by rw [Subrepresentation.coe_subtype]; exact Subtype.val_injective) (hρ g)
    have hmem : (c : V) ∈ (ρ.invariantsSubrepresentation ⊓ C).toSubmodule := by
      rw [Subrepresentation.toSubmodule_inf, toSubmodule_invariantsSubrepresentation]
      exact ⟨fun g ↦ Subrepresentation.toRepresentation_apply_coe.1 (hc g), c.property⟩
    rw [hC.inf_eq_bot] at hmem
    exact hc0 (Subtype.ext ((Submodule.mem_bot k).1 hmem))
  have htop := hC.sup_eq_top
  rwa [hCbot, sup_bot_eq, invariantsSubrepresentation_eq_top_iff] at htop

variable [ExpChar k p]

/-- **Semisimple representations in which every element acts with `p`-power order are trivial.**
In exponential characteristic `p`, such a finite-dimensional representation is unipotent, so this
is a case of `Representation.IsSemisimpleRepresentation.eq_trivial_of_isUnipotent`. -/
theorem IsSemisimpleRepresentation.eq_trivial_of_forall_pow_expChar_pow_eq_one
    (h : ρ.IsSemisimpleRepresentation) (hρ : ∀ g : G, ∃ n : ℕ, ρ g ^ p ^ n = 1) :
    ρ = trivial k G V :=
  h.eq_trivial_of_isUnipotent (forall_isNilpotent_sub_one_of_forall_pow_expChar_pow_eq_one ρ hρ)

/-- **Semisimple representations of `p`-groups in characteristic `p` are trivial.** The
specialization of
`Representation.IsSemisimpleRepresentation.eq_trivial_of_forall_pow_expChar_pow_eq_one` to a
`p`-group: in exponential characteristic `p`, a semisimple finite-dimensional representation of
a `p`-group is trivial. -/
theorem IsSemisimpleRepresentation.eq_trivial_of_isPGroup (h : ρ.IsSemisimpleRepresentation)
    (hG : IsPGroup p G) : ρ = trivial k G V :=
  h.eq_trivial_of_forall_pow_expChar_pow_eq_one (hG.exists_pow_pow_eq_one_map ρ)

end Representation
