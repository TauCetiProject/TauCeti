/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses.SimpleModule
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfModule

/-!
# The irreducible representations of a finite group and the `p`-regular classes

Let `k` be a field of characteristic `p` that splits the finite group `G`: every simple
finite-dimensional representation of `G` over `k` has a one-dimensional endomorphism space, as
over an algebraically closed field. A family of pairwise inequivalent irreducible representations
of `G` over `k` which contains every irreducible representation up to equivalence has as many
members as `G` has `p`-regular conjugacy classes (Webb, Theorem 9.3.6). This is the
representation form of the count of simple `k[G]`-modules in
`TauCeti.RepresentationTheory.GroupAlgebra.PRegularClasses.SimpleModule`.

## Main results

* `TauCeti.finite_and_card_le_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur`: over a
  splitting field, a family of pairwise inequivalent irreducible representations is finite, with
  at most as many members as there are `p`-regular classes;
  `TauCeti.finite_and_card_le_card_pRegularConjClasses_of_isIrreducible` is the algebraically
  closed case.
* `TauCeti.card_eq_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur`: **the count** over
  a splitting field; a complete such family has exactly as many members as there are `p`-regular
  classes. `TauCeti.card_eq_card_pRegularConjClasses_of_isIrreducible` is the algebraically closed
  case.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge Studies in Advanced
  Mathematics 161, Cambridge University Press, 2016, Theorem 9.3.6, p. 147.
-/

public section

open CategoryTheory MonoidAlgebra

namespace TauCeti

universe u v

variable {k : Type u} {G : Type v} [Field k] [Group G] [Finite G]

variable (p : ℕ) [Fact p.Prime] [CharP k p]

/-- **At most as many irreducible representations as `p`-regular classes over a splitting
field.** If every simple finite-dimensional representation of the finite group `G` over the field
`k` of characteristic `p` has a one-dimensional endomorphism space, a family of pairwise
inequivalent irreducible representations of `G` is finite and has at most as many members as `G`
has `p`-regular conjugacy classes. -/
theorem finite_and_card_le_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {ι : Type*}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    Finite ι ∧ Nat.card ι ≤ Nat.card (pRegularConjClasses p G) := by
  refine finite_and_card_le_card_pRegularConjClasses_of_isSimpleModule_of_scalarSchur p k hk
    (fun i ↦ (ρ i).asModule) fun i j ⟨e⟩ ↦ ?_
  by_contra hij
  exact (h hij).false (Representation.equivOfAsModuleLinearEquiv e)

/-- **At most as many irreducible representations as `p`-regular classes.** Over an
algebraically closed field `k` of characteristic `p`, a family of pairwise inequivalent
irreducible representations of a finite group `G` is finite and has at most as many members as
`G` has `p`-regular conjugacy classes. -/
theorem finite_and_card_le_card_pRegularConjClasses_of_isIrreducible [IsAlgClosed k] {ι : Type*}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j))) :
    Finite ι ∧ Nat.card ι ≤ Nat.card (pRegularConjClasses p G) :=
  finite_and_card_le_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p
    (fun V _ ↦ finrank_endomorphism_simple_eq_one k V) ρ h

omit [Fact p.Prime] [CharP k p] in
/-- If every irreducible representation on a type in the universe of `k[G]` is equivalent to one
of the `ρ i`, then so is the representation of every simple `k[G]`-module in that universe. -/
private theorem exists_nonempty_linearEquiv_asModule {ι : Type*} {V : ι → Type*}
    [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)] (ρ : ∀ i, Representation k G (V i))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i)))
    (M : Type (max u v)) [AddCommGroup M] [Module (MonoidAlgebra k G) M]
    [IsSimpleModule (MonoidAlgebra k G) M] :
    ∃ i, Nonempty (M ≃ₗ[MonoidAlgebra k G] (ρ i).asModule) := by
  let := Module.restrictScalars k (MonoidAlgebra k G) M
  let := IsScalarTower.restrictScalars k (MonoidAlgebra k G) M
  have : FiniteDimensional k M := Module.Finite.trans (MonoidAlgebra k G) M
  obtain ⟨i, ⟨φ⟩⟩ := hcomp M (Representation.ofModule' (k := k) (G := G) M)
    ((Representation.isIrreducible_ofModule'_iff M).mpr inferInstance)
  exact ⟨i, ⟨(Representation.ofModule'AsModuleEquiv M).symm.trans
    (Representation.asModuleLinearEquivOfEquiv φ)⟩⟩

/-- **The count over a splitting field** (Webb, Theorem 9.3.6): if every simple
finite-dimensional representation of the finite group `G` over the field `k` of characteristic `p`
has a one-dimensional endomorphism space, a family of pairwise inequivalent irreducible
representations of `G` which contains every irreducible representation up to equivalence has
exactly as many members as `G` has `p`-regular conjugacy classes. Completeness is asked of
representations on types in the universe of `k[G]`, where every irreducible representation has a
model. -/
theorem card_eq_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur
    (hk : ∀ V : FDRep k G, Simple V → Module.finrank k (V ⟶ V) = 1) {ι : Type*}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i)) [∀ i, (ρ i).IsIrreducible]
    (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Nat.card ι = Nat.card (pRegularConjClasses p G) := by
  obtain ⟨_, hle⟩ :=
    finite_and_card_le_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p hk ρ h
  refine le_antisymm hle ?_
  obtain ⟨S, hS, hSinj, -⟩ :=
    exists_simpleSubmodule_fin_card_pRegularConjClasses_of_scalarSchur.{u, v, 0} p k hk
  -- Each simple module `S j` is the module of one of the `ρ i`.
  have key (j : Fin (Nat.card (pRegularConjClasses p G))) :
      ∃ i, Nonempty ((S j) ≃ₗ[MonoidAlgebra k G] (ρ i).asModule) :=
    exists_nonempty_linearEquiv_asModule ρ hcomp (S j)
  choose f hf using key
  have hinj : Function.Injective f := fun j j' hjj' ↦ by
    obtain ⟨φ⟩ := hf j
    obtain ⟨ψ⟩ := hf j'
    rw [hjj'] at φ
    exact hSinj j j' ⟨φ.trans ψ.symm⟩
  simpa using Nat.card_le_card_of_injective f hinj

/-- **The count** (Webb, Theorem 9.3.6): over an algebraically closed field `k` of
characteristic `p`, a family of pairwise inequivalent irreducible representations of a finite
group `G` which contains every irreducible representation up to equivalence has exactly as many
members as `G` has `p`-regular conjugacy classes. Completeness is asked of representations on
types in the universe of `k[G]`, where every irreducible representation has a model. -/
theorem card_eq_card_pRegularConjClasses_of_isIrreducible [IsAlgClosed k] {ι : Type*}
    {V : ι → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
    (ρ : ∀ i, Representation k G (V i))
    [∀ i, (ρ i).IsIrreducible] (h : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcomp : ∀ (W : Type (max u v)) [AddCommGroup W] [Module k W] [FiniteDimensional k W]
      (σ : Representation k G W), σ.IsIrreducible → ∃ i, Nonempty (σ.Equiv (ρ i))) :
    Nat.card ι = Nat.card (pRegularConjClasses p G) :=
  card_eq_card_pRegularConjClasses_of_isIrreducible_of_scalarSchur p
    (fun V _ ↦ finrank_endomorphism_simple_eq_one k V) ρ h hcomp

end TauCeti
