/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RingTheory.Semisimple.Wedderburn.Canonical
import TauCeti.RingTheory.SimpleModule.Basic

/-!
# Complete families of irreducible representations

A family of irreducible representations of a monoid `G` over a field `k` is complete if it contains
every irreducible representation of `G` over `k` exactly once up to equivalence. Sums over the
irreducible representations of `G`, such as the decomposition of a semisimple representation into
its isotypic components, are indexed by such a family. The definition does not require `k[G]` to be
semisimple, nor the representations to be finite-dimensional.

## Main definitions

* `Representation.IsCompleteIrreducibleFamily`: a family of pairwise inequivalent irreducible
  representations containing every irreducible representation up to equivalence.

## Main results

* `Representation.IsCompleteIrreducibleFamily.exists_nonempty_equiv`: every irreducible
  representation, in any universe, is equivalent to a member of a complete family.
* `Representation.isCompleteIrreducibleFamily_iff`: a family of pairwise inequivalent irreducible
  representations is complete exactly when every irreducible representation is equivalent to a
  member.
* `Representation.exists_isCompleteIrreducibleFamily`: finite complete families exist when `k[G]` is
  semisimple.
-/

public section

namespace Representation

open scoped MonoidAlgebra

variable {k G : Type*} [Field k] [Monoid G]
  {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
  {σ : ∀ i, Representation k G (W i)}

/-- A family of representations `σ i` of `G` over `k` is a **complete family of irreducible
representations** if its members are irreducible and pairwise inequivalent and every simple
`k[G]`-module is isomorphic to one of them. The last condition is stated for the quotients of `k[G]`
by maximal left ideals, which are all the simple modules up to isomorphism, so that it involves no
choice of universe. Every irreducible representation is then equivalent to exactly one member
(`Representation.IsCompleteIrreducibleFamily.exists_nonempty_equiv`). To show that a family is
complete, use `Representation.isCompleteIrreducibleFamily_iff`. -/
structure IsCompleteIrreducibleFamily (σ : ∀ i, Representation k G (W i)) : Prop where
  /-- The members of the family are irreducible. -/
  isIrreducible (i : ι) : (σ i).IsIrreducible
  /-- Equivalent members of the family are equal. -/
  eq_of_equiv (i j : ι) : Nonempty ((σ i).Equiv (σ j)) → i = j
  /-- Every quotient of `k[G]` by a maximal left ideal is isomorphic to a member of the family. -/
  exists_linearEquiv (I : Ideal k[G]) :
    I.IsMaximal → ∃ i, Nonempty ((k[G] ⧸ I) ≃ₗ[k[G]] (σ i).asModule)

/-- Every irreducible representation is equivalent to a member of a complete family of irreducible
representations. -/
theorem IsCompleteIrreducibleFamily.exists_nonempty_equiv
    (hσ : IsCompleteIrreducibleFamily σ) {V : Type*} [AddCommGroup V] [Module k V]
    (τ : Representation k G V) [τ.IsIrreducible] : ∃ i, Nonempty (τ.Equiv (σ i)) := by
  have := (irreducible_iff_isSimpleModule_asModule τ).1 ‹_›
  exact (TauCeti.exists_linearEquiv_of_forall_isMaximal hσ.exists_linearEquiv).imp fun _ ↦
    TauCeti.Representation.nonempty_equiv_iff.2

universe u v in
/-- **Criterion for completeness.** A family of representations is a complete family of irreducible
representations exactly when its members are irreducible and pairwise inequivalent and every
irreducible representation is equivalent to a member. It is enough to test the last condition on
representations in the universe of `k[G]`. -/
theorem isCompleteIrreducibleFamily_iff {k : Type u} {G : Type v} [Field k] [Monoid G]
    {ι : Type*} {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module k (W i)]
    {σ : ∀ i, Representation k G (W i)} :
    IsCompleteIrreducibleFamily σ ↔
      (∀ i, (σ i).IsIrreducible) ∧ (∀ i j, Nonempty ((σ i).Equiv (σ j)) → i = j) ∧
        ∀ (V : Type (max u v)) [AddCommGroup V] [Module k V] (τ : Representation k G V),
          τ.IsIrreducible → ∃ i, Nonempty (τ.Equiv (σ i)) := by
  refine ⟨fun hσ ↦ ⟨hσ.isIrreducible, hσ.eq_of_equiv, fun V _ _ τ _ ↦ hσ.exists_nonempty_equiv τ⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, fun I hI ↦ ?_⟩⟩
  have : IsSimpleModule k[G] (k[G] ⧸ I) := isSimpleModule_iff_quot_maximal.2 ⟨I, hI, ⟨.refl _ _⟩⟩
  obtain ⟨i, hi⟩ := h₃ _ (ofModule' (k := k) (G := G) (k[G] ⧸ I))
    ((TauCeti.Representation.isIrreducible_ofModule'_iff _).2 this)
  obtain ⟨e⟩ := TauCeti.Representation.nonempty_equiv_iff.1 hi
  exact ⟨i, ⟨(TauCeti.Representation.ofModule'AsModuleEquiv _).symm.trans e⟩⟩

variable (k G) in
/-- **A group with semisimple group algebra has a finite complete family of irreducible
representations**, consisting of left ideals of the group algebra. -/
theorem exists_isCompleteIrreducibleFamily [IsSemisimpleRing k[G]] :
    ∃ (n : ℕ) (I : Fin n → Ideal k[G]),
      IsCompleteIrreducibleFamily fun i ↦ ofModule' (k := k) (G := G) (I i) := by
  obtain ⟨n, I, -, hI, -, -, hne, hall, -⟩ :=
    TauCeti.exists_ringEquiv_pi_matrix_end_mulOpposite_blockMultiplicity k[G]
  refine ⟨n, I, fun i ↦ (TauCeti.Representation.isIrreducible_ofModule'_iff _).2 (hI i),
    fun i j hij ↦ ?_, fun M hM ↦ ?_⟩
  · obtain ⟨f⟩ := TauCeti.Representation.nonempty_equiv_iff.1 hij
    exact hne i j ⟨(TauCeti.Representation.ofModule'AsModuleEquiv (I i)).symm.trans
      (f.trans (TauCeti.Representation.ofModule'AsModuleEquiv (I j)))⟩
  · have : IsSimpleModule k[G] (k[G] ⧸ M) :=
      isSimpleModule_iff_quot_maximal.2 ⟨M, hM, ⟨.refl _ _⟩⟩
    obtain ⟨i, ⟨f⟩⟩ := hall (k[G] ⧸ M)
    exact ⟨i, ⟨f.trans (TauCeti.Representation.ofModule'AsModuleEquiv _).symm⟩⟩

end Representation
