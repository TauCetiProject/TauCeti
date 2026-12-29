/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Direct sum decompositions of monoid representations

Characters detect decompositions of finite-dimensional semisimple representations in
characteristic zero. For irreducible summands, the module multiplicity theorem and
Krull–Schmidt uniqueness apply via the monoid algebra.
-/

public section

namespace Representation

variable {k G ι : Type*} [Field k] [Monoid G]
  {V : Type*} [AddCommGroup V] [Module k V]
  {U : ι → Type*} [∀ i, AddCommGroup (U i)] [∀ i, Module k (U i)]
  {ρ : Representation k G V} {π : ∀ i, Representation k G (U i)}

/-- A finite family of semisimple representations decomposes a semisimple representation
in characteristic zero exactly when the characters add up. -/
theorem nonempty_equiv_directSum_iff_character_eq_sum [CharZero k] [Fintype ι]
    [FiniteDimensional k V] [∀ i, FiniteDimensional k (U i)]
    [ρ.IsSemisimpleRepresentation] [∀ i, (π i).IsSemisimpleRepresentation] :
    Nonempty (ρ.Equiv (directSum π)) ↔ ρ.character = ∑ i, (π i).character := by
  have h : (directSum π).character = ∑ i, (π i).character := by
    funext g
    rw [char_directSum, Finset.sum_apply]
  rw [← h]
  exact ⟨fun ⟨e⟩ ↦ char_iso e, nonempty_equiv_of_character_eq_of_isSemisimpleRepresentation _ _⟩

/-- In a finite irreducible decomposition over an arbitrary field, each copy of `τ`
contributes the dimension of its endomorphism algebra to the intertwining space. -/
theorem Equiv.finrank_intertwiningMap_eq_natCard_mul_finrank_intertwiningMap_self [Finite ι]
    [∀ i, (π i).IsIrreducible] (e : ρ.Equiv (directSum π))
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (τ : Representation k G W) [τ.IsIrreducible] :
    Module.finrank k (τ.IntertwiningMap ρ) =
      Nat.card {i // Nonempty (τ.Equiv (π i))} * Module.finrank k (τ.IntertwiningMap τ) := by
  let := Fintype.ofFinite ι
  let E := TauCeti.Representation.asModuleLinearEquivOfEquiv e ≪≫ₗ
    directSumAsModuleEquiv π ≪≫ₗ DFinsupp.linearEquivFunOnFintype
  rw [(IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
    E.finrank_linearMap_eq_natCard_mul_finrank_end (k := k),
    (IntertwiningMap.equivLinearMapAsModule τ τ).finrank_eq]
  exact congrArg (· * _) (Nat.card_congr (Equiv.subtypeEquivRight fun _ ↦
    TauCeti.Representation.nonempty_equiv_iff.symm))

/-- Over an algebraically closed field, the dimension of the intertwining space from a
finite-dimensional irreducible counts its copies in a finite irreducible decomposition. -/
theorem Equiv.finrank_intertwiningMap_eq_natCard [IsAlgClosed k] [Finite ι]
    [∀ i, (π i).IsIrreducible] (e : ρ.Equiv (directSum π))
    {W : Type*} [AddCommGroup W] [Module k W] [FiniteDimensional k W]
    (τ : Representation k G W) [τ.IsIrreducible] :
    Module.finrank k (τ.IntertwiningMap ρ) = Nat.card {i // Nonempty (τ.Equiv (π i))} := by
  rw [e.finrank_intertwiningMap_eq_natCard_mul_finrank_intertwiningMap_self τ,
    IsIrreducible.finrank_intertwiningMap_self, mul_one]

/-- **Krull–Schmidt uniqueness for irreducible representations.** An equivalence between
two sums of irreducibles matches their summands up to equivalence, provided the second
family is finite. -/
theorem Equiv.exists_equiv_nonempty_equiv_of_directSum
    {κ : Type*} [Finite κ] {T : κ → Type*} [∀ j, AddCommGroup (T j)] [∀ j, Module k (T j)]
    {σ : ∀ j, Representation k G (T j)} [∀ i, (π i).IsIrreducible]
    [∀ j, (σ j).IsIrreducible] (e : (directSum π).Equiv (directSum σ)) :
    ∃ f : ι ≃ κ, ∀ i, Nonempty ((π i).Equiv (σ (f i))) := by
  let E := (directSumAsModuleEquiv π).symm ≪≫ₗ
    TauCeti.Representation.asModuleLinearEquivOfEquiv e ≪≫ₗ directSumAsModuleEquiv σ
  obtain ⟨f, hf⟩ := TauCeti.exists_equiv_linearEquiv_of_directSumEquiv E
    (fun _ ↦ inferInstance) (fun _ ↦ TauCeti.IsSimpleModule.isIndecomposableModule)
  exact ⟨f, fun i ↦ TauCeti.Representation.nonempty_equiv_iff.mpr (hf i)⟩

end Representation
