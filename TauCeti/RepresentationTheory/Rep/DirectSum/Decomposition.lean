/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Rep.DirectSum.AsModule
public import TauCeti.RepresentationTheory.Rep.DirectSum.Character
import Mathlib.LinearAlgebra.DirectSum.Finite
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Semisimple
import TauCeti.RingTheory.KrullSchmidt.DirectSum

/-!
# Direct sum decompositions of monoid representations

Characters detect decompositions of finite-dimensional semisimple representations in
characteristic zero. For irreducible summands, the module multiplicity theorem and
Krull–Schmidt uniqueness apply via the monoid algebra. A decomposition of the module over the
monoid algebra into simple submodules gives one of the representation into irreducible
subrepresentations (`Representation.exists_nonempty_equiv_directSum_isIrreducible_of_linearEquiv`).
In particular every semisimple representation that is finitely generated over the monoid algebra is
a finite direct sum of irreducible subrepresentations.
-/

public section

open scoped MonoidAlgebra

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

/-- A decomposition of the group-algebra module of `ρ` into a direct sum of simple submodules is a
decomposition of `ρ` into a direct sum of irreducible subrepresentations. -/
theorem exists_nonempty_equiv_directSum_isIrreducible_of_linearEquiv
    {N : ι → Submodule k[G] ρ.asModule} (e : ρ.asModule ≃ₗ[k[G]] Π₀ i, N i)
    (hN : ∀ i, IsSimpleModule k[G] (N i)) :
    ∃ S : ι → Subrepresentation ρ, (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      Nonempty (ρ.Equiv (directSum fun i ↦ (S i).toRepresentation)) := by
  -- The simple submodules are carried by subrepresentations.
  obtain ⟨S, rfl⟩ : ∃ S : ι → Subrepresentation ρ, (fun i ↦ (S i).asSubmodule) = N :=
    Subrepresentation.subrepresentationSubmoduleOrderIso.surjective.comp_left N
  exact ⟨S, fun i ↦ isIrreducible_toRepresentation_of_isAtom
    (Subrepresentation.isSimpleModule_asSubmodule_iff.mp (hN i)),
    ⟨TauCeti.Representation.equivOfAsModuleLinearEquiv <| e ≪≫ₗ
      DFinsupp.mapRange.linearEquiv (fun i ↦ (S i).asModuleEquivAsSubmodule.symm) ≪≫ₗ
        (directSumAsModuleEquiv fun i ↦ (S i).toRepresentation).symm⟩⟩

variable (ρ) in
/-- **A finitely generated semisimple representation is a finite direct sum of irreducible
subrepresentations.** Finite generation is over the monoid algebra, so it holds in particular for a
finite-dimensional representation. The monoid need not be finite, and the field is arbitrary. -/
theorem exists_nonempty_equiv_directSum_isIrreducible [Module.Finite k[G] ρ.asModule]
    [ρ.IsSemisimpleRepresentation] :
    ∃ (m : ℕ) (S : Fin m → Subrepresentation ρ), (∀ i, (S i).toRepresentation.IsIrreducible) ∧
      Nonempty (ρ.Equiv (directSum fun i ↦ (S i).toRepresentation)) := by
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  obtain ⟨m, N, e, hN⟩ := IsSemisimpleModule.exists_linearEquiv_fin_dfinsupp k[G] ρ.asModule
  exact ⟨m, exists_nonempty_equiv_directSum_isIrreducible_of_linearEquiv e hN⟩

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
