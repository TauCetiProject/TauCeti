/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
import TauCeti.LinearAlgebra.LinearMap.EqOn
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation.Semisimple

/-!
# Commutants of multiplicity-free representations

For a finite-dimensional semisimple representation of a monoid over an algebraically
closed field, the equivariant endomorphisms commute exactly when each irreducible
occurs with multiplicity at most one. Multiplicity is measured by the dimension of
the space of intertwining maps from the irreducible. In particular this criterion
applies to the permutation representation on cosets in a finite Gelfand pair.

The implication from the dimension bound to commutativity works over any field.
In the other direction, Mathlib's Schur lemma
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed`
identifies the endomorphisms of a simple summand with the scalars.

See I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., VII.1.
-/

public section

universe u

namespace Representation

open Module

variable {k : Type u} {G V : Type*} [Field k] [Monoid G] [AddCommGroup V] [Module k V]
  (ρ : Representation k G V) [ρ.IsSemisimpleRepresentation]

/-- If the commutant of a semisimple representation is commutative, the space of
intertwiners from any irreducible with only scalar endomorphisms has dimension
at most one. -/
theorem rank_intertwiningMap_le_one_of_isMulCommutative
    (h : IsMulCommutative (IntertwiningMap ρ ρ)) {W : Type*} [AddCommGroup W] [Module k W]
    (σ : Representation k G W) [σ.IsIrreducible]
    (hσ : Function.Surjective (algebraMap k (IntertwiningMap σ σ))) :
    Module.rank k (IntertwiningMap σ ρ) ≤ 1 := by
  by_cases hzero : ∀ f : IntertwiningMap σ ρ, f = 0
  · exact rank_le_one 0 fun f ↦ ⟨0, by rw [zero_smul, hzero f]⟩
  push Not at hzero
  obtain ⟨f, hf⟩ := hzero
  have hinj := (IsIrreducible.injective_or_eq_zero f).resolve_right hf
  -- Extend the identity along f to obtain an equivariant retraction.
  have := (isSemisimpleRepresentation_iff_isSemisimpleModule_asModule ρ).mp ‹_›
  have hmap (x : σ.asModule) : IntertwiningMap.equivLinearMapAsModule σ ρ f x =
      ρ.asModuleEquiv.symm (f (σ.asModuleEquiv x)) := by
    rw [IntertwiningMap.equivLinearMapAsModule_apply, asModuleEquiv_symm_apply, asModuleEquiv_apply]
  have hinj' : Function.Injective (IntertwiningMap.equivLinearMapAsModule σ ρ f) := by
    intro x y hxy
    rw [hmap, hmap] at hxy
    exact σ.asModuleEquiv.injective (hinj (ρ.asModuleEquiv.symm.injective hxy))
  obtain ⟨p, hp⟩ := IsSemisimpleModule.extension_property
    (IntertwiningMap.equivLinearMapAsModule σ ρ f) hinj' .id
  let r := (IntertwiningMap.equivLinearMapAsModule ρ σ).symm p
  have hr (x : W) : r (f x) = x := by
    simpa only [r, IntertwiningMap.equivLinearMapAsModule_symm_apply, LinearMap.comp_apply,
      hmap, LinearMap.id_apply, LinearEquiv.apply_symm_apply] using
      congrArg σ.asModuleEquiv (DFunLike.congr_fun hp (σ.asModuleEquiv.symm x))
  -- Commuting f ∘ r with g ∘ r forces g to factor through the same copy of σ.
  refine rank_le_one f fun g ↦ ?_
  obtain ⟨c, hc⟩ := hσ (r.comp g)
  refine ⟨c, ?_⟩
  ext x
  have hs : r (g x) = c • x := by simpa using DFunLike.congr_fun hc.symm x
  have heq := DFunLike.congr_fun (isMulCommutative_iff.mp h (f.comp r) (g.comp r)) (f x)
  simpa [hr, hs] using heq

/-- Endomorphisms of a semisimple representation commute if each simple summand
has at most a line of intertwining maps into the representation. -/
theorem isMulCommutative_intertwiningMap_of_rank_le_one
    (h : ∀ S : Subrepresentation ρ, IsAtom S →
      Module.rank k (IntertwiningMap S.toRepresentation ρ) ≤ 1) :
    IsMulCommutative (IntertwiningMap ρ ρ) := by
  refine isMulCommutative_iff.mpr fun a b ↦ LinearMap.ext_of_iSup_eq_top
    (isSemisimpleRepresentation_iff_iSup_atoms_eq_top.mp ‹ρ.IsSemisimpleRepresentation›)
    fun ⟨S, hS⟩ v hv ↦ ?_
  -- Every endomorphism acts by a scalar on the inclusion of this summand.
  have hi : S.subtype ≠ 0 := mt S.subtype_eq_zero_iff.mp hS.ne_bot
  have hdim := (h S hS).antisymm
    (Cardinal.one_le_iff_pos.mpr (rank_pos_iff_exists_ne_zero.mpr ⟨_, hi⟩))
  rw [rank_eq_one_iff_finrank_eq_one] at hdim
  have scalar (t : IntertwiningMap ρ ρ) : ∃ c : k, ∀ x : S.toSubmodule, t x = c • (x : V) := by
    obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' S.subtype hi).mp hdim (t.comp S.subtype)
    exact ⟨c, fun x ↦ by simpa using DFunLike.congr_fun hc.symm x⟩
  obtain ⟨c, hc⟩ := scalar a
  obtain ⟨d, hd⟩ := scalar b
  simp only [IntertwiningMap.mul_apply, hc ⟨v, hv⟩, hd ⟨v, hv⟩, map_smul, smul_comm d c]

variable [FiniteDimensional k V]

/-- **Multiplicity-free criterion.** Over an algebraically closed field, a
finite-dimensional semisimple representation has commutative commutant precisely
when every irreducible occurs at most once. It suffices to test representations
in the universe of the field. -/
theorem isMulCommutative_intertwiningMap_iff_finrank_le_one [IsAlgClosed k] :
    IsMulCommutative (IntertwiningMap ρ ρ) ↔
      ∀ (W : Type u) [AddCommGroup W] [Module k W] [Module.Finite k W]
        (σ : Representation k G W), σ.IsIrreducible → finrank k (IntertwiningMap σ ρ) ≤ 1 := by
  constructor
  · intro h W _ _ _ σ hσ
    apply finrank_le_of_rank_le
    simpa only [Nat.cast_one] using ρ.rank_intertwiningMap_le_one_of_isMulCommutative h σ
      IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAlgClosed.surjective
  · intro h
    refine ρ.isMulCommutative_intertwiningMap_of_rank_le_one fun S hS ↦ ?_
    let e := FDRep.ofShrinkEquiv S.toRepresentation
    rw [← finrank_eq_rank, Nat.cast_le_one, ← (e.intertwiningMapCongr (.refl ρ)).finrank_eq]
    exact h _ _ (e.symm.isIrreducible (isIrreducible_toRepresentation_of_isAtom hS))

end Representation
