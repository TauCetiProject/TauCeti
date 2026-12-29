/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Basic
public import TauCeti.RepresentationTheory.Irreducible.Absolute
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange

/-!
# Decomposition numbers under scalar extension

Extending the coefficients of stable lattices preserves their decomposition numbers when the
simple residue-field representations are absolutely irreducible. This is the matrix form of
scalar extension of reduction classes. Absolute irreducibility preserves the simplicity of the
columns, and Noether–Deuring ensures that distinct columns remain distinct.
-/

public section

open IsLocalRing
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

variable {O O' : Type u} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
  [Algebra O O'] [IsLocalHom (algebraMap O O')] {G : Type u} [Monoid G] [Finite G]

local notation "k₀" => ResidueField O
local notation "k₁" => ResidueField O'

/-- Extending lattices along a local ring map leaves their decomposition matrix unchanged
when the columns are a complete family of pairwise inequivalent, absolutely irreducible
representations of the original residue field. The columns over the new residue field are
indexed by the scalar extensions of the original representations. -/
theorem decompositionMatrix_baseChange {κ ι : Type*} [Finite ι]
    {L : κ → Type u} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k₀ (V i)]
    (σ : ∀ i, Representation k₀ G (V i))
    (habs : ∀ i, (σ i).IsAbsolutelyIrreducible)
    (hnoniso : Pairwise fun i j ↦ IsEmpty ((σ i).Equiv (σ j)))
    (hcomp : letI : ∀ i, Module.Finite k₀ (V i) := fun i ↦ (habs i).finiteDimensional
      IsExhaustiveSimpleFamily fun i ↦ (σ i).asModuleFG) :
    letI : Algebra k₀ k₁ := (ResidueField.map (algebraMap O O')).toAlgebra
    letI : ∀ c, Module.Finite O' (O' ⊗[O] L c) := fun _ ↦ inferInstance
    let σ' := fun i ↦ (σ i).baseChange k₁
    letI : ∀ i, AddCommGroup (σ' i).asModule := fun _ ↦ inferInstance
    letI : ∀ i, Module k₁[G] (σ' i).asModule := fun _ ↦ inferInstance
    decompositionMatrix (fun c ↦ (ρ c).baseChange O') (fun i ↦ (σ' i).asModule) =
      decompositionMatrix ρ (fun i ↦ (σ i).asModule) := by
  classical
  let := Fintype.ofFinite ι
  let : Algebra k₀ k₁ := (ResidueField.map (algebraMap O O')).toAlgebra
  let : ∀ c, Module.Finite O' (O' ⊗[O] L c) := fun _ ↦ inferInstance
  let : ∀ i, Module.Finite k₀ (V i) := fun i ↦ (habs i).finiteDimensional
  let : ∀ i, (σ i).IsIrreducible := fun i ↦ (habs i).isIrreducible
  let σ' := fun i ↦ (σ i).baseChange k₁
  let : ∀ i, (σ' i).IsIrreducible := fun i ↦
    (Representation.isAbsolutelyIrreducible_baseChange_iff.mpr (habs i)).isIrreducible
  let S := fun i ↦ (σ i).asModuleFG
  let S' := fun i ↦ (σ' i).asModuleFG
  let : ∀ i, IsSimpleModule k₁[G] (S' i) := fun i ↦
    (Representation.irreducible_iff_isSimpleModule_asModule (σ' i)).mp inferInstance
  have hS : Pairwise fun i j ↦ IsEmpty ((S i : Type u) ≃ₗ[k₀[G]] S j) :=
    fun i j hij ↦ (Representation.isEmpty_equiv_iff (ρ := σ i) (σ := σ j)).mp (hnoniso hij)
  have hS' : Pairwise fun i j ↦ IsEmpty ((S' i : Type u) ≃ₗ[k₁[G]] S' j) :=
    fun i j hij ↦ (Representation.isEmpty_equiv_iff (ρ := σ' i) (σ := σ' j)).mp
      ⟨fun e ↦ (hnoniso hij).false
        ((σ i).nonempty_equiv_of_nonempty_equiv_baseChange (σ j) ⟨e⟩).some⟩
  have : IsArtinianRing k₁[G] := .of_finite k₁ _
  ext c i
  have h := congrArg (jordanHolderCoordinate k₁[G] (S' i) ∘ groupAlgebraBaseChangeK0 k₁)
    (reductionK0_eq_sum_decompositionMatrix ρ S hS hcomp c)
  simp only [Function.comp_apply, groupAlgebraBaseChangeK0_reductionK0, map_sum, map_zsmul] at h
  have hcol (j : ι) : groupAlgebraBaseChangeK0 k₁ (ExactK0.of (S j)) =
      exactK0OfFamily S' j := by
    rw [exactK0OfFamily_apply]
    exact groupAlgebraBaseChangeK0_of_asModule k₁ (σ j)
  simp only [hcol, jordanHolderCoordinate_exactK0OfFamily S' hS', zsmul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  rw [decompositionMatrix_eq_jordanHolderCoordinate _ S']
  exact h

end TauCeti
