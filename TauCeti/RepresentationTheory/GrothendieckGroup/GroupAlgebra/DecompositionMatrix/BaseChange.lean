/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Basic
public import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.BaseChange.NoetherDeuring

/-!
# Decomposition numbers under scalar extension

Extending the coefficients of stable lattices preserves their decomposition numbers when the
simple residue-field representations remain irreducible over the extended field. This is the
matrix form of scalar extension of reduction classes. Noether–Deuring ensures that scalar
extension reflects equivalence of the column representations.
-/

public section

open IsLocalRing
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O O' : Type u} [CommRing O] [IsLocalRing O] [CommRing O'] [IsLocalRing O']
  [Algebra O O'] [IsLocalHom (algebraMap O O')] {G : Type u} [Monoid G] [Finite G]

local notation "k₀" => ResidueField O
local notation "k₁" => ResidueField O'

/-- Extending lattices along a local ring map leaves their decomposition matrix unchanged
when the columns exhaust the simple representations over the original residue field and
remain irreducible over the extended residue field. Repeated columns are allowed. -/
theorem decompositionMatrix_baseChange {κ ι : Type*}
    {L : κ → Type u} [∀ c, AddCommGroup (L c)] [∀ c, Module O (L c)]
    [∀ c, Module.Finite O (L c)]
    (ρ : ∀ c, Representation O G (L c))
    {V : ι → Type u} [∀ i, AddCommGroup (V i)] [∀ i, Module k₀ (V i)]
    (σ : ∀ i, Representation k₀ G (V i))
    [∀ i, (σ i).IsIrreducible]
    (hirr : ∀ i, ((σ i).baseChange k₁).IsIrreducible)
    (hcomp : IsExhaustiveSimpleFamily fun i ↦ (σ i).asModuleFG) :
    decompositionMatrix (fun c ↦ (ρ c).baseChange O')
        (fun i ↦ ((σ i).baseChange k₁).asModule) =
      decompositionMatrix ρ (fun i ↦ (σ i).asModule) := by
  let σ' := fun i ↦ (σ i).baseChange k₁
  let : ∀ i, IsSimpleModule k₁[G] (σ' i).asModule := fun i ↦
    (Representation.irreducible_iff_isSimpleModule_asModule _).mp (hirr i)
  let : ∀ i, Module.Finite k₀ (V i) := fun i ↦
    inferInstanceAs (Module.Finite k₀ (σ i).asModule)
  let S := fun i ↦ (σ i).asModuleFG
  let S' := fun i ↦ (σ' i).asModuleFG
  have : IsArtinianRing k₀[G] := .of_finite k₀ _
  have : IsArtinianRing k₁[G] := .of_finite k₁ _
  ext c i
  rw [decompositionMatrix_eq_jordanHolderCoordinate _ S',
    decompositionMatrix_eq_jordanHolderCoordinate _ S,
    ← (ρ c).groupAlgebraBaseChangeK0_reductionK0 (O' := O')]
  let f := (jordanHolderCoordinate k₁[G] (S' i)).comp
    (groupAlgebraBaseChangeK0 (k := k₀) k₁ (G := G)).toAddMonoidHom
  let g := jordanHolderCoordinate k₀[G] (S i)
  have hfg : f = g := by
    apply AddMonoidHom.toIntLinearMap_injective
    refine LinearMap.ext_on_range (span_range_exactK0OfFamily_eq_top S hcomp) fun j ↦ ?_
    have hcol : groupAlgebraBaseChangeK0 k₁ (exactK0OfFamily S j) =
        exactK0OfFamily S' j := by
      simpa only [exactK0OfFamily_apply] using groupAlgebraBaseChangeK0_of_asModule k₁ (σ j)
    change jordanHolderCoordinate k₁[G] (S' i)
        (groupAlgebraBaseChangeK0 k₁ (exactK0OfFamily S j)) =
      jordanHolderCoordinate k₀[G] (S i) (exactK0OfFamily S j)
    rw [hcol]
    by_cases h : Nonempty ((σ j).Equiv (σ i))
    · obtain ⟨e⟩ := h
      rw [← jordanHolderCoordinate_congr k₁[G] (S' j)
          (Representation.asModuleLinearEquivOfEquiv (e.baseChange k₁)),
        ← jordanHolderCoordinate_congr k₀[G] (S j)
          (Representation.asModuleLinearEquivOfEquiv e),
        jordanHolderCoordinate_exactK0OfFamily_self, jordanHolderCoordinate_exactK0OfFamily_self]
    · have h' : ¬ Nonempty ((σ' j).Equiv (σ' i)) :=
        fun he ↦ h ((σ j).nonempty_equiv_of_nonempty_equiv_baseChange (σ i) he)
      rw [jordanHolderCoordinate_exactK0OfFamily_eq_zero S'
          ((Representation.isEmpty_equiv_iff (ρ := σ' j) (σ := σ' i)).mp
            (not_nonempty_iff.mp h')),
        jordanHolderCoordinate_exactK0OfFamily_eq_zero S
          ((Representation.isEmpty_equiv_iff (ρ := σ j) (σ := σ i)).mp
            (not_nonempty_iff.mp h))]
  exact DFunLike.congr_fun hfg (reductionK0 k₀ (ρ c))

end TauCeti
