/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Surjectivity

/-!
# Scalar extension of the decomposition map

For a map of modular systems, the decomposition map commutes with scalar extension on the
fraction fields and on the residue fields. On a representation class, both routes give the
class of the scalar extension of the reduced lattice. The comparison uses
`Representation.baseChangeTowerEquiv` on both the ordinary and modular sides and
`decompositionMap_of_baseChange` to compute the decomposition map on a lattice.
-/

public section

open CategoryTheory IsLocalRing
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O O' : Type u} [CommRing O] [CommRing O'] [Algebra O O']

local notation "k₀" => ResidueField O
local notation "k₁" => ResidueField O'

section LocalRing

variable [IsLocalRing O] [IsLocalRing O'] [IsLocalHom (algebraMap O O')]
  {G : Type u} [Monoid G] [Finite G]

/-- Reducing an extended lattice gives the scalar extension of its original reduction class. -/
theorem groupAlgebraBaseChangeK0_reductionK0 {W : Type u} [AddCommGroup W] [Module O W]
    [Module.Finite O W] (ρ : Representation O G W) :
    letI : Algebra k₀ k₁ := (ResidueField.map (algebraMap O O')).toAlgebra
    groupAlgebraBaseChangeK0 k₁ (reductionK0 k₀ ρ) =
      reductionK0 k₁ (ρ.baseChange O') := by
  let : Algebra k₀ k₁ := (ResidueField.map (algebraMap O O')).toAlgebra
  let : Algebra O k₁ := ((residue O').comp (algebraMap O O')).toAlgebra
  let : IsScalarTower O O' k₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  let : IsScalarTower O k₀ k₁ := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  rw [reductionK0_def k₀ ρ, groupAlgebraBaseChangeK0_of_asModule, reductionK0_def]
  let e := (ρ.baseChangeTowerEquiv (A := k₀) (B := k₁)).trans
    (ρ.baseChangeTowerEquiv (A := O') (B := k₁)).symm
  exact ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso

end LocalRing

variable [IsDomain O] [IsDiscreteValuationRing O] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsLocalHom (algebraMap O O')] {K K' : Type u} [Field K] [CharZero K] [Field K'] [CharZero K']
  [Algebra O K] [IsFractionRing O K] [Algebra O' K'] [IsFractionRing O' K']
  [Algebra K K'] [Algebra O K'] [IsScalarTower O K K'] [IsScalarTower O O' K']

/-- The decomposition map commutes with scalar extension along compatible maps of discrete
valuation rings and their characteristic-zero fraction fields, including nonsplitting systems. -/
theorem groupAlgebraBaseChangeK0_comp_decompositionMap {H : Type u} [Group H] [Finite H] :
    letI : Algebra k₀ k₁ := (ResidueField.map (algebraMap O O')).toAlgebra
    (groupAlgebraBaseChangeK0 k₁ (G := H)).toAddMonoidHom.comp
        (decompositionMap (O := O) (K := K)) =
      (decompositionMap (O := O') (K := K')).comp
        (groupAlgebraBaseChangeK0 (k := K) K' (G := H)).toAddMonoidHom := by
  let : Algebra k₀ k₁ := (ResidueField.map (algebraMap O O')).toAlgebra
  apply hom_ext_fdRep
  intro V
  let := Module.restrictScalars O K V
  let := IsScalarTower.restrictScalars O K V
  let L := Representation.stableLattice (O := O) V.ρ
  have : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O L.toSubmodule := Submodule.IsLattice.free K _
  have hL : (ExactK0.of (FGModuleCat.of K[H] (Representation.asModule V.ρ)) :
      ExactK0 (finiteModulesExactStructure K[H])) =
      ExactK0.of (FGModuleCat.of K[H] (L.toRepresentation.baseChange K).asModule) :=
    ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv
      L.rationalizationEquiv.symm).toFGModuleCatIso
  rw [hL]
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    decompositionMap_of_baseChange, groupAlgebraBaseChangeK0_of_asModule,
    groupAlgebraBaseChangeK0_reductionK0]
  have e := (L.toRepresentation.baseChangeTowerEquiv (A := K) (B := K')).trans
    (L.toRepresentation.baseChangeTowerEquiv (A := O') (B := K')).symm
  have he : (ExactK0.of (FGModuleCat.of K'[H]
      ((L.toRepresentation.baseChange K).baseChange K').asModule) :
      ExactK0 (finiteModulesExactStructure K'[H])) =
      ExactK0.of (FGModuleCat.of K'[H]
        ((L.toRepresentation.baseChange O').baseChange K').asModule) :=
    ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv e).toFGModuleCatIso
  rw [he, decompositionMap_of_baseChange]

end TauCeti
