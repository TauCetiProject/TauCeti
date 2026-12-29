/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.BaseChange
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Surjectivity
import TauCeti.RepresentationTheory.Lattice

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

variable [IsDomain O] [IsDiscreteValuationRing O] [IsDomain O'] [IsDiscreteValuationRing O']
  [IsLocalHom (algebraMap O O')] {K K' : Type u} [Field K] [CharZero K] [Field K'] [CharZero K']
  [Algebra O K] [IsFractionRing O K] [Algebra O' K'] [IsFractionRing O' K']
  [Algebra K K'] [Algebra O K'] [IsScalarTower O K K'] [IsScalarTower O O' K']

/-- The decomposition map commutes with scalar extension along compatible maps of discrete
valuation rings and their characteristic-zero fraction fields, including nonsplitting systems. -/
theorem groupAlgebraBaseChangeK0_comp_decompositionMap {H : Type u} [Group H] [Finite H] :
    (groupAlgebraBaseChangeK0 k₁ (G := H)).toAddMonoidHom.comp
        (decompositionMap (O := O) (K := K)) =
      (decompositionMap (O := O') (K := K')).comp
        (groupAlgebraBaseChangeK0 (k := K) K' (G := H)).toAddMonoidHom := by
  apply hom_ext_fdRep
  intro V
  obtain ⟨n, τ, ⟨e⟩⟩ := Representation.exists_nonempty_equiv_baseChange O V.ρ
  have hL : (ExactK0.of (FGModuleCat.of K[H] (Representation.asModule V.ρ)) :
      ExactK0 (finiteModulesExactStructure K[H])) =
      ExactK0.of (FGModuleCat.of K[H] (τ.baseChange K).asModule) :=
    ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv
      e.symm).toFGModuleCatIso
  rw [hL]
  simp only [AddMonoidHom.comp_apply, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass,
    decompositionMap_of_baseChange, groupAlgebraBaseChangeK0_of_asModule,
    Representation.groupAlgebraBaseChangeK0_reductionK0]
  have eTower := (τ.baseChangeTowerEquiv (A := K) (B := K')).trans
    (τ.baseChangeTowerEquiv (A := O') (B := K')).symm
  have he : (ExactK0.of (FGModuleCat.of K'[H]
      ((τ.baseChange K).baseChange K').asModule) :
      ExactK0 (finiteModulesExactStructure K'[H])) =
      ExactK0.of (FGModuleCat.of K'[H]
        ((τ.baseChange O').baseChange K').asModule) :=
    ExactK0.of_congr (Representation.asModuleLinearEquivOfEquiv eTower).toFGModuleCatIso
  rw [he, decompositionMap_of_baseChange]

end TauCeti
