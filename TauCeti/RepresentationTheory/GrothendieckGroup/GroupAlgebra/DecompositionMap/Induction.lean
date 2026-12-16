/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Induction
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Projection
import TauCeti.RepresentationTheory.Induction.BaseChange

/-!
# The decomposition map commutes with induction

Let `O` be a discrete valuation ring with fraction field `K` of characteristic zero and
residue field `k`, let `G` be a finite group and `S ≤ G` a subgroup. The decomposition map
`TauCeti.decompositionMap : G₀(K[G]) →+ G₀(k[G])` of
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/DecompositionMap/Basic.lean` commutes
with induction from `S`:

```text
d_G (Ind_S^G x) = Ind_S^G (d_S x),   x ∈ G₀(K[S]).
```

Indeed, if `L` is an `S`-stable full `O`-lattice in a representation `V` of `S` over `K`,
then the induced `O`-representation `Ind_S^G L` is finitely generated and torsion-free over
`O`, and its scalar extension to `K` is the induced representation `Ind_S^G V`
(`Rep.indBaseChangeEquiv` applied to the rationalization of `L`). By the well-definedness
of reduction of stable lattices
(`TauCeti.reductionK0_residueField_eq_of_nonempty_equiv_baseChange`), the reduction class
of `Ind_S^G V` is therefore the reduction class of `Ind_S^G L`, and scalar extension to `k`
commutes with induction (`Rep.indBaseChangeEquiv` again), so this class is the induction
of the reduction class of `L`, that is, of `V`.

## Main results

* `TauCeti.reductionK0_ind_subtype`: over a general commutative ring `O` and a
  commutative `O`-algebra `k`, the reduction class of an induced representation of a
  finitely generated `S`-representation is the induction of its reduction class.
* `FDRep.reductionK0_indFDRep`: the reduction class of an induced finite-dimensional
  representation is the induction of the reduction class.
* `TauCeti.decompositionMap_comp_indK0` and `TauCeti.decompositionMap_indK0`: the
  decomposition map commutes with induction from a subgroup, as a composite of
  homomorphisms and on classes.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2 and §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), §9.4.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra TensorProduct

namespace TauCeti

universe u

section InductionOverGeneralRing

variable {O : Type u} [CommRing O] {G : Type u} [Group G] [Finite G] (S : Subgroup G)
  {W : Type u} [AddCommGroup W] [Module O W]

/-- **The reduction class of an induced representation.** For a finitely
generated representation `ρ` of `S` over a commutative ring `O` and a commutative
`O`-algebra `k`, the reduction class of the induced representation `Ind_S^G ρ` is
the induction of the reduction class of `ρ`: scalar extension to `k` commutes
with induction (`Rep.indBaseChangeEquiv`). -/
theorem reductionK0_ind_subtype (k : Type u) [CommRing k] [Algebra O k]
    [Module.Finite O W] (ρ : Representation O S W) :
    reductionK0 k (Representation.ind S.subtype ρ) =
      indK0 k S (reductionK0 k ρ) := by
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  rw [reductionK0_def, reductionK0_def]
  refine (ExactK0.of_congr (LinearEquiv.toFGModuleCatIso (R :=
    k[G])
    (Representation.asModuleLinearEquivOfEquiv
      (Rep.indBaseChangeEquiv (Rep.of ρ))))).trans ?_
  exact (indK0_of_asModule_of_equiv k S _ _
    (Representation.Equiv.refl _)).symm

end InductionOverGeneralRing

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K]
  {G : Type u} [Group G] [Finite G] (S : Subgroup G)

/-- **The reduction class of an induced representation.** For a finite-dimensional
representation `V` of a subgroup `S` of `G` over `K`, the reduction class of the induced
representation `Ind_S^G V` is the induction, from `S` to `G`, of the reduction class of
`V`. -/
theorem _root_.FDRep.reductionK0_indFDRep (V : FDRep K S) :
    FDRep.reductionK0 (IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) (indFDRep V) =
      indK0 (IsLocalRing.ResidueField O) S
        (FDRep.reductionK0 (IsLocalRing.ResidueField O) (O := O) (K := K) (G := S) V) := by
  classical
  have : S.FiniteIndex := Subgroup.finiteIndex_of_finite_quotient
  let := Module.restrictScalars O K (Representation.IndV S.subtype V.ρ)
  let := IsScalarTower.restrictScalars O K (Representation.IndV S.subtype V.ρ)
  let := Module.restrictScalars O K ↥(indFDRep V)
  let := IsScalarTower.restrictScalars O K ↥(indFDRep V)
  let := Module.restrictScalars O K ↥V
  let := IsScalarTower.restrictScalars O K ↥V
  -- The chosen stable lattices of `V`, of `Ind_S^G V` in the `IndV` model, and of `indFDRep V`.
  let L : Subrepresentation (Representation.restrictScalars O V.ρ) :=
    Representation.stableLattice (O := O) (K := K) (G := S) V.ρ
  have : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O L.toSubmodule := Submodule.IsLattice.free K _
  let M : Subrepresentation
      (Representation.restrictScalars O (Representation.ind S.subtype V.ρ)) :=
    Representation.stableLattice (O := O) (K := K) (G := G)
      (Representation.ind S.subtype V.ρ)
  have : Module.Finite O M.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O M.toSubmodule := Submodule.IsLattice.free K _
  have : Module.IsTorsionFree O (Representation.IndV S.subtype L.toRepresentation) :=
    Representation.isTorsionFree_indV L.toRepresentation
  have : Module.IsTorsionFree O (Representation.IndV S.subtype V.ρ) :=
    Module.IsTorsionFree.trans_faithfulSMul O K (Representation.IndV S.subtype V.ρ)
  let M' : Subrepresentation (Representation.restrictScalars O (indFDRep V).ρ) :=
    Representation.stableLattice (O := O) (K := K) (G := G) (indFDRep V).ρ
  have : Module.Finite O M'.toSubmodule := Submodule.IsLattice.finite K _
  have eFG : _root_.Representation.Equiv (indFDRep V).ρ (Representation.ind S.subtype V.ρ) :=
    _root_.Representation.Equiv.mk (indFDRepForgetEquiv V).toLinearEquiv
      (indFDRepForgetEquiv V).isIntertwining'
  -- Rationalize `L`, induce, and move the scalar extension to `K` inside the induction.
  have hbase : Nonempty ((M.toRepresentation.baseChange K).Equiv
      ((Representation.ind S.subtype L.toRepresentation).baseChange K)) :=
    ⟨M.rationalizationEquiv.trans
      ((L.rationalizationEquiv.ind S.subtype).symm.trans
        (Rep.indBaseChangeEquiv (Rep.of L.toRepresentation)).symm)⟩
  calc FDRep.reductionK0 (IsLocalRing.ResidueField O) (O := O) (K := K) (G := G) (indFDRep V)
      = reductionK0 (IsLocalRing.ResidueField O) M'.toRepresentation :=
        FDRep.reductionK0_eq_of_isFullLattice (indFDRep V) M'
    _ = reductionK0 (IsLocalRing.ResidueField O) M.toRepresentation :=
        reductionK0_eq_of_equiv_of_isFullLattice M' M eFG
    _ = reductionK0 (IsLocalRing.ResidueField O)
          (Representation.ind S.subtype L.toRepresentation) :=
        reductionK0_residueField_eq_of_nonempty_equiv_baseChange K hbase
    _ = indK0 (IsLocalRing.ResidueField O) S
          (reductionK0 (IsLocalRing.ResidueField O) L.toRepresentation) :=
        reductionK0_ind_subtype S (IsLocalRing.ResidueField O) L.toRepresentation
    _ = indK0 (IsLocalRing.ResidueField O) S
          (FDRep.reductionK0 (IsLocalRing.ResidueField O) (O := O) (K := K) (G := S) V) := by
        rw [FDRep.reductionK0_eq_of_isFullLattice V L]

/-- **The decomposition map commutes with induction**, as a composite of homomorphisms:
inducing a class from `S` to `G` over `K` and then applying the decomposition map for `G`
is applying the decomposition map for `S` and then inducing over the residue field. -/
theorem decompositionMap_comp_indK0 :
    (decompositionMap (O := O) (K := K) (G := G)).comp (indK0 K S) =
      (indK0 (IsLocalRing.ResidueField O) S).comp
        (decompositionMap (O := O) (K := K) (G := S)) := by
  apply hom_ext_fdRep
  intro V
  simp only [AddMonoidHom.comp_apply]
  rw [← fdRepK0RingEquiv_of, indK0_fdRepK0RingEquiv_of, fdRepK0RingEquiv_of,
    decompositionMap_of_fdRep, fdRepK0RingEquiv_of, decompositionMap_of_fdRep,
    FDRep.reductionK0_indFDRep]

/-- **The decomposition map commutes with induction**, on classes:
`TauCeti.decompositionMap_comp_indK0` evaluated at a class `x`. -/
@[simp]
theorem decompositionMap_indK0 (x : ExactK0 (finiteModulesExactStructure K[S])) :
    decompositionMap (O := O) (K := K) (G := G) (indK0 K S x) =
      indK0 (IsLocalRing.ResidueField O) S
        (decompositionMap (O := O) (K := K) (G := S) x) :=
  DFunLike.congr_fun (decompositionMap_comp_indK0 S) x

end TauCeti
