/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic

/-!
# Brauer's decomposition homomorphism

Let `R` be a discrete valuation ring with fraction field `K`, and let `k` be a field equipped
with a surjective ring homomorphism `R → k` whose kernel is the maximal ideal of `R`. This
module constructs **Brauer's decomposition ring homomorphism**

`TauCeti.decompositionMapK0 : G₀(K[G]) →+* G₀(k[G])`,

characterized on lattices by `d([V]) = [k ⊗_R L]` for any `G`-stable `R`-lattice `L` in `V`:
the class of a finite-dimensional `K`-representation is sent to the class of the reduction of
any of its stable lattices, which does not depend on the lattice by
`TauCeti.reductionK0_eq_of_nonempty_equiv_baseChange_of_ker_eq_maximalIdeal`. Additivity along
short exact sequences of finite-dimensional representations is proved by pulling a lattice in
the middle term back and pushing it forward along the sequence.

## Main declarations

- `TauCeti.decompositionMapK0`: the decomposition ring homomorphism `G₀(K[G]) →+* G₀(k[G])`.
- `TauCeti.decompositionMapK0_of_lattice`: its characterization by any stable lattice.
- `TauCeti.decompositionMapK0_of_fdRep`: its value on the class of a representation.
- `TauCeti.decompositionMapK0_residueField`: at the residue field it is
  `TauCeti.decompositionMap`.

## Attribution

The declarations in this file are ported from PaperLib:
`PaperLib/RepresentationTheory/GrothendieckGroup/ModularDecomposition/Map.lean` in
google-deepmind/formal-papers (commit `642cfe616ff9cac7357068d0bb3f4043ef4a7be6`),
licensed under the Apache License 2.0.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §15.2 (the decomposition homomorphism `d : R_K(G) → R_k(G)`).
-/

public section

namespace TauCeti

open CategoryTheory CategoryTheory.Limits Function TensorProduct
open _root_.Representation (IntertwiningMap)
open scoped _root_.MonoidAlgebra Pointwise Matrix ModuleCat.Algebra

universe u

section DecompositionMap

variable {R K k G : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  [Field k] [Algebra R k] [Monoid G] [Finite G]

section FDRepReduction

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite G] in
/-- The tensor unit of `FDRep R G` carries the trivial representation: its action is
`Representation.trivial R G R`, since both actions are the identity, by
`FDRep.tensorUnit_ρ`. This is the identification used silently, through definitional
equality, in `fdRepReductionK0_tensorUnit` below. -/
private lemma fdRepTensorUnit_ρ_eq_trivial :
    (MonoidalCategoryStruct.tensorUnit (FDRep R G)).ρ =
      _root_.Representation.trivial R G R := by
  apply MonoidHom.ext
  intro g
  exact FDRep.tensorUnit_ρ g

/-- The reduction class of the tensor unit is `1`. -/
private lemma fdRepReductionK0_tensorUnit
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    FDRep.reductionK0 k (O := R) (K := K) (G := G)
      (MonoidalCategoryStruct.tensorUnit (FDRep K G)) = 1 := by
  let _ : Module.Finite k[G]
      (_root_.Representation.baseChange k (_root_.Representation.trivial R G R)).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  let _ : Module.Finite k[G] (_root_.Representation.trivial k G k).asModule :=
    Module.Finite.of_restrictScalars_finite k k[G] _
  have hunitK : (FDRep.of (_root_.Representation.baseChange K
      (MonoidalCategoryStruct.tensorUnit (FDRep R G)).ρ) : FDRep K G) ≅
      MonoidalCategoryStruct.tensorUnit (FDRep K G) :=
    baseChangeFDRepUnitIso (k := R) K
  rw [fdRepTensorUnit_ρ_eq_trivial] at hunitK
  have htriv₀ := FDRep.isoToEquiv hunitK
  rw [FDRep.of_ρ'] at htriv₀
  let htriv : (_root_.Representation.baseChange K
      (_root_.Representation.trivial R G R)).Equiv
      (MonoidalCategoryStruct.tensorUnit (FDRep K G)).ρ :=
    htriv₀
  rw [FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker
    (MonoidalCategoryStruct.tensorUnit (FDRep K G))
    (_root_.Representation.trivial R G R) htriv, exactK0_of_asModuleFG_eq_fdRep]
  have hunit : ExactK0.of (FDRep.of (_root_.Representation.baseChange k
      (_root_.Representation.trivial R G R))) =
      (1 : ExactK0 (ExactStructure.abelian (FDRep k G))) := by
    rw [ExactK0.one_def]
    have hunitk : (FDRep.of (_root_.Representation.baseChange k
        (MonoidalCategoryStruct.tensorUnit (FDRep R G)).ρ) : FDRep k G) ≅
        MonoidalCategoryStruct.tensorUnit (FDRep k G) :=
      baseChangeFDRepUnitIso (k := R) k
    rw [fdRepTensorUnit_ρ_eq_trivial] at hunitk
    exact ExactK0.of_congr hunitk
  rw [hunit, map_one]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Finite G] in
/-- Scalar extension of a tensor product of lattices: the equivalence over `K` used for
multiplicativity of the reduction class. -/
private lemma baseChange_tprod_equiv_tensorObj (X Y : FDRep K G)
    {LX LY : Type u} [AddCommGroup LX] [Module R LX]
    [AddCommGroup LY] [Module R LY]
    (ρX : _root_.Representation R G LX) (ρY : _root_.Representation R G LY)
    (eX : (_root_.Representation.baseChange K ρX).Equiv X.ρ)
    (eY : (_root_.Representation.baseChange K ρY).Equiv Y.ρ) :
    Nonempty ((_root_.Representation.baseChange K (ρX.tprod ρY)).Equiv
      (MonoidalCategoryStruct.tensorObj X Y).ρ) :=
  ⟨(TauCeti.baseChangeTprodEquiv (k := R) K ρX ρY).trans
    ((eX.tprod eY).trans (FDRep.tprodEquiv X Y).symm)⟩

/-- The reduction class is multiplicative for the tensor product of representations. -/
private lemma fdRepReductionK0_tensorObj
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (X Y : FDRep K G) :
    FDRep.reductionK0 k (O := R) (K := K) (G := G)
        (MonoidalCategoryStruct.tensorObj X Y) =
      FDRep.reductionK0 k (O := R) (K := K) (G := G) X *
        FDRep.reductionK0 k (O := R) (K := K) (G := G) Y := by
  obtain ⟨LX, _, _, _, _, _, ρX, ⟨eX⟩⟩ := TauCeti.exists_free_lattice_equiv (O := R) X.ρ
  obtain ⟨LY, _, _, _, _, _, ρY, ⟨eY⟩⟩ := TauCeti.exists_free_lattice_equiv (O := R) Y.ρ
  obtain ⟨eXY⟩ := baseChange_tprod_equiv_tensorObj (R := R) X Y ρX ρY eX eY
  have hρ : (MonoidalCategoryStruct.tensorObj (FDRep.of ρX) (FDRep.of ρY)).ρ =
      ρX.tprod ρY := by
    ext g : 1
    rw [FDRep.tensor_ρ, _root_.Representation.tprod_apply, FDRep.of_ρ' ρX, FDRep.of_ρ' ρY]
  have iso_k : FDRep.of (_root_.Representation.baseChange k
      (MonoidalCategoryStruct.tensorObj (FDRep.of ρX) (FDRep.of ρY)).ρ) ≅
      MonoidalCategoryStruct.tensorObj
        (FDRep.of (_root_.Representation.baseChange k ρX))
        (FDRep.of (_root_.Representation.baseChange k ρY)) :=
    baseChangeFDRepTensorIso k (FDRep.of ρX) (FDRep.of ρY)
  rw [hρ] at iso_k
  have hXY_eq : FDRep.reductionK0 k (O := R) (K := K) (G := G)
        (MonoidalCategoryStruct.tensorObj X Y) =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of
        (_root_.Representation.baseChange k (ρX.tprod ρY)))) := by
    exact (FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker _ (ρX.tprod ρY) eXY).trans
      (exactK0_of_asModuleFG_eq_fdRep _)
  have hX_eq : FDRep.reductionK0 k (O := R) (K := K) (G := G) X =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of
        (_root_.Representation.baseChange k ρX))) := by
    exact (FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker X ρX eX).trans
      (exactK0_of_asModuleFG_eq_fdRep _)
  have hY_eq : FDRep.reductionK0 k (O := R) (K := K) (G := G) Y =
      fdRepK0RingEquiv k G (ExactK0.of (FDRep.of
        (_root_.Representation.baseChange k ρY))) := by
    exact (FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker Y ρY eY).trans
      (exactK0_of_asModuleFG_eq_fdRep _)
  rw [hXY_eq, hX_eq, hY_eq, ← map_mul, ExactK0.of_mul_of]
  exact congrArg (fdRepK0RingEquiv k G) (ExactK0.of_congr iso_k)

/-- The ring homomorphism out of `G₀` of finite-dimensional representations induced
by the reduction class `FDRep.reductionK0` at `k`: the unfactored core of
`TauCeti.decompositionMapK0`, before transport along `TauCeti.fdRepK0RingEquiv`. -/
private noncomputable def decompositionMapK0Lift
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    ExactK0 (ExactStructure.abelian (FDRep K G)) →+*
      ExactK0 (finiteModulesExactStructure k[G]) :=
  ExactK0.liftRingHom
    { obj := FDRep.reductionK0 k (O := R) (K := K) (G := G)
      map_conflation := fun {S} hS ↦
        FDRep.reductionK0_X₂_eq_add_of_shortExact (O := R) (K := K) (G := G) (k := k)
          hπ_surj hπ_ker ((ExactStructure.abelian_conflation S).mp hS) }
    (fdRepReductionK0_tensorUnit (K := K) hπ_surj hπ_ker)
    (fdRepReductionK0_tensorObj (K := K) hπ_surj hπ_ker)

/-- **Brauer's modular decomposition ring homomorphism** `d : G₀(K[G]) →+* G₀(k[G])`
attached to a modular system `(K, R, k)` where `R` is a discrete valuation ring with
fraction field `K` and `k` is a residue field with surjective structure map `R → k` of
kernel `𝔪_R`: the ring homomorphism out of `G₀(K[G])` induced by the reduction class
`FDRep.reductionK0` at `k`, transported along `TauCeti.fdRepK0RingEquiv`. -/
noncomputable def decompositionMapK0
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R) :
    ExactK0 (finiteModulesExactStructure K[G]) →+*
      ExactK0 (finiteModulesExactStructure k[G]) :=
  (decompositionMapK0Lift hπ_surj hπ_ker).comp (fdRepK0RingEquiv K G).symm.toRingHom

/-- **The decomposition map on the class of a representation, in simp normal form.**
The decomposition map sends the class of a finite-dimensional representation `V` to
the reduction class of `V`, with the class of `V` written as the class of its
associated group-algebra module `Representation.asModule V.ρ`. -/
@[simp]
theorem decompositionMapK0_of_fdRep
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    (V : FDRep K G) :
    decompositionMapK0 hπ_surj hπ_ker
        (ExactK0.of (FGModuleCat.of K[G] (Representation.asModule V.ρ))) =
      FDRep.reductionK0 k (O := R) V := by
  have h : decompositionMapK0 hπ_surj hπ_ker (fdRepK0RingEquiv K G (ExactK0.of V)) =
      FDRep.reductionK0 k (O := R) V := by
    simp only [decompositionMapK0, decompositionMapK0Lift, RingHom.comp_apply,
      RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, RingEquiv.symm_apply_apply,
      ExactK0.liftRingHom_of]
  rwa [← fdRepK0RingEquiv_of]

/-- **Defining characterization of `TauCeti.decompositionMapK0` via any `G`-stable
`R`-lattice**: if `L` is a finitely generated torsion-free `R`-representation of `G` whose
`K`-scalar extension is equivalent to `V`, then `d([V]) = [k ⊗_R L]` in `G₀(k[G])`. -/
theorem decompositionMapK0_of_lattice
    (hπ_surj : Surjective (algebraMap R k))
    (hπ_ker : RingHom.ker (algebraMap R k) = IsLocalRing.maximalIdeal R)
    {V : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (ρ : _root_.Representation K G V)
    {L : Type u} [AddCommGroup L] [Module R L] [Module.Finite R L] [Module.IsTorsionFree R L]
    (ρL : _root_.Representation R G L)
    (e : (_root_.Representation.baseChange K ρL).Equiv ρ) :
    decompositionMapK0 hπ_surj hπ_ker (ExactK0.of (_root_.Representation.asModuleFG ρ)) =
      reductionK0 k ρL := by
  rw [exactK0_of_asModuleFG_eq_fdRep, fdRepK0RingEquiv_of,
    decompositionMapK0_of_fdRep]
  rw [← exactK0_of_asModuleFG_baseChange]
  exact FDRep.reductionK0_eq_of_equiv hπ_surj hπ_ker (FDRep.of ρ) ρL e

/-- **At the residue field, `TauCeti.decompositionMapK0` is
`TauCeti.decompositionMap`**: the additive homomorphism underlying the decomposition
ring homomorphism at `k = IsLocalRing.ResidueField R` is the decomposition map, so
the landed `decompositionMap` is the residue-field specialization of
`decompositionMapK0`. Both sides send the class of a representation to its reduction
class, by `TauCeti.decompositionMapK0_of_fdRep` and
`TauCeti.decompositionMap_of_fdRep`. -/
theorem decompositionMapK0_residueField :
    (decompositionMapK0 (R := R) (K := K) (G := G)
      (k := IsLocalRing.ResidueField R)
      IsLocalRing.residue_surjective IsLocalRing.ker_residue).toAddMonoidHom =
      decompositionMap := by
  apply hom_ext_fdRep
  intro V
  exact (decompositionMapK0_of_fdRep IsLocalRing.residue_surjective
    IsLocalRing.ker_residue V).trans (decompositionMap_of_fdRep V).symm

end FDRepReduction

end DecompositionMap

end TauCeti
