/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleLift
public import TauCeti.RepresentationTheory.GrothendieckGroup.SimpleBasis
public import TauCeti.GroupTheory.Elementary

/-!
# Surjectivity of the decomposition map for groups with a normal Sylow subgroup

Let `O` be a complete discrete valuation ring with fraction field `K` of characteristic zero
and residue field `k` of characteristic `p`, and let `E` be a finite group with a normal
Sylow `p`-subgroup `Q`, in the sense that `Q` is a `p`-group and the quotient `E ⧸ Q` has
order prime to `p`. Then the decomposition map
`TauCeti.decompositionMap : G₀(K[E]) →+ G₀(k[E])` is surjective: every class in `G₀(k[E])`
is an integral combination of reduction classes of stable lattices in finite-dimensional
representations of `E` over `K`, so every class has a virtual preimage under the
decomposition map. Indeed, every finitely generated `k[E]`-module has finite length, so it suffices
to hit the class of a simple module, and a simple module is the reduction of a free
`O`-lattice with simple generic fibre by
`IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule`.

In particular the decomposition map of a `p`-elementary group is surjective, since such a
group is the internal direct product of a cyclic group of order prime to `p` and a
`p`-group centralising it, so its `p`-factor is a normal Sylow `p`-subgroup.

## Main results

* `TauCeti.decompositionMap_of_baseChange`: the decomposition map sends the class of the
  scalar extension of an `O`-representation on a free module of finite rank to its
  reduction class.
* `TauCeti.decompositionMap_one`: the decomposition map sends `1` to `1`.
* `TauCeti.decompositionMap_surjective_of_forall_isSimpleModule`: the decomposition map is
  surjective once every simple module over the residue field is a reduction class.
* `TauCeti.decompositionMap_surjective_of_isPGroup`: surjectivity of the decomposition map
  for a group with a finite normal `p`-subgroup of index prime to `p`.
* `TauCeti.decompositionMap_surjective_of_isNilpotent`: surjectivity of the decomposition
  map for a nilpotent group.
* `TauCeti.decompositionMap_surjective_of_isPElementary`: surjectivity of the decomposition
  map for a `p`-elementary group.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Graduate Texts in Mathematics 42,
  Springer (1977), Part III, §16.1.
* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press
  (2016), §10.2.
-/

public section

open TensorProduct
open scoped MonoidAlgebra

namespace TauCeti

universe u

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  {K : Type u} [Field K] [Algebra O K] [IsFractionRing O K] [CharZero K]

section BaseChange

variable {E : Type u} [Group E] [Finite E] {W : Type u} [AddCommGroup W] [Module O W]

/-- **The decomposition map on the class of a scalar extension.** For a representation
`ρ` of a finite group `E` on a free `O`-module `W` of finite rank, the decomposition map
sends the class of the scalar extension `K ⊗_O W` of `ρ` to the reduction class of `ρ`:
any stable full lattice in the scalar extension has reduction class `reductionK0 k ρ`, by
lattice-independence of the reduction class and the rationalization equivalence. -/
theorem decompositionMap_of_baseChange [Module.Free O W] [Module.Finite O W]
    (ρ : Representation O E W) :
    decompositionMap (O := O) (K := K) (G := E)
        (ExactK0.of (FGModuleCat.of K[E]
          (Representation.baseChange K ρ).asModule)) =
      reductionK0 (IsLocalRing.ResidueField O) ρ := by
  let L := Representation.stableLattice (O := O) (ρ.baseChange K)
  have : Module.Finite O L.toSubmodule := Submodule.IsLattice.finite K _
  have : Module.Free O L.toSubmodule := Submodule.IsLattice.free K _
  rw [decompositionMap_of _ L]
  exact reductionK0_residueField_eq_of_nonempty_equiv_baseChange K ⟨L.rationalizationEquiv⟩

/-- **The decomposition map sends `1` to `1`.** The unit of `G₀(K[E])` is the class of the
trivial line, which is the scalar extension of the trivial `O`-representation on `O`; its
decomposition image is the reduction class of that representation, the class of the trivial
line over the residue field. -/
@[simp]
theorem decompositionMap_one :
    decompositionMap (O := O) (K := K) (G := E) 1 = 1 := by
  have hK : (1 : ExactK0 (finiteModulesExactStructure K[E])) =
      ExactK0.of (FGModuleCat.of K[E]
        (Representation.baseChange K (Representation.trivial O E O)).asModule) := by
    rw [exactK0_one_eq_of_trivial]
    exact ExactK0.of_congr
      (Representation.asModuleLinearEquivOfEquiv
        (baseChangeTrivialEquiv (O := O)).symm).toFGModuleCatIso
  rw [hK, decompositionMap_of_baseChange, reductionK0_def]
  refine (ExactK0.of_congr
    (Representation.asModuleLinearEquivOfEquiv
      (baseChangeTrivialEquiv (O := O))).toFGModuleCatIso).trans ?_
  exact exactK0_one_eq_of_trivial.symm

end BaseChange

section SimpleClasses

variable {E : Type u} [Group E] [Finite E]

/-- **Surjectivity of the decomposition map from lifts of simple modules.** If every simple
`k[E]`-module `S`, where `k` is the residue field of `O`, has the class in `G₀(k[E])` of the
reduction of a representation of `E` on a free `O`-module of finite rank, then the
decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective: every class of `G₀(k[E])` is
an integral combination of simple classes, and each simple class is the image of the class
of the corresponding scalar extension (`TauCeti.decompositionMap_of_baseChange`). -/
theorem decompositionMap_surjective_of_forall_isSimpleModule
    (h : ∀ (S : Type u) [AddCommGroup S] [Module (IsLocalRing.ResidueField O) S]
      [Module (IsLocalRing.ResidueField O)[E] S]
      [IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[E] S]
      [Module.Finite (IsLocalRing.ResidueField O)[E] S]
      [IsSimpleModule (IsLocalRing.ResidueField O)[E] S],
      ∃ (W : Type u) (_ : AddCommGroup W) (_ : Module O W) (ρ : Representation O E W),
        Module.Free O W ∧ ∃ _ : Module.Finite O W,
        reductionK0 (IsLocalRing.ResidueField O) ρ =
          ExactK0.of (FGModuleCat.of (IsLocalRing.ResidueField O)[E] S)) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  have : IsArtinianRing (IsLocalRing.ResidueField O)[E] :=
    IsArtinianRing.of_finite (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)[E]
  have htop : (decompositionMap (O := O) (K := K) (G := E)).range = ⊤ :=
    addSubgroup_eq_top_of_forall_isSimpleModule_mem
      (R := (IsLocalRing.ResidueField O)[E])
      (H := (decompositionMap (O := O) (K := K) (G := E)).range) (by
      intro S _ _ _ _
      let : Module (IsLocalRing.ResidueField O) S :=
        Module.restrictScalars (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[E] S
      have : IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[E] S :=
        IsScalarTower.restrictScalars (IsLocalRing.ResidueField O)
          (IsLocalRing.ResidueField O)[E] S
      obtain ⟨W, _, _, ρ, _, _, hred⟩ := h S
      exact ⟨ExactK0.of (FGModuleCat.of K[E] (Representation.baseChange K ρ).asModule),
        (decompositionMap_of_baseChange ρ).trans hred⟩)
  exact AddMonoidHom.range_eq_top.mp htop

end SimpleClasses

section Surjective

variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
  {E : Type u} [Group E] [Finite E]

/-- **Surjectivity of the decomposition map for a group with a normal Sylow
`p`-subgroup.** Let `O` be a complete discrete valuation ring with fraction field `K` of
characteristic zero and residue field `k` of characteristic `p`, and let `E` be a finite
group with a finite normal `p`-subgroup `Q` whose quotient has order prime to `p`. Then
the decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective. -/
theorem decompositionMap_surjective_of_isPGroup
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q)) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  refine decompositionMap_surjective_of_forall_isSimpleModule fun S _ _ _ _ _ _ ↦ ?_
  obtain ⟨W, _, _, ρ, hfree, hfin, -, hred⟩ :=
    hQ.exists_reductionK0_eq_exactK0_of_isSimpleModule (O := O) (p := p) K hquot S
  exact ⟨W, _, _, ρ, hfree, hfin, hred⟩

include p in
/-- **Surjectivity of the decomposition map for a nilpotent group.** Let `O` be a complete
discrete valuation ring with fraction field `K` of characteristic zero and residue field of
characteristic `p`, and let `E` be a finite nilpotent group. Then the decomposition map
`d_E : G₀(K[E]) →+ G₀(k[E])` is surjective: a nilpotent group has a normal Sylow
`p`-subgroup, with index prime to `p`, and
`TauCeti.decompositionMap_surjective_of_isPGroup` applies. -/
theorem decompositionMap_surjective_of_isNilpotent [Group.IsNilpotent E] :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  let P : Sylow p E := Classical.arbitrary _
  have hquot : ¬ p ∣ Nat.card (E ⧸ (P : Subgroup E)) := by
    rw [← Subgroup.index_eq_card]
    exact P.not_dvd_index
  exact decompositionMap_surjective_of_isPGroup (K := K) P.isPGroup hquot

/-- **Surjectivity of the decomposition map for a `p`-elementary group.** Let `O` be a
complete discrete valuation ring with fraction field `K` of characteristic zero and
residue field `k` of characteristic `p`, and let `E` be a finite `p`-elementary group.
Then the decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective: a `p`-elementary
group is nilpotent (`TauCeti.IsPElementary.isNilpotent`), so
`TauCeti.decompositionMap_surjective_of_isNilpotent` applies. -/
theorem decompositionMap_surjective_of_isPElementary (hE : IsPElementary p E) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  have := hE.isNilpotent
  exact decompositionMap_surjective_of_isNilpotent

end Surjective

end TauCeti
