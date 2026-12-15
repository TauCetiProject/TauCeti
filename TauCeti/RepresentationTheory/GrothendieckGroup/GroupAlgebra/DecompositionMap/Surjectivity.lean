/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMap.Basic
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleLift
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
* `TauCeti.decompositionMap_surjective_of_isPGroup`: surjectivity of the decomposition map
  for a group with a finite normal `p`-subgroup of index prime to `p`.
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

omit [IsDomain O] [IsDiscreteValuationRing O] [IsFractionRing O K] [CharZero K]
  [Finite E] in
/-- Scalar extension commutes with the inclusion `x ↦ 1 ⊗ x` of a module in its
scalar extension: `(K ⊗_O ρ)(g) (1 ⊗ x) = 1 ⊗ ρ(g) x`. -/
theorem baseChange_one_tmul {ρ : Representation O E W}
    (g : E) (x : W) :
    (Representation.baseChange K ρ) g ((1 : K) ⊗ₜ[O] x) = (1 : K) ⊗ₜ[O] (ρ g x) := by
  simp [Representation.baseChange_apply, LinearMap.baseChange_tmul]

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

end BaseChange

section Surjective

variable [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
  {p : ℕ} [Fact p.Prime] [CharP (IsLocalRing.ResidueField O) p]
  {E : Type u} [Group E] [Finite E]

/-- **The class of a simple module is a decomposition row.** For a simple
`k[E]`-module `S`, where `k` is the residue field of `O`, there is a class in `G₀(K[E])`
mapping to `[S]` under the decomposition map: the lattice supplied by
`IsPGroup.exists_reductionK0_eq_exactK0_of_isSimpleModule` has scalar extension whose
class maps to the reduction class of the lattice, which is `[S]`. -/
private theorem exists_decompositionMap_eq_of_isSimpleModule
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q))
    (S : Type u) [AddCommGroup S] [Module (IsLocalRing.ResidueField O)[E] S]
    [Module.Finite (IsLocalRing.ResidueField O)[E] S]
    [IsSimpleModule (IsLocalRing.ResidueField O)[E] S]
    (hmod : Module (IsLocalRing.ResidueField O) S)
    (htow : IsScalarTower (IsLocalRing.ResidueField O)
      (IsLocalRing.ResidueField O)[E] S) :
    ∃ x : ExactK0 (finiteModulesExactStructure K[E]),
      decompositionMap (O := O) (K := K) (G := E) x =
        ExactK0.of (FGModuleCat.of (IsLocalRing.ResidueField O)[E] S) := by
  obtain ⟨W, _, _, ρ, hfree, hfin, -, hred⟩ :=
    hQ.exists_reductionK0_eq_exactK0_of_isSimpleModule (O := O) (p := p) K hquot S
  exact ⟨ExactK0.of (FGModuleCat.of K[E] (Representation.baseChange K ρ).asModule),
    (decompositionMap_of_baseChange ρ).trans hred⟩

/-- **Every actual module class in `G₀(k[E])` has a preimage under the decomposition
map**, for `E` finite: finitely generated modules over the Artinian ring `k[E]` have
finite length, and induction on a simple-quotient filtration expresses the class of a
module as a sum of simple classes, each of which has a preimage. -/
private theorem exists_decompositionMap_eq_exactK0_of
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q))
    (M : FGModuleCat.{u} (IsLocalRing.ResidueField O)[E]) :
    ∃ x : ExactK0 (finiteModulesExactStructure K[E]),
      decompositionMap (O := O) (K := K) (G := E) x = ExactK0.of M := by
  classical
  have hart : IsArtinianRing (IsLocalRing.ResidueField O)[E] :=
    IsArtinianRing.of_finite (IsLocalRing.ResidueField O) _
  have hfinite : IsFiniteLength (IsLocalRing.ResidueField O)[E] (M : Type u) :=
    isFiniteLength_iff_isNoetherian_isArtinian.mpr ⟨inferInstance, inferInstance⟩
  refine IsFiniteLength.rec (motive := fun (X : Type u) [AddCommGroup X]
      [Module (IsLocalRing.ResidueField O)[E] X] _ ↦
      ∀ hX : Module.Finite (IsLocalRing.ResidueField O)[E] X,
        ∃ x : ExactK0 (finiteModulesExactStructure K[E]),
          decompositionMap (O := O) (K := K) (G := E) x =
            ExactK0.of (@FGModuleCat.of (IsLocalRing.ResidueField O)[E] _ X _ _ hX))
    ?_ ?_ hfinite inferInstance
  · intro X _ _ _ hX
    let _ : Module.Finite (IsLocalRing.ResidueField O)[E] X := hX
    have hzero : CategoryTheory.Limits.IsZero
        (FGModuleCat.of (IsLocalRing.ResidueField O)[E] X) :=
      CategoryTheory.Limits.IsZero.of_full_of_faithful_of_isZero
        (ModuleCat.isFG _).ι (FGModuleCat.of (IsLocalRing.ResidueField O)[E] X)
          (ModuleCat.isZero_of_subsingleton
            (ModuleCat.of (IsLocalRing.ResidueField O)[E] X))
    exact ⟨0, by rw [map_zero, ExactK0.of_eq_zero_of_isZero hzero]⟩
  · intro X _ _ N _ hN ih hX
    let _ : Module.Finite (IsLocalRing.ResidueField O)[E] X := hX
    let _ : IsNoetherian (IsLocalRing.ResidueField O)[E] N :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).1
    let _ : IsArtinian (IsLocalRing.ResidueField O)[E] N :=
      (isFiniteLength_iff_isNoetherian_isArtinian.mp hN).2
    let _ : Module.Finite (IsLocalRing.ResidueField O)[E] N := inferInstance
    obtain ⟨xN, hxN⟩ := ih inferInstance
    obtain ⟨xQ, hxQ⟩ := exists_decompositionMap_eq_of_isSimpleModule (O := O) (K := K)
      hQ hquot (X ⧸ N)
      (Module.restrictScalars (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O)[E] (X ⧸ N))
      (IsScalarTower.restrictScalars (IsLocalRing.ResidueField O)
        (IsLocalRing.ResidueField O)[E] (X ⧸ N))
    refine ⟨xN + xQ, ?_⟩
    rw [map_add, hxN, hxQ, exactK0_of_eq_submodule_add_quotient _ N]

/-- **Surjectivity of the decomposition map for a group with a normal Sylow
`p`-subgroup.** Let `O` be a complete discrete valuation ring with fraction field `K` of
characteristic zero and residue field `k` of characteristic `p`, and let `E` be a finite
group with a finite normal `p`-subgroup `Q` whose quotient has order prime to `p`. Then
the decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective. -/
theorem decompositionMap_surjective_of_isPGroup
    {Q : Subgroup E} (hQ : IsPGroup p Q) [Q.Normal]
    (hquot : ¬ p ∣ Nat.card (E ⧸ Q)) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  intro y
  induction y using ExactK0.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | of M => exact exists_decompositionMap_eq_exactK0_of hQ hquot M
  | add x y hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    exact ⟨a + b, by rw [map_add, ha, hb]⟩
  | neg x hx =>
    obtain ⟨a, ha⟩ := hx
    exact ⟨-a, by rw [map_neg, ha]⟩

/-- **Surjectivity of the decomposition map for a `p`-elementary group.** Let `O` be a
complete discrete valuation ring with fraction field `K` of characteristic zero and
residue field `k` of characteristic `p`, and let `E` be a finite `p`-elementary group.
Then the decomposition map `d_E : G₀(K[E]) →+ G₀(k[E])` is surjective: writing `E` as the
internal direct product of a cyclic group `C` of order prime to `p` and a `p`-group `P`
centralising `C`, the factor `P` is normal in `E`, and `E ⧸ P` has the order of `C`,
prime to `p`. -/
theorem decompositionMap_surjective_of_isPElementary (hE : IsPElementary p E) :
    Function.Surjective (decompositionMap (O := O) (K := K) (G := E)) := by
  obtain ⟨C, P, -, hCp, hP, hcomm, hcompl⟩ := isPElementary_def.mp hE
  have : P.Normal :=
    normal_of_commute_of_isComplement' (fun x hx c hc ↦ (hcomm c hc x hx).symm) hcompl.symm
  have hquot : ¬ p ∣ Nat.card (E ⧸ P) := by
    rw [← Subgroup.index_eq_card, hcompl.index_eq_card]
    exact hCp
  exact decompositionMap_surjective_of_isPGroup hP hquot

end Surjective

end TauCeti
