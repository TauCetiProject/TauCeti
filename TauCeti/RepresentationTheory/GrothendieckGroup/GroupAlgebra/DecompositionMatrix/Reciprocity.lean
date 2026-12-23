/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Hom
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Basic
import TauCeti.Algebra.Module.Equiv.Basic
import TauCeti.RepresentationTheory.AsModule.Projective
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.Semisimple
import TauCeti.RepresentationTheory.OfModule
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Brauer reciprocity

Let `O` be a complete discrete valuation ring with residue field `k`, let `G` be a finite group, and
let `K` be a field over `O` in which `|G|` is invertible, for instance the fraction field of `O`
when it has characteristic zero. Suppose that `K` and `k` split `G`. For the decomposition matrix
`D` of `G` (`TauCeti.decompositionMatrix`) and the Cartan matrix `C` of `k[G]`
(`TauCeti.cartanMatrix`), **Brauer reciprocity** is `C = Dᵀ D`.

The proof lifts the projective cover `P i` of the simple module `S i` to a representation `ξ i` on
an `O`-lattice that is projective over `O[G]`. For such a lattice the dimension of
`Hom_G(ξ i, L)` is the same after reduction to `k` and after extension to `K`, for every lattice
`L`. With `L = L c` this gives `D c i = dim_K Hom_G(K ⊗ ξ i, K ⊗ L c)`: the decomposition numbers
are also the multiplicities of the irreducible characters in the projective characters. With
`L = ξ j` it gives `C i j = dim_K Hom_G(K ⊗ ξ i, K ⊗ ξ j)`, which is computed over the
semisimple algebra `K[G]`.

The lattice comparison is `Representation.finrank_intertwiningMap_baseChange_eq_of_projective`, and
the computation over `K[G]` is `Representation.finrank_intertwiningMap_eq_sum_mul`.

Splitting is a hypothesis on the endomorphism rings of the given simple modules. Some splitting
hypothesis is needed, as the following example, not formalised here, shows. For `G = C₄` over
`O = ℤ₂`, the three irreducible `ℚ₂[C₄]`-modules have dimensions `1, 1, 2`, so every entry of `Dᵀ D`
is `1 + 1 + 4 = 6`, while the Cartan invariant of the local algebra `𝔽₂[C₄]` is `4`. The `Dᵀ D`
side of this computation is `TauCeti.transpose_mul_decompositionMatrix_apply_of_isPGroup`.

## Main results

* `TauCeti.decompositionMatrix_eq_finrank_intertwiningMap`: decomposition numbers are
  multiplicities in projective lifts.
* `TauCeti.character_baseChange_eq_sum_decompositionMatrix_smul`: `Φ i = ∑ c, D c i • χ c`.
* `TauCeti.trace_eq_sum_decompositionMatrix_smul_trace`: the same identity for traces in `O`.
* `TauCeti.cartanMatrix_eq_transpose_mul_decompositionMatrix`: `C = Dᵀ D`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.5.4 and Corollary 9.5.6.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Matrix

namespace TauCeti

universe u v w

/-! ### Decomposition numbers and lifts of projective covers -/

section Reciprocity

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type u) [Field K] [Algebra O K]
  {G : Type u} [Group G] {κ : Type v} {L : κ → Type u} [∀ c, AddCommGroup (L c)]
  [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)] [∀ c, Module.Free O (L c)]
  (ρ : ∀ c, Representation O G (L c))

/-- **Decomposition numbers are multiplicities in projective lifts** (Webb, Theorem 9.5.4). Let
`ξ` be a representation of `G` on an `O`-lattice, projective over `O[G]`, whose reduction covers
the absolutely simple `k[G]`-module `S i`. Then the decomposition number `D c i` is the dimension
of `Hom_{K[G]}(K ⊗ ξ, K ⊗ L c)`. -/
theorem decompositionMatrix_eq_finrank_intertwiningMap {ι : Type*} {S : ι → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O) (S i)]
    [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]
    [∀ i, IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[G] (S i)]
    {i : ι} [IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (hend : Module.finrank (IsLocalRing.ResidueField O)
      (Module.End (IsLocalRing.ResidueField O)[G] (S i)) = 1)
    {X : Type*} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O G X) [Module.Projective O[G] ξ.asModule]
    {Y : Type*} [AddCommGroup Y] [Module (IsLocalRing.ResidueField O)[G] Y]
    (e : (Representation.baseChange (IsLocalRing.ResidueField O) ξ).asModule
      ≃ₗ[(IsLocalRing.ResidueField O)[G]] Y)
    {f : Y →ₗ[(IsLocalRing.ResidueField O)[G]] S i} (hf : IsProjectiveCover f) (c : κ) :
    decompositionMatrix ρ S c i =
      Module.finrank K (Representation.IntertwiningMap (Representation.baseChange K ξ)
        (Representation.baseChange K (ρ c))) := by
  rw [decompositionMatrix_apply, Nat.cast_inj,
    ← hf.finrank_linearMap_eq_jordanHolderMultiplicity (k := IsLocalRing.ResidueField O) hend,
    ← Representation.finrank_intertwiningMap_baseChange_eq_of_projective
      (IsLocalRing.ResidueField O) K ξ (ρ c),
    (Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq]
  exact (e.congrLeft _ (IsLocalRing.ResidueField O)).finrank_eq.symm

variable [NeZero (Nat.card G : K)] [Fintype κ]
  [∀ c, (Representation.baseChange K (ρ c)).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty
    ((Representation.baseChange K (ρ c)).Equiv (Representation.baseChange K (ρ d))))
  (hcomp : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (σ : Representation K G V), σ.IsIrreducible →
      ∃ c, Nonempty (σ.Equiv (Representation.baseChange K (ρ c))))
  (hendK : ∀ c, Module.finrank K
    (Module.End K[G] (Representation.baseChange K (ρ c)).asModule) = 1)

include hρ hcomp hendK in
/-- **Projective characters** (Webb, Theorem 9.5.4). Suppose that `|G|` is invertible in `K`, and
let `(ρ c)` be lattices whose scalar extensions to `K` are the irreducible `K[G]`-modules, all with
endomorphism ring `K`. If `ξ` is a representation on
an `O`-lattice, projective over `O[G]`, whose reduction is a projective cover of the absolutely
simple module `S i`, then the character of `K ⊗ ξ` is `∑ c, D c i • χ c`. -/
theorem character_baseChange_eq_sum_decompositionMatrix_smul {ι : Type*} {S : ι → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O) (S i)]
    [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]
    [∀ i, IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[G] (S i)]
    {i : ι} [IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (hend : Module.finrank (IsLocalRing.ResidueField O)
      (Module.End (IsLocalRing.ResidueField O)[G] (S i)) = 1)
    {X : Type u} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O G X) [Module.Projective O[G] ξ.asModule]
    {Y : Type*} [AddCommGroup Y] [Module (IsLocalRing.ResidueField O)[G] Y]
    (e : (Representation.baseChange (IsLocalRing.ResidueField O) ξ).asModule
      ≃ₗ[(IsLocalRing.ResidueField O)[G]] Y)
    {f : Y →ₗ[(IsLocalRing.ResidueField O)[G]] S i} (hf : IsProjectiveCover f) :
    (Representation.baseChange K ξ).character =
      ∑ c, decompositionMatrix ρ S c i • (Representation.baseChange K (ρ c)).character := by
  rw [Representation.character_eq_sum_finrank_intertwiningMap_nsmul _ hρ hcomp hendK]
  simp only [decompositionMatrix_eq_finrank_intertwiningMap K ρ hend ξ e hf, natCast_zsmul]

include hρ hcomp hendK in
/-- **Projective characters over `O`**: `Φ i = ∑ c, D c i • χ c` as an identity of traces in `O`.
This is `TauCeti.character_baseChange_eq_sum_decompositionMatrix_smul` before extension of scalars
to a field `K` containing `O`. -/
theorem trace_eq_sum_decompositionMatrix_smul_trace [FaithfulSMul O K] {ι : Type*} {S : ι → Type*}
    [∀ i, AddCommGroup (S i)] [∀ i, Module (IsLocalRing.ResidueField O) (S i)]
    [∀ i, Module (IsLocalRing.ResidueField O)[G] (S i)]
    [∀ i, IsScalarTower (IsLocalRing.ResidueField O) (IsLocalRing.ResidueField O)[G] (S i)]
    {i : ι} [IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (hend : Module.finrank (IsLocalRing.ResidueField O)
      (Module.End (IsLocalRing.ResidueField O)[G] (S i)) = 1)
    {X : Type u} [AddCommGroup X] [Module O X] [Module.Finite O X]
    (ξ : Representation O G X) [Module.Projective O[G] ξ.asModule]
    {Y : Type*} [AddCommGroup Y] [Module (IsLocalRing.ResidueField O)[G] Y]
    (e : (Representation.baseChange (IsLocalRing.ResidueField O) ξ).asModule
      ≃ₗ[(IsLocalRing.ResidueField O)[G]] Y)
    {f : Y →ₗ[(IsLocalRing.ResidueField O)[G]] S i} (hf : IsProjectiveCover f) (x : G) :
    LinearMap.trace O X (ξ x) =
      ∑ c, decompositionMatrix ρ S c i • LinearMap.trace O (L c) (ρ c x) := by
  have := ξ.free_of_projective_asModule
  apply FaithfulSMul.algebraMap_injective O K
  simpa only [Finset.sum_apply, Pi.smul_apply, map_sum, map_zsmul,
      Representation.character_baseChange_eq_algebraMap_trace]
    using congrFun (character_baseChange_eq_sum_decompositionMatrix_smul K ρ hρ hcomp hendK hend
      ξ e hf) x

open scoped ModuleCat.Algebra in
include hρ hcomp hendK in
/-- **Brauer reciprocity `C = Dᵀ D`** (Webb, Theorem 9.5.4 and Corollary 9.5.6). Let `O` be a
complete discrete valuation ring with residue field `k`, and `K` a field over `O` in which `|G|` is
invertible, for instance the fraction field when it has characteristic zero. Take exhaustive
families of pairwise non-isomorphic indecomposable projective `k[G]`-modules `P i` and simple
`k[G]`-modules `S i`, with `P i` a projective cover of `S i`, and lattices `L c` whose
scalar extensions `K ⊗_O L c` are pairwise inequivalent irreducible representations including every
irreducible one. If `K` and `k` split `G`, in the form `End (K ⊗_O L c) = K` and `End (S i) = k`,
then the Cartan matrix is `Dᵀ D` for the decomposition matrix `D`. -/
theorem cartanMatrix_eq_transpose_mul_decompositionMatrix
    [IsAdicComplete (IsLocalRing.maximalIdeal O) O]
    [IsArtinianRing (IsLocalRing.ResidueField O)[G]] {ι : Type w} [Fintype ι]
    (P : ι → (finiteProjectiveModules (IsLocalRing.ResidueField O)[G]).FullSubcategory)
    (S : ι → FGModuleCat.{u} (IsLocalRing.ResidueField O)[G])
    [∀ i, IsSimpleModule (IsLocalRing.ResidueField O)[G] (S i)]
    (hind : ∀ i, IsIndecomposableModule (IsLocalRing.ResidueField O)[G] (P i).obj)
    (hPnoniso : Pairwise fun i j ↦
      IsEmpty (↥(P i).obj ≃ₗ[(IsLocalRing.ResidueField O)[G]] ↥(P j).obj))
    (hPexhaustive : IsExhaustiveIndecomposableProjectiveFamily P)
    (hSnoniso : Pairwise fun i j ↦
      IsEmpty ((S i : Type u) ≃ₗ[(IsLocalRing.ResidueField O)[G]] S j))
    (hSexhaustive : IsExhaustiveSimpleFamily S)
    (hcover : ∀ i, ∃ f : (P i).obj →ₗ[(IsLocalRing.ResidueField O)[G]] (S i : Type u),
      IsProjectiveCover f)
    (hendk : ∀ i, Module.finrank (IsLocalRing.ResidueField O)
      (Module.End (IsLocalRing.ResidueField O)[G] (S i)) = 1) :
    cartanMatrix P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive =
      (decompositionMatrix ρ fun i ↦ S i)ᵀ * decompositionMatrix ρ fun i ↦ S i := by
  have : Finite G := finite_of_natCast_card_ne_zero (NeZero.ne (Nat.card G : K))
  choose f hf using hcover
  -- Lift each projective cover `P i` to a projective representation `ξ i` on an `O`-lattice.
  have hP (i : ι) := finiteProjectiveModules_iff.mp (P i).property
  have (i : ι) : Module.Finite (IsLocalRing.ResidueField O)[G] (P i).obj := (hP i).1
  have (i : ι) : Module.Projective (IsLocalRing.ResidueField O)[G] (P i).obj := (hP i).2
  choose n X ξ hfree hfin hproj e using fun i ↦
    exists_representation_projective_nonempty_equiv_baseChange_ofModule' (O := O) (G := G)
      (P i).obj
  let e' (i : ι) := (Representation.asModuleLinearEquivOfEquiv (e i).some).trans
    (Representation.ofModule'AsModuleEquiv (k := IsLocalRing.ResidueField O) (G := G) (P i).obj)
  ext i j
  rw [cartanMatrix_eq_finrank_linearMap P S hind hPnoniso hPexhaustive hSnoniso hSexhaustive
    (IsLocalRing.ResidueField O) hf hendk, Matrix.of_apply, Matrix.mul_apply]
  -- `dim_k Hom(P i, P j) = dim_K Hom(K ⊗ ξ i, K ⊗ ξ j)`.
  have hij : Module.finrank (IsLocalRing.ResidueField O)
      ((P i).obj →ₗ[(IsLocalRing.ResidueField O)[G]] (P j).obj) =
      Module.finrank K (_root_.Representation.IntertwiningMap
        (_root_.Representation.baseChange K (ξ i)) (_root_.Representation.baseChange K (ξ j))) := by
    rw [← _root_.Representation.finrank_intertwiningMap_baseChange_eq_of_projective
      (IsLocalRing.ResidueField O) K (ξ i) (ξ j)]
    rw [(Representation.IntertwiningMap.equivLinearMapAsModule _ _).finrank_eq,
      (LinearEquiv.homCongrRight (IsLocalRing.ResidueField O) (e' j).symm).finrank_eq]
    exact ((e' i).congrLeft _ (IsLocalRing.ResidueField O)).finrank_eq.symm
  rw [hij, _root_.Representation.finrank_intertwiningMap_eq_sum_mul _ hρ hcomp hendK]
  push_cast
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  exact (congrArg₂ (· * ·)
    (decompositionMatrix_eq_finrank_intertwiningMap K ρ (S := fun i ↦ S i) (hendk i) (ξ i) (e' i)
      (hf i) c)
    (decompositionMatrix_eq_finrank_intertwiningMap K ρ (S := fun i ↦ S i) (hendk j) (ξ j) (e' j)
      (hf j) c)).symm

end Reciprocity

end TauCeti
