/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GrothendieckGroup.Cartan.Hom
public import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.DecompositionMatrix.Basic
import TauCeti.RepresentationTheory.BaseChange.Intertwiner
import TauCeti.RepresentationTheory.GroupAlgebra.ProjectiveLift
import TauCeti.RepresentationTheory.GrothendieckGroup.GroupAlgebra.SimpleBasis
import TauCeti.RepresentationTheory.OfModule
import TauCeti.RepresentationTheory.Maschke

/-!
# Brauer reciprocity

Let `O` be a complete discrete valuation ring with residue field `k`, let `K` be a field of
characteristic zero over `O`, for instance its fraction field, and let `G` be a finite group split
by `K` and by `k`. For the decomposition matrix `D` of `G` (`TauCeti.decompositionMatrix`) and the
Cartan matrix `C` of `k[G]` (`TauCeti.cartanMatrix`), **Brauer reciprocity** is `C = Dᵀ D`.

The proof lifts the projective cover `P i` of the simple module `S i` to a representation `ξ i` on
an `O`-lattice that is projective over `O[G]`. For such a lattice the dimension of
`Hom_G(ξ i, L)` is the same after reduction to `k` and after extension to `K`, for every lattice
`L`. With `L = L c` this gives `D c i = dim_K Hom_G(K ⊗ ξ i, K ⊗ L c)`: the decomposition numbers
are also the multiplicities of the irreducible characters in the projective characters. With
`L = ξ j` it gives `C i j = dim_K Hom_G(K ⊗ ξ i, K ⊗ ξ j)`, which is computed over the
semisimple algebra `K[G]`.

Splitting is a hypothesis on the endomorphism rings of the given simple modules. It cannot be
dropped; see `TauCeti.transpose_mul_decompositionMatrix_of_isPGroup`.

## Main results

* `Representation.finrank_intertwiningMap_baseChange_eq_of_projective`: intertwiners out of a
  projective lattice have the same dimension on every fibre.
* `Representation.finrank_intertwiningMap_eq_sum_mul` and
  `Representation.character_eq_sum_finrank_intertwiningMap_nsmul`: intertwiner dimensions and
  characters over a splitting field, expanded in the irreducible representations.
* `TauCeti.decompositionMatrix_eq_finrank_intertwiningMap`: decomposition numbers are
  multiplicities in projective lifts.
* `TauCeti.character_baseChange_eq_sum_decompositionMatrix_smul`: `Φ i = ∑ c, D c i • χ c`.
* `TauCeti.cartanMatrix_eq_transpose_mul_decompositionMatrix`: `C = Dᵀ D`.

## References

* P. Webb, *A Course in Finite Group Representation Theory*, Cambridge University Press (2016),
  Theorem 9.5.4 and Corollary 9.5.6.
-/

public section

open CategoryTheory
open scoped MonoidAlgebra Matrix

namespace Representation

open TauCeti

universe u v

/-! ### Intertwiner dimensions in characteristic prime to the group order -/

section Semisimple

variable {K G : Type u} [Field K] [Group G] [NeZero (Nat.card G : K)]
  {κ : Type v} {U : κ → Type u} [∀ c, AddCommGroup (U c)] [∀ c, Module K (U c)]
  [∀ c, FiniteDimensional K (U c)] (σ : ∀ c, Representation K G (U c))
  [∀ c, (σ c).IsIrreducible]
  {V W : Type u} [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W]

/-- When `|G|` is invertible, the multiplicity of an absolutely simple representation is the
dimension of the space of intertwiners into it. -/
theorem jordanHolderMultiplicity_eq_finrank_intertwiningMap (ρ : Representation K G V)
    (τ : Representation K G W) [τ.IsIrreducible]
    (hτ : Module.finrank K (Module.End K[G] τ.asModule) = 1) :
    jordanHolderMultiplicity K[G] ρ.asModule τ.asModule =
      Module.finrank K (IntertwiningMap ρ τ) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : K) (by simp [h])
  have : IsSimpleModule K[G] τ.asModule :=
    (irreducible_iff_isSimpleModule_asModule τ).mp inferInstance
  have := Module.projective_of_isSemisimpleRing K[G] τ.asModule
  rw [finrank_intertwiningMap_comm, (IntertwiningMap.equivLinearMapAsModule τ ρ).finrank_eq]
  exact ((isProjectiveCover_id (R := K[G]) (M := τ.asModule)
    ).finrank_linearMap_eq_jordanHolderMultiplicity hτ _).symm

omit [NeZero (Nat.card G : K)] [∀ c, FiniteDimensional K (U c)] [∀ c, (σ c).IsIrreducible] in
/-- A family of representations containing every finite-dimensional irreducible representation up
to equivalence gives an exhaustive family of simple `K[G]`-modules. -/
private theorem isExhaustiveSimpleFamily_asModuleFG [Finite G]
    [∀ c, Module.Finite K[G] (σ c).asModule]
    (hcomp : ∀ (V' : Type u) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V'), σ'.IsIrreducible → ∃ c, Nonempty (σ'.Equiv (σ c))) :
    IsExhaustiveSimpleFamily fun c ↦ asModuleFG (σ c) :=
  isExhaustiveSimpleFamily_of_forall_isIrreducible _ fun {V'} _ _ σ' hσ' ↦ by
    have := (irreducible_iff_isSimpleModule_asModule σ').mp hσ'
    have : FiniteDimensional K V' := inferInstanceAs (Module.Finite K σ'.asModule)
    obtain ⟨c, hc⟩ := hcomp V' σ' hσ'
    exact ⟨c, show Nonempty (σ'.asModule ≃ₗ[K[G]] (σ c).asModule) from
      TauCeti.Representation.nonempty_equiv_iff.mp hc⟩

/-- **Intertwiner dimensions through a complete family of absolutely simple representations.**
When `|G|` is invertible in `K` and `(σ c)` is a finite complete family of pairwise inequivalent
irreducible representations with one-dimensional endomorphism rings,
`dim Hom_G(ρ, τ) = ∑ c, dim Hom_G(ρ, σ c) · dim Hom_G(τ, σ c)`. -/
theorem finrank_intertwiningMap_eq_sum_mul [Fintype κ]
    (hσ : Pairwise fun c d ↦ IsEmpty ((σ c).Equiv (σ d)))
    (hcomp : ∀ (V' : Type u) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V'), σ'.IsIrreducible → ∃ c, Nonempty (σ'.Equiv (σ c)))
    (hend : ∀ c, Module.finrank K (Module.End K[G] (σ c).asModule) = 1)
    (ρ : Representation K G V) (τ : Representation K G W) :
    Module.finrank K (IntertwiningMap ρ τ) =
      ∑ c, Module.finrank K (IntertwiningMap ρ (σ c)) *
        Module.finrank K (IntertwiningMap τ (σ c)) := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : K) (by simp [h])
  have : IsArtinianRing K[G] := .of_finite K _
  have (c : κ) : IsSimpleModule K[G] (asModuleFG (σ c)) :=
    (irreducible_iff_isSimpleModule_asModule (σ c)).mp inferInstance
  have := Module.projective_of_isSemisimpleRing K[G] ρ.asModule
  let (c : κ) : Module K (asModuleFG (σ c)) := inferInstanceAs (Module K (σ c).asModule)
  have (c : κ) : IsScalarTower K K[G] (asModuleFG (σ c)) :=
    inferInstanceAs (IsScalarTower K K[G] (σ c).asModule)
  rw [(IntertwiningMap.equivLinearMapAsModule ρ τ).finrank_eq,
    finrank_linearMap_eq_sum_jordanHolderMultiplicity_mul (fun c ↦ asModuleFG (σ c))
      (fun c d hcd ↦ show IsEmpty ((σ c).asModule ≃ₗ[K[G]] (σ d).asModule) from
        TauCeti.Representation.isEmpty_equiv_iff.mp (hσ hcd))
      (isExhaustiveSimpleFamily_asModuleFG σ hcomp) K ρ.asModule τ.asModule]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [mul_comm, (IntertwiningMap.equivLinearMapAsModule ρ (σ c)).finrank_eq,
    ← jordanHolderMultiplicity_eq_finrank_intertwiningMap τ (σ c) (hend c)]

/-- **Expansion of a character in the irreducible characters.** In characteristic zero the
character of a finite-dimensional representation `ρ` of a finite group is
`∑ c, dim Hom_G(ρ, σ c) • χ c`, for a finite complete family `(σ c)` of pairwise inequivalent
irreducible representations with one-dimensional endomorphism rings and characters `χ c`. -/
theorem character_eq_sum_finrank_intertwiningMap_nsmul [CharZero K] [Fintype κ]
    (hσ : Pairwise fun c d ↦ IsEmpty ((σ c).Equiv (σ d)))
    (hcomp : ∀ (V' : Type u) [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V'), σ'.IsIrreducible → ∃ c, Nonempty (σ'.Equiv (σ c)))
    (hend : ∀ c, Module.finrank K (Module.End K[G] (σ c).asModule) = 1)
    (ρ : Representation K G V) :
    ρ.character = ∑ c, Module.finrank K (IntertwiningMap ρ (σ c)) • (σ c).character := by
  have : Finite G := Nat.finite_of_card_ne_zero fun h ↦ NeZero.ne (Nat.card G : K) (by simp [h])
  have : IsArtinianRing K[G] := .of_finite K _
  have (c : κ) : IsSimpleModule K[G] (asModuleFG (σ c)) :=
    (irreducible_iff_isSimpleModule_asModule (σ c)).mp inferInstance
  -- The character is additive on short exact sequences, so it descends to `G₀(K[G])`.
  let χ : ExactK0 (finiteModulesExactStructure K[G]) →+ (G → K) :=
    liftFDRepK0 (fun V : FDRep K G ↦ V.character) fun {S} hS ↦ by
      rw [FDRep.char_iso hS.splittingOfProjective.isoBinaryBiproduct, FDRep.char_biprod]
  have hχ {V' : Type u} [AddCommGroup V'] [Module K V'] [FiniteDimensional K V']
      (σ' : Representation K G V') : χ (ExactK0.of (asModuleFG σ')) = σ'.character :=
    liftFDRepK0_of _ _ (FDRep.of σ')
  have hnoniso : Pairwise fun c d ↦
      IsEmpty ((asModuleFG (σ c) : Type u) ≃ₗ[K[G]] (asModuleFG (σ d) : Type u)) :=
    fun c d hcd ↦ show IsEmpty ((σ c).asModule ≃ₗ[K[G]] (σ d).asModule) from
      TauCeti.Representation.isEmpty_equiv_iff.mp (hσ hcd)
  have hexh := isExhaustiveSimpleFamily_asModuleFG σ hcomp
  have h := congrArg χ ((simpleClassBasis (fun c ↦ asModuleFG (σ c)) hnoniso hexh).sum_repr
    (ExactK0.of (asModuleFG ρ)))
  rw [map_sum, hχ] at h
  refine h.symm.trans (Finset.sum_congr rfl fun c _ ↦ ?_)
  rw [map_zsmul, ← natCast_zsmul, ← jordanHolderMultiplicity_eq_finrank_intertwiningMap ρ (σ c)
    (hend c)]
  exact congrArg₂ (· • ·)
    ((simpleClassBasis_repr_apply _ hnoniso hexh _ c).trans (jordanHolderCoordinate_of _ _ _))
    ((congrArg χ (simpleClassBasis_apply _ hnoniso hexh c)).trans (hχ (σ c)))

end Semisimple

/-! ### The reduction and the generic fibre of a lattice -/

section Lattice

variable {O G : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O] [Monoid G]
  {X L : Type*} [AddCommGroup X] [Module O X] [Module.Finite O X]
  [AddCommGroup L] [Module O L] [Module.Finite O L] [Module.Free O L]

/-- **Intertwiners out of a projective lattice have the same dimension on every fibre.** For a
principal ideal domain `O`, representations `ρ` and `σ` of `G` on finitely generated `O`-modules
with `ρ` projective over `O[G]` and `σ` on a free module, and nonzero commutative `O`-algebras `A` and `B`, the intertwiner
spaces of the base changes to `A` and to `B` have the same rank. For `O` a discrete valuation ring
with residue field `k` and fraction field `K` this is
`dim_k Hom_G(k ⊗_O X, k ⊗_O L) = dim_K Hom_G(K ⊗_O X, K ⊗_O L)`. -/
theorem finrank_intertwiningMap_baseChange_eq_of_projective (A B : Type*) [CommRing A]
    [Nontrivial A] [Algebra O A] [CommRing B] [Nontrivial B] [Algebra O B]
    (ρ : Representation O G X) (σ : Representation O G L) [Module.Projective O[G] ρ.asModule] :
    Module.finrank A (IntertwiningMap (baseChange A ρ) (baseChange A σ)) =
      Module.finrank B (IntertwiningMap (baseChange B ρ) (baseChange B σ)) := by
  have := free_intertwiningMap ρ σ
  have : Module.Finite O[G] ρ.asModule := .of_restrictScalars_finite O _ _
  rw [finrank_intertwiningMap_baseChange_of_projective,
    finrank_intertwiningMap_baseChange_of_projective]

end Lattice

end Representation

namespace TauCeti

universe u v w

/-- The dimension of `Hom_A(Q, M)` over `k` only depends on the `A`-module `M` up to
isomorphism. -/
private theorem finrank_linearMap_congr_right {k A Q M N : Type*} [Field k] [Ring A] [Algebra k A]
    [AddCommGroup Q] [Module A Q] [AddCommGroup M] [Module A M] [Module k M] [IsScalarTower k A M]
    [AddCommGroup N] [Module A N] [Module k N] [IsScalarTower k A N] (e : M ≃ₗ[A] N) :
    Module.finrank k (Q →ₗ[A] M) = Module.finrank k (Q →ₗ[A] N) :=
  LinearEquiv.finrank_eq
    { toFun := fun g ↦ e.toLinearMap ∘ₗ g
      invFun := fun g ↦ e.symm.toLinearMap ∘ₗ g
      map_add' := fun g h ↦ LinearMap.comp_add _ _ _
      map_smul' := fun c g ↦ LinearMap.ext fun x ↦
        show e (c • g x) = c • e (g x) by
          rw [← algebraMap_smul A c, map_smul, algebraMap_smul]
      left_inv := fun g ↦ by ext x; simp
      right_inv := fun g ↦ by ext x; simp }

/-! ### Decomposition numbers and lifts of projective covers -/

section Reciprocity

variable {O : Type u} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (K : Type u) [Field K] [Algebra O K]
  {G : Type u} [Group G] [Finite G] {κ : Type v} {L : κ → Type u} [∀ c, AddCommGroup (L c)]
  [∀ c, Module O (L c)] [∀ c, Module.Finite O (L c)] [∀ c, Module.Free O (L c)]
  (ρ : ∀ c, Representation O G (L c))

omit [Finite G] in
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

variable [CharZero K] [Fintype κ]
  [∀ c, (Representation.baseChange K (ρ c)).IsIrreducible]
  (hρ : Pairwise fun c d ↦ IsEmpty
    ((Representation.baseChange K (ρ c)).Equiv (Representation.baseChange K (ρ d))))
  (hcomp : ∀ (V : Type u) [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (σ : Representation K G V), σ.IsIrreducible →
      ∃ c, Nonempty (σ.Equiv (Representation.baseChange K (ρ c))))
  (hendK : ∀ c, Module.finrank K
    (Module.End K[G] (Representation.baseChange K (ρ c)).asModule) = 1)

include hρ hcomp hendK in
/-- **Projective characters** (Webb, Theorem 9.5.4). Let `(ρ c)` be lattices whose generic fibres
are the irreducible `K[G]`-modules, all with endomorphism ring `K`. If `ξ` is a representation on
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

open scoped ModuleCat.Algebra in
include hρ hcomp hendK in
/-- **Brauer reciprocity `C = Dᵀ D`** (Webb, Theorem 9.5.4 and Corollary 9.5.6). Let `O` be a
complete discrete valuation ring with residue field `k`, and `K` a field of characteristic zero
over `O`, for instance the fraction field. Take exhaustive families of pairwise non-isomorphic
indecomposable projective `k[G]`-modules `P i` and simple `k[G]`-modules `S i`, with `P i` a
projective cover of `S i`, and lattices `L c` whose scalar extensions `K ⊗_O L c` are pairwise
inequivalent irreducible representations including every irreducible one. If `K` and `k` split `G`,
in the form `End (K ⊗_O L c) = K` and `End (S i) = k`, then the Cartan matrix is `Dᵀ D` for the
decomposition matrix `D`. -/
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
      finrank_linearMap_congr_right (N := (_root_.Representation.baseChange
        (IsLocalRing.ResidueField O) (ξ j)).asModule) (e' j).symm]
    exact ((e' i).congrLeft _ (IsLocalRing.ResidueField O)).finrank_eq.symm
  have : NeZero (Nat.card G : K) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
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
