/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.Algebra.Homology.HomologicalComplexLimits
public import Mathlib.Algebra.Homology.Linear
public import Mathlib.CategoryTheory.Linear.FunctorCategory
public import Mathlib.Topology.Sheaves.KSheaf
public import TauCeti.Algebra.Category.ModuleCat.Invariants
public import TauCeti.Algebra.Homology.Embedding.Restriction.Shift
public import TauCeti.Algebra.Homology.Linear
public import TauCeti.Algebra.Homology.OrderedCech.IntervalDiagram
public import TauCeti.AlgebraicTopology.Singular.EquivariantChains
public import TauCeti.AlgebraicTopology.Singular.LocalHomology.Orientation.Representation
public import TauCeti.RepresentationTheory.Pi.External
public import TauCeti.Topology.Category.TopPair.Action
public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic
import TauCeti.Algebra.BigOperators.Finset.SDiff
import TauCeti.Algebra.Ring.NegOnePow

/-!
# The partial virtual complexes of an implicit atlas

Let `𝒜` be an implicit atlas of virtual dimension `d` on `X`, with or without boundary, through
its core `TauCeti.ImplicitAtlas.Core`, with isotropy groups `Γ_α` and
obstruction representations `E_α`, and let `B` be a finite set of indices. For `I ⊆ J ⊆ B` and a
subset `K ⊆ X`, Pardon's **partial virtual complex** is the complex of invariant relative chains

`R_IJ(K)^q = C_(d + m_B - q)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`

on the deformation space `D_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationSpace`) relative to the
complement of the support `Z_K` of `K` (`TauCeti.ImplicitAtlas.Core.deformationSupport`), where
`m_B = dim E_B`, with coefficients in the dual `o_(E_B)^∨` of the orientation line of
`E_B = ⊕_(α ∈ B) E_α`, and invariant under `Γ_B = ∏_(α ∈ B) Γ_α`, which acts diagonally on the
deformation space and on the coefficients. These complexes, glued over the finite poset of subsets
of `B`, make up the virtual cochain complex of the atlas, from which its virtual fundamental class
is defined.

This file constructs them, for coefficients in a commutative ring `k`.

* **The action on the deformation pairs.** `Γ_B` acts on `D_(I,J,B)` through
  `TauCeti.ImplicitAtlas.Core.deformationAction`, and the supports `Z_K` are invariant, so it acts
  on the pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` (`TauCeti.ImplicitAtlas.Core.deformationPairFunctor`).
  For `K ⊆ L` the identity of `D_(I,J,B)` restricts the pair of `L` to the pair of `K`, since
  `Z_K ⊆ Z_L`, so the pairs form a K-presheaf
  (`TauCeti.ImplicitAtlas.Core.deformationPairPresheaf`).
* **The coefficients.** The dual orientation line `o_(E_B)^∨`, on which `g ∈ Γ_B` acts by the sign
  of the determinant of `g` on `E_B`, is `Representation.dualOrientationLine` of the external
  direct sum `E_B` (`Representation.externalPi`), named
  `TauCeti.ImplicitAtlas.partialVirtualCoefficients`.
* **The complexes.** The complex of invariant relative chains
  `C(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`, in its homological grading, is the limit
  of the diagonal action `TopPair.diagonalChainAction`. Placing the chains of degree `n` in
  cochain degree `d + m_B - n`, invariant chains become a functor of the pair with its action
  (`TauCeti.ImplicitAtlas.invariantChainsFunctor`), and the complexes form a K-presheaf of cochain
  complexes on `X`, `TauCeti.ImplicitAtlas.Core.partialVirtualComplex`, the invariant chains of the
  K-presheaf of deformation pairs: for `K ⊆ L` the restriction `R_IJ(L) ⟶ R_IJ(K)` is induced by
  the identity of `D_(I,J,B)`.
* **Reindexing.** For `n + d = n'`, the invariant chains in the cochain degrees `n' - •` are the
  native shift by `-d` of those in the degrees `n - •`, naturally in the pair, through the sign
  `(-1)^(d (q - d))` in degree `q` (`TauCeti.ImplicitAtlas.invariantChainsFunctorReindexIso`). In
  cohomology, in degree `q = n' - i`, it is `(-1)^(d q')`, `q' = n - i`, times the identity of the
  homology of the invariant chains in dimension `i`, through the identifications of both
  cohomologies with it
  (`homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app`).
* **The interval arrows.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison map
  `D_(I,J,B) ⟶ D_(I',J',B)` (`TauCeti.ImplicitAtlas.Core.deformationMap`) is an equivariant map of
  pairs, so it induces a map of K-presheaves
  (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexMap`). The interval arrow `R_IJ ⟶ R_I'J'` is
  this map multiplied by `|Γ_(J ∖ J')|⁻¹` (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow`),
  for coefficients in a commutative ring in which the orders of the isotropy groups are units, such
  as a field of characteristic zero. The arrows are strictly functorial: the arrow of an interval to
  itself is the identity (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow_self`), and the
  arrows compose
  (`TauCeti.ImplicitAtlas.Core.partialVirtualComplexArrow_comp_partialVirtualComplexArrow`), the
  weights multiplying because `|Γ_(J ∖ J')| |Γ_(J' ∖ J'')| = |Γ_(J ∖ J'')|`. A single weight `w ≠ 1`
  on every arrow would not compose, since a composite of two arrows would carry `w²`. So the partial
  virtual complexes form an interval diagram on the subsets of `B`
  (`TauCeti.ImplicitAtlas.Core.partialVirtualDiagram`), the input of the flag total
  `TauCeti.IntervalDiagram.total`.
* **The empty set.** The support of `∅` is empty, so the partial virtual complexes of `∅` are zero
  (`TauCeti.ImplicitAtlas.Core.isZero_partialVirtualComplex_obj_of_coe_eq_empty`).

The complexes are built from the core of an atlas (`TauCeti.ImplicitAtlas.Core`), with the virtual
dimension `d` as a parameter. For an implicit atlas without boundary the relative and absolute
partial complexes of Pardon coincide. For an atlas with boundary
(`TauCeti.ImplicitAtlasWithBoundary`) these are the relative partial complexes; the absolute
ones, cones over the physical boundary pieces of the deformation spaces, are in
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Absolute`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.5 (the partial
  complexes), Definition 4.2.6 (the weighted interval arrows and the virtual cochain complex) and
  equation (4.2.12) (the reindexing of the invariant chains by the virtual dimension).
-/

public section

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Module
open scoped TensorProduct

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type u} [DecidableEq A] {Γ : A → Type u} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type u} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type u} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X]

/-! ### The pairs along an equivariant family of supports -/

section SupportPairs

variable {B : Finset A} (Y : Type u) [TopologicalSpace Y] [MulAction ((α : B) → Γ α) Y]
  [ContinuousConstSMul ((α : B) → Γ α) Y] (Z : Compacts (TopCat.of X) →o Set Y)
  (hZ : ∀ (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)), Set.MapsTo (g • ·) (Z K)ᶜ (Z K)ᶜ)

/-- **The pairs along an equivariant family of supports.** For a space `Y` with a continuous action
of `Γ_B` and a monotone family `K ↦ Z_K` of subsets of `Y`, indexed by the compact subsets of `X`,
whose complements are invariant, the pairs `(Y, Y ∖ Z_K)` with the action of `Γ_B`, as a
contravariant functor of `K`, whose restrictions are induced by the identity of `Y`. The
deformation pairs of an implicit atlas are of this form
(`TauCeti.ImplicitAtlas.Core.deformationPairPresheaf`). -/
-- The body is exposed so that the values are definitionally the pairs `(Y, Y ∖ Z_K)`: maps of
-- pairs out of and into them typecheck only then.
@[expose, simps]
def supportPairPresheaf :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) where
  obj K := TopPair.ofSubsetActionFunctor (TopCat.of Y) _ (Z K.unop)ᶜ fun g ↦ hZ g K.unop
  map h :=
    { app _ := TopPair.ofSubsetMap (𝟙 _)
        (Set.compl_subset_compl.2 (Z.monotone (leOfHom h.unop)))
      naturality x y g := by
        obtain rfl : x = SingleObj.star _ := rfl
        obtain rfl : y = SingleObj.star _ := rfl
        rw [TopPair.ofSubsetActionFunctor_map, TopPair.ofSubsetActionFunctor_map]
        -- Both composites have ambient map `g • ·`, as the restriction is the identity.
        exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq
          (h := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) .. }
  map_id _ := NatTrans.ext (funext fun _ ↦ TopPair.ofSubsetMap_id _)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦
    (TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)).symm)

end SupportPairs

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-! ### The action of `Γ_B` on the deformation pairs -/

/-- **The deformation pair** `(D_(I,J,B), D_(I,J,B) ∖ Z_K)` of a subset `K ⊆ X`, with the action of
`Γ_B`, as a functor `SingleObj Γ_B ⥤ TopPair`. The action preserves the complement of the support
`Z_K`, since `Z_K` is invariant (`deformationAction_mem_deformationSupport_iff`). -/
-- The body is exposed so that the values are definitionally the pairs `(D, D ∖ Z_K)`: the maps of
-- pairs below, between these values, typecheck only then.
@[expose]
def deformationPairFunctor (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    SingleObj ((α : B) → Γ α) ⥤ TopPair.{u} :=
  TopPair.ofSubsetActionFunctor (TopCat.of (𝒜.deformationSpace I hJB)) _
    (𝒜.deformationSupport I hJB K)ᶜ fun g p hp ↦
      (deformationAction_mem_deformationSupport_iff g p).not.2 hp

/-- The deformation pair functor is the action `TopPair.ofSubsetActionFunctor` of `Γ_B` on the pair
`(D_(I,J,B), D_(I,J,B) ∖ Z_K)`. -/
theorem deformationPairFunctor_def (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationPairFunctor I hJB K =
      TopPair.ofSubsetActionFunctor (TopCat.of (𝒜.deformationSpace I hJB)) _
        (𝒜.deformationSupport I hJB K)ᶜ fun g p hp ↦
          (deformationAction_mem_deformationSupport_iff g p).not.2 hp :=
  (rfl)

/-- The deformation pair of `K` is the pair `(D_(I,J,B), D_(I,J,B) ∖ Z_K)`. -/
@[simp]
theorem deformationPairFunctor_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X)
    (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationPairFunctor I hJB K).obj Y =
      TopPair.ofSubset (X := TopCat.of (𝒜.deformationSpace I hJB))
        (𝒜.deformationSupport I hJB K)ᶜ :=
  (rfl)

/-- An element `g` of `Γ_B` acts on the deformation pair of `K` by the map of pairs induced by the
homeomorphism `deformationAction g` of `D_(I,J,B)`. -/
theorem deformationPairFunctor_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) (K : Set X)
    (g : (α : B) → Γ α) :
    (𝒜.deformationPairFunctor I hJB K).map (X := SingleObj.star _) (Y := SingleObj.star _) g =
      TopPair.ofSubsetMap (TopCat.ofHom (𝒜.deformationAction I hJB g).toContinuousMap)
        fun p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp :=
  (rfl)

/-- An element `g` of `Γ_B` acts on the deformation pair of `K` by `deformationAction g`. -/
@[simp]
theorem deformationPairFunctor_map_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Set X) (g : (α : B) → Γ α) (p : 𝒜.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.deformationPairFunctor I hJB K).map (X := SingleObj.star _)
      (Y := SingleObj.star _) g) p = 𝒜.deformationAction I hJB g p :=
  (TopPair.ofSubsetActionFunctor_map_fst_apply (TopCat.of (𝒜.deformationSpace I hJB)) _ _ _ g
    p).trans (deformationSpace_smul_def g p)

/-- **Restriction of the deformation pairs.** For `K ⊆ L`, the identity of `D_(I,J,B)` is an
equivariant map of pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_L) ⟶ (D_(I,J,B), D_(I,J,B) ∖ Z_K)`, since
`Z_K ⊆ Z_L` (`deformationSupport_mono`). -/
def deformationPairRestriction (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {K L : Set X}
    (h : K ⊆ L) : 𝒜.deformationPairFunctor I hJB L ⟶ 𝒜.deformationPairFunctor I hJB K where
  app _ := TopPair.ofSubsetMap (𝟙 _) fun _ hp ↦
    Set.compl_subset_compl.2 (deformationSupport_mono h) hp
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    -- Both composites have ambient map `deformationAction g`, as the restriction is the identity.
    exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun _ ↦ rfl) ..

/-- The component of the restriction of the deformation pairs is the map of pairs induced by the
identity of `D_(I,J,B)`. -/
theorem deformationPairRestriction_app (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) {K L : Set X}
    (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationPairRestriction I hJB h).app Y =
      TopPair.ofSubsetMap (𝟙 (TopCat.of (𝒜.deformationSpace I hJB)))
        (Set.compl_subset_compl.2 (deformationSupport_mono h)) :=
  (rfl)

/-- The restriction of the deformation pairs is the identity on `D_(I,J,B)`. -/
@[simp]
theorem deformationPairRestriction_app_fst_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : Set X} (h : K ⊆ L) (Y : SingleObj ((α : B) → Γ α)) (p : 𝒜.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.deformationPairRestriction I hJB h).app Y) p = p :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.deformationSpace I hJB)) _ _ p

/-- **The comparison of deformation pairs.** For `I ⊆ I' ⊆ J' ⊆ J ⊆ B`, the comparison map
`D_(I,J,B) ⟶ D_(I',J',B)`, `(e, t, x) ↦ (e, t, ψ_J'J(x))`
(`TauCeti.ImplicitAtlas.Core.deformationMap`, with no new obstruction coordinates), is an
equivariant map of pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_K) ⟶ (D_(I',J',B), D_(I',J',B) ∖ Z_K)`: a point
outside `Z_K` goes to a point outside `Z_K` (`deformationMap_mem_deformationSupport_iff`). -/
def deformationPairArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationPairFunctor I hJB K ⟶ 𝒜.deformationPairFunctor I' (hJ'J.trans hJB) K where
  app _ := TopPair.ofSubsetMap
    (TopCat.ofHom ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0,
      continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩)
    fun p hp h ↦ hp ((deformationMap_mem_deformationSupport_iff p 0).1 h).1
  naturality x y g := by
    obtain rfl : x = SingleObj.star _ := rfl
    obtain rfl : y = SingleObj.star _ := rfl
    dsimp only [deformationPairFunctor_map]
    refine TopPair.ofSubsetMap_comp_ofSubsetMap_eq (h := ConcreteCategory.hom_ext _ _ fun p ↦ ?_) ..
    have h := 𝒜.deformationMap_deformationAction (hII' := hII') (hIJ' := hII'.trans hI'J')
      (hJ'J := hJ'J) (hBB' := subset_rfl) g p 0
    simp only [Pi.zero_apply, map_zero] at h
    exact h

/-- The component of the comparison of deformation pairs is the map of pairs induced by the
comparison map of deformation spaces. -/
theorem deformationPairArrow_app {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) (Y : SingleObj ((α : B) → Γ α)) :
    (𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K).app Y =
      TopPair.ofSubsetMap (B := (𝒜.deformationSupport I hJB K)ᶜ)
        (B' := (𝒜.deformationSupport I' (hJ'J.trans hJB) K)ᶜ)
        (TopCat.ofHom ⟨fun p ↦ 𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0,
          continuous_deformationMap.comp (continuous_id.prodMk continuous_const)⟩)
        fun p hp h ↦ hp ((deformationMap_mem_deformationSupport_iff p 0).1 h).1 :=
  (rfl)

/-- The comparison of deformation pairs is the comparison map of deformation spaces. -/
@[simp]
theorem deformationPairArrow_app_fst_apply {I I' J J' B : Finset A} (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (K : Set X) (Y : SingleObj ((α : B) → Γ α))
    (p : 𝒜.deformationSpace I hJB) :
    TopPair.Hom.fst ((𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K).app Y) p =
      𝒜.deformationMap hII' (hII'.trans hI'J') hJ'J hJB subset_rfl p 0 :=
  TopPair.ofSubsetMap_fst_apply (X := TopCat.of (𝒜.deformationSpace I hJB)) _ _ p

section PairLaws

variable {𝒜} {I I' I'' J J' J'' B : Finset A}

/-- The restriction of the deformation pairs along `K ⊆ K` is the identity. -/
@[simp]
theorem deformationPairRestriction_refl (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationPairRestriction I hJB (subset_refl K) = 𝟙 _ := by
  exact NatTrans.ext (funext fun _ ↦ TopPair.ofSubsetMap_id _)

/-- Restrictions of the deformation pairs compose. -/
@[reassoc (attr := simp)]
theorem deformationPairRestriction_comp_deformationPairRestriction (hJB : J ⊆ B)
    {K L M : Set X} (h₁ : K ⊆ L) (h₂ : L ⊆ M) :
    𝒜.deformationPairRestriction I hJB h₂ ≫ 𝒜.deformationPairRestriction I hJB h₁ =
      𝒜.deformationPairRestriction I hJB (h₁.trans h₂) := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  dsimp only [NatTrans.comp_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (Category.comp_id _)

/-- The comparison of deformation pairs commutes with their restrictions. -/
@[reassoc]
theorem deformationPairRestriction_comp_deformationPairArrow (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) {K L : Set X} (h : K ⊆ L) :
    𝒜.deformationPairRestriction I hJB h ≫ 𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K =
      𝒜.deformationPairArrow hII' hI'J' hJ'J hJB L ≫
        𝒜.deformationPairRestriction I' (hJ'J.trans hJB) h := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  dsimp only [NatTrans.comp_app]
  -- Both composites have ambient map `deformationMap · 0`, since the restrictions are identities.
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_eq _ _ _ _ (ConcreteCategory.hom_ext _ _ fun _ ↦ rfl)

/-- The comparison of a deformation pair with itself is the identity
(`deformationMap_self`). -/
@[simp]
theorem deformationPairArrow_self (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationPairArrow subset_rfl hIJ subset_rfl hJB K = 𝟙 _ := by
  refine NatTrans.ext (funext fun Y ↦ TopPair.hom_ext_of_fst _ ?_)
  exact (TopPair.ofSubsetMap_fst _ _).trans
    (ConcreteCategory.hom_ext _ _ fun p ↦ deformationMap_self hIJ p 0)

/-- Comparisons of deformation pairs compose (`deformationMap_deformationMap`). -/
@[reassoc (attr := simp)]
theorem deformationPairArrow_comp_deformationPairArrow (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J')
    (hJB : J ⊆ B) (K : Set X) :
    𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K ≫
        𝒜.deformationPairArrow hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) K =
      𝒜.deformationPairArrow (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB K := by
  refine NatTrans.ext (funext fun Y ↦ ?_)
  dsimp only [deformationPairArrow, NatTrans.comp_app]
  exact TopPair.ofSubsetMap_comp_ofSubsetMap_of_comp_eq _ _ _ (ConcreteCategory.hom_ext _ _
    fun p ↦ 𝒜.deformationMap_deformationMap _ _ _ subset_rfl p 0 0 0 rfl rfl)

end PairLaws

/-! ### The deformation pairs as a K-presheaf -/

/-- The support `Z_K ⊆ D_(I,J,B)` as a monotone function of the compact set `K ⊆ X`. -/
-- The body is exposed so that its values are definitionally the supports `Z_K`: the values of
-- `deformationPairPresheaf`, built from it, are the deformation pairs `deformationPairFunctor`
-- only then, and the partial virtual complexes typecheck against those pairs.
@[expose]
def deformationSupportHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Compacts (TopCat.of X) →o Set (𝒜.deformationSpace I hJB) :=
  ⟨fun K ↦ 𝒜.deformationSupport I hJB K, fun _ _ h ↦ deformationSupport_mono h⟩

@[simp]
theorem deformationSupportHom_apply (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : Compacts (TopCat.of X)) :
    𝒜.deformationSupportHom I hJB K = 𝒜.deformationSupport I hJB K :=
  (rfl)

/-- The supports `Z_K` have complements invariant under `Γ_B`
(`deformationAction_mem_deformationSupport_iff`). -/
theorem mapsTo_smul_compl_deformationSupportHom (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (g : (α : B) → Γ α) (K : Compacts (TopCat.of X)) :
    Set.MapsTo (g • ·) (𝒜.deformationSupportHom I hJB K)ᶜ (𝒜.deformationSupportHom I hJB K)ᶜ :=
  fun p hp ↦ (deformationAction_mem_deformationSupport_iff g p).not.2 hp

/-- **The deformation pairs as a K-presheaf**: the deformation pairs `(D_(I,J,B), D_(I,J,B) ∖ Z_K)`
with their actions of `Γ_B`, as a contravariant functor of the compact set `K ⊆ X`, with the
restrictions `deformationPairRestriction`: the pairs along the invariant family of supports
`K ↦ Z_K` (`TauCeti.ImplicitAtlas.supportPairPresheaf`). -/
-- The body is exposed so that the values are definitionally the deformation pairs: the partial
-- virtual complex is defined through it, and its values typecheck against the pairs only then.
@[expose]
def deformationPairPresheaf (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    (Compacts (TopCat.of X))ᵒᵖ ⥤ (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :=
  supportPairPresheaf (𝒜.deformationSpace I hJB) (𝒜.deformationSupportHom I hJB)
    (𝒜.mapsTo_smul_compl_deformationSupportHom I hJB)

/-- The value of the K-presheaf of deformation pairs on a compact set `K` is the deformation pair
of `K`. -/
@[simp]
theorem deformationPairPresheaf_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.deformationPairPresheaf I hJB).obj K = 𝒜.deformationPairFunctor I hJB K.unop :=
  (rfl)

/-- The restrictions of the K-presheaf of deformation pairs are the restrictions of the deformation
pairs. -/
@[simp]
theorem deformationPairPresheaf_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.deformationPairPresheaf I hJB).map h =
      𝒜.deformationPairRestriction I hJB (SetLike.coe_subset_coe.2 (leOfHom h.unop)) :=
  (rfl)

end Core

/-! ### The partial virtual complexes -/

section Complexes

variable (k : Type u) [CommRing k]

variable (ρ) in
/-- The dual orientation line `o_(E_B)^∨` of the obstruction space `E_B`, as an action of `Γ_B` on
a `k`-module: the coefficients of the partial virtual complexes. -/
abbrev partialVirtualCoefficients (B : Finset A) : SingleObj ((α : B) → Γ α) ⥤ ModuleCat.{u} k :=
  (Representation.externalPi fun α : B ↦ ρ α).dualOrientationLine k

variable (ρ) in
/-- **The invariant relative chains with coefficients in the dual orientation line, in cochain
degrees `n - •`**, as a functor of a pair with an action of `Γ_B`: a pair `P` goes to the complex
`C(P; o_(E_B)^∨)^(Γ_B)` of the chains invariant under the diagonal action, placed in cochain degrees
`n - •`, and an equivariant map of pairs to the induced map of invariant chains. -/
-- The body is exposed so that the values are definitionally the extended limits: the statement of
-- `invariantChainsFunctor_map`, a map between values, typechecks only then.
@[expose]
def invariantChainsFunctor (B : Finset A) (n : ℤ) :
    (SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) ⥤ CochainComplex (ModuleCat.{u} k) ℤ :=
  TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙ lim ⋙
    (ComplexShape.embeddingUpIntLE n).extendFunctor _

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- The invariant chains of a pair `P` with an action of `Γ_B`, in cochain degrees `n - •`, are the
extension to `ℤ` of the limit of the diagonal action on its chains. -/
@[simp]
theorem invariantChainsFunctor_obj (B : Finset A) (n : ℤ)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :
    (invariantChainsFunctor ρ k B n).obj P =
      (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extend
        (ComplexShape.embeddingUpIntLE n) :=
  (rfl)

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- An equivariant map of pairs `τ : P ⟶ Q` induces the extension to `ℤ` of the map of limits
induced by the equivariant chain map of `τ`. -/
theorem invariantChainsFunctor_map (B : Finset A) (n : ℤ)
    {P Q : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}} (τ : P ⟶ Q) :
    (invariantChainsFunctor ρ k B n).map τ = HomologicalComplex.extendMap (lim.map
      (TopPair.diagonalChainActionMap (partialVirtualCoefficients ρ k B) τ))
          (ComplexShape.embeddingUpIntLE n) :=
  (rfl)

omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- The invariant chains of a pair in the cochain degrees `n - •` are concentrated in the degrees
`≤ n`, the image of `ComplexShape.embeddingUpIntLE n`. -/
instance isStrictlySupported_invariantChainsFunctor_obj (B : Finset A) (n : ℤ)
    (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :
    ((invariantChainsFunctor ρ k B n).obj P).IsStrictlySupported
      (ComplexShape.embeddingUpIntLE n) := by
  rw [invariantChainsFunctor_obj]
  infer_instance

variable (ρ) in
omit [DecidableEq A] [∀ α, Finite (Γ α)] in
/-- **The invariant chains of a pair whose subspace is everything vanish.** If the inclusion of the
subspace of a pair `P` with an action of `Γ_B` is onto, as for the pair `(Y, Y)` or a pair of empty
spaces, the relative chains of `P` vanish, and so do its invariant chains. -/
theorem isZero_invariantChainsFunctor_obj_of_surjective (B : Finset A) (n : ℤ)
    {P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}}
    (hP : Function.Surjective (P.obj (SingleObj.star _)).map) :
    IsZero ((invariantChainsFunctor ρ k B n).obj P) := by
  have hlim : IsZero (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)) :=
    (IsZero.iff_id_eq_zero _).2 <| limit.hom_ext fun j ↦ IsZero.eq_of_tgt (by
      obtain rfl : j = SingleObj.star _ := rfl
      rw [TopPair.diagonalChainAction_obj, TopPair.singularChainComplexFunctor_obj_obj]
      exact TopPair.isZero_singularChainComplex_of_surjective_map _ _ hP) _ _
  rw [invariantChainsFunctor_obj]
  exact (ComplexShape.embeddingUpIntLE n).extendFunctor _ |>.map_isZero hlim

/-! ### Reindexing the invariant chains -/

section Reindex

omit [DecidableEq A] [∀ α, Finite (Γ α)]

variable (ρ)

/-- **Reindexing the invariant chains** (Pardon, (4.2.12)). The invariant chains of a pair in the
cochain degrees `n' - •` are the native shift by `-d` of the invariant chains in the degrees
`n - •`, when `n + d = n'`, naturally in the pair: both have the invariant chains of dimension
`n' - q` in degree `q`, and the comparison multiplies degree `q` by `(-1)^(d (q - d))`, which is
`+1` in degree `d`. For the obstruction pair and `n = m_B` this is the comparison `T_B ≅ B_B[-d]`
of the target `T_B^q = C_(d + m_B - q)(E_B, E_B ∖ 0; o_(E_B)^∨)^(Γ_B)` of the global obstruction
trace with the shifted obstruction complex. -/
def invariantChainsFunctorReindexIso (B : Finset A) {n n' : ℤ} (d : ℤ) (h : n + d = n') :
    invariantChainsFunctor ρ k B n' ≅
      invariantChainsFunctor ρ k B n ⋙ CategoryTheory.shiftFunctor (CochainComplex _ ℤ) (-d) :=
  d.negOnePow • Functor.isoWhiskerLeft
    (TopPair.diagonalChainActionFunctor (partialVirtualCoefficients ρ k B) ⋙ lim)
    (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-d)
      (by rw [← h, add_neg_cancel_right]))

/-- The reindexing of the invariant chains of a pair `P` is `(-1)^d` times the comparison of the
two readings of its invariant chains in shifted cochain degrees
(`CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift`). -/
theorem invariantChainsFunctorReindexIso_hom_app (B : Finset A) {n n' : ℤ} (d : ℤ)
    (h : n + d = n') (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) :
    (invariantChainsFunctorReindexIso ρ k B d h).hom.app P =
      d.negOnePow • (CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift (ModuleCat.{u} k) (-d)
        (by rw [← h, add_neg_cancel_right])).hom.app
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)) :=
  (rfl)

/-- In the degree `q = n' - i`, the reindexing of the invariant chains of a pair `P` is
`(-1)^(d (q - d))` times the composite of the identifications of both terms with the invariant
chains of dimension `i`. -/
theorem invariantChainsFunctorReindexIso_hom_app_f (B : Finset A) {n n' : ℤ} (d : ℤ)
    (h : n + d = n') (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u}) {i : ℕ} {q : ℤ}
    (hq : (ComplexShape.embeddingUpIntLE n').f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE n).f i = q + -d) :
    ((invariantChainsFunctorReindexIso ρ k B d h).hom.app P).f q =
      (d * (q - d)).negOnePow •
        (((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq).hom ≫
          ((limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)).extendXIso
            _ hq').inv) := by
  rw [invariantChainsFunctorReindexIso_hom_app, Units.smul_def, HomologicalComplex.zsmul_f_apply,
    CochainComplex.extendFunctorEmbeddingUpIntLEIsoShift_hom_app_f _ _ _ _ hq hq',
    ← Int.negOnePow_mul_negOnePow_mul_neg]
  simp only [mul_smul, Units.smul_def]
  -- Both sides now agree, but the left one is typed with the values of `invariantChainsFunctor`
  -- and the right one with the extensions of the invariant chains, which they are by definition
  -- (`invariantChainsFunctor_obj`).
  rfl

/-- **The reindexing of the invariant chains in cohomology.** In the degree `q = n' - i`, the
reindexing of the invariant chains of a pair `P`, followed by the identification of the cohomology
of the shift (`(homologyFunctor _ (up ℤ) 0).shiftIso`), is `(-1)^(d q')`, `q' = n - i`, times the
composite of the identifications of both cohomologies with the homology of the invariant chains in
dimension `i`. -/
theorem homologyMap_invariantChainsFunctorReindexIso_hom_app_comp_shiftIso_hom_app
    (B : Finset A) {n n' : ℤ} (d : ℤ) (h : n + d = n') (P : SingleObj ((α : B) → Γ α) ⥤ TopPair.{u})
    {i : ℕ} {q q' : ℤ} (hq : (ComplexShape.embeddingUpIntLE n').f i = q)
    (hq' : (ComplexShape.embeddingUpIntLE n).f i = q') (hqq' : -d + q = q') :
    HomologicalComplex.homologyMap ((invariantChainsFunctorReindexIso ρ k B d h).hom.app P) q ≫
      ((HomologicalComplex.homologyFunctor _ (ComplexShape.up ℤ) 0).shiftIso (-d) q q' hqq').hom.app
        _ =
      (d * q').negOnePow • ((HomologicalComplex.extendHomologyIso
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)) _ hq).hom ≫
        (HomologicalComplex.extendHomologyIso
          (limit (TopPair.diagonalChainAction (partialVirtualCoefficients ρ k B) P)) _
            hq').inv) := by
  have hsign : (d * q').negOnePow = d.negOnePow * (q * -d).negOnePow := by
    rw [Int.negOnePow_mul_negOnePow_mul_neg, ← hqq', neg_add_eq_sub]
  rw [invariantChainsFunctorReindexIso_hom_app, Units.smul_def]
  refine (congrArg (· ≫ _) (HomologicalComplex.homologyMap_smul _ _ q)).trans ?_
  rw [Linear.smul_comp, hsign, mul_smul, Units.smul_def, Units.smul_def]
  -- The values of `invariantChainsFunctor` are by definition the extensions of the invariant
  -- chains (`invariantChainsFunctor_obj`).
  exact congrArg _
    (CochainComplex.homologyMap_extendFunctorEmbeddingUpIntLEIsoShift_hom_app_comp_shiftIso_hom_app
      _ _ _ _ hq hq' hqq')

end Reindex

end Complexes

namespace Core

variable (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

section Complexes

variable (k : Type u) [CommRing k] (d : ℤ)

-- The body is exposed so that the values are definitionally the extended chain complexes: the
-- statement of `partialVirtualComplexMap_app`, a map between values, typechecks only then.
/-- **The partial virtual complex** `R_IJ` of an implicit atlas of virtual dimension `d`, for
`I ⊆ J ⊆ B` (Pardon, Definition 4.2.5): the K-presheaf of cochain complexes on `X` whose value on a
compact set `K` is `R_IJ(K)^q = C_(d + m_B - q)(D_(I,J,B), D_(I,J,B) ∖ Z_K; o_(E_B)^∨)^(Γ_B)`,
`m_B = dim E_B`, with the restrictions induced by the identity of the deformation space. -/
@[expose]
def partialVirtualComplex (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X) :=
  𝒜.deformationPairPresheaf I hJB ⋙
    invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))

/-- The value of the partial virtual complex on a compact set `K` is the complex of invariant
relative chains of the deformation pair of `K`, the limit of the diagonal action of `Γ_B`, in
cochain degrees `d + m_B - •`. It is stated with the limit, as `invariantChainsFunctor_obj` is, so
that values and restrictions share one simp normal form. -/
@[simp]
theorem partialVirtualComplex_obj (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualComplex k d I hJB).obj K = (limit (TopPair.diagonalChainAction
      (partialVirtualCoefficients ρ k B) (𝒜.deformationPairFunctor I hJB K.unop))).extend
        (ComplexShape.embeddingUpIntLE (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))) :=
  (rfl)

/-- The restrictions of the partial virtual complex are induced by the restrictions of the
deformation pairs. -/
theorem partialVirtualComplex_map (I : Finset A) {J B : Finset A} (hJB : J ⊆ B)
    {K L : (Compacts (TopCat.of X))ᵒᵖ} (h : K ⟶ L) :
    (𝒜.partialVirtualComplex k d I hJB).map h = (invariantChainsFunctor ρ k B _).map
      (𝒜.deformationPairRestriction I hJB (SetLike.coe_subset_coe.2 (leOfHom h.unop))) :=
  (rfl)

/-- **The comparison of partial virtual complexes** `R_IJ ⟶ R_I'J'`, for `I ⊆ I' ⊆ J' ⊆ J ⊆ B`,
induced by the comparison maps of the deformation pairs (`deformationPairArrow`), without weight. -/
def partialVirtualComplexMap {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplex k d I hJB ⟶ 𝒜.partialVirtualComplex k d I' (hJ'J.trans hJB) where
  app K := (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K.unop)
  naturality K L h := by
    let F := invariantChainsFunctor ρ k B (d + ∑ α ∈ B, (finrank ℝ (E α) : ℤ))
    refine (F.map_comp _ _).symm.trans (Eq.trans ?_ (F.map_comp _ _))
    exact F.congr_map (deformationPairRestriction_comp_deformationPairArrow hII' hI'J' hJ'J hJB
      (SetLike.coe_subset_coe.2 (leOfHom h.unop)))

variable {𝒜 k d} {I I' I'' J J' J'' B : Finset A}

/-- The component at `K` of the comparison of partial virtual complexes is the map of invariant
relative chains induced by the comparison of the deformation pairs of `K`. -/
theorem partialVirtualComplexMap_app (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) (K : (Compacts (TopCat.of X))ᵒᵖ) :
    (𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB).app K =
      (invariantChainsFunctor ρ k B _).map (𝒜.deformationPairArrow hII' hI'J' hJ'J hJB K.unop) :=
  (rfl)

/-- The comparison of a partial virtual complex with itself is the identity. -/
@[simp]
theorem partialVirtualComplexMap_self (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexMap k d subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  rw [partialVirtualComplexMap_app, NatTrans.id_app, deformationPairArrow_self]
  exact CategoryTheory.Functor.map_id _ _

/-- Comparisons of partial virtual complexes compose. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexMap_comp_partialVirtualComplexMap (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'') (hJ''J' : J'' ⊆ J')
    (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB ≫
        𝒜.partialVirtualComplexMap k d hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒜.partialVirtualComplexMap k d (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  refine NatTrans.ext (funext fun K ↦ ?_)
  refine ((invariantChainsFunctor ρ k B _).map_comp _ _).symm.trans ?_
  exact (invariantChainsFunctor ρ k B _).congr_map
    (deformationPairArrow_comp_deformationPairArrow hII' hI'J' hJ'J hI'I'' hI''J'' hJ''J' hJB
      (K.unop : Set X))

/-- **The partial virtual complex of the empty set is zero.** The support `Z_∅` is empty, so the
deformation pair of `∅` is `(D_(I,J,B), D_(I,J,B))`, whose relative chains vanish. -/
theorem isZero_partialVirtualComplex_obj_of_coe_eq_empty (hJB : J ⊆ B)
    {K : (Compacts (TopCat.of X))ᵒᵖ} (hK : (K.unop : Set X) = ∅) :
    IsZero ((𝒜.partialVirtualComplex k d I hJB).obj K) := by
  have hZ : 𝒜.deformationSupport I hJB K.unop = ∅ :=
    Set.eq_empty_of_forall_notMem fun _ hp ↦ by
      obtain ⟨_, _, h⟩ := mem_deformationSupport.1 hp
      rwa [hK] at h
  have hP : Function.Surjective (TopPair.ofSubset
      (X := TopCat.of (𝒜.deformationSpace I hJB)) (𝒜.deformationSupport I hJB K.unop)ᶜ).map := by
    rw [← Set.range_eq_univ, TopPair.range_ofSubset_map, hZ]
    exact Set.compl_empty
  exact isZero_invariantChainsFunctor_obj_of_surjective ρ k B _ hP

end Complexes

/-! ### The weighted interval arrows -/

section Arrows

variable (k : Type u) [CommRing k] (hΓ : ∀ α, IsUnit (Nat.card (Γ α) : k)) (d : ℤ)

/-- **The interval arrow** `R_IJ ⟶ R_I'J'` of the partial virtual complexes, for
`I ⊆ I' ⊆ J' ⊆ J ⊆ B` (Pardon, Definition 4.2.6): the comparison induced by the comparison maps
of the deformation pairs, multiplied by `|Γ_(J ∖ J')|⁻¹ = ∏_(α ∈ J ∖ J') |Γ_α|⁻¹`, for coefficients
in a commutative ring `k` in which the orders `|Γ_α|` of the isotropy groups are units (`hΓ`), as in
a field of characteristic zero. -/
def partialVirtualComplexArrow {I I' J J' B : Finset A} (hII' : I ⊆ I') (hI'J' : I' ⊆ J')
    (hJ'J : J' ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplex k d I hJB ⟶ 𝒜.partialVirtualComplex k d I' (hJ'J.trans hJB) :=
  (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB

variable {𝒜 k d} {I I' I'' J J' J'' B : Finset A}

/-- The interval arrow is the weighted comparison of partial virtual complexes. -/
theorem partialVirtualComplexArrow_def (hII' : I ⊆ I') (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J)
    (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB =
      (↑(∏ α ∈ J \ J', (hΓ α).unit)⁻¹ : k) • 𝒜.partialVirtualComplexMap k d hII' hI'J' hJ'J hJB :=
  (rfl)

/-- **The interval arrow of an interval to itself is the identity**: its weight is
`|Γ_∅|⁻¹ = 1`. -/
@[simp]
theorem partialVirtualComplexArrow_self (hIJ : I ⊆ J) (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexArrow k hΓ d subset_rfl hIJ subset_rfl hJB = 𝟙 _ := by
  simp [partialVirtualComplexArrow_def]

/-- **The interval arrows compose**, for `I ⊆ I' ⊆ I'' ⊆ J'' ⊆ J' ⊆ J ⊆ B`: the comparisons
compose, and the weights multiply, since `J ∖ J''` is the disjoint union of `J ∖ J'` and
`J' ∖ J''`, so that `|Γ_(J ∖ J')| |Γ_(J' ∖ J'')| = |Γ_(J ∖ J'')|`. -/
@[reassoc (attr := simp)]
theorem partialVirtualComplexArrow_comp_partialVirtualComplexArrow (hII' : I ⊆ I')
    (hI'J' : I' ⊆ J') (hJ'J : J' ⊆ J) (hI'I'' : I' ⊆ I'') (hI''J'' : I'' ⊆ J'')
    (hJ''J' : J'' ⊆ J') (hJB : J ⊆ B) :
    𝒜.partialVirtualComplexArrow k hΓ d hII' hI'J' hJ'J hJB ≫
        𝒜.partialVirtualComplexArrow k hΓ d hI'I'' hI''J'' hJ''J' (hJ'J.trans hJB) =
      𝒜.partialVirtualComplexArrow k hΓ d (hII'.trans hI'I'') hI''J'' (hJ''J'.trans hJ'J) hJB := by
  simp [partialVirtualComplexArrow_def, smul_smul, ← Units.val_mul, ← mul_inv_rev,
    Finset.prod_sdiff_mul_prod_sdiff hJ'J hJ''J']

variable (𝒜 k d) in
/-- **The interval diagram of partial virtual complexes** of a finite set `B` of indices (Pardon,
Definition 4.2.6): the partial virtual complex `R_IJ` on each interval `I ⊆ J` of subsets of `B`,
and the weighted interval arrow `R_IJ ⟶ R_I'J'` on each inclusion of intervals
`I ⊆ I' ⊆ J' ⊆ J`. Its flag total (`TauCeti.IntervalDiagram.total`) is the virtual cochain
complex of the atlas. -/
-- The body is exposed so that the values are definitionally the partial virtual complexes: the
-- statement of `partialVirtualDiagram_map`, a map between values, typechecks only then.
@[expose]
def partialVirtualDiagram (B : Finset A) :
    IntervalDiagram (Set.Iic B)
      (TopCat.KPresheaf (CochainComplex (ModuleCat.{u} k) ℤ) (TopCat.of X)) where
  obj x := 𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property
  map {x y} f := 𝒜.partialVirtualComplexArrow k hΓ d (NonemptyInterval.le_def.1 (leOfHom f.unop)).1
    y.unop.fst_le_snd (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property
  map_id _ := partialVirtualComplexArrow_self hΓ _ _
  map_comp _ _ :=
    (partialVirtualComplexArrow_comp_partialVirtualComplexArrow hΓ _ _ _ _ _ _ _).symm

/-- The value of the interval diagram on an interval `I ⊆ J` of subsets of `B` is the partial
virtual complex `R_IJ`. -/
@[simp]
theorem partialVirtualDiagram_obj (B : Finset A) (x : (NonemptyInterval (Set.Iic B))ᵒᵖ) :
    (𝒜.partialVirtualDiagram k hΓ d B).obj x =
      𝒜.partialVirtualComplex k d x.unop.fst.val x.unop.snd.property :=
  (rfl)

/-- The arrows of the interval diagram are the weighted interval arrows. -/
theorem partialVirtualDiagram_map (B : Finset A) {x y : (NonemptyInterval (Set.Iic B))ᵒᵖ}
    (f : x ⟶ y) :
    (𝒜.partialVirtualDiagram k hΓ d B).map f =
      𝒜.partialVirtualComplexArrow k hΓ d (NonemptyInterval.le_def.1 (leOfHom f.unop)).1
        y.unop.fst_le_snd (NonemptyInterval.le_def.1 (leOfHom f.unop)).2 x.unop.snd.property :=
  (rfl)

end Arrows

end Core

end TauCeti.ImplicitAtlas
