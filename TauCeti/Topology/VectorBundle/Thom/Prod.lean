/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.AlgebraicTopology.Cohomology.Local.Cross
public import TauCeti.Topology.VectorBundle.EulerClass
public import TauCeti.Topology.VectorBundle.MayerVietoris.DirectedUnion

/-!
# Products of Thom pair classes of direct sums

Let `E₁` and `E₂` be real vector bundles over a common base `B`, with model fibres `F₁` and `F₂`,
and let `E₁ ⊕ E₂` be their fibrewise direct sum `E₁ ×ᵇ E₂`, with model fibre `F₁ × F₂`. A nonzero
vector of `E₁ ⊕ E₂` has a nonzero first or second component, so the Thom pair
`(E₁ ⊕ E₂, (E₁ ⊕ E₂)₀)` receives the relative cup product
(`TopCat.singularRelativeCupPullback`) of classes pulled back along the two projections
`p₁ : E₁ ⊕ E₂ → E₁` and `p₂ : E₁ ⊕ E₂ → E₂`:

`Hᵖ(E₁, E₁₀) × H^q(E₂, E₂₀) ⟶ Hᵖ⁺^q(E₁ ⊕ E₂, (E₁ ⊕ E₂)₀)`,  `(a, b) ↦ p₁^* a ⌣ p₂^* b`

(`TauCeti.thomPairCup`). On the fibre over a point `b` it is the product
`TauCeti.complSingletonPairCross` of the fibre restrictions for `E₁_b` and `E₂_b`
(`TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup`), and its Euler class is the cup
product of the Euler classes (`TauCeti.eulerClass_thomPairCup`): the zero section of `E₁ ⊕ E₂`
followed by `pᵢ` is the zero section of `Eᵢ`. No orientation is involved; the oriented form is in
`TauCeti.Topology.VectorBundle.Orientation.Whitney`. These hold for coefficients in any abelian
monoidal preadditive category with coproducts and a compatible linear structure over the
commutative base ring `k`.

Over a commutative ring `K`, for `R₁, R₂, M₁, M₂ ≃ₗ[K] K` and isomorphisms `u, μ`,
`TauCeti.thomPairCup` produces a Thom class of `E₁ ⊕ E₂` iff both factors are Thom classes
(`TauCeti.isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso`, with scalar-unitor specialization
`TauCeti.isThomClass_thomPairCup_iff`), giving unoriented Whitney formulas identifying any given
scalar Thom class of `E₁ ⊕ E₂` (and its Euler class) with `TauCeti.thomPairCup` of given scalar
Thom classes of `E₁` and `E₂` when `Subsingleton Kˣ`
(`TauCeti.IsThomClass.eq_thomPairCup_of_subsingleton_units`, whose product is a Thom class by
`TauCeti.IsThomClass.thomPairCup`).

## Main definitions

* `TauCeti.totalSpaceProdFst`, `TauCeti.totalSpaceProdSnd`: the projections of the total space of
  `E₁ ⊕ E₂` onto those of `E₁` and `E₂`.
* `TauCeti.thomPairCup`: the product of classes of the Thom pairs of `E₁` and `E₂`, a class of
  the Thom pair of `E₁ ⊕ E₂`.

## Main results

* `TauCeti.thomPairCup_precomp`, `TauCeti.thomPairCup_comp_tensorHom`: compatibility of
  `thomPairCup` with change of chain coefficients.
* `TauCeti.singularCohomologyMap_fiberThomPairMap_thomPairCup`: the restriction of the product to a
  fibre is `TauCeti.complSingletonPairCross`.
* `TauCeti.eulerClass_thomPairCup`: the Euler class of the product is the cup product of the
  Euler classes.
* `TauCeti.isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso` and its scalar-unitor
  specialization `TauCeti.isThomClass_thomPairCup_iff`: `thomPairCup` preserves and reflects
  `TauCeti.IsThomClass` for `R₁, R₂, M₁, M₂ ≃ₗ[K] K` and isomorphisms `u`, `μ`.
* `TauCeti.IsThomClass.thomPairCup_of_linearEquiv_of_isIso` and `TauCeti.IsThomClass.thomPairCup`:
  `thomPairCup` preserves `TauCeti.IsThomClass`.
* `TauCeti.IsThomClass.eq_thomPairCup_of_subsingleton_units`,
  `TauCeti.IsThomClass.eulerClass_eq_singularCup_of_subsingleton_units`: unoriented Whitney
  formulas identifying any given scalar Thom class of `E₁ ⊕ E₂` (and its Euler class) with the
  product of given scalar Thom classes of `E₁` and `E₂` (whose product is a Thom class by
  `TauCeti.IsThomClass.thomPairCup`) when `Subsingleton Kˣ`.

## References

* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, Annals of Mathematics Studies 76,
  Princeton (1974), §9, the product formula for Thom classes used in the proof of Property 9.6.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits MonoidalCategory Set

universe w v u

namespace TauCeti

section Prod

variable {B : Type w} [TopologicalSpace B]
  (F₁ : Type w) [TopologicalSpace F₁] (E₁ : B → Type w) [TopologicalSpace (TotalSpace F₁ E₁)]
  (F₂ : Type w) [TopologicalSpace F₂] (E₂ : B → Type w) [TopologicalSpace (TotalSpace F₂ E₂)]

/-- The projection of the total space of the direct sum `E₁ ⊕ E₂` onto the total space of `E₁`. -/
def totalSpaceProdFst :
    TopCat.of (TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) ⟶ TopCat.of (TotalSpace F₁ E₁) :=
  TopCat.ofHom ⟨fun v ↦ ⟨v.proj, v.snd.1⟩,
    continuous_fst.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous⟩

/-- The projection of the total space of the direct sum `E₁ ⊕ E₂` onto the total space of `E₂`. -/
def totalSpaceProdSnd :
    TopCat.of (TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) ⟶ TopCat.of (TotalSpace F₂ E₂) :=
  TopCat.ofHom ⟨fun v ↦ ⟨v.proj, v.snd.2⟩,
    continuous_snd.comp (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous⟩

omit [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂] in
@[simp]
theorem totalSpaceProdFst_apply (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :
    totalSpaceProdFst F₁ E₁ F₂ E₂ v = ⟨v.proj, v.snd.1⟩ :=
  (rfl)

omit [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂] in
@[simp]
theorem totalSpaceProdSnd_apply (v : TotalSpace (F₁ × F₂) (E₁ ×ᵇ E₂)) :
    totalSpaceProdSnd F₁ E₁ F₂ E₂ v = ⟨v.proj, v.snd.2⟩ :=
  (rfl)

variable [∀ b, Zero (E₁ b)] [∀ b, Zero (E₂ b)]

omit [TopologicalSpace B] [TopologicalSpace F₁] [TopologicalSpace F₂] in
/-- If a vector of the direct sum is nonzero, then one of its components is nonzero: the nonzero
vectors of `E₁ ⊕ E₂` lie in the union of the preimages of the nonzero vectors of `E₁` and
`E₂`. -/
theorem zeroSectionCompl_prod_subset :
    zeroSectionCompl (F₁ × F₂) (E₁ ×ᵇ E₂) ⊆
      totalSpaceProdFst F₁ E₁ F₂ E₂ ⁻¹' zeroSectionCompl F₁ E₁ ∪
        totalSpaceProdSnd F₁ E₁ F₂ E₂ ⁻¹' zeroSectionCompl F₂ E₂ := by
  intro v hv
  by_contra hc
  simp only [mem_union, mem_preimage, mem_zeroSectionCompl, not_or, not_not] at hc
  exact mem_zeroSectionCompl.1 hv (Prod.ext hc.1 hc.2)

end Prod

section ThomPairCup

variable {C : Type u} [Category.{v} C] [Abelian C] [HasCoproducts.{w} C] [MonoidalCategory C]
  [MonoidalPreadditive C] {R S T M N L : C} (k : Type*) [CommRing k] [Linear k C]
  [MonoidalLinear k C]

variable {B : Type w} [TopologicalSpace B]
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]

variable (F₁ E₁ F₂ E₂) in
/-- **The product of classes of two Thom pairs.** For real vector bundles `E₁` and `E₂` over a
common base, this is the pairing
`Hᵖ(E₁, E₁₀; R, M) × H^q(E₂, E₂₀; S, N) ⟶ Hⁿ(E₁ ⊕ E₂, (E₁ ⊕ E₂)₀; T, L)`, `p + q = n`, sending
`(a, b)` to the relative cup product `p₁^* a ⌣ p₂^* b` of the pull-backs along the projections
`p₁` and `p₂` of the direct sum, restricted to the Thom pair of the direct sum
(`TopCat.singularRelativeCupPullback`). -/
def thomPairCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    (thomPair F₁ E₁).singularCohomology R k M p →ₗ[k]
      (thomPair F₂ E₂).singularCohomology S k N q →ₗ[k]
        (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomology T k L n :=
  TopCat.singularRelativeCupPullback k u μ (totalSpaceProdFst F₁ E₁ F₂ E₂)
    (totalSpaceProdSnd F₁ E₁ F₂ E₂) (isOpen_zeroSectionCompl F₁ E₁)
    (isOpen_zeroSectionCompl F₂ E₂) (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h

variable (F₁ E₁ F₂ E₂) in
theorem thomPairCup_def (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n) :
    thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h =
      TopCat.singularRelativeCupPullback k u μ (totalSpaceProdFst F₁ E₁ F₂ E₂)
        (totalSpaceProdSnd F₁ E₁ F₂ E₂) (isOpen_zeroSectionCompl F₁ E₁)
        (isOpen_zeroSectionCompl F₂ E₂) (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h :=
  (rfl)

open AlgebraicTopology in
variable (F₁ E₁ F₂ E₂) in
/-- **Compatibility of `thomPairCup` with change of chain coefficients**: for `g : T' ⟶ T` and
`u : T ⟶ R ⊗ S`, the product of Thom pair classes along `g ≫ u` is the product along `u`
followed by the chain-coefficient change induced by `g`. -/
theorem thomPairCup_precomp {T' : C} (g : T' ⟶ T) (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (p q n : ℕ) (h : p + q = n) (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    thomPairCup k F₁ E₁ F₂ E₂ (g ≫ u) μ p q n h a a' =
      (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomologyChainCoefficientMap k L g n
        (thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h a a') := by
  rw [thomPairCup_def, thomPairCup_def]
  exact TopCat.singularRelativeCupPullback_precomp k g u μ (totalSpaceProdFst F₁ E₁ F₂ E₂)
    (totalSpaceProdSnd F₁ E₁ F₂ E₂) (isOpen_zeroSectionCompl F₁ E₁)
    (isOpen_zeroSectionCompl F₂ E₂) (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h a a'

open AlgebraicTopology in
variable (F₁ E₁ F₂ E₂) in
/-- **Compatibility of `thomPairCup` with factor chain-coefficient changes**: the product of Thom
pair classes along `u ≫ (f ⊗ g)` is the product along `u` of the classes pulled back along the
changes of chain coefficients `f` and `g` of the two factors. -/
theorem thomPairCup_comp_tensorHom {R' S' : C} (u : T ⟶ R' ⊗ S') (f : R' ⟶ R) (g : S' ⟶ S)
    (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    thomPairCup k F₁ E₁ F₂ E₂ (u ≫ (f ⊗ₘ g)) μ p q n h a a' =
      thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h
        ((thomPair F₁ E₁).singularCohomologyChainCoefficientMap k M f p a)
        ((thomPair F₂ E₂).singularCohomologyChainCoefficientMap k N g q a') := by
  rw [thomPairCup_def, thomPairCup_def]
  exact TopCat.singularRelativeCupPullback_comp_tensorHom k u f g μ (totalSpaceProdFst F₁ E₁ F₂ E₂)
    (totalSpaceProdSnd F₁ E₁ F₂ E₂) (isOpen_zeroSectionCompl F₁ E₁)
    (isOpen_zeroSectionCompl F₂ E₂) (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h a a'

/-- **The product of Thom pair classes on a fibre.** Restricted to the fibre pair over `b`, the
product of `a` and `a'` is the product `complSingletonPairCross` of the restrictions of `a` and `a'`
to the fibre pairs over `b`. -/
@[simp]
theorem singularCohomologyMap_fiberThomPairMap_thomPairCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L)
    (p q n : ℕ) (h : p + q = n) (b : B) (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    TopPair.singularCohomologyMap (fiberThomPairMap (F₁ × F₂) (E₁ ×ᵇ E₂) b) n
        (thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h a a') =
      complSingletonPairCross k (0 : E₁ b) (0 : E₂ b) u μ p q n h
        (isOpen_compl_zero_fiber F₁ b) (isOpen_compl_zero_fiber F₂ b)
        (TopPair.singularCohomologyMap (fiberThomPairMap F₁ E₁ b) p a)
        (TopPair.singularCohomologyMap (fiberThomPairMap F₂ E₂ b) q a') := by
  rw [complSingletonPairCross_def, thomPairCup_def,
    fiberThomPairMap_eq_ofSubsetMap (F := F₁ × F₂) (E := E₁ ×ᵇ E₂),
    fiberThomPairMap_eq_ofSubsetMap (F := F₁) (E := E₁),
    fiberThomPairMap_eq_ofSubsetMap (F := F₂) (E := E₂)]
  exact (TopCat.singularRelativeCupPullback_naturality k u μ
    (f₁ := TopCat.ofHom (ContinuousMap.fst : C(E₁ b × E₂ b, E₁ b)))
    (f₂ := TopCat.ofHom (ContinuousMap.snd : C(E₁ b × E₂ b, E₂ b)))
    (f₁' := totalSpaceProdFst F₁ E₁ F₂ E₂)
    (f₂' := totalSpaceProdSnd F₁ E₁ F₂ E₂) _ _ _
    (TopCat.ext fun _ ↦ rfl) (TopCat.ext fun _ ↦ rfl) (isOpen_compl_zero_fiber F₁ b)
    (isOpen_compl_zero_fiber F₂ b) (isOpen_zeroSectionCompl F₁ E₁)
    (isOpen_zeroSectionCompl F₂ E₂) _
    (Set.compl_singleton_prodMk_eq_union (0 : E₁ b) (0 : E₂ b)).subset
    (zeroSectionCompl_prod_subset F₁ E₁ F₂ E₂) p q n h a a').symm

variable (F₁ E₁ F₂ E₂) in
/-- The zero section of `E₁ ⊕ E₂` followed by the projection onto `E₁` is the zero section of
`E₁`. -/
@[simp, reassoc]
theorem zeroSectionHom_comp_totalSpaceProdFst :
    zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) ≫ totalSpaceProdFst F₁ E₁ F₂ E₂ = zeroSectionHom F₁ E₁ :=
  TopCat.ext fun b ↦ by
    -- Neither `ConcreteCategory.comp_apply` nor `TopCat.comp_app` rewrites this composite, so
    -- evaluate it by `change`.
    change totalSpaceProdFst F₁ E₁ F₂ E₂ (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) b) =
      zeroSectionHom F₁ E₁ b
    rw [zeroSectionHom_apply, zeroSectionHom_apply, totalSpaceProdFst_apply]
    simp [zeroSection]

variable (F₁ E₁ F₂ E₂) in
/-- The zero section of `E₁ ⊕ E₂` followed by the projection onto `E₂` is the zero section of
`E₂`. -/
@[simp, reassoc]
theorem zeroSectionHom_comp_totalSpaceProdSnd :
    zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) ≫ totalSpaceProdSnd F₁ E₁ F₂ E₂ = zeroSectionHom F₂ E₂ :=
  TopCat.ext fun b ↦ by
    -- Neither `ConcreteCategory.comp_apply` nor `TopCat.comp_app` rewrites this composite, so
    -- evaluate it by `change`.
    change totalSpaceProdSnd F₁ E₁ F₂ E₂ (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂) b) =
      zeroSectionHom F₂ E₂ b
    rw [zeroSectionHom_apply, zeroSectionHom_apply, totalSpaceProdSnd_apply]
    simp [zeroSection]

variable (F₁ E₁ F₂ E₂) in
/-- **The Euler class of a product of Thom pair classes is the cup product of the Euler classes**:
the Euler class of `thomPairCup a a'` is the cup product of the Euler classes of `a` and `a'`. -/
@[simp]
theorem eulerClass_thomPairCup (u : T ⟶ R ⊗ S) (μ : M ⊗ N ⟶ L) (p q n : ℕ) (h : p + q = n)
    (a : (thomPair F₁ E₁).singularCohomology R k M p)
    (a' : (thomPair F₂ E₂).singularCohomology S k N q) :
    eulerClass T k L (F₁ × F₂) (E₁ ×ᵇ E₂) n (thomPairCup k F₁ E₁ F₂ E₂ u μ p q n h a a') =
      (TopCat.of B).singularCup k u μ p q n h (eulerClass R k M F₁ E₁ p a)
        (eulerClass S k N F₂ E₂ q a') := by
  rw [eulerClass_def, ConcreteCategory.comp_apply, thomPairCup_def,
    TopCat.singularCohomologyπ_singularRelativeCupPullback]
  refine (TopCat.singularCup_naturality _ k u μ p q n h _ _).symm.trans ?_
  rw [eulerClass_def, eulerClass_def]
  -- The zero section of `E₁ ⊕ E₂` followed by the projection onto `Eᵢ` is the zero section of `Eᵢ`.
  refine congrArg₂ (fun x y ↦ (TopCat.of B).singularCup k u μ p q n h x y) ?_ ?_
  · rw [← zeroSectionHom_comp_totalSpaceProdFst F₁ E₁ F₂ E₂]
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := R) (k := k)
      (M := M) (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂)) (totalSpaceProdFst F₁ E₁ F₂ E₂) p) _).symm
  · rw [← zeroSectionHom_comp_totalSpaceProdSnd F₁ E₁ F₂ E₂]
    exact (ConcreteCategory.congr_hom (TopCat.singularCohomologyMap_comp (R := S) (k := k)
      (M := N) (zeroSectionHom (F₁ × F₂) (E₁ ×ᵇ E₂)) (totalSpaceProdSnd F₁ E₁ F₂ E₂) q) _).symm

end ThomPairCup

section IsThomClass

variable {B : Type w} [TopologicalSpace B]
  {F₁ : Type w} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
  {E₁ : B → Type w} [TopologicalSpace (TotalSpace F₁ E₁)] [∀ b, AddCommMonoid (E₁ b)]
  [∀ b, Module ℝ (E₁ b)] [∀ b, TopologicalSpace (E₁ b)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  {F₂ : Type w} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂]
  {E₂ : B → Type w} [TopologicalSpace (TotalSpace F₂ E₂)] [∀ b, AddCommMonoid (E₂ b)]
  [∀ b, Module ℝ (E₂ b)] [∀ b, TopologicalSpace (E₂ b)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  {K : Type w} [CommRing K]

/-- **The product of Thom pair classes preserves and reflects Thom classes** for
`R₁, R₂, M₁, M₂ ≃ₗ[K] K` and isomorphism pairings `u` and `μ`. -/
theorem isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso
    {R₁ R₂ R₃ M₁ M₂ M₃ : ModuleCat.{w} K}
    (eR₁ : R₁ ≃ₗ[K] K) (eR₂ : R₂ ≃ₗ[K] K) (eM₁ : M₁ ≃ₗ[K] K) (eM₂ : M₂ ≃ₗ[K] K)
    {u : R₃ ⟶ R₁ ⊗ R₂} [IsIso u] {μ : M₁ ⊗ M₂ ⟶ M₃} [IsIso μ]
    {h : Module.finrank ℝ F₁ + Module.finrank ℝ F₂ = Module.finrank ℝ (F₁ × F₂)}
    (a₁ : (thomPair F₁ E₁).singularCohomology R₁ K M₁ (Module.finrank ℝ F₁))
    (a₂ : (thomPair F₂ E₂).singularCohomology R₂ K M₂ (Module.finrank ℝ F₂)) :
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂)
        (thomPairCup K F₁ E₁ F₂ E₂ u μ _ _ _ h a₁ a₂) ↔
      IsThomClass F₁ E₁ a₁ ∧ IsThomClass F₂ E₂ a₂ := by
  have hiff : ∀ [FiniteDimensional ℝ F₁] [FiniteDimensional ℝ F₂],
      (∀ b, Submodule.span K {(TopPair.singularCohomologyMap
          (fiberThomPairMap (F₁ × F₂) (E₁ ×ᵇ E₂) b) _
          (thomPairCup K F₁ E₁ F₂ E₂ u μ _ _ _ h a₁ a₂))} = ⊤) ↔
        (∀ b, Submodule.span K {TopPair.singularCohomologyMap (fiberThomPairMap F₁ E₁ b) _ a₁} =
            ⊤) ∧
          (∀ b, Submodule.span K {TopPair.singularCohomologyMap (fiberThomPairMap F₂ E₂ b) _ a₂} =
            ⊤) := by
    intro _ _
    rw [← forall_and]
    refine forall_congr' fun b ↦ ?_
    have := FiberBundle.t1Space F₁ E₁ b; have := FiberBundle.t1Space F₂ E₂ b
    rw [singularCohomologyMap_fiberThomPairMap_thomPairCup]
    exact (
  span_singleton_complSingletonPairCross_eq_top_iff_of_linearEquiv_of_openPartialHomeomorph_of_isIso
      eR₁ eR₂ eM₁ eM₂ (FiberBundle.homeomorphAt F₁ E₁ b).toOpenPartialHomeomorph
      (mem_univ (0 : E₁ b)) (FiberBundle.homeomorphAt F₂ E₂ b).toOpenPartialHomeomorph
      (mem_univ (0 : E₂ b)) h _ _)
  constructor
  · intro hprod
    obtain ⟨hfin, hfib⟩ := isThomClass_iff.1 hprod
    have : FiniteDimensional ℝ (F₁ × F₂) := hfin
    have : FiniteDimensional ℝ F₁ :=
      FiniteDimensional.of_injective (LinearMap.inl ℝ F₁ F₂) LinearMap.inl_injective
    have : FiniteDimensional ℝ F₂ :=
      FiniteDimensional.of_injective (LinearMap.inr ℝ F₁ F₂) LinearMap.inr_injective
    obtain ⟨ha₁, ha₂⟩ := hiff.1 hfib
    exact ⟨isThomClass_iff.2 ⟨inferInstance, ha₁⟩, isThomClass_iff.2 ⟨inferInstance, ha₂⟩⟩
  · rintro ⟨ha₁, ha₂⟩
    obtain ⟨hfin₁, hfib₁⟩ := isThomClass_iff.1 ha₁
    obtain ⟨hfin₂, hfib₂⟩ := isThomClass_iff.1 ha₂
    have : FiniteDimensional ℝ F₁ := hfin₁
    have : FiniteDimensional ℝ F₂ := hfin₂
    exact isThomClass_iff.2 ⟨inferInstance, hiff.2 ⟨hfib₁, hfib₂⟩⟩

/-- **The product of Thom pair classes is a Thom class iff both factors are Thom classes**, for
standard unitor pairings of `ModuleCat K`. -/
@[simp]
theorem isThomClass_thomPairCup_iff
    {h : Module.finrank ℝ F₁ + Module.finrank ℝ F₂ = Module.finrank ℝ (F₁ × F₂)}
    (a₁ : (thomPair F₁ E₁).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₁))
    (a₂ : (thomPair F₂ E₂).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₂)) :
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂)
        (thomPairCup K F₁ E₁ F₂ E₂ (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
          _ _ _ h a₁ a₂) ↔
      IsThomClass F₁ E₁ a₁ ∧ IsThomClass F₂ E₂ a₂ :=
  isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso (.refl K K) (.refl K K)
    (.refl K K) (.refl K K) a₁ a₂

/-- **The product of two Thom classes is a Thom class** for `R₁, R₂, M₁, M₂ ≃ₗ[K] K` and
isomorphisms `u`, `μ`. -/
theorem IsThomClass.thomPairCup_of_linearEquiv_of_isIso
    {R₁ R₂ R₃ M₁ M₂ M₃ : ModuleCat.{w} K}
    (eR₁ : R₁ ≃ₗ[K] K) (eR₂ : R₂ ≃ₗ[K] K) (eM₁ : M₁ ≃ₗ[K] K) (eM₂ : M₂ ≃ₗ[K] K)
    {u : R₃ ⟶ R₁ ⊗ R₂} [IsIso u] {μ : M₁ ⊗ M₂ ⟶ M₃} [IsIso μ]
    {a₁ : (thomPair F₁ E₁).singularCohomology R₁ K M₁ (Module.finrank ℝ F₁)}
    {a₂ : (thomPair F₂ E₂).singularCohomology R₂ K M₂ (Module.finrank ℝ F₂)}
    (ha₁ : IsThomClass F₁ E₁ a₁) (ha₂ : IsThomClass F₂ E₂ a₂) :
    have := (isThomClass_iff.1 ha₁).1
    have := (isThomClass_iff.1 ha₂).1
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂)
      (TauCeti.thomPairCup K F₁ E₁ F₂ E₂ u μ _ _ _ Module.finrank_prod.symm a₁ a₂) :=
  have := (isThomClass_iff.1 ha₁).1
  have := (isThomClass_iff.1 ha₂).1
  (isThomClass_thomPairCup_iff_of_linearEquiv_of_isIso eR₁ eR₂ eM₁ eM₂ a₁ a₂).2 ⟨ha₁, ha₂⟩

/-- **The product of two scalar Thom classes is a Thom class of the direct sum** over any
`CommRing K`, taking coefficients in `ModuleCat.of K K` with the standard left-unitor pairings
`(λ_ (ModuleCat.of K K)).inv` and `(λ_ (ModuleCat.of K K)).hom`. -/
theorem IsThomClass.thomPairCup
    {a₁ : (thomPair F₁ E₁).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₁)}
    {a₂ : (thomPair F₂ E₂).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₂)}
    (ha₁ : IsThomClass F₁ E₁ a₁) (ha₂ : IsThomClass F₂ E₂ a₂) :
    have := (isThomClass_iff.1 ha₁).1
    have := (isThomClass_iff.1 ha₂).1
    IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂)
      (TauCeti.thomPairCup K F₁ E₁ F₂ E₂ (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        _ _ _ Module.finrank_prod.symm a₁ a₂) :=
  have := (isThomClass_iff.1 ha₁).1
  have := (isThomClass_iff.1 ha₂).1
  (isThomClass_thomPairCup_iff a₁ a₂).2 ⟨ha₁, ha₂⟩

/-- **Whitney product formula for unoriented scalar Thom classes** when `Subsingleton Kˣ`: any
given Thom class `u₁₂` of `E₁ ⊕ E₂` agrees with `TauCeti.thomPairCup` of given Thom classes
`u₁`, `u₂` of `E₁`, `E₂` (whose product is a Thom class by `TauCeti.IsThomClass.thomPairCup`),
with coefficients in `ModuleCat.of K K` and standard left-unitor pairings. -/
theorem IsThomClass.eq_thomPairCup_of_subsingleton_units [Subsingleton Kˣ]
    {u₁ : (thomPair F₁ E₁).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₁)}
    {u₂ : (thomPair F₂ E₂).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₂)}
    {u₁₂ : (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ (F₁ × F₂))}
    (hu₁₂ : IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂) u₁₂)
    (hu₁ : IsThomClass F₁ E₁ u₁) (hu₂ : IsThomClass F₂ E₂ u₂) :
    have := (isThomClass_iff.1 hu₁).1
    have := (isThomClass_iff.1 hu₂).1
    u₁₂ = TauCeti.thomPairCup K F₁ E₁ F₂ E₂ (λ_ (ModuleCat.of K K)).inv
      (λ_ (ModuleCat.of K K)).hom _ _ _ Module.finrank_prod.symm u₁ u₂ :=
  have : FiniteDimensional ℝ F₁ := (isThomClass_iff.1 hu₁).1
  have : FiniteDimensional ℝ F₂ := (isThomClass_iff.1 hu₂).1
  (existsUnique_isThomClass_of_subsingleton_units K (F := F₁ × F₂) (E := E₁ ×ᵇ E₂)).unique
    hu₁₂ (hu₁.thomPairCup hu₂)

/-- **Whitney product formula for unoriented scalar Euler classes** when `Subsingleton Kˣ`: the
Euler class of any given Thom class `u₁₂` of `E₁ ⊕ E₂` is the cup product of the Euler classes of
given Thom classes `u₁`, `u₂` of `E₁`, `E₂` (whose product is a Thom class by
`TauCeti.IsThomClass.thomPairCup`), with coefficients in `ModuleCat.of K K` and standard
left-unitor pairings. -/
theorem IsThomClass.eulerClass_eq_singularCup_of_subsingleton_units [Subsingleton Kˣ]
    {u₁ : (thomPair F₁ E₁).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₁)}
    {u₂ : (thomPair F₂ E₂).singularCohomology (ModuleCat.of K K) K (ModuleCat.of K K)
      (Module.finrank ℝ F₂)}
    {u₁₂ : (thomPair (F₁ × F₂) (E₁ ×ᵇ E₂)).singularCohomology (ModuleCat.of K K) K
      (ModuleCat.of K K) (Module.finrank ℝ (F₁ × F₂))}
    (hu₁₂ : IsThomClass (F₁ × F₂) (E₁ ×ᵇ E₂) u₁₂)
    (hu₁ : IsThomClass F₁ E₁ u₁) (hu₂ : IsThomClass F₂ E₂ u₂) :
    have := (isThomClass_iff.1 hu₁).1
    have := (isThomClass_iff.1 hu₂).1
    eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) (F₁ × F₂) (E₁ ×ᵇ E₂) _ u₁₂ =
      (TopCat.of B).singularCup K (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom
        _ _ _ Module.finrank_prod.symm
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F₁ E₁ _ u₁)
        (eulerClass (ModuleCat.of K K) K (ModuleCat.of K K) F₂ E₂ _ u₂) :=
  have := (isThomClass_iff.1 hu₁).1
  have := (isThomClass_iff.1 hu₂).1
  (congrArg _ (hu₁₂.eq_thomPairCup_of_subsingleton_units hu₁ hu₂)).trans <|
    eulerClass_thomPairCup (R := ModuleCat.of K K) (M := ModuleCat.of K K) K F₁ E₁ F₂ E₂
      (λ_ (ModuleCat.of K K)).inv (λ_ (ModuleCat.of K K)).hom _ _ _ Module.finrank_prod.symm u₁ u₂

end IsThomClass

end TauCeti
