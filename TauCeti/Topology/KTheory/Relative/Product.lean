/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Relative.Pullback
public import TauCeti.Topology.KTheory.Ring

import TauCeti.Topology.Category.TopPair.Quotient
import TauCeti.Topology.KTheory.Relative.Connecting
import TauCeti.Topology.KTheory.Relative.Exact
import TauCeti.Topology.KTheory.Relative.Excision

/-!
# Products in relative topological `K⁰`

For closed subspaces `Y` and `Z` of a compact Hausdorff space `X`, and real or complex bundles, this
file constructs the relative product

```text
K(X, Y) × K(X, Z) ──▶ K(X, Y ∪ Z)
```

(`TauCeti.RelativeTopologicalKZero.product`) and the external product

```text
K(X, Y) × K(X', Y') ──▶ K(X × X', Y × X' ∪ X × Y')
```

(`TauCeti.RelativeTopologicalKZero.externalProduct`). Under the difference maps `K(X, Y) → K⁰(X)`
they become the tensor product of bundles. The difference maps are not injective in general, so this
alone does not determine the relative product. Together with naturality for maps of pairs it does
(`TauCeti.RelativeTopologicalKZero.eq_product`), so any other construction of a natural product, for
instance by a block matrix formed from representing bundle morphisms, gives the same classes.

The construction goes through the universal case. Let `(A, a₀)` and `(B, b₀)` be based compact
Hausdorff spaces. Both parts of the wedge `A ∨ B = {a₀} × B ∪ A × {b₀}` are retracts of `A × B`, so
the difference map embeds `K(A × B, A ∨ B)` in `K⁰(A × B)`, with image the classes that vanish on
both parts. The external product of two reduced classes is such a class. In general `K(X, Y)` is the
reduced group of `X / Y` and `K(X, Z)` that of `X / Z`, and the relative product is the pullback of
the product over `(X / Y) × (X / Z)` along the two collapse maps. The algebraic laws of the product
hold in `K⁰`, and for the same reason they hold for relative classes: it is enough to check them
over a product of based spaces.

The product is bilinear, natural, commutative and associative, and the class `1` of
`K(X, ∅) = K⁰(X)` is its unit. The groups `K(X, Y ∪ Z)` and `K(X, Z ∪ Y)` belong to subsets that are
equal but not by definition, so the laws are stated through
`TauCeti.RelativeTopologicalKZero.mapOfSubset`.

## Main definitions

* `TauCeti.RelativeTopologicalKZero.product`: the product `K(X, Y) × K(X, Z) → K(X, Y ∪ Z)`.
* `TauCeti.RelativeTopologicalKZero.externalProduct`: the external product
  `K(X, Y) × K(X', Y') → K(X × X', Y × X' ∪ X × Y')`.

## Main results

* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_wedge_injective`: for based spaces `(A, a₀)`
  and `(B, b₀)`, the difference map `K(A × B, {a₀} × B ∪ A × {b₀}) → K⁰(A × B)` is injective.
* `TauCeti.RelativeTopologicalKZero.toTopologicalKZero_product`,
  `TauCeti.RelativeTopologicalKZero.pullback_product`: compatibility with the product of `K⁰(X)` and
  naturality.
* `TauCeti.RelativeTopologicalKZero.eq_product`: these two properties characterize the product.
* `TauCeti.RelativeTopologicalKZero.product_comm`,
  `TauCeti.RelativeTopologicalKZero.product_assoc`,
  `TauCeti.RelativeTopologicalKZero.one_product`,
  `TauCeti.RelativeTopologicalKZero.product_one`: the algebraic laws.
* `TauCeti.RelativeTopologicalKZero.product_eq_pullback_externalProduct`: the relative product is
  the restriction of the external product to the diagonal.
* `TauCeti.RelativeTopologicalKZero.externalProduct_comm`,
  `TauCeti.RelativeTopologicalKZero.externalProduct_assoc`,
  `TauCeti.RelativeTopologicalKZero.one_externalProduct`,
  `TauCeti.RelativeTopologicalKZero.externalProduct_one`: the laws of the external product.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.6, for the products
  `K(X, A) ⊗ K(Y, B) → K(X × Y, X × B ∪ A × Y)` through reduced groups of smash products.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.2, p. 54 for the reduced
  external product, and pp. 55 and 58 for the relative forms of the product.
-/

public section

open TopPair

namespace TauCeti.RelativeTopologicalKZero

universe u u' u'' w w' v

variable {𝕜 : Type v} [RCLike 𝕜]

/-! ### The product of classes of based spaces -/

section Wedge

variable {A : Type w} [TopologicalSpace A] {B : Type w'} [TopologicalSpace B]

/-- The wedge `A ∨ B = {a₀} × B ∪ A × {b₀}` in `A × B`. -/
private abbrev wedge (a₀ : A) (b₀ : B) : Set (A × B) := Prod.fst ⁻¹' {a₀} ∪ Prod.snd ⁻¹' {b₀}

variable (𝕜) in
/-- The product `fst^* α * snd^* β` in `K⁰(A × B)` of the difference classes of `α` and `β`. -/
private noncomputable def absoluteProduct (Y : Set A) (Z : Set B) :
    RelativeTopologicalKZero 𝕜 A Y →+ RelativeTopologicalKZero 𝕜 B Z →+
      TopologicalKZero 𝕜 (A × B) :=
  (AddMonoidHom.mul.comp ((TopologicalKZero.pullback 𝕜 .fst).comp
    (toTopologicalKZero 𝕜 A Y))).compl₂
      ((TopologicalKZero.pullback 𝕜 .snd).comp (toTopologicalKZero 𝕜 B Z))

private theorem absoluteProduct_apply {Y : Set A} {Z : Set B}
    (α : RelativeTopologicalKZero 𝕜 A Y) (β : RelativeTopologicalKZero 𝕜 B Z) :
    absoluteProduct 𝕜 Y Z α β = TopologicalKZero.pullback 𝕜 .fst (toTopologicalKZero 𝕜 _ _ α) *
      TopologicalKZero.pullback 𝕜 .snd (toTopologicalKZero 𝕜 _ _ β) :=
  (rfl)

variable [CompactSpace A] [T2Space A] [CompactSpace B] [T2Space B]

/-- For based compact Hausdorff spaces `(A, a₀)` and `(B, b₀)`, a class of `A × B` relative to the
wedge `A ∨ B = {a₀} × B ∪ A × {b₀}` is determined by its difference class in `K⁰(A × B)`. -/
theorem toTopologicalKZero_wedge_injective (a₀ : A) (b₀ : B) :
    Function.Injective
      (toTopologicalKZero 𝕜 (A × B) (Prod.fst ⁻¹' {a₀} ∪ Prod.snd ⁻¹' {b₀})) :=
  toTopologicalKZero_union_injective_of_retraction (isClosed_singleton.preimage continuous_fst)
    ⟨fun p ↦ ⟨(p.1, b₀), rfl⟩, by fun_prop⟩ (by ext ⟨p, rfl⟩ <;> simp) (fun _ h ↦ h) <|
      toTopologicalKZero_injective_of_retraction ⟨fun p ↦ ⟨(a₀, p.2), rfl⟩, by fun_prop⟩
        (by ext ⟨p, rfl⟩ <;> simp)

private theorem absoluteProduct_mem_range (a₀ : A) (b₀ : B)
    (α : RelativeTopologicalKZero 𝕜 A {a₀}) (β : RelativeTopologicalKZero 𝕜 B {b₀}) :
    absoluteProduct 𝕜 {a₀} {b₀} α β ∈ (toTopologicalKZero 𝕜 (A × B) (wedge a₀ b₀)).range := by
  rw [absoluteProduct_apply]
  refine exists_toTopologicalKZero_union_eq_of_retraction
    (isClosed_singleton.preimage continuous_fst).isCompact
    (isClosed_singleton.preimage continuous_snd).isCompact ⟨fun p ↦ ⟨(a₀, p.2), rfl⟩, by fun_prop⟩
    (by ext ⟨p, rfl⟩ <;> simp) (fun _ h ↦ h) ?_ ?_ <;> rw [TopologicalKZero.pullback_mul]
  · rw [← toTopologicalKZero_pullback .fst
        (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' {a₀}))),
      topologicalKZeroPullback_subtypeVal_toTopologicalKZero_eq_zero, zero_mul]
  · rw [← toTopologicalKZero_pullback .snd
        (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.snd ⁻¹' {b₀}))),
      topologicalKZeroPullback_subtypeVal_toTopologicalKZero_eq_zero, mul_zero]

variable (𝕜) in
/-- The product `K(A, {a₀}) × K(B, {b₀}) → K(A × B, {a₀} × B ∪ A × {b₀})` of classes of based
spaces: the unique lift of the product of the difference classes. -/
private noncomputable def smashProduct (a₀ : A) (b₀ : B) :
    RelativeTopologicalKZero 𝕜 A {a₀} →+ RelativeTopologicalKZero 𝕜 B {b₀} →+
      RelativeTopologicalKZero 𝕜 (A × B) (wedge a₀ b₀) :=
  let e := AddMonoidHom.ofInjective (toTopologicalKZero_wedge_injective (𝕜 := 𝕜) a₀ b₀)
  .mk' (fun α ↦ e.symm.toAddMonoidHom.comp
      ((absoluteProduct 𝕜 {a₀} {b₀} α).codRestrict _ (absoluteProduct_mem_range a₀ b₀ α)))
    fun α α' ↦ AddMonoidHom.ext fun β ↦ e.injective <| Subtype.ext <| by simp

private theorem toTopologicalKZero_smashProduct (a₀ : A) (b₀ : B)
    (α : RelativeTopologicalKZero 𝕜 A {a₀}) (β : RelativeTopologicalKZero 𝕜 B {b₀}) :
    toTopologicalKZero 𝕜 _ _ (smashProduct 𝕜 a₀ b₀ α β) =
      TopologicalKZero.pullback 𝕜 .fst (toTopologicalKZero 𝕜 _ _ α) *
        TopologicalKZero.pullback 𝕜 .snd (toTopologicalKZero 𝕜 _ _ β) :=
  -- By definition, `smashProduct` is the inverse of the injective difference map, applied to
  -- `absoluteProduct`.
  (AddMonoidHom.apply_ofInjective_symm (toTopologicalKZero_wedge_injective (𝕜 := 𝕜) a₀ b₀)
    ⟨_, absoluteProduct_mem_range a₀ b₀ α β⟩).trans (absoluteProduct_apply α β)

private theorem smashProduct_pullback {A' : Type u} [TopologicalSpace A'] [CompactSpace A']
    [T2Space A'] {B' : Type u'} [TopologicalSpace B'] [CompactSpace B'] [T2Space B'] {a₀ : A}
    {b₀ : B} {a₀' : A'} {b₀' : B'} (f : C(A, A')) (hf : Set.MapsTo f {a₀} {a₀'}) (g : C(B, B'))
    (hg : Set.MapsTo g {b₀} {b₀'}) (α : RelativeTopologicalKZero 𝕜 A' {a₀'})
    (β : RelativeTopologicalKZero 𝕜 B' {b₀'}) :
    smashProduct 𝕜 a₀ b₀ (pullback 𝕜 f hf α) (pullback 𝕜 g hg β) =
      pullback 𝕜 (f.prodMap g) (Set.MapsTo.union_union (fun _ h ↦ hf h) fun _ h ↦ hg h)
        (smashProduct 𝕜 a₀' b₀' α β) := by
  apply toTopologicalKZero_wedge_injective
  simp only [toTopologicalKZero_smashProduct, toTopologicalKZero_pullback,
    TopologicalKZero.pullback_mul, TopologicalKZero.pullback_pullback]
  -- The projections of `A' × B'` after `f × g` are literally `f` and `g` after those of `A × B`.
  rfl

end Wedge

/-! ### The collapse of a pair -/

section Collapse

variable {X : Type u} [TopologicalSpace X]

/-- The quotient `X / Y`, which has a disjoint basepoint if `Y` is empty. -/
private noncomputable abbrev Collapse (Y : Set X) : TopCat.{u} :=
  (ofSubset (X := .of X) Y).ordinaryPairQuotient

/-- The basepoint of `X / Y`. -/
private noncomputable abbrev basepoint (Y : Set X) : Collapse Y :=
  (ofSubset (X := .of X) Y).ordinaryPairQuotientBasepoint

/-- The collapse map `X → X / Y`. -/
private noncomputable abbrev collapse (Y : Set X) : C(X, Collapse Y) :=
  (ofSubset (X := .of X) Y).ordinaryPairQuotientπ.hom

private theorem mapsTo_collapse (Y : Set X) : Set.MapsTo (collapse Y) Y {basepoint Y} :=
  mapsTo_ordinaryPairQuotientπ_ofSubset (X := .of X) Y

private theorem bijOn_collapse (Y : Set X) : Set.BijOn (collapse Y) Yᶜ {basepoint Y}ᶜ :=
  bijOn_ordinaryPairQuotientπ_ofSubset (X := .of X) Y

private theorem exists_comp_collapse_eq {Y : Set X} {A : Type w} [TopologicalSpace A] {a₀ : A}
    (f : C(X, A)) (hf : Set.MapsTo f Y {a₀}) :
    ∃ g : C(Collapse Y, A), g.comp (collapse Y) = f ∧ Set.MapsTo g {basepoint Y} {a₀} :=
  let ⟨g, hg, hg₀⟩ := ((ofSubset (X := .of X)
    Y).existsUnique_continuousMap_comp_ordinaryPairQuotientπ f a₀ fun b ↦ hf b.property).exists
  ⟨g, hg, Set.mapsTo_singleton.2 hg₀⟩

end Collapse

/-! ### The relative product -/

section Product

variable {X : Type u} [TopologicalSpace X] {Y Z W : Set X}

private theorem mapsTo_prodMk_wedge {A : Type w} {B : Type w'} [TopologicalSpace A]
    [TopologicalSpace B] {a₀ : A} {b₀ : B} {f : C(X, A)} (hf : Set.MapsTo f Y {a₀}) {g : C(X, B)}
    (hg : Set.MapsTo g Z {b₀}) : Set.MapsTo (f.prodMk g) (Y ∪ Z) (wedge a₀ b₀) :=
  Set.MapsTo.union_union (fun _ h ↦ hf h) fun _ h ↦ hg h

variable [CompactSpace X] [T2Space X]

variable (𝕜) in
/-- **The relative product** `K(X, Y) × K(X, Z) → K(X, Y ∪ Z)`, for closed subspaces `Y` and `Z` of
a compact Hausdorff space `X`. It is the only natural product that the difference maps to `K⁰(X)`
turn into the tensor product of bundles (`TauCeti.RelativeTopologicalKZero.eq_product`). -/
noncomputable def product (hY : IsClosed Y) (hZ : IsClosed Z) :
    RelativeTopologicalKZero 𝕜 X Y →+ RelativeTopologicalKZero 𝕜 X Z →+
      RelativeTopologicalKZero 𝕜 X (Y ∪ Z) :=
  have := hY.t2Space_ordinaryPairQuotient
  have := hZ.t2Space_ordinaryPairQuotient
  let e := excisionAddEquiv 𝕜 (collapse Y) (mapsTo_collapse Y) isClosed_singleton (bijOn_collapse Y)
  let e' := excisionAddEquiv 𝕜 (collapse Z) (mapsTo_collapse Z) isClosed_singleton
    (bijOn_collapse Z)
  (((smashProduct 𝕜 (basepoint Y) (basepoint Z)).comp e.symm.toAddMonoidHom).compl₂
    e'.symm.toAddMonoidHom).compr₂ (pullback 𝕜 ((collapse Y).prodMk (collapse Z))
      (mapsTo_prodMk_wedge (mapsTo_collapse Y) (mapsTo_collapse Z)))

/-- The product of classes pulled back from based spaces `A` and `B` is pulled back from
`A × B`. -/
private theorem product_pullback_pullback (hY : IsClosed Y) (hZ : IsClosed Z) {A : Type w}
    [TopologicalSpace A] [CompactSpace A] [T2Space A] {B : Type w'} [TopologicalSpace B]
    [CompactSpace B] [T2Space B] {a₀ : A} {b₀ : B} (f : C(X, A)) (hf : Set.MapsTo f Y {a₀})
    (g : C(X, B)) (hg : Set.MapsTo g Z {b₀}) (α : RelativeTopologicalKZero 𝕜 A {a₀})
    (β : RelativeTopologicalKZero 𝕜 B {b₀}) :
    product 𝕜 hY hZ (pullback 𝕜 f hf α) (pullback 𝕜 g hg β) =
      pullback 𝕜 (f.prodMk g) (mapsTo_prodMk_wedge hf hg) (smashProduct 𝕜 a₀ b₀ α β) := by
  have := hY.t2Space_ordinaryPairQuotient
  have := hZ.t2Space_ordinaryPairQuotient
  obtain ⟨f, rfl, hf'⟩ := exists_comp_collapse_eq f hf
  obtain ⟨g, rfl, hg'⟩ := exists_comp_collapse_eq g hg
  rw [← pullback_pullback f hf' _ (mapsTo_collapse Y), ← pullback_pullback g hg' _
    (mapsTo_collapse Z)]
  simp only [product, AddMonoidHom.compr₂_apply, AddMonoidHom.compl₂_apply, AddMonoidHom.comp_apply,
    AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, excisionAddEquiv_symm_pullback]
  rw [smashProduct_pullback, pullback_pullback]
  -- `f × g` after the pair of collapse maps is literally the pair of the composites.
  rfl

/-- The difference map turns the relative product into the product of `K⁰(X)`. -/
@[simp]
theorem toTopologicalKZero_product (hY : IsClosed Y) (hZ : IsClosed Z)
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X Z) :
    toTopologicalKZero 𝕜 X (Y ∪ Z) (product 𝕜 hY hZ a b) =
      toTopologicalKZero 𝕜 X Y a * toTopologicalKZero 𝕜 X Z b := by
  obtain ⟨A, _, _, _, a₀, f, hf, α, rfl⟩ := exists_pullback_singleton_eq hY a
  obtain ⟨B, _, _, _, b₀, g, hg, β, rfl⟩ := exists_pullback_singleton_eq hZ b
  rw [product_pullback_pullback, toTopologicalKZero_pullback, toTopologicalKZero_smashProduct,
    TopologicalKZero.pullback_mul, TopologicalKZero.pullback_pullback,
    TopologicalKZero.pullback_pullback, toTopologicalKZero_pullback, toTopologicalKZero_pullback]
  -- The projections of `A × B` after `(f, g)` are literally `f` and `g`.
  rfl

/-- **Naturality of the relative product** for maps `f : X → X'` with `f(Y) ⊆ Y'` and
`f(Z) ⊆ Z'`. -/
theorem pullback_product {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X']
    {Y' Z' : Set X'} (hY : IsClosed Y) (hZ : IsClosed Z) (hY' : IsClosed Y') (hZ' : IsClosed Z')
    (f : C(X, X')) (hfY : Set.MapsTo f Y Y') (hfZ : Set.MapsTo f Z Z')
    (a : RelativeTopologicalKZero 𝕜 X' Y') (b : RelativeTopologicalKZero 𝕜 X' Z') :
    pullback 𝕜 f (hfY.union_union hfZ) (product 𝕜 hY' hZ' a b) =
      product 𝕜 hY hZ (pullback 𝕜 f hfY a) (pullback 𝕜 f hfZ b) := by
  obtain ⟨A, _, _, _, a₀, g, hg, α, rfl⟩ := exists_pullback_singleton_eq hY' a
  obtain ⟨B, _, _, _, b₀, h, hh, β, rfl⟩ := exists_pullback_singleton_eq hZ' b
  rw [product_pullback_pullback, pullback_pullback, pullback_pullback, pullback_pullback,
    product_pullback_pullback]
  -- The pair `(g, h)` after `f` is literally the pair of the composites.
  rfl

/-- The relative product is compatible with passing to smaller subsets. -/
theorem mapOfSubset_product {Y' Z' : Set X} (hY : IsClosed Y) (hZ : IsClosed Z)
    (hY' : IsClosed Y') (hZ' : IsClosed Z') (h : Y' ⊆ Y) (h' : Z' ⊆ Z)
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X Z) :
    mapOfSubset 𝕜 (Set.union_subset_union h h') (product 𝕜 hY hZ a b) =
      product 𝕜 hY' hZ' (mapOfSubset 𝕜 h a) (mapOfSubset 𝕜 h' b) := by
  simp only [mapOfSubset_def]
  exact pullback_product hY' hZ' hY hZ (.id X) h h' a b

/-- **The relative product is characterized by naturality and the product of `K⁰`.** An operation
`K(X, Y) × K(X, Z) → K(X, Y ∪ Z)`, defined for closed subspaces of compact Hausdorff spaces, is the
relative product if it is natural for maps of pairs and the difference maps turn it into the product
of `K⁰(X)`. Bilinearity is not assumed. -/
theorem eq_product
    (μ : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y Z : Set X},
      IsClosed Y → IsClosed Z → RelativeTopologicalKZero 𝕜 X Y → RelativeTopologicalKZero 𝕜 X Z →
        RelativeTopologicalKZero 𝕜 X (Y ∪ Z))
    (hμ : ∀ {X X' : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace X']
      [CompactSpace X'] [T2Space X'] {Y Z : Set X} {Y' Z' : Set X'} (hY : IsClosed Y)
      (hZ : IsClosed Z) (hY' : IsClosed Y') (hZ' : IsClosed Z') (f : C(X, X'))
      (hfY : Set.MapsTo f Y Y') (hfZ : Set.MapsTo f Z Z') (a : RelativeTopologicalKZero 𝕜 X' Y')
      (b : RelativeTopologicalKZero 𝕜 X' Z'),
        pullback 𝕜 f (hfY.union_union hfZ) (μ hY' hZ' a b) =
          μ hY hZ (pullback 𝕜 f hfY a) (pullback 𝕜 f hfZ b))
    (hμ' : ∀ {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y Z : Set X}
      (hY : IsClosed Y) (hZ : IsClosed Z) (a : RelativeTopologicalKZero 𝕜 X Y)
      (b : RelativeTopologicalKZero 𝕜 X Z), toTopologicalKZero 𝕜 X (Y ∪ Z) (μ hY hZ a b) =
        toTopologicalKZero 𝕜 X Y a * toTopologicalKZero 𝕜 X Z b)
    (hY : IsClosed Y) (hZ : IsClosed Z) (a : RelativeTopologicalKZero 𝕜 X Y)
    (b : RelativeTopologicalKZero 𝕜 X Z) : μ hY hZ a b = product 𝕜 hY hZ a b := by
  obtain ⟨A, _, _, _, a₀, f, hf, α, rfl⟩ := exists_pullback_singleton_eq hY a
  obtain ⟨B, _, _, _, b₀, g, hg, β, rfl⟩ := exists_pullback_singleton_eq hZ b
  let α' : RelativeTopologicalKZero 𝕜 (A × B) (Prod.fst ⁻¹' {a₀}) :=
    pullback 𝕜 .fst (Set.mapsTo_preimage _ _) α
  let β' : RelativeTopologicalKZero 𝕜 (A × B) (Prod.snd ⁻¹' {b₀}) :=
    pullback 𝕜 .snd (Set.mapsTo_preimage _ _) β
  have hA : IsClosed (Prod.fst ⁻¹' {a₀} : Set (A × B)) := isClosed_singleton.preimage continuous_fst
  have hB : IsClosed (Prod.snd ⁻¹' {b₀} : Set (A × B)) := isClosed_singleton.preimage continuous_snd
  have hfA : Set.MapsTo (f.prodMk g) Y (Prod.fst ⁻¹' {a₀}) := hf
  have hgB : Set.MapsTo (f.prodMk g) Z (Prod.snd ⁻¹' {b₀}) := hg
  -- The projections of `A × B` after `(f, g)` are literally `f` and `g`.
  have hα : pullback 𝕜 f hf α = pullback 𝕜 (f.prodMk g) hfA α' :=
    (pullback_pullback .fst _ (f.prodMk g) hfA α).symm
  have hβ : pullback 𝕜 g hg β = pullback 𝕜 (f.prodMk g) hgB β' :=
    (pullback_pullback .snd _ (f.prodMk g) hgB β).symm
  -- Both products are pulled back from `A × B`, where difference classes determine classes.
  have h : μ hA hB α' β' = product 𝕜 hA hB α' β' := toTopologicalKZero_wedge_injective a₀ b₀ <|
    (hμ' hA hB α' β').trans (toTopologicalKZero_product hA hB α' β').symm
  rw [hα, hβ, ← hμ hY hZ hA hB, h, pullback_product hY hZ hA hB]

/-- **The relative product is commutative.** -/
theorem product_comm (hY : IsClosed Y) (hZ : IsClosed Z) (a : RelativeTopologicalKZero 𝕜 X Y)
    (b : RelativeTopologicalKZero 𝕜 X Z) :
    mapOfSubset 𝕜 (Set.union_comm Z Y).subset (product 𝕜 hY hZ a b) = product 𝕜 hZ hY b a := by
  refine eq_product (fun hZ hY b a ↦
    mapOfSubset 𝕜 (Set.union_comm _ _).subset (product 𝕜 hY hZ a b)) ?_ ?_ hZ hY b a
  · intro X X' _ _ _ _ _ _ Y Z Y' Z' hY hZ hY' hZ' f hfY hfZ a b
    rw [pullback_mapOfSubset, ← pullback_product hZ hY hZ' hY' f hfZ hfY, mapOfSubset_pullback]
  · intro X _ _ _ Y Z hY hZ a b
    rw [toTopologicalKZero_mapOfSubset, toTopologicalKZero_product, mul_comm]

/-- Over a product of three based spaces, a class relative to the fat wedge (the points with some
coordinate equal to the basepoint) is determined by its difference class. -/
private theorem toTopologicalKZero_fatWedge₃_injective {A : Type u} {B : Type u'} {C : Type u''}
    [TopologicalSpace A] [CompactSpace A] [T2Space A] [TopologicalSpace B] [CompactSpace B]
    [T2Space B] [TopologicalSpace C] [CompactSpace C] [T2Space C] (a₀ : A) (b₀ : B) (c₀ : C) :
    Function.Injective (toTopologicalKZero 𝕜 (A × B × C)
      ((fun p ↦ p.1) ⁻¹' {a₀} ∪ ((fun p ↦ p.2.1) ⁻¹' {b₀} ∪ (fun p ↦ p.2.2) ⁻¹' {c₀}))) := by
  have hA : IsClosed ((fun p : A × B × C ↦ p.1) ⁻¹' {a₀}) :=
    isClosed_singleton.preimage (by fun_prop)
  have hB : IsClosed ((fun p : A × B × C ↦ p.2.1) ⁻¹' {b₀}) :=
    isClosed_singleton.preimage (by fun_prop)
  rw [← Set.union_assoc]
  refine toTopologicalKZero_union_injective_of_retraction (hA.union hB)
    ⟨fun p ↦ ⟨(p.1, p.2.1, c₀), rfl⟩, by fun_prop⟩ (by ext ⟨p, rfl⟩ <;> simp) (fun _ h ↦ h) ?_
  refine toTopologicalKZero_union_injective_of_retraction hA
    ⟨fun p ↦ ⟨(p.1, b₀, p.2.2), rfl⟩, by fun_prop⟩ (by ext ⟨p, rfl⟩ <;> simp) (fun _ h ↦ h) ?_
  exact toTopologicalKZero_injective_of_retraction ⟨fun p ↦ ⟨(a₀, p.2), rfl⟩, by fun_prop⟩
    (by ext ⟨p, rfl⟩ <;> simp)

/-- **The relative product is associative.** -/
theorem product_assoc (hY : IsClosed Y) (hZ : IsClosed Z) (hW : IsClosed W)
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X Z)
    (c : RelativeTopologicalKZero 𝕜 X W) :
    mapOfSubset 𝕜 (Set.union_assoc Y Z W).superset
        (product 𝕜 (hY.union hZ) hW (product 𝕜 hY hZ a b) c) =
      product 𝕜 hY (hZ.union hW) a (product 𝕜 hZ hW b c) := by
  obtain ⟨A, _, _, _, a₀, f, hf, α, rfl⟩ := exists_pullback_singleton_eq hY a
  obtain ⟨B, _, _, _, b₀, g, hg, β, rfl⟩ := exists_pullback_singleton_eq hZ b
  obtain ⟨C, _, _, _, c₀, h, hh, γ, rfl⟩ := exists_pullback_singleton_eq hW c
  let P : C(X, A × B × C) := f.prodMk (g.prodMk h)
  let α' : RelativeTopologicalKZero 𝕜 (A × B × C) ((fun p ↦ p.1) ⁻¹' {a₀}) :=
    pullback 𝕜 .fst (Set.mapsTo_preimage _ _) α
  let β' : RelativeTopologicalKZero 𝕜 (A × B × C) ((fun p ↦ p.2.1) ⁻¹' {b₀}) :=
    pullback 𝕜 (.comp .fst .snd) (Set.mapsTo_preimage _ _) β
  let γ' : RelativeTopologicalKZero 𝕜 (A × B × C) ((fun p ↦ p.2.2) ⁻¹' {c₀}) :=
    pullback 𝕜 (.comp .snd .snd) (Set.mapsTo_preimage _ _) γ
  have hA : IsClosed ((fun p : A × B × C ↦ p.1) ⁻¹' {a₀}) :=
    isClosed_singleton.preimage (by fun_prop)
  have hB : IsClosed ((fun p : A × B × C ↦ p.2.1) ⁻¹' {b₀}) :=
    isClosed_singleton.preimage (by fun_prop)
  have hC : IsClosed ((fun p : A × B × C ↦ p.2.2) ⁻¹' {c₀}) :=
    isClosed_singleton.preimage (by fun_prop)
  have hPA : Set.MapsTo P Y ((fun p ↦ p.1) ⁻¹' {a₀}) := hf
  have hPB : Set.MapsTo P Z ((fun p ↦ p.2.1) ⁻¹' {b₀}) := hg
  have hPC : Set.MapsTo P W ((fun p ↦ p.2.2) ⁻¹' {c₀}) := hh
  -- The three projections of `A × B × C` after `P` are literally `f`, `g` and `h`.
  have hα : pullback 𝕜 f hf α = pullback 𝕜 P hPA α' := (pullback_pullback .fst _ P hPA α).symm
  have hβ : pullback 𝕜 g hg β = pullback 𝕜 P hPB β' :=
    (pullback_pullback (.comp .fst .snd) _ P hPB β).symm
  have hγ : pullback 𝕜 h hh γ = pullback 𝕜 P hPC γ' :=
    (pullback_pullback (.comp .snd .snd) _ P hPC γ).symm
  -- All products are pulled back from `A × B × C`, where difference classes determine classes.
  have key : mapOfSubset 𝕜 (Set.union_assoc _ _ _).superset
      (product 𝕜 (hA.union hB) hC (product 𝕜 hA hB α' β') γ') =
        product 𝕜 hA (hB.union hC) α' (product 𝕜 hB hC β' γ') := by
    apply toTopologicalKZero_fatWedge₃_injective
    simp only [toTopologicalKZero_mapOfSubset, toTopologicalKZero_product, mul_assoc]
  rw [hα, hβ, hγ, ← pullback_product hY hZ hA hB, ← pullback_product hZ hW hB hC,
    ← pullback_product (hY.union hZ) hW (hA.union hB) hC,
    ← pullback_product hY (hZ.union hW) hA (hB.union hC), ← key, mapOfSubset_pullback,
    pullback_mapOfSubset]

/-- The class `1` of `K(X, ∅) = K⁰(X)` is a left unit for the relative product. -/
@[simp]
theorem one_product (hY : IsClosed Y) (a : RelativeTopologicalKZero 𝕜 X Y) :
    mapOfSubset 𝕜 (Set.empty_union Y).superset (product 𝕜 isClosed_empty hY
      ((toTopologicalKZeroEquivOfIsEmpty 𝕜 X ∅).symm 1) a) = a := by
  obtain ⟨A, _, _, _, a₀, f, hf, α, rfl⟩ := exists_pullback_singleton_eq hY a
  have h₁ : (toTopologicalKZeroEquivOfIsEmpty 𝕜 X ∅).symm 1 = pullback 𝕜 f (Set.mapsTo_empty f ∅)
      ((toTopologicalKZeroEquivOfIsEmpty 𝕜 A ∅).symm 1) := by
    simp
  have h : mapOfSubset 𝕜 (Set.empty_union {a₀}).superset (product 𝕜 isClosed_empty
      isClosed_singleton ((toTopologicalKZeroEquivOfIsEmpty 𝕜 A ∅).symm 1) α) = α := by
    refine toTopologicalKZero_injective_of_retraction (.const A ⟨a₀, rfl⟩)
      (by ext ⟨_, rfl⟩; simp) ?_
    rw [toTopologicalKZero_mapOfSubset, toTopologicalKZero_product,
      ← toTopologicalKZeroEquivOfIsEmpty_apply, AddEquiv.apply_symm_apply, one_mul]
  rw [h₁, ← pullback_product isClosed_empty hY isClosed_empty isClosed_singleton,
    mapOfSubset_pullback]
  exact (pullback_mapOfSubset _ f hf _).symm.trans (congrArg _ h)

/-- The class `1` of `K(X, ∅) = K⁰(X)` is a right unit for the relative product. -/
@[simp]
theorem product_one (hY : IsClosed Y) (a : RelativeTopologicalKZero 𝕜 X Y) :
    mapOfSubset 𝕜 (Set.union_empty Y).superset (product 𝕜 hY isClosed_empty a
      ((toTopologicalKZeroEquivOfIsEmpty 𝕜 X ∅).symm 1)) = a := by
  rw [← product_comm isClosed_empty hY, mapOfSubset_mapOfSubset, one_product]

end Product

/-! ### The external product -/

section ExternalProduct

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y : Set X}
  {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {Y' : Set X'}

variable (𝕜) in
/-- **The external product** `K(X, Y) × K(X', Y') → K(X × X', Y × X' ∪ X × Y')`, for closed
subspaces of compact Hausdorff spaces: the relative product of the pullbacks along the two
projections. -/
noncomputable def externalProduct (hY : IsClosed Y) (hY' : IsClosed Y') :
    RelativeTopologicalKZero 𝕜 X Y →+ RelativeTopologicalKZero 𝕜 X' Y' →+
      RelativeTopologicalKZero 𝕜 (X × X') (Prod.fst ⁻¹' Y ∪ Prod.snd ⁻¹' Y') :=
  -- `Set.mapsTo_preimage` is about the preimage under the coercion of `ContinuousMap.fst`, which
  -- `rw` does not identify with the preimage under `Prod.fst`.
  ((product 𝕜 (hY.preimage continuous_fst) (hY'.preimage continuous_snd)).comp
    (pullback 𝕜 .fst (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' Y))))).compl₂
      (pullback 𝕜 .snd (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.snd ⁻¹' Y'))))

/-- The defining formula of `TauCeti.RelativeTopologicalKZero.externalProduct`. -/
theorem externalProduct_apply (hY : IsClosed Y) (hY' : IsClosed Y')
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X' Y') :
    externalProduct 𝕜 hY hY' a b =
      product 𝕜 (hY.preimage continuous_fst) (hY'.preimage continuous_snd)
        (pullback 𝕜 .fst (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' Y))) a)
        (pullback 𝕜 .snd (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.snd ⁻¹' Y'))) b) :=
  (rfl)

/-- The difference map turns the external product into the external product of `K⁰`. -/
@[simp]
theorem toTopologicalKZero_externalProduct (hY : IsClosed Y) (hY' : IsClosed Y')
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X' Y') :
    toTopologicalKZero 𝕜 (X × X') _ (externalProduct 𝕜 hY hY' a b) =
      TopologicalKZero.pullback 𝕜 .fst (toTopologicalKZero 𝕜 X Y a) *
        TopologicalKZero.pullback 𝕜 .snd (toTopologicalKZero 𝕜 X' Y' b) := by
  rw [externalProduct_apply, toTopologicalKZero_product, toTopologicalKZero_pullback,
    toTopologicalKZero_pullback]

/-- **Naturality of the external product** in both variables. -/
theorem pullback_externalProduct {X₁ : Type w} [TopologicalSpace X₁] [CompactSpace X₁] [T2Space X₁]
    {X₁' : Type w'} [TopologicalSpace X₁'] [CompactSpace X₁'] [T2Space X₁'] {Y₁ : Set X₁}
    {Y₁' : Set X₁'} (hY : IsClosed Y) (hY' : IsClosed Y') (hY₁ : IsClosed Y₁) (hY₁' : IsClosed Y₁')
    (f : C(X₁, X)) (hf : Set.MapsTo f Y₁ Y) (g : C(X₁', X')) (hg : Set.MapsTo g Y₁' Y')
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X' Y') :
    pullback 𝕜 (f.prodMap g) (Set.MapsTo.union_union (fun _ h ↦ hf h) fun _ h ↦ hg h)
        (externalProduct 𝕜 hY hY' a b) =
      externalProduct 𝕜 hY₁ hY₁' (pullback 𝕜 f hf a) (pullback 𝕜 g hg b) := by
  have hf' : Set.MapsTo (f.prodMap g) (Prod.fst ⁻¹' Y₁) (Prod.fst ⁻¹' Y) := fun _ h ↦ hf h
  have hg' : Set.MapsTo (f.prodMap g) (Prod.snd ⁻¹' Y₁') (Prod.snd ⁻¹' Y') := fun _ h ↦ hg h
  rw [externalProduct_apply, externalProduct_apply, pullback_product (hY₁.preimage continuous_fst)
    (hY₁'.preimage continuous_snd) _ _ _ hf' hg']
  simp only [pullback_pullback]
  -- The projections after `f × g` are literally `f` and `g` after the projections.
  rfl

/-- The external product is compatible with passing to smaller subsets. -/
theorem mapOfSubset_externalProduct {Y₁ : Set X} {Y₁' : Set X'} (hY : IsClosed Y)
    (hY' : IsClosed Y') (hY₁ : IsClosed Y₁) (hY₁' : IsClosed Y₁') (h : Y₁ ⊆ Y) (h' : Y₁' ⊆ Y')
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X' Y') :
    mapOfSubset 𝕜 (Set.union_subset_union (Set.preimage_mono h) (Set.preimage_mono h'))
        (externalProduct 𝕜 hY hY' a b) =
      externalProduct 𝕜 hY₁ hY₁' (mapOfSubset 𝕜 h a) (mapOfSubset 𝕜 h' b) := by
  rw [externalProduct_apply, mapOfSubset_product _ _ (hY₁.preimage continuous_fst)
    (hY₁'.preimage continuous_snd) (Set.preimage_mono h) (Set.preimage_mono h'),
    externalProduct_apply]
  simp only [mapOfSubset_pullback, pullback_mapOfSubset]

/-- The relative product is the pullback of the external product along the diagonal. -/
theorem product_eq_pullback_externalProduct {Z : Set X} (hY : IsClosed Y) (hZ : IsClosed Z)
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X Z) :
    product 𝕜 hY hZ a b =
      pullback 𝕜 (.prodMk (.id X) (.id X)) (fun _ h ↦ h) (externalProduct 𝕜 hY hZ a b) := by
  let Δ : C(X, X × X) := .prodMk (.id X) (.id X)
  have hΔY : Set.MapsTo Δ Y (Prod.fst ⁻¹' Y) := Set.mapsTo_id Y
  have hΔZ : Set.MapsTo Δ Z (Prod.snd ⁻¹' Z) := Set.mapsTo_id Z
  -- The projections after the diagonal are literally the identity.
  have ha : pullback 𝕜 Δ hΔY (pullback 𝕜 .fst
      (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' Y))) a) = a :=
    (pullback_pullback .fst _ Δ hΔY a).trans (DFunLike.congr_fun (pullback_id 𝕜 X Y) a)
  have hb : pullback 𝕜 Δ hΔZ (pullback 𝕜 .snd
      (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.snd ⁻¹' Z))) b) = b :=
    (pullback_pullback .snd _ Δ hΔZ b).trans (DFunLike.congr_fun (pullback_id 𝕜 X Z) b)
  rw [externalProduct_apply]
  refine .trans ?_ (pullback_product hY hZ (hY.preimage continuous_fst) (hZ.preimage continuous_snd)
    Δ hΔY hΔZ _ _).symm
  rw [ha, hb]

/-- **The external product is commutative**, up to exchanging the factors of the product space. -/
theorem externalProduct_comm (hY : IsClosed Y) (hY' : IsClosed Y')
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X' Y') :
    pullback 𝕜 .prodSwap (fun _ ↦ Or.symm) (externalProduct 𝕜 hY' hY b a) =
      externalProduct 𝕜 hY hY' a b := by
  have h : Set.MapsTo (.prodSwap : C(X × X', X' × X)) (Prod.snd ⁻¹' Y') (Prod.fst ⁻¹' Y') :=
    fun _ h ↦ h
  have h' : Set.MapsTo (.prodSwap : C(X × X', X' × X)) (Prod.fst ⁻¹' Y) (Prod.snd ⁻¹' Y) :=
    fun _ h ↦ h
  have hY₁ : IsClosed (Prod.fst ⁻¹' Y : Set (X × X')) := hY.preimage continuous_fst
  have hY₁' : IsClosed (Prod.snd ⁻¹' Y' : Set (X × X')) := hY'.preimage continuous_snd
  rw [externalProduct_apply hY hY', ← product_comm hY₁' hY₁]
  have key := pullback_product hY₁' hY₁ (hY'.preimage continuous_fst) (hY.preimage continuous_snd)
    .prodSwap h h'
    (pullback 𝕜 .fst (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' Y'))) b)
    (pullback 𝕜 .snd (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.snd ⁻¹' Y))) a)
  rw [pullback_pullback, pullback_pullback] at key
  -- In `key`, a projection after the exchange of the factors is literally the other projection.
  refine .trans ?_ (congrArg (mapOfSubset 𝕜 (Set.union_comm _ _).subset) key)
  rw [mapOfSubset_pullback, externalProduct_apply]

-- The unit laws of the external product are not simp lemmas: `Set.preimage_empty` rewrites the
-- subspace in the type of their left-hand sides.
/-- The external product with the class `1` of `K(X, ∅) = K⁰(X)` on the left is the pullback along
the projection `X × X' → X'`. -/
theorem one_externalProduct (hY' : IsClosed Y') (b : RelativeTopologicalKZero 𝕜 X' Y') :
    externalProduct 𝕜 isClosed_empty hY' ((toTopologicalKZeroEquivOfIsEmpty 𝕜 X ∅).symm 1) b =
      pullback 𝕜 .snd (fun _ h ↦ Or.resolve_left h id) b := by
  have h := one_product (hY'.preimage continuous_snd) (pullback 𝕜 (.snd : C(X × X', X'))
    (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.snd ⁻¹' Y'))) b)
  have h₁ : pullback 𝕜 (.fst : C(X × X', X)) (Set.mapsTo_empty _ ∅)
      ((toTopologicalKZeroEquivOfIsEmpty 𝕜 X ∅).symm 1) =
        (toTopologicalKZeroEquivOfIsEmpty 𝕜 (X × X') ∅).symm 1 := by
    simp
  rw [← h₁] at h
  have h₂ := congrArg (mapOfSubset 𝕜 (Set.empty_union (Prod.snd ⁻¹' Y')).subset) h
  rw [mapOfSubset_mapOfSubset, mapOfSubset_rfl, AddMonoidHom.id_apply, mapOfSubset_pullback] at h₂
  -- The preimage of `∅` under the first projection is literally `∅`.
  exact (externalProduct_apply _ _ _ _).trans h₂

/-- The external product with the class `1` of `K(X', ∅) = K⁰(X')` on the right is the pullback
along the projection `X × X' → X`. -/
theorem externalProduct_one (hY : IsClosed Y) (a : RelativeTopologicalKZero 𝕜 X Y) :
    externalProduct 𝕜 hY isClosed_empty a ((toTopologicalKZeroEquivOfIsEmpty 𝕜 X' ∅).symm 1) =
      pullback 𝕜 .fst (fun _ h ↦ Or.resolve_right h id) a := by
  rw [← externalProduct_comm, one_externalProduct]
  -- The second projection after the exchange of the factors is literally the first projection.
  exact pullback_pullback .snd _ .prodSwap _ a

end ExternalProduct

section Assoc

variable {X : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] {Y : Set X}
  {X' : Type u'} [TopologicalSpace X'] [CompactSpace X'] [T2Space X'] {Y' : Set X'}
  {X'' : Type u''} [TopologicalSpace X''] [CompactSpace X''] [T2Space X''] {Y'' : Set X''}

/-- **The external product is associative**, up to the homeomorphism
`(X × X') × X'' ≃ X × (X' × X'')`. -/
theorem externalProduct_assoc (hY : IsClosed Y) (hY' : IsClosed Y') (hY'' : IsClosed Y'')
    (a : RelativeTopologicalKZero 𝕜 X Y) (b : RelativeTopologicalKZero 𝕜 X' Y')
    (c : RelativeTopologicalKZero 𝕜 X'' Y'') :
    pullback 𝕜 (Homeomorph.prodAssoc X X' X'').toContinuousMap (fun _ ↦ or_assoc.1)
        (externalProduct 𝕜 hY ((hY'.preimage continuous_fst).union (hY''.preimage continuous_snd))
          a (externalProduct 𝕜 hY' hY'' b c)) =
      externalProduct 𝕜 ((hY.preimage continuous_fst).union (hY'.preimage continuous_snd)) hY''
        (externalProduct 𝕜 hY hY' a b) c := by
  let Q : C((X × X') × X'', X × X' × X'') := (Homeomorph.prodAssoc X X' X'').toContinuousMap
  let S : Set ((X × X') × X'') := Prod.fst ⁻¹' (Prod.fst ⁻¹' Y)
  let S' : Set ((X × X') × X'') := Prod.fst ⁻¹' (Prod.snd ⁻¹' Y')
  let S'' : Set ((X × X') × X'') := Prod.snd ⁻¹' Y''
  have hS : IsClosed S := (hY.preimage continuous_fst).preimage continuous_fst
  have hS' : IsClosed S' := (hY'.preimage continuous_snd).preimage continuous_fst
  have hS'' : IsClosed S'' := hY''.preimage continuous_snd
  let a' : RelativeTopologicalKZero 𝕜 _ S := pullback 𝕜 (.comp .fst .fst) (fun _ h ↦ h) a
  let b' : RelativeTopologicalKZero 𝕜 _ S' := pullback 𝕜 (.comp .snd .fst) (fun _ h ↦ h) b
  let c' : RelativeTopologicalKZero 𝕜 _ S'' := pullback 𝕜 .snd (fun _ h ↦ h) c
  have h₁ : externalProduct 𝕜 ((hY.preimage continuous_fst).union (hY'.preimage continuous_snd))
      hY'' (externalProduct 𝕜 hY hY' a b) c =
        product 𝕜 (hS.union hS') hS'' (product 𝕜 hS hS' a' b') c' := by
    rw [externalProduct_apply, externalProduct_apply]
    refine congrArg (fun z ↦ product 𝕜 (hS.union hS') hS'' z c') <|
      (pullback_product hS hS' _ _ .fst
        (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' _)))
        (Set.mapsTo_iff_subset_preimage.2 (subset_refl (Prod.fst ⁻¹' _))) _ _).trans ?_
    rw [pullback_pullback, pullback_pullback]
  have h₂ : pullback 𝕜 Q (fun _ h ↦ h) (externalProduct 𝕜 hY
      ((hY'.preimage continuous_fst).union (hY''.preimage continuous_snd)) a
        (externalProduct 𝕜 hY' hY'' b c)) =
        product 𝕜 hS (hS'.union hS'') a' (product 𝕜 hS' hS'' b' c') := by
    have hQ' : Set.MapsTo (ContinuousMap.snd.comp Q) S' (Prod.fst ⁻¹' Y') := fun _ h ↦ h
    have hQ'' : Set.MapsTo (ContinuousMap.snd.comp Q) S'' (Prod.snd ⁻¹' Y'') := fun _ h ↦ h
    rw [externalProduct_apply, externalProduct_apply]
    -- The three projections of `X × X' × X''` after `Q` are literally those of `(X × X') × X''`.
    refine (pullback_product hS (hS'.union hS'') _ _ Q (fun _ h ↦ h) (fun _ h ↦ h) _ _).trans <|
      congrArg₂ (fun z w ↦ product 𝕜 hS (hS'.union hS'') z w) (pullback_pullback .fst _ Q _ a) <|
        (pullback_pullback .snd _ Q _ _).trans <|
          (pullback_product hS' hS'' _ _ (ContinuousMap.snd.comp Q) hQ' hQ'' _ _).trans <|
            congrArg₂ (fun z w ↦ product 𝕜 hS' hS'' z w) (pullback_pullback .fst _ _ hQ' b)
              (pullback_pullback .snd _ _ hQ'' c)
  have h₃ : mapOfSubset 𝕜 (Set.union_assoc S S' S'').subset
      (product 𝕜 hS (hS'.union hS'') a' (product 𝕜 hS' hS'' b' c')) =
        product 𝕜 (hS.union hS') hS'' (product 𝕜 hS hS' a' b') c' := by
    rw [← product_assoc hS hS' hS'', mapOfSubset_mapOfSubset, mapOfSubset_rfl,
      AddMonoidHom.id_apply]
  exact (mapOfSubset_pullback (Set.union_assoc S S' S'').subset Q _ _).symm.trans <|
    (congrArg _ h₂).trans <| h₃.trans h₁.symm

end Assoc

end TauCeti.RelativeTopologicalKZero
