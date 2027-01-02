/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Constructions
public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.Group.Units.Equiv

/-!
# Topological isomorphisms between type tags

The multiplicative type tag of a product of additive topological groups is topologically
isomorphic to the product of the multiplicative type tags, both for binary products and for
dependent products, and when `T` has a unique element, `Multiplicative (M × T)` is topologically
isomorphic to `Multiplicative M`. These are `MulEquiv.prodMultiplicative`,
`MulEquiv.piMultiplicative` and `Equiv.prodUnique` between the multiplicative type tags,
upgraded to `ContinuousMulEquiv`s: the first two transport properties of topological groups, such
as being pro-`p` or amenable, between the two shapes of a product, and the last collapses a
product decomposition of a topological group whose second factor turns out to be trivial. The
product of two topological isomorphisms is `MulEquiv.prodCongr` upgraded to a `ContinuousMulEquiv`,
which needs only `Mul` on the factors. The product `M × N` with a one-point topological magma `M`
is topologically isomorphic to `N` through the second projection, which is `Homeomorph.uniqueProd`
upgraded to a `ContinuousMulEquiv`; it applies, for instance, when the first factor is the vector
group of a zero real vector space.
Likewise,
`ContinuousMulEquiv.multiplicativeAdditive` upgrades the round-trip equivalence
`MulEquiv.multiplicativeAdditive` (`Multiplicative (Additive M) ≃ₜ* M`), and the universe lift
`ULift M` of a topological monoid is topologically isomorphic to `M`, which is `MulEquiv.ulift`
upgraded to a `ContinuousMulEquiv`; it lets a universal property whose target must live in a fixed
universe be applied to a group in a smaller one.
Postcomposition with a topological isomorphism `N ≃ₜ* N'` identifies the continuous homomorphisms
into `N` with those into `N'`, as `MulEquiv.monoidHomCongrRightEquiv` does without topologies.
Inversion on a commutative group with continuous inversion is a topological isomorphism, which is
`MulEquiv.inv` upgraded to a `ContinuousMulEquiv`.
A continuous bijective homomorphism from a compact space to a Hausdorff space is a topological
isomorphism, since its inverse is automatically continuous.
As monoid homomorphisms, the identity topological isomorphism is the identity and a topological
isomorphism composed with its inverse is the identity, as `MulEquiv.toMonoidHom_refl` and
`MulEquiv.toMonoidHom_comp_toMonoidHom_symm` say without topologies. As multiplicative
equivalences, taking the inverse commutes with forgetting the topologies
(`ContinuousMulEquiv.symm_toMulEquiv`). The inverse of the identity is the identity
(`ContinuousMulEquiv.refl_symm`).

## Main definitions

* `TauCeti.ContinuousMulEquiv.prodMultiplicative`: the topological isomorphism
  `Multiplicative (M × N) ≃ₜ* Multiplicative M × Multiplicative N`, with its evaluation lemmas
  `prodMultiplicative_apply` and `prodMultiplicative_symm_apply`.
* `TauCeti.ContinuousMulEquiv.piMultiplicative`: the topological isomorphism
  `Multiplicative (∀ i, K i) ≃ₜ* ∀ i, Multiplicative (K i)`, with its evaluation lemmas
  `piMultiplicative_apply` and `piMultiplicative_symm_apply`.
* `TauCeti.ContinuousMulEquiv.multiplicativeProdUnique`: the topological isomorphism
  `Multiplicative (M × T) ≃ₜ* Multiplicative M` for `[Unique T]`, with its evaluation lemmas
  `multiplicativeProdUnique_apply` and `multiplicativeProdUnique_symm_apply`.
* `ContinuousMulEquiv.prodCongr`: the product `M × N ≃ₜ* M' × N'` of topological isomorphisms
  `M ≃ₜ* M'` and `N ≃ₜ* N'` (with additive version `ContinuousAddEquiv.prodCongr`), with its
  evaluation lemmas `prodCongr_apply` and `prodCongr_symm`.
* `ContinuousMulEquiv.uniqueProd`: the second projection `M × N ≃ₜ* N` for a one-point `M` (with
  additive version `ContinuousAddEquiv.uniqueProd`), with its evaluation lemmas `coe_uniqueProd`
  and `uniqueProd_symm_apply`.
* `ContinuousMulEquiv.piUnique`: evaluation `(∀ i, M i) ≃ₜ* M default` for an index type with a
  unique element (with additive version `ContinuousAddEquiv.piUnique`), with its evaluation lemmas
  `piUnique_apply` and `piUnique_symm_apply`.
* `ContinuousAddEquiv.toMultiplicative`: a topological isomorphism `M ≃ₜ+ N` of additive groups
  as a topological isomorphism `Multiplicative M ≃ₜ* Multiplicative N`, with its evaluation
  lemmas `toMultiplicative_apply` and `toMultiplicative_symm_apply`.
* `ContinuousMulEquiv.toAdditive`: a topological multiplicative isomorphism as a topological
  additive isomorphism between the additive type tags.
* `TauCeti.ContinuousMulEquiv.multiplicativeAdditive`: the round-trip topological isomorphism
  `Multiplicative (Additive M) ≃ₜ* M`, with its evaluation lemmas `multiplicativeAdditive_apply`
  and `multiplicativeAdditive_symm_apply`.
* `TauCeti.ContinuousMulEquiv.ulift`: the topological isomorphism `ULift M ≃ₜ* M`, with its
  evaluation lemmas `ulift_apply` and `ulift_symm_apply`.
* `ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv`: the equivalence
  `(M →ₜ* N) ≃ (M →ₜ* N')` given by postcomposition with `N ≃ₜ* N'` (with additive version
  `ContinuousAddEquiv.continuousAddMonoidHomCongrRightEquiv`), with its evaluation lemma
  `continuousMonoidHomCongrRightEquiv_apply_apply`.
* `ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv`: the equivalence
  `(M →ₜ* N) ≃ (M' →ₜ* N)` given by precomposition with the inverse of `M ≃ₜ* M'` (with additive
  version `ContinuousAddEquiv.continuousAddMonoidHomCongrLeftEquiv`), with its evaluation lemma
  `continuousMonoidHomCongrLeftEquiv_apply_apply`.
* `ContinuousMulEquiv.inv`: inversion `G ≃ₜ* G` on a commutative topological group (with
  additive version `ContinuousAddEquiv.neg`), with its evaluation lemmas `inv_apply` and
  `symm_inv`.
* `ContinuousMulEquiv.ofBijectiveOfCompact`: a continuous bijective homomorphism from a compact
  space to a Hausdorff space, as a topological isomorphism (with additive version
  `ContinuousAddEquiv.ofBijectiveOfCompact`), with its coercion lemma `coe_ofBijectiveOfCompact`.
-/

public section

namespace TauCeti

open Additive Multiplicative

section Prod

variable (M N : Type*) [Add M] [Add N] [TopologicalSpace M] [TopologicalSpace N]

/-- The multiplicative type tag of a product is the product of the multiplicative type tags, as a
topological isomorphism. This is `MulEquiv.prodMultiplicative` as a `ContinuousMulEquiv`. -/
def ContinuousMulEquiv.prodMultiplicative :
    Multiplicative (M × N) ≃ₜ* Multiplicative M × Multiplicative N where
  toMulEquiv := MulEquiv.prodMultiplicative M N
  continuous_toFun :=
    (continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)).prodMk
      (continuous_ofAdd.comp (continuous_snd.comp continuous_toAdd))
  continuous_invFun :=
    continuous_ofAdd.comp
      ((continuous_toAdd.comp continuous_fst).prodMk (continuous_toAdd.comp continuous_snd))

@[simp]
theorem ContinuousMulEquiv.prodMultiplicative_apply (x : Multiplicative (M × N)) :
    ContinuousMulEquiv.prodMultiplicative M N x = (ofAdd x.toAdd.1, ofAdd x.toAdd.2) :=
  (rfl)

@[simp]
theorem ContinuousMulEquiv.prodMultiplicative_symm_apply (x : Multiplicative M × Multiplicative N) :
    (ContinuousMulEquiv.prodMultiplicative M N).symm x = ofAdd (x.1.toAdd, x.2.toAdd) :=
  (rfl)

end Prod

section Pi

variable {ι : Type*} (K : ι → Type*) [∀ i, Add (K i)] [∀ i, TopologicalSpace (K i)]

/-- The multiplicative type tag of a dependent product is the product of the multiplicative type
tags, as a topological isomorphism. This is `MulEquiv.piMultiplicative` as a
`ContinuousMulEquiv`. -/
def ContinuousMulEquiv.piMultiplicative :
    Multiplicative (∀ i, K i) ≃ₜ* ∀ i, Multiplicative (K i) where
  toMulEquiv := MulEquiv.piMultiplicative K
  continuous_toFun :=
    continuous_pi fun i ↦ continuous_ofAdd.comp ((continuous_apply i).comp continuous_toAdd)
  continuous_invFun :=
    continuous_ofAdd.comp (continuous_pi fun i ↦ continuous_toAdd.comp (continuous_apply i))

@[simp]
theorem ContinuousMulEquiv.piMultiplicative_apply (x : Multiplicative (∀ i, K i)) (i : ι) :
    ContinuousMulEquiv.piMultiplicative K x i = ofAdd (x.toAdd i) :=
  (rfl)

@[simp]
theorem ContinuousMulEquiv.piMultiplicative_symm_apply (x : ∀ i, Multiplicative (K i)) :
    (ContinuousMulEquiv.piMultiplicative K).symm x = ofAdd fun i ↦ (x i).toAdd :=
  (rfl)

end Pi

section Unique

variable (M T : Type*) [Add M] [Add T] [TopologicalSpace M] [TopologicalSpace T] [Unique T]

/-- Dropping a trivial factor: when `T` has a unique element, `Multiplicative (M × T)` is
topologically isomorphic to `Multiplicative M`. This is `Equiv.prodUnique` between the
multiplicative type tags, as a `ContinuousMulEquiv`; unlike `AddEquiv.prodUnique` it needs no
zero on `M` or `T`. -/
def ContinuousMulEquiv.multiplicativeProdUnique : Multiplicative (M × T) ≃ₜ* Multiplicative M where
  toEquiv := toAdd.trans ((Equiv.prodUnique M T).trans ofAdd)
  map_mul' _ _ := rfl
  continuous_toFun := continuous_ofAdd.comp (continuous_fst.comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp (continuous_toAdd.prodMk continuous_const)

variable {M T}

@[simp]
theorem ContinuousMulEquiv.multiplicativeProdUnique_apply (x : Multiplicative (M × T)) :
    ContinuousMulEquiv.multiplicativeProdUnique M T x = ofAdd x.toAdd.1 :=
  (rfl)

@[simp]
theorem ContinuousMulEquiv.multiplicativeProdUnique_symm_apply (v : Multiplicative M) :
    (ContinuousMulEquiv.multiplicativeProdUnique M T).symm v = ofAdd (v.toAdd, default) :=
  (rfl)

end Unique

section ProdCongr

variable {M M' N N' : Type*} [Mul M] [Mul M'] [Mul N] [Mul N'] [TopologicalSpace M]
  [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']

/-- The product of two topological isomorphisms, as a topological isomorphism of the products.
This is `MulEquiv.prodCongr` as a `ContinuousMulEquiv`, needing only `Mul` on the factors. -/
@[to_additive /-- The product of two topological isomorphisms of additive structures, as a
topological isomorphism of the products. This is `AddEquiv.prodCongr` as a `ContinuousAddEquiv`,
needing only `Add` on the factors. -/]
def _root_.ContinuousMulEquiv.prodCongr (e : M ≃ₜ* M') (e' : N ≃ₜ* N') : M × N ≃ₜ* M' × N' where
  toEquiv := e.toEquiv.prodCongr e'.toEquiv
  map_mul' _ _ := Prod.ext (map_mul e _ _) (map_mul e' _ _)
  continuous_toFun := e.continuous.prodMap e'.continuous
  continuous_invFun := e.symm.continuous.prodMap e'.symm.continuous

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.prodCongr_apply (e : M ≃ₜ* M') (e' : N ≃ₜ* N') (x : M × N) :
    e.prodCongr e' x = (e x.1, e' x.2) :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.prodCongr_symm (e : M ≃ₜ* M') (e' : N ≃ₜ* N') :
    (e.prodCongr e').symm = e.symm.prodCongr e'.symm :=
  (rfl)

end ProdCongr

section UniqueProd

variable (M N : Type*) [Mul M] [Mul N] [TopologicalSpace M] [TopologicalSpace N] [Unique M]

/-- The second projection `M × N ≃ₜ* N` from the product with a one-point topological magma `M`.
This is `Homeomorph.uniqueProd` as a continuous multiplicative isomorphism. -/
@[to_additive /-- The second projection `M × N ≃ₜ+ N` from the product with a one-point
topological additive magma `M`. This is `Homeomorph.uniqueProd` as a continuous additive
isomorphism. -/]
def _root_.ContinuousMulEquiv.uniqueProd : M × N ≃ₜ* N :=
  ContinuousMulEquiv.mk' (Homeomorph.uniqueProd M N) fun _ _ ↦ rfl

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.coe_uniqueProd :
    ⇑(ContinuousMulEquiv.uniqueProd M N) = Prod.snd :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.uniqueProd_symm_apply (y : N) :
    (ContinuousMulEquiv.uniqueProd M N).symm y = (default, y) :=
  (rfl)

end UniqueProd

section PiUnique

variable {ι : Type*} [Unique ι] (M : ι → Type*) [∀ i, Mul (M i)] [∀ i, TopologicalSpace (M i)]

/-- A product over an index type with a unique element is topologically isomorphic to its only
factor, by evaluation. This is `MulEquiv.piUnique` as a `ContinuousMulEquiv`. -/
@[to_additive /-- A product over an index type with a unique element is topologically isomorphic to
its only factor, by evaluation. This is `AddEquiv.piUnique` as a `ContinuousAddEquiv`. -/]
def _root_.ContinuousMulEquiv.piUnique : (∀ i, M i) ≃ₜ* M default :=
  ContinuousMulEquiv.mk' (Homeomorph.piUnique M) fun _ _ ↦ Pi.mul_apply _ _ _

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.piUnique_apply (x : ∀ i, M i) :
    ContinuousMulEquiv.piUnique M x = x default :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.piUnique_symm_apply (x : M default) :
    (ContinuousMulEquiv.piUnique M).symm x = uniqueElim x :=
  (rfl)

end PiUnique

section ToMultiplicative

variable {M N : Type*} [Add M] [Add N] [TopologicalSpace M] [TopologicalSpace N]

/-- A topological isomorphism `M ≃ₜ+ N` of additive topological groups, as a topological
isomorphism `Multiplicative M ≃ₜ* Multiplicative N` of the multiplicative type tags. This is
`AddEquiv.toMultiplicative` as a `ContinuousMulEquiv`. -/
def _root_.ContinuousAddEquiv.toMultiplicative (e : M ≃ₜ+ N) :
    Multiplicative M ≃ₜ* Multiplicative N where
  toMulEquiv := AddEquiv.toMultiplicative e.toAddEquiv
  continuous_toFun := continuous_ofAdd.comp (e.continuous.comp continuous_toAdd)
  continuous_invFun := continuous_ofAdd.comp (e.symm.continuous.comp continuous_toAdd)

@[simp]
theorem _root_.ContinuousAddEquiv.toMultiplicative_apply (e : M ≃ₜ+ N) (x : Multiplicative M) :
    e.toMultiplicative x = ofAdd (e x.toAdd) :=
  (rfl)

@[simp]
theorem _root_.ContinuousAddEquiv.toMultiplicative_symm_apply (e : M ≃ₜ+ N)
    (y : Multiplicative N) : e.toMultiplicative.symm y = ofAdd (e.symm y.toAdd) :=
  (rfl)

end ToMultiplicative

section ToAdditive

variable {M N : Type*} [Mul M] [Mul N] [TopologicalSpace M] [TopologicalSpace N]

/-- A topological multiplicative isomorphism as a topological additive isomorphism between
the additive type tags. -/
def _root_.ContinuousMulEquiv.toAdditive (e : M ≃ₜ* N) : Additive M ≃ₜ+ Additive N where
  toAddEquiv := MulEquiv.toAdditive e.toMulEquiv
  continuous_toFun := continuous_ofMul.comp (e.continuous.comp continuous_toMul)
  continuous_invFun := continuous_ofMul.comp (e.symm.continuous.comp continuous_toMul)

/-- Applying the additive isomorphism applies the original isomorphism to the untagged value. -/
@[simp]
theorem _root_.ContinuousMulEquiv.toAdditive_apply (e : M ≃ₜ* N) (x : Additive M) :
    e.toAdditive x = ofMul (e x.toMul) :=
  (rfl)

/-- Applying the inverse additive isomorphism applies the original inverse to the untagged
value. -/
@[simp]
theorem _root_.ContinuousMulEquiv.toAdditive_symm_apply (e : M ≃ₜ* N) (y : Additive N) :
    e.toAdditive.symm y = ofMul (e.symm y.toMul) :=
  (rfl)

end ToAdditive

section RoundTrip

/-- `Multiplicative (Additive M)` is topologically isomorphic to `M`. This is
`MulEquiv.multiplicativeAdditive` as a `ContinuousMulEquiv`. -/
def ContinuousMulEquiv.multiplicativeAdditive (M : Type*) [Mul M] [TopologicalSpace M] :
    Multiplicative (Additive M) ≃ₜ* M where
  toMulEquiv := MulEquiv.multiplicativeAdditive M
  continuous_toFun := continuous_toMul.comp continuous_toAdd
  continuous_invFun := continuous_ofAdd.comp continuous_ofMul

/-- Forward evaluation of `ContinuousMulEquiv.multiplicativeAdditive`. -/
@[simp]
theorem ContinuousMulEquiv.multiplicativeAdditive_apply {M : Type*} [Mul M] [TopologicalSpace M]
    (x : Multiplicative (Additive M)) :
    ContinuousMulEquiv.multiplicativeAdditive M x = x.toAdd.toMul :=
  (rfl)

/-- Inverse evaluation of `ContinuousMulEquiv.multiplicativeAdditive`. -/
@[simp]
theorem ContinuousMulEquiv.multiplicativeAdditive_symm_apply {M : Type*} [Mul M]
    [TopologicalSpace M] (x : M) :
    (ContinuousMulEquiv.multiplicativeAdditive M).symm x = ofAdd (ofMul x) :=
  (rfl)

end RoundTrip

section ULift

universe u v

variable {M : Type u} [Mul M] [TopologicalSpace M]

/-- The universe lift of a topological monoid is topologically isomorphic to it. This is
`MulEquiv.ulift` as a `ContinuousMulEquiv`. -/
def ContinuousMulEquiv.ulift : ULift.{v} M ≃ₜ* M where
  toMulEquiv := MulEquiv.ulift
  continuous_toFun := continuous_uliftDown
  continuous_invFun := continuous_uliftUp

@[simp]
theorem ContinuousMulEquiv.ulift_apply (x : ULift.{v} M) : ContinuousMulEquiv.ulift x = x.down :=
  (rfl)

@[simp]
theorem ContinuousMulEquiv.ulift_symm_apply (x : M) :
    (ContinuousMulEquiv.ulift : ULift.{v} M ≃ₜ* M).symm x = ULift.up.{v} x :=
  (rfl)

end ULift

section HomCongr

variable {M M' N N' : Type*} [Monoid M] [Monoid M'] [Monoid N] [Monoid N'] [TopologicalSpace M]
  [TopologicalSpace M'] [TopologicalSpace N] [TopologicalSpace N']

/-- The equivalence `(M →ₜ* N) ≃ (M →ₜ* N')` given by postcomposition with a topological
isomorphism `e : N ≃ₜ* N'`. This is `MulEquiv.monoidHomCongrRightEquiv` for continuous
homomorphisms. -/
@[to_additive /-- The equivalence `(M →ₜ+ N) ≃ (M →ₜ+ N')` given by postcomposition with a
topological isomorphism `e : N ≃ₜ+ N'`. This is `AddEquiv.addMonoidHomCongrRightEquiv` for
continuous homomorphisms. -/]
def _root_.ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv (e : N ≃ₜ* N') :
    (M →ₜ* N) ≃ (M →ₜ* N') where
  toFun φ := e.toContinuousMonoidHom.comp φ
  invFun φ := e.symm.toContinuousMonoidHom.comp φ
  left_inv _ := ContinuousMonoidHom.ext fun _ ↦ e.symm_apply_apply _
  right_inv _ := ContinuousMonoidHom.ext fun _ ↦ e.apply_symm_apply _

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_apply_apply (e : N ≃ₜ* N')
    (φ : M →ₜ* N) (x : M) : e.continuousMonoidHomCongrRightEquiv φ x = e (φ x) :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.continuousMonoidHomCongrRightEquiv_symm (e : N ≃ₜ* N') :
    (e.continuousMonoidHomCongrRightEquiv : (M →ₜ* N) ≃ (M →ₜ* N')).symm =
      e.symm.continuousMonoidHomCongrRightEquiv :=
  (rfl)

/-- The equivalence `(M →ₜ* N) ≃ (M' →ₜ* N)` given by precomposition with the inverse of a
topological isomorphism `e : M ≃ₜ* M'`. This is `MulEquiv.monoidHomCongrLeftEquiv` for continuous
homomorphisms. -/
@[to_additive /-- The equivalence `(M →ₜ+ N) ≃ (M' →ₜ+ N)` given by precomposition with the inverse
of a topological isomorphism `e : M ≃ₜ+ M'`. This is `AddEquiv.addMonoidHomCongrLeftEquiv` for
continuous homomorphisms. -/]
def _root_.ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv (e : M ≃ₜ* M') :
    (M →ₜ* N) ≃ (M' →ₜ* N) where
  toFun φ := φ.comp e.symm.toContinuousMonoidHom
  invFun φ := φ.comp e.toContinuousMonoidHom
  left_inv φ := ContinuousMonoidHom.ext fun _ ↦ congrArg φ (e.symm_apply_apply _)
  right_inv φ := ContinuousMonoidHom.ext fun _ ↦ congrArg φ (e.apply_symm_apply _)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_apply_apply (e : M ≃ₜ* M')
    (φ : M →ₜ* N) (x : M') : e.continuousMonoidHomCongrLeftEquiv φ x = φ (e.symm x) :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.continuousMonoidHomCongrLeftEquiv_symm (e : M ≃ₜ* M') :
    (e.continuousMonoidHomCongrLeftEquiv : (M →ₜ* N) ≃ (M' →ₜ* N)).symm =
      e.symm.continuousMonoidHomCongrLeftEquiv :=
  (rfl)

end HomCongr

section ToMonoidHom

variable {M N : Type*} [MulOneClass M] [MulOneClass N] [TopologicalSpace M] [TopologicalSpace N]

/-- The identity topological isomorphism, as a monoid homomorphism, is the identity. This is
`MulEquiv.toMonoidHom_refl` for `ContinuousMulEquiv`. -/
@[to_additive (attr := simp) /-- The identity topological isomorphism, as an additive monoid
homomorphism, is the identity. This is `AddEquiv.toAddMonoidHom_refl` for
`ContinuousAddEquiv`. -/]
theorem _root_.ContinuousMulEquiv.toMonoidHom_refl :
    ((ContinuousMulEquiv.refl M : M ≃ₜ* M) : M →* M) = MonoidHom.id M := by
  ext; simp

/-- A topological isomorphism composed with its inverse, as monoid homomorphisms, is the
identity. This is `MulEquiv.toMonoidHom_comp_toMonoidHom_symm` for `ContinuousMulEquiv`. -/
@[to_additive (attr := simp) /-- A topological isomorphism composed with its inverse, as additive
monoid homomorphisms, is the identity. This is `AddEquiv.toAddMonoidHom_comp_toAddMonoidHom_symm`
for `ContinuousAddEquiv`. -/]
theorem _root_.ContinuousMulEquiv.toMonoidHom_comp_toMonoidHom_symm (e : M ≃ₜ* N) :
    (e : M →* N).comp (e.symm : N →* M) = MonoidHom.id N := by
  ext; simp

end ToMonoidHom

section ToMulEquiv

variable {M N : Type*} [Mul M] [Mul N] [TopologicalSpace M] [TopologicalSpace N]

/-- Taking the inverse of a topological isomorphism commutes with forgetting the topologies. This is
the analogue of `ContinuousMulEquiv.symm_toHomeomorph` for the underlying multiplicative
equivalence. -/
@[to_additive (attr := simp) /-- Taking the inverse of a topological isomorphism of additive groups
commutes with forgetting the topologies. This is the analogue of
`ContinuousAddEquiv.symm_toHomeomorph` for the underlying additive equivalence. -/]
theorem _root_.ContinuousMulEquiv.symm_toMulEquiv (e : M ≃ₜ* N) :
    (e : M ≃* N).symm = (e.symm : N ≃* M) :=
  rfl

/-- The inverse of the identity topological isomorphism is the identity. This is the analogue of
`MulEquiv.refl_symm`. -/
@[to_additive (attr := simp) /-- The inverse of the identity topological isomorphism of additive
groups is the identity. This is the analogue of `AddEquiv.refl_symm`. -/]
theorem _root_.ContinuousMulEquiv.refl_symm :
    (ContinuousMulEquiv.refl M).symm = ContinuousMulEquiv.refl M :=
  rfl

end ToMulEquiv

section Inv

variable (G : Type*) [DivisionCommMonoid G] [TopologicalSpace G] [ContinuousInv G]

/-- Inversion on a commutative group with continuous inversion, as a topological isomorphism.
This is `MulEquiv.inv` as a `ContinuousMulEquiv`. -/
@[to_additive /-- Negation on a commutative additive group with continuous negation, as a
topological isomorphism. This is `AddEquiv.neg` as a `ContinuousAddEquiv`. -/]
def _root_.ContinuousMulEquiv.inv : G ≃ₜ* G where
  toMulEquiv := MulEquiv.inv G
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.inv_apply (x : G) : ContinuousMulEquiv.inv G x = x⁻¹ :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.symm_inv :
    (ContinuousMulEquiv.inv G).symm = ContinuousMulEquiv.inv G :=
  (rfl)

end Inv

section OfBijective

variable {G H F : Type*} [Mul G] [Mul H] [TopologicalSpace G] [TopologicalSpace H] [CompactSpace G]
  [T2Space H] [FunLike F G H] [MulHomClass F G H]

/-- A continuous bijective homomorphism from a compact space to a Hausdorff space is a topological
isomorphism. This is `MulEquiv.ofBijective` as a `ContinuousMulEquiv`: its inverse is continuous
by `Continuous.continuous_symm_of_equiv_compact_to_t2`. -/
@[to_additive /-- A continuous bijective additive homomorphism from a compact space to a Hausdorff
space is a topological isomorphism. This is `AddEquiv.ofBijective` as a `ContinuousAddEquiv`: its
inverse is continuous by `Continuous.continuous_symm_of_equiv_compact_to_t2`. -/]
noncomputable def _root_.ContinuousMulEquiv.ofBijectiveOfCompact (f : F) (hf : Continuous f)
    (hb : Function.Bijective f) : G ≃ₜ* H where
  toMulEquiv := MulEquiv.ofBijective f hb
  continuous_toFun := hf
  continuous_invFun :=
    hf.continuous_symm_of_equiv_compact_to_t2 (f := (MulEquiv.ofBijective f hb).toEquiv)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.coe_ofBijectiveOfCompact (f : F) (hf : Continuous f)
    (hb : Function.Bijective f) : ⇑(ContinuousMulEquiv.ofBijectiveOfCompact f hf hb) = f :=
  (rfl)

end OfBijective

end TauCeti
