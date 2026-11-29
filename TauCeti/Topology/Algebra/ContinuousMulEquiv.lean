/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Constructions
public import Mathlib.Algebra.Group.Equiv.TypeTags
public import Mathlib.Algebra.Group.ULift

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
which needs only `Mul` on the factors.
Likewise,
`ContinuousMulEquiv.multiplicativeAdditive` upgrades the round-trip equivalence
`MulEquiv.multiplicativeAdditive` (`Multiplicative (Additive M) ≃ₜ* M`), and the universe lift
`ULift M` of a topological monoid is topologically isomorphic to `M`, which is `MulEquiv.ulift`
upgraded to a `ContinuousMulEquiv`; it lets a universal property whose target must live in a fixed
universe be applied to a group in a smaller one.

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
* `ContinuousAddEquiv.toMultiplicative`: a topological isomorphism `M ≃ₜ+ N` of additive groups
  as a topological isomorphism `Multiplicative M ≃ₜ* Multiplicative N`, with its evaluation
  lemmas `toMultiplicative_apply` and `toMultiplicative_symm_apply`.
* `TauCeti.ContinuousMulEquiv.multiplicativeAdditive`: the round-trip topological isomorphism
  `Multiplicative (Additive M) ≃ₜ* M`, with its evaluation lemmas `multiplicativeAdditive_apply`
  and `multiplicativeAdditive_symm_apply`.
* `TauCeti.ContinuousMulEquiv.ulift`: the topological isomorphism `ULift M ≃ₜ* M`, with its
  evaluation lemmas `ulift_apply` and `ulift_symm_apply`.
* `ContinuousMulEquiv.inv`: inversion on a commutative topological group (or `DivisionCommMonoid`
  with continuous inversion) as a `ContinuousMulEquiv` (with additive version
  `ContinuousAddEquiv.neg`), with `inv_apply` and `inv_symm`.

## Main results

* `ContinuousMulEquiv.refl_symm`, `ContinuousAddEquiv.refl_symm`: `(refl M).symm = refl M`.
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

section Inv

variable (G : Type*) [DivisionMonoid G] [IsMulCommutative G] [TopologicalSpace G]
  [ContinuousInv G]

/-- Inversion on a commutative topological group (or `DivisionMonoid` with `IsMulCommutative` and
continuous inversion) as a `ContinuousMulEquiv`. This is `MulEquiv.inv` upgraded to a
`ContinuousMulEquiv`. -/
@[to_additive
  /-- Negation on a commutative additive topological group (or `SubtractionMonoid` with
  `IsAddCommutative` and continuous negation) as a `ContinuousAddEquiv`. This is `AddEquiv.neg`
  upgraded to a `ContinuousAddEquiv`. -/]
def _root_.ContinuousMulEquiv.inv : G ≃ₜ* G where
  toEquiv := Equiv.inv G
  map_mul' a b := (mul_inv_rev a b).trans (IsMulCommutative.is_comm.comm _ _)
  continuous_toFun := continuous_inv
  continuous_invFun := continuous_inv

variable {G}

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.inv_apply (x : G) :
    ContinuousMulEquiv.inv G x = x⁻¹ :=
  (rfl)

@[to_additive (attr := simp)]
theorem _root_.ContinuousMulEquiv.inv_symm (G : Type*) [DivisionMonoid G] [IsMulCommutative G]
    [TopologicalSpace G] [ContinuousInv G] :
    (ContinuousMulEquiv.inv G).symm = ContinuousMulEquiv.inv G :=
  DFunLike.ext _ _ fun x ↦ (ContinuousMulEquiv.inv G).symm_apply_eq.mpr (inv_inv x).symm

end Inv

section Refl

/-- The inverse of `ContinuousMulEquiv.refl M` is `ContinuousMulEquiv.refl M`. -/
@[to_additive (attr := simp)
  /-- The inverse of `ContinuousAddEquiv.refl M` is `ContinuousAddEquiv.refl M`. -/]
theorem _root_.ContinuousMulEquiv.refl_symm (M : Type*) [Mul M] [TopologicalSpace M] :
    (ContinuousMulEquiv.refl M).symm = ContinuousMulEquiv.refl M :=
  rfl

end Refl

end TauCeti
