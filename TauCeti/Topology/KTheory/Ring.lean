/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Basic
public import TauCeti.Topology.KTheory.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Monoidal

/-!
# The ring structure on topological `K⁰`

The tensor product of bundles makes `TauCeti.TopologicalKZero 𝕜 X` a commutative ring, with the
class of the trivial line bundle as unit. The symmetric monoidal preadditive structure of
`FiniteRankAtlas 𝕜 X` is exactly what the ring structure `TauCeti.SplitK0.instCommRing` on split
Grothendieck groups consumes, so the ring laws are the actual associativity, unit, symmetry and
distributivity isomorphisms of bundles: `[E] * [F] = [E ⊗ F]`
(`TauCeti.TopologicalKZero.of_tensor`) and `1 = [trivial 𝕜 X 1]`
(`TauCeti.TopologicalKZero.one_def`). Over the empty space this ring is zero
(`TauCeti.TopologicalKZero.instSubsingletonOfIsEmpty`).

The rank of a tensor product is the product of the ranks, so the rank homomorphism is a ring
homomorphism `TauCeti.TopologicalKZero.rankRingHom` onto the locally constant integer-valued
functions, with no bound on the ranks. Pullback along a continuous map is a monoidal additive
functor (`FiniteRankAtlas.instMonoidalPullbackFunctor`), so `TauCeti.SplitK0.mapRingHom` makes it a
unital ring homomorphism `TauCeti.TopologicalKZero.pullbackRingHom`. It is functorial and, over a
paracompact R₁ base and for real or complex scalars, homotopy invariant; a homotopy equivalence
therefore induces a ring isomorphism. As for the additive pullback, no hypothesis on the map, such
as properness, is needed.

## Main definitions

* `TauCeti.TopologicalKZero.rankRingHom`: the rank, as a ring homomorphism
  `K⁰(X) →+* LocallyConstant X ℤ`.
* `TauCeti.TopologicalKZero.pullbackRingHom`: the ring homomorphism `f* : K⁰(Y) →+* K⁰(X)`.
* `TauCeti.TopologicalKZero.pullbackRingEquiv`: the ring isomorphism `K⁰(Y) ≃+* K⁰(X)` induced by a
  homotopy equivalence `X ≃ₕ Y` of paracompact R₁ spaces.

## Main results

* `TauCeti.TopologicalKZero.of_tensor` and `TauCeti.TopologicalKZero.one_def`: the product and the
  unit on classes of bundles.
* `TauCeti.TopologicalKZero.pullbackRingHom_id`, `TauCeti.TopologicalKZero.pullbackRingHom_comp`:
  functoriality.
* `TauCeti.TopologicalKZero.pullbackRingHom_eq_of_homotopic`: homotopic maps out of a paracompact
  R₁ space induce the same ring homomorphism.
* `TauCeti.TopologicalKZero.rankRingHom_comp_pullbackRingHom`: rank commutes with pullback.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §2.1, for the ring `K(X)` under the tensor
  product and the ring homomorphisms induced by continuous maps.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.1, pp. 40–41, for the same over
  a compact Hausdorff base.
-/

public section

namespace TauCeti.TopologicalKZero

open CategoryTheory MonoidalCategory FiniteRankAtlas
open scoped ContinuousMap

universe u v w z

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} {Y : Type w} {Z : Type z}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- The class of a tensor product of bundles is the product of the classes. -/
-- Not `@[simp]`: `SplitK0.of_mul_of` rewrites a product of classes the other way, to the class of
-- the monoidal tensor product.
theorem of_tensor (A D : FiniteRankAtlas 𝕜 X) :
    (SplitK0.of (tensor A D) : TopologicalKZero 𝕜 X) = SplitK0.of A * SplitK0.of D := by
  rw [SplitK0.of_mul_of, tensorObj_def]

/-- The unit of `K⁰` is the class of the trivial line bundle. -/
theorem one_def : (1 : TopologicalKZero 𝕜 X) = SplitK0.of (trivial 𝕜 X 1) := by
  rw [SplitK0.one_def, tensorUnit_def]

section Rank

variable (𝕜 X) in
/-- The rank homomorphism `K⁰(X) →+* LocallyConstant X ℤ` as a ring homomorphism: the rank of a
tensor product is the product of the ranks, and the trivial line bundle has rank one. No bound on
the rank is imposed. -/
noncomputable def rankRingHom : TopologicalKZero 𝕜 X →+* LocallyConstant X ℤ :=
  SplitK0.liftRingHom (SplitK0.liftEquiv.symm (rankHom 𝕜 X))
    (LocallyConstant.ext fun x ↦ by
      simp only [SplitK0.liftEquiv_symm_apply_obj, rankHom_of_apply, rank_tensorUnit,
        LocallyConstant.coe_one, Pi.one_apply, Nat.cast_one])
    fun A D ↦ LocallyConstant.ext fun x ↦ by
      simp only [SplitK0.liftEquiv_symm_apply_obj, rankHom_of_apply, LocallyConstant.coe_mul,
        Pi.mul_apply, rank_tensorObj, Nat.cast_mul]

/-- The additive homomorphism underlying `TauCeti.TopologicalKZero.rankRingHom` is
`TauCeti.TopologicalKZero.rankHom`. -/
@[simp]
theorem rankRingHom_toAddMonoidHom :
    (rankRingHom 𝕜 X : TopologicalKZero 𝕜 X →+ LocallyConstant X ℤ) = rankHom 𝕜 X :=
  (SplitK0.liftRingHom_toAddMonoidHom _ _ _).trans
    ((SplitK0.liftEquiv_apply _).symm.trans (SplitK0.liftEquiv.apply_symm_apply _))

/-- The rank ring homomorphism is the rank homomorphism. -/
@[simp]
theorem rankRingHom_apply (a : TopologicalKZero 𝕜 X) : rankRingHom 𝕜 X a = rankHom 𝕜 X a :=
  DFunLike.congr_fun rankRingHom_toAddMonoidHom a

/-- The rank of the unit is the constant function one. -/
@[simp]
theorem rankHom_one : rankHom 𝕜 X 1 = 1 := by
  rw [← rankRingHom_apply, map_one]

/-- The rank of a product is the product of the ranks. -/
@[simp]
theorem rankHom_mul (a b : TopologicalKZero 𝕜 X) :
    rankHom 𝕜 X (a * b) = rankHom 𝕜 X a * rankHom 𝕜 X b := by
  rw [← rankRingHom_apply, map_mul, rankRingHom_apply, rankRingHom_apply]

end Rank

section Pullback

variable (𝕜) in
/-- The pullback `f* : K⁰(Y) →+* K⁰(X)` along a continuous map, as a unital ring homomorphism:
the ring homomorphism of split Grothendieck groups induced by the monoidal pullback functor
(`FiniteRankAtlas.instMonoidalPullbackFunctor`). -/
noncomputable def pullbackRingHom (f : C(X, Y)) :
    TopologicalKZero 𝕜 Y →+* TopologicalKZero 𝕜 X :=
  SplitK0.mapRingHom (pullbackFunctor 𝕜 f)

variable (𝕜) in
/-- The additive homomorphism underlying `TauCeti.TopologicalKZero.pullbackRingHom` is
`TauCeti.TopologicalKZero.pullback`. -/
@[simp]
theorem pullbackRingHom_toAddMonoidHom (f : C(X, Y)) :
    (pullbackRingHom 𝕜 f : TopologicalKZero 𝕜 Y →+ TopologicalKZero 𝕜 X) = pullback 𝕜 f :=
  (SplitK0.mapRingHom_toAddMonoidHom _).trans (pullback_def 𝕜 f).symm

/-- The pullback ring homomorphism is the pullback homomorphism. -/
@[simp]
theorem pullbackRingHom_apply (f : C(X, Y)) (a : TopologicalKZero 𝕜 Y) :
    pullbackRingHom 𝕜 f a = pullback 𝕜 f a :=
  DFunLike.congr_fun (pullbackRingHom_toAddMonoidHom 𝕜 f) a

variable (𝕜) in
/-- Rank commutes with pullback: the rank of the pullback of a class is the rank of the class
composed with the map. -/
theorem rankRingHom_comp_pullbackRingHom (f : C(X, Y)) :
    (rankRingHom 𝕜 X).comp (pullbackRingHom 𝕜 f) =
      (LocallyConstant.comapRingHom f).comp (rankRingHom 𝕜 Y) :=
  RingHom.ext fun a ↦ LocallyConstant.ext fun x ↦ by simp [rankHom_pullback]

/-- Pullback sends the unit to the unit. -/
@[simp]
theorem pullback_one (f : C(X, Y)) : pullback 𝕜 f 1 = 1 := by
  rw [← pullbackRingHom_apply, map_one]

/-- Pullback is multiplicative. -/
@[simp]
theorem pullback_mul (f : C(X, Y)) (a b : TopologicalKZero 𝕜 Y) :
    pullback 𝕜 f (a * b) = pullback 𝕜 f a * pullback 𝕜 f b := by
  rw [← pullbackRingHom_apply, map_mul, pullbackRingHom_apply, pullbackRingHom_apply]

variable (𝕜 X) in
/-- Pullback along the identity is the identity ring homomorphism. -/
@[simp]
theorem pullbackRingHom_id : pullbackRingHom 𝕜 (ContinuousMap.id X) = RingHom.id _ :=
  RingHom.toAddMonoidHom_injective <| (pullbackRingHom_toAddMonoidHom 𝕜 _).trans <|
    (pullback_id 𝕜 X).trans RingHom.toAddMonoidHom_id.symm

variable (𝕜) in
/-- Pullback along a composite is the composite of the pullbacks, in the opposite order. -/
theorem pullbackRingHom_comp (g : C(Y, Z)) (f : C(X, Y)) :
    pullbackRingHom 𝕜 (g.comp f) = (pullbackRingHom 𝕜 f).comp (pullbackRingHom 𝕜 g) :=
  RingHom.ext fun a ↦ by
    simp only [RingHom.comp_apply, pullbackRingHom_apply, pullback_comp, AddMonoidHom.comp_apply]

section Homotopy

variable [NormedAlgebra ℝ 𝕜] [CompleteSpace 𝕜]

/-- **Homotopy invariance of the ring `K⁰`.** Homotopic maps out of a paracompact R₁ space induce
the same ring homomorphism on `K⁰`. -/
theorem pullbackRingHom_eq_of_homotopic [R1Space X] [ParacompactSpace X] {f₀ f₁ : C(X, Y)}
    (h : f₀.Homotopic f₁) : pullbackRingHom 𝕜 f₀ = pullbackRingHom 𝕜 f₁ :=
  RingHom.toAddMonoidHom_injective <| (pullbackRingHom_toAddMonoidHom 𝕜 f₀).trans <|
    (pullback_eq_of_homotopic h).trans (pullbackRingHom_toAddMonoidHom 𝕜 f₁).symm

variable [R1Space X] [ParacompactSpace X] [R1Space Y] [ParacompactSpace Y]

variable (𝕜) in
/-- A homotopy equivalence `X ≃ₕ Y` of paracompact R₁ spaces induces a ring isomorphism
`K⁰(Y) ≃+* K⁰(X)`, by pullback along either of its maps: the additive isomorphism
`TauCeti.TopologicalKZero.pullbackAddEquiv` is multiplicative. -/
noncomputable def pullbackRingEquiv (e : X ≃ₕ Y) :
    TopologicalKZero 𝕜 Y ≃+* TopologicalKZero 𝕜 X :=
  AddEquiv.toRingEquiv (pullbackAddEquiv 𝕜 e) fun a b ↦ by
    rw [pullbackAddEquiv_apply, pullbackAddEquiv_apply, pullbackAddEquiv_apply, pullback_mul]

/-- The additive isomorphism underlying `TauCeti.TopologicalKZero.pullbackRingEquiv` is
`TauCeti.TopologicalKZero.pullbackAddEquiv`. -/
@[simp]
theorem pullbackRingEquiv_toAddEquiv (e : X ≃ₕ Y) :
    (pullbackRingEquiv 𝕜 e : TopologicalKZero 𝕜 Y ≃+ TopologicalKZero 𝕜 X) = pullbackAddEquiv 𝕜 e :=
  (rfl)

/-- The ring isomorphism induced by a homotopy equivalence is pullback along its forward map. -/
@[simp]
theorem pullbackRingEquiv_apply (e : X ≃ₕ Y) (a : TopologicalKZero 𝕜 Y) :
    pullbackRingEquiv 𝕜 e a = pullback 𝕜 e.toFun a :=
  pullbackAddEquiv_apply e a

/-- The inverse of the ring isomorphism induced by a homotopy equivalence is pullback along its
backward map. -/
@[simp]
theorem pullbackRingEquiv_symm_apply (e : X ≃ₕ Y) (a : TopologicalKZero 𝕜 X) :
    (pullbackRingEquiv 𝕜 e).symm a = pullback 𝕜 e.invFun a :=
  pullbackAddEquiv_symm_apply e a

/-- As a ring homomorphism, the ring isomorphism induced by a homotopy equivalence is the pullback
along its forward map. -/
@[simp]
theorem pullbackRingEquiv_toRingHom (e : X ≃ₕ Y) :
    (pullbackRingEquiv 𝕜 e : TopologicalKZero 𝕜 Y →+* TopologicalKZero 𝕜 X) =
      pullbackRingHom 𝕜 e.toFun :=
  RingHom.ext fun a ↦ (pullbackRingEquiv_apply e a).trans (pullbackRingHom_apply _ a).symm

/-- As a ring homomorphism, the inverse of the ring isomorphism induced by a homotopy equivalence
is the pullback along its backward map. -/
@[simp]
theorem pullbackRingEquiv_symm_toRingHom (e : X ≃ₕ Y) :
    ((pullbackRingEquiv 𝕜 e).symm : TopologicalKZero 𝕜 X →+* TopologicalKZero 𝕜 Y) =
      pullbackRingHom 𝕜 e.invFun :=
  RingHom.ext fun a ↦ (pullbackRingEquiv_symm_apply e a).trans (pullbackRingHom_apply _ a).symm

end Homotopy

end Pullback

end TauCeti.TopologicalKZero
