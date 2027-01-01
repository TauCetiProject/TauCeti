/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Complex.Tietze
public import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary
public import TauCeti.Topology.ContinuousMap.Pushout
public import TauCeti.Topology.KTheory.SerreSwan
public import TauCeti.Topology.KTheory.Sphere
public import TauCeti.Topology.TietzeExtension
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.MilnorBoundary.Comm
import TauCeti.Algebra.Category.ModuleCat.FiniteProjective.KZero.Naturality
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Clutching.Section

/-!
# The Milnor boundary in topological `K⁰`

Let `X` be a compact normal space glued from `A` and `B` along maps `m : S ⟶ A` and `g : S ⟶ B`,
such that every function on `S` extends to `A`, or every function on `S` extends to `B`. The rings
of real or complex functions form a Milnor square, with boundary homomorphism
`K₁(C(S, 𝕜)) → K₀(C(X, 𝕜))` (`RingHom.milnorBoundary`). Swan's theorem identifies `K₀(C(X, 𝕜))`
with the topological `K⁰(X)` (`TauCeti.TopologicalKZero.kZeroEquiv`), so there is a boundary

`δ : K₁(C(S, 𝕜)) → K⁰(X)`

(`TauCeti.TopologicalKZero.milnorBoundary`).

Suppose moreover that `m` is a closed embedding, `A` is paracompact and normal, and `B` is regular.
Then an invertible matrix `u` of size `n` over `C(S, 𝕜)` clutches a bundle `E_u` over `X`, and this
file proves that `δ [u] = [E_u] - n`. The reason is that the continuous sections of `E_u` form the
projective module that Milnor patches from `u`
(`TauCeti.FiniteRankAtlas.matrixClutchingSectionEquiv`). If also `S` is compact and `A` is R₁, then
`[u] ↦ [E_u] - n` is the clutching homomorphism (`TauCeti.TopologicalKZero.clutchingHom`), which
therefore agrees with `δ`.

The sign of `δ` depends on the order of the two sides: `u` carries coordinates over `A` to
coordinates over `B`, and exchanging `A` and `B` replaces `δ` by `-δ`.

For the Riemann sphere `S² = ℂ ∪ {∞}`, glued from the disc `D₀` about `0` and the disc `D∞` about
`∞`, in this order, the boundary of the coordinate function `z` of the circle is the Bott class
`β = [L] - 1`, the generator of `K⁰(S²) ≃ ℤ[β] / (β²)` (`TauCeti.TopologicalKZero.sphereEquiv`). In
the other order it is `-β`. The corresponding statement for the projective line, in the algebraic
`K₀` of its ring of functions, is
`TauCeti.ComplexProjectiveSpace.clutchingBoundary_ofUnits_fourierUnit_one`.

## Main definitions

* `TauCeti.TopologicalKZero.milnorBoundary`: the boundary `δ : K₁(C(S, 𝕜)) → K⁰(X)`.
* `TauCeti.TopologicalKZero.sphereMilnorBoundary`: the boundary for the two-sphere.

## Main results

* `TauCeti.TopologicalKZero.milnorBoundary_mk`: the boundary of the class of an invertible matrix
  `u` of size `n` is `[E_u] - n`.
* `TauCeti.TopologicalKZero.milnorBoundary_ofMul`: for compact `S`, the boundary is the clutching
  homomorphism.
* `TauCeti.TopologicalKZero.milnorBoundary_flip`: exchanging the two sides changes the sign.
* `TauCeti.TopologicalKZero.milnorBoundary_ofMul_eq_zero_iff`: exactness at `K₁(C(S, 𝕜))`.
* `TauCeti.TopologicalKZero.sphereMilnorBoundary_ofUnits_circleCoordinateUnit`: `δ [z] = β`, and
  `TauCeti.TopologicalKZero.milnorBoundary_flip_ofUnits_circleCoordinateUnit`: it is `-β` for the
  discs in the other order.
* `TauCeti.TopologicalKZero.sphereMilnorBoundary_ofMul`: on `S²`, the boundary of a class is the
  winding number of its determinant times `β`.

## References

* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §§2–3.
* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Clutching Construction 4.7,
  and Chapter II, §2, the Mayer–Vietoris paragraph before Theorem 2.9.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §1.2 and §2.1.
-/

public section

open CategoryTheory Matrix OnePoint Topology

namespace TauCeti.TopologicalKZero

open FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {S A B X : TopCat.{u}} {m : S ⟶ A} {g : S ⟶ B}
  {i : A ⟶ X} {j : B ⟶ X} [CompactSpace X] [NormalSpace X]

section Boundary

variable (sq : IsPushout m g i j)
  (h : Function.Surjective (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)) ∨
    Function.Surjective (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)))

/-- **The Milnor boundary in topological `K⁰`.** Let `X` be a compact normal space glued from `A`
and `B` along `S`, such that restriction of functions to `S` is surjective from `A` or from `B`.
This is the boundary `K₁(C(S, 𝕜)) → K₀(C(X, 𝕜))` of the Milnor square of function rings, followed
by the inverse of Swan's isomorphism `K⁰(X) ≃+ K₀(C(X, 𝕜))`. -/
noncomputable def milnorBoundary : Additive (AlgebraicK1 C(S, 𝕜)) →+ TopologicalKZero 𝕜 X :=
  ((kZeroEquiv 𝕜 X).symm : KZero C(X, 𝕜) →+ TopologicalKZero 𝕜 X).comp <|
    (KZero.map ((sq.continuousMapRingEquiv 𝕜 𝕜).symm : _ →+* C(X, 𝕜))).comp <|
      RingHom.milnorBoundary _ _ h

/-- Swan's isomorphism carries the boundary in topological `K⁰` to the boundary of the Milnor square
of function rings. -/
@[simp] theorem kZeroEquiv_milnorBoundary (x : Additive (AlgebraicK1 C(S, 𝕜))) :
    kZeroEquiv 𝕜 X (milnorBoundary sq h x) =
      KZero.map ((sq.continuousMapRingEquiv 𝕜 𝕜).symm : _ →+* C(X, 𝕜))
        (RingHom.milnorBoundary _ _ h x) :=
  (kZeroEquiv 𝕜 X).apply_symm_apply _

/-- Exchanging the two sides of the pushout square changes the sign of the boundary. -/
theorem milnorBoundary_flip (x : Additive (AlgebraicK1 C(S, 𝕜))) :
    milnorBoundary sq.flip h.symm x = -milnorBoundary sq h x := by
  apply (kZeroEquiv 𝕜 X).injective
  rw [map_neg, kZeroEquiv_milnorBoundary, kZeroEquiv_milnorBoundary, ← map_neg,
    ← KZero.map_pullbackComm_milnorBoundary h.symm, KZero.map_map, sq.continuousMapRingEquiv_flip,
    RingEquiv.symm_trans, RingHom.pullbackComm_symm, RingEquiv.toRingHom_trans]

/-- **Exactness at `K₁(C(S, 𝕜))`.** The boundary vanishes exactly on the quotients of a class that
comes from `A` by a class that comes from `B`. -/
theorem milnorBoundary_ofMul_eq_zero_iff (x : AlgebraicK1 C(S, 𝕜)) :
    milnorBoundary sq h (.ofMul x) = 0 ↔ ∃ (a : AlgebraicK1 C(A, 𝕜)) (b : AlgebraicK1 C(B, 𝕜)),
      AlgebraicK1.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)) a /
        AlgebraicK1.map (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)) b = x := by
  rw [← EmbeddingLike.map_eq_zero_iff (f := kZeroEquiv 𝕜 X), kZeroEquiv_milnorBoundary,
    ← KZero.mapEquiv_apply, EmbeddingLike.map_eq_zero_iff,
    RingHom.milnorBoundary_ofMul_eq_zero_iff]
  simp [Prod.exists]

end Boundary

section Matrix

variable [NormalSpace A] [ParacompactSpace A] [RegularSpace B]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)
  (h : Function.Surjective (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)) ∨
    Function.Surjective (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)))

/-- **The boundary of an invertible matrix.** If `A` is paracompact and normal, `B` is regular and
`m : S ⟶ A` is a closed embedding, the boundary of the class of an invertible matrix `u` of size `n`
is `[E] - n`, for the bundle `E` clutched by `u`. -/
theorem milnorBoundary_mk (n : ℕ) (u : GL (Fin n) C(S, 𝕜)) :
    milnorBoundary sq h (.ofMul (AlgebraicK1.mk _ n u)) =
      SplitK0.of (matrixClutching sq hm u) - n := by
  apply (kZeroEquiv 𝕜 X).injective
  rw [kZeroEquiv_milnorBoundary, ← of_trivial_const, map_sub, kZeroEquiv_of_trivial,
    RingHom.milnorBoundary_mk, map_sub, map_nsmul, KZero.map_of_finiteProjectiveModulesRegular,
    kZeroEquiv_of]
  congr 1
  refine KZero.map_of_semilinearEquiv (o := sq.continuousMapOpRingEquiv 𝕜 𝕜) (by simp) _ _ ?_
  rw [RingHom.patchedFiniteProjective_obj]
  -- By definition, `finiteProjectiveSectionFunctor` sends a bundle to its module of sections.
  exact matrixClutchingSectionEquiv sq hm u

end Matrix

section Clutching

variable [R1Space A] [ParacompactSpace A] [RegularSpace B] [CompactSpace S]
  (sq : IsPushout m g i j) (hm : IsClosedEmbedding m)
  (h : Function.Surjective (ContinuousMap.compRightAlgHom 𝕜 𝕜 m.hom : C(A, 𝕜) →+* C(S, 𝕜)) ∨
    Function.Surjective (ContinuousMap.compRightAlgHom 𝕜 𝕜 g.hom : C(B, 𝕜) →+* C(S, 𝕜)))

/-- **The Milnor boundary is the clutching homomorphism.** If `A` is paracompact and R₁, `B` is
regular, `S` is compact and `m : S ⟶ A` is a closed embedding, the boundary of a class of the
algebraic `K₁(C(S, 𝕜))` depends only on its image in the stable component group, and is the value
there of the clutching homomorphism `TauCeti.TopologicalKZero.clutchingHom`. -/
theorem milnorBoundary_ofMul (x : AlgebraicK1 C(S, 𝕜)) :
    milnorBoundary sq h (.ofMul x) =
      (clutchingHom sq hm (AlgebraicK1.toStableComponentGroup _ x)).toAdd := by
  obtain ⟨n, u, rfl⟩ := x.exists_mk
  rw [milnorBoundary_mk sq hm, AlgebraicK1.toStableComponentGroup_mk, clutchingHom_mk, toAdd_ofAdd]

end Clutching

/-! ### The two-sphere -/

/-- The Milnor boundary `δ : K₁(C(S¹, ℂ)) → K⁰(S²)` of the decomposition of the Riemann sphere into
the disc `D₀` about `0` and the disc `D∞` about `∞`, in this order. -/
noncomputable abbrev sphereMilnorBoundary :
    Additive (AlgebraicK1 C(Circle, ℂ)) →+ TopologicalKZero ℂ (OnePoint ℂ) :=
  milnorBoundary isPushout_disc (.inl (ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding
    ℂ (isClosedEmbedding_circleToClosedBall zero_lt_one)))

/-- The boundary of a class of `K₁(C(S¹, ℂ))` is the Bott class times the integer given by
`TauCeti.circleKOneEquiv`, the winding number of the determinant. -/
theorem sphereMilnorBoundary_ofMul (x : AlgebraicK1 C(Circle, ℂ)) :
    sphereMilnorBoundary (.ofMul x) =
      circleKOneEquiv (.ofMul ((UnitizationKOne.unitalEquiv ℂ _).symm
        (AlgebraicK1.toStableComponentGroup _ x))) • sphereBottClass := by
  have hx := sphereClutchingHom_unitalEquiv ((UnitizationKOne.unitalEquiv ℂ _).symm
    (AlgebraicK1.toStableComponentGroup _ x))
  rw [MulEquiv.apply_symm_apply] at hx
  rw [milnorBoundary_ofMul isPushout_disc (isClosedEmbedding_circleToClosedBall zero_lt_one), hx,
    toAdd_ofAdd]

/-- The boundary of an invertible function `v` on the circle is the winding number of the loop
`t ↦ v (exp (2πit))` times the Bott class. -/
theorem sphereMilnorBoundary_ofUnits {v : C(Circle, ℂ)ˣ} {w : C(UnitAddCircle, ℂ)ˣ}
    (hw : ∀ t, (w : C(UnitAddCircle, ℂ)) t = (v : C(Circle, ℂ)) (AddCircle.toCircle t)) :
    sphereMilnorBoundary (.ofMul (AlgebraicK1.ofUnits _ v)) =
      (ContinuousMap.windingNumberHom 1 w).toAdd • sphereBottClass := by
  rw [sphereMilnorBoundary_ofMul, ← circleKOneEquiv_ofUnits hw, AlgebraicK1.ofUnits_apply,
    AlgebraicK1.toStableComponentGroup_mk, ← UnitizationKOne.unitalEquiv_ofUnits (𝕜 := ℂ),
    MulEquiv.symm_apply_apply]

/-- **The boundary of the degree-one clutching function is the Bott class**: `δ [z] = β` in
`K⁰(S²)`. -/
@[simp] theorem sphereMilnorBoundary_ofUnits_circleCoordinateUnit :
    sphereMilnorBoundary (.ofMul (AlgebraicK1.ofUnits _ circleCoordinateUnit)) =
      sphereBottClass := by
  rw [milnorBoundary_ofMul isPushout_disc (isClosedEmbedding_circleToClosedBall zero_lt_one),
    AlgebraicK1.ofUnits_apply, AlgebraicK1.toStableComponentGroup_mk,
    sphereClutchingHom_mk_scalar_circleCoordinateUnit, toAdd_ofAdd]

/-- **Exchanging the two discs** of the Riemann sphere gives `-β`. -/
theorem milnorBoundary_flip_ofUnits_circleCoordinateUnit :
    milnorBoundary isPushout_disc.flip (.inr
      (ContinuousMap.surjective_compRightAlgHom_of_isClosedEmbedding ℂ
        (isClosedEmbedding_circleToClosedBall zero_lt_one)))
      (.ofMul (AlgebraicK1.ofUnits _ circleCoordinateUnit)) = -sphereBottClass := by
  rw [← sphereMilnorBoundary_ofUnits_circleCoordinateUnit]
  exact milnorBoundary_flip ..

end TauCeti.TopologicalKZero
