/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.FiniteRank.Realification

/-!
# Realification on topological `K⁰`

Regarding a complex bundle of rank `n` as a real bundle of rank `2n` is the bundle operation of the
continuous coordinate functor `TauCeti.CoordinateFunctor.realify`, which reads complex matrices in
real coordinates. On variable-rank atlases it is the additive functor
`TauCeti.CoordinateFunctor.atlasFunctor`, so it preserves Whitney sums and descends to an additive
homomorphism `TauCeti.TopologicalKZero.realify : K⁰(X) →+ KO⁰(X)` from complex to real `K⁰`, with
`realify [E] = [E_ℝ]` (`TauCeti.TopologicalKZero.realify_of`).

Realification doubles ranks (`TauCeti.TopologicalKZero.rankHom_realify`), sends the trivial
complex bundle of rank `r` to the trivial real bundle of rank `2r`
(`TauCeti.TopologicalKZero.realify_trivialHom`), and commutes with pullback along every continuous
map (`TauCeti.TopologicalKZero.pullback_realify`). The base is an arbitrary topological space and
ranks need not be bounded.

Realification is additive but not multiplicative: the realification of the trivial complex line is
the trivial real plane, so `realify 1 = 2 ≠ 1` whenever `X` is nonempty.

## Main definitions

* `TauCeti.TopologicalKZero.realify`: realification `K⁰(X) →+ KO⁰(X)`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2 and §3.1, for realification of complex
  bundles and the induced homomorphism `K(X) → KO(X)`.
-/

public section

namespace TauCeti.TopologicalKZero

open CategoryTheory FiniteRankAtlas

universe u w

variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Realification of variable-rank atlases is additive; in particular it preserves Whitney sums. -/
instance : (CoordinateFunctor.realify.atlasFunctor X).Additive :=
  CoordinateFunctor.realify.atlasFunctor_additive ContinuousLinearMap.realifyCoords_add

variable (X) in
/-- **Realification on `K⁰`.** The additive homomorphism from complex to real `K⁰` sending the
class of a complex bundle to the class of the underlying real bundle. -/
noncomputable def realify : TopologicalKZero ℂ X →+ TopologicalKZero ℝ X :=
  SplitK0.map (CoordinateFunctor.realify.atlasFunctor X)

/-- Realification sends the class of a complex bundle to the class of its realification. -/
@[simp]
theorem realify_of (A : FiniteRankAtlas ℂ X) :
    realify X (SplitK0.of A) = SplitK0.of (CoordinateFunctor.realify.mapAtlas A) :=
  SplitK0.map_of _ A

/-- Realification doubles ranks. -/
@[simp]
theorem rankHom_realify (a : TopologicalKZero ℂ X) :
    rankHom ℝ X (realify X a) = 2 • rankHom ℂ X a := by
  have h : (rankHom ℝ X).comp (realify X) = 2 • rankHom ℂ X :=
    SplitK0.hom_ext fun A ↦ LocallyConstant.ext fun x ↦ by
      rw [AddMonoidHom.comp_apply, realify_of, rankHom_of_apply, AddMonoidHom.smul_apply,
        LocallyConstant.smul_apply, rankHom_of_apply, CoordinateFunctor.rank_mapAtlas_apply,
        CoordinateFunctor.rank_realify, nsmul_eq_mul]
      push_cast
      ring
  exact DFunLike.congr_fun h a

/-- Realification sends the difference of trivial complex bundles of locally constant rank `r` to
the difference of trivial real bundles of rank `2 • r`. -/
@[simp]
theorem realify_trivialHom (r : LocallyConstant X ℤ) :
    realify X (trivialHom ℂ X r) = trivialHom ℝ X (2 • r) := by
  have h (s : LocallyConstant X ℕ) :
      SplitK0.of (CoordinateFunctor.realify.mapAtlas (trivial ℂ X s)) =
        (SplitK0.of (trivial ℝ X (s.map (fun n ↦ n + n))) : TopologicalKZero ℝ X) :=
    SplitK0.of_congr (CoordinateFunctor.realify.mapAtlasTrivialIso s)
  have hpos : (r.map Int.toNat).map (fun n ↦ n + n) = (2 • r).map Int.toNat :=
    LocallyConstant.ext fun x ↦ by
      simp only [LocallyConstant.map_apply, Function.comp_apply, LocallyConstant.smul_apply]
      rw [nsmul_eq_mul]
      omega
  have hneg : ((-r).map Int.toNat).map (fun n ↦ n + n) = (-(2 • r)).map Int.toNat :=
    LocallyConstant.ext fun x ↦ by
      simp only [LocallyConstant.map_apply, Function.comp_apply, LocallyConstant.coe_neg,
        Pi.neg_apply, LocallyConstant.smul_apply]
      rw [nsmul_eq_mul]
      omega
  rw [trivialHom_apply, trivialHom_apply, map_sub, realify_of, realify_of, h, h, hpos, hneg]

/-- Realification commutes with pullback along every continuous map. -/
@[simp]
theorem pullback_realify (f : C(X, Y)) (a : TopologicalKZero ℂ Y) :
    pullback ℝ f (realify Y a) = realify X (pullback ℂ f a) := by
  have h : (pullback ℝ f).comp (realify Y) = (realify X).comp (pullback ℂ f) :=
    SplitK0.hom_ext fun A ↦ by
      rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, realify_of, pullback_of, pullback_of,
        realify_of]
      exact SplitK0.of_congr (CoordinateFunctor.realify.pullbackMapAtlasIso f A).symm
  exact DFunLike.congr_fun h a

end TauCeti.TopologicalKZero
