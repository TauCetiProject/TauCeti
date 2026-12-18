/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.CoordinateFunctor
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Realification

/-!
# Realification on topological `K⁰`

Regarding a complex bundle of rank `n` as a real bundle of rank `2n` is the bundle operation of the
continuous coordinate functor `TauCeti.CoordinateFunctor.realify`, which reads complex matrices in
real coordinates. On variable-rank atlases it is the additive functor
`TauCeti.CoordinateFunctor.atlasFunctor`, so it preserves Whitney sums and descends to an additive
homomorphism `TauCeti.TopologicalKZero.realify : K⁰(X) →+ KO⁰(X)` from complex to real `K⁰`, with
`realify [E] = [E_ℝ]` (`TauCeti.TopologicalKZero.realify_of`). This is the homomorphism
`TauCeti.CoordinateFunctor.kZeroMap` of the coordinate functor `TauCeti.CoordinateFunctor.realify`,
and the properties below are those of `TauCeti.CoordinateFunctor.kZeroMap` with ranks doubled.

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

universe u w

variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- **Realification on `K⁰`.** The additive homomorphism from complex to real `K⁰` sending the
class of a complex bundle to the class of the underlying real bundle. -/
noncomputable def realify : TopologicalKZero ℂ X →+ TopologicalKZero ℝ X :=
  CoordinateFunctor.realify.kZeroMap X

/-- Realification sends the class of a complex bundle to the class of its realification. -/
@[simp]
theorem realify_of (A : FiniteRankAtlas ℂ X) :
    realify X (SplitK0.of A) = SplitK0.of (CoordinateFunctor.realify.mapAtlas A) :=
  CoordinateFunctor.realify.kZeroMap_of A

/-- Realification doubles ranks. -/
@[simp]
theorem rankHom_realify (a : TopologicalKZero ℂ X) :
    rankHom ℝ X (realify X a) = 2 • rankHom ℂ X a :=
  CoordinateFunctor.realify.rankHom_kZeroMap 2 (fun n ↦ (two_mul n).symm) a

/-- Realification sends the difference of trivial complex bundles of locally constant rank `r` to
the difference of trivial real bundles of rank `2 • r`. -/
@[simp]
theorem realify_trivialHom (r : LocallyConstant X ℤ) :
    realify X (trivialHom ℂ X r) = trivialHom ℝ X (2 • r) :=
  CoordinateFunctor.realify.kZeroMap_trivialHom 2 (fun n ↦ (two_mul n).symm) r

/-- Realification commutes with pullback along every continuous map. -/
@[simp]
theorem pullback_realify (f : C(X, Y)) (a : TopologicalKZero ℂ Y) :
    pullback ℝ f (realify Y a) = realify X (pullback ℂ f a) :=
  CoordinateFunctor.realify.pullback_kZeroMap f a

end TauCeti.TopologicalKZero
