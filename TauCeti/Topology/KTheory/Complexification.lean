/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.CoordinateFunctor.Ring
public import TauCeti.Topology.KTheory.Realification
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complexification

/-!
# Complexification on topological `K⁰`

Complexifying real bundles, `E ↦ ℂ ⊗_ℝ E`, is the bundle operation of the continuous coordinate
functor `TauCeti.CoordinateFunctor.complexify`, which regards real matrices as complex ones. It
preserves Whitney sums, tensor products and the trivial line, so it descends to a unital ring
homomorphism `TauCeti.TopologicalKZero.complexify : KO⁰(X) →+* K⁰(X)` from real to complex `K⁰`,
with `complexify [E] = [E_ℂ]` (`TauCeti.TopologicalKZero.complexify_of`). It preserves ranks, sends
trivial bundles to trivial bundles of the same rank, and commutes with pullback along every
continuous map.

The real bundle underlying `E_ℂ` is `E ⊕ E`, so complexification followed by realification
`TauCeti.TopologicalKZero.realify` is multiplication by two
(`TauCeti.TopologicalKZero.realify_complexify`). The base is an arbitrary topological space and
ranks need not be bounded.

## Main definitions

* `TauCeti.TopologicalKZero.complexify`: complexification `KO⁰(X) →+* K⁰(X)`.

## Main results

* `TauCeti.TopologicalKZero.realify_complexify`: `r (c a) = 2 a`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2 and §3.1, for the complexification of real
  bundles and the induced homomorphism `KO(X) → K(X)`.
-/

public section

namespace TauCeti.TopologicalKZero

open FiniteRankAtlas

universe u w

variable {X : Type u} {Y : Type w} [TopologicalSpace X] [TopologicalSpace Y]

variable (X) in
/-- **Complexification on `K⁰`.** The unital ring homomorphism from real to complex `K⁰` sending the
class of a real bundle to the class of its complexification. -/
noncomputable def complexify : TopologicalKZero ℝ X →+* TopologicalKZero ℂ X :=
  CoordinateFunctor.complexify.kZeroRingHom X (CoordinateFunctor.rank_complexify 1)
    fun A D ↦ ⟨complexifyTensorIso A D⟩

/-- Complexification on `K⁰` is the map `TauCeti.CoordinateFunctor.kZeroMap` induced by the
coordinate functor `TauCeti.CoordinateFunctor.complexify`. -/
theorem complexify_eq_kZeroMap (a : TopologicalKZero ℝ X) :
    complexify X a = CoordinateFunctor.complexify.kZeroMap X a :=
  CoordinateFunctor.complexify.kZeroRingHom_apply X _ _ a

/-- Complexification sends the class of a real bundle to the class of its complexification. -/
@[simp]
theorem complexify_of (A : FiniteRankAtlas ℝ X) :
    complexify X (SplitK0.of A) = SplitK0.of (CoordinateFunctor.complexify.mapAtlas A) :=
  (complexify_eq_kZeroMap _).trans (CoordinateFunctor.complexify.kZeroMap_of A)

/-- Complexification preserves ranks. -/
@[simp]
theorem rankHom_complexify (a : TopologicalKZero ℝ X) :
    rankHom ℂ X (complexify X a) = rankHom ℝ X a := by
  rw [complexify_eq_kZeroMap, CoordinateFunctor.complexify.rankHom_kZeroMap 1
    (fun n ↦ (CoordinateFunctor.rank_complexify n).trans (one_mul n).symm), one_smul]

/-- Complexification sends the difference of trivial real bundles of locally constant rank `r` to
the difference of trivial complex bundles of rank `r`. -/
@[simp]
theorem complexify_trivialHom (r : LocallyConstant X ℤ) :
    complexify X (trivialHom ℝ X r) = trivialHom ℂ X r := by
  rw [complexify_eq_kZeroMap, CoordinateFunctor.complexify.kZeroMap_trivialHom 1
    (fun n ↦ (CoordinateFunctor.rank_complexify n).trans (one_mul n).symm), one_smul]

/-- Complexification commutes with pullback along every continuous map. -/
@[simp]
theorem pullback_complexify (f : C(X, Y)) (a : TopologicalKZero ℝ Y) :
    pullback ℂ f (complexify Y a) = complexify X (pullback ℝ f a) := by
  rw [complexify_eq_kZeroMap, complexify_eq_kZeroMap, CoordinateFunctor.pullback_kZeroMap]

/-- **Realification after complexification is multiplication by two**: the real bundle underlying
the complexification of `E` is `E ⊕ E`. -/
@[simp]
theorem realify_complexify (a : TopologicalKZero ℝ X) : realify X (complexify X a) = 2 • a := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | of A =>
    rw [complexify_of, realify_of, SplitK0.of_congr (realifyComplexifyIso A), of_whitneySum,
      two_nsmul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | neg a ha => simp only [map_neg, ha, smul_neg]

end TauCeti.TopologicalKZero
