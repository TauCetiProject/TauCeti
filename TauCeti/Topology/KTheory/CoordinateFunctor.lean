/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.KTheory.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateFunctor

/-!
# Continuous coordinate functors on topological `K⁰`

A continuous coordinate functor `Φ : TauCeti.CoordinateFunctor 𝕜 𝕜'` whose bundle operation
`TauCeti.CoordinateFunctor.atlasFunctor` on variable-rank atlases is additive preserves Whitney
sums, so it descends to an additive homomorphism
`TauCeti.CoordinateFunctor.kZeroMap : K⁰(X; 𝕜) →+ K⁰(X; 𝕜')` with `Φ.kZeroMap X [E] = [Φ E]`
(`TauCeti.CoordinateFunctor.kZeroMap_of`). It commutes with pullback along every continuous map
(`TauCeti.CoordinateFunctor.pullback_kZeroMap`). When `Φ` multiplies ranks by a natural number
`c`, so does `Φ.kZeroMap X` (`TauCeti.CoordinateFunctor.rankHom_kZeroMap`), and it sends the
difference of trivial bundles of locally constant rank `r` to that of rank `c • r`
(`TauCeti.CoordinateFunctor.kZeroMap_trivialHom`). Realification (`c = 2`), conjugation and
complexification (`c = 1`) are of this form. The base is an arbitrary topological space and ranks
need not be bounded.

## Main definitions

* `TauCeti.CoordinateFunctor.kZeroMap`: the additive map `K⁰(X; 𝕜) →+ K⁰(X; 𝕜')` induced by `Φ`.

## Main results

* `TauCeti.CoordinateFunctor.kZeroMap_of`: the image of the class of a bundle.
* `TauCeti.CoordinateFunctor.rankHom_kZeroMap`, `TauCeti.CoordinateFunctor.kZeroMap_trivialHom`
  and `TauCeti.CoordinateFunctor.pullback_kZeroMap`: compatibility with rank, trivial bundles and
  pullback.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2 and §2.1, for bundle operations induced by
  continuous functors and the homomorphisms they induce on `K(X)`.
-/

public section

namespace TauCeti.CoordinateFunctor

open CategoryTheory FiniteRankAtlas TopologicalKZero

universe u v w z

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {𝕜' : Type w} [NontriviallyNormedField 𝕜']
  (Φ : CoordinateFunctor 𝕜 𝕜') {X : Type u} {Y : Type z} [TopologicalSpace X] [TopologicalSpace Y]

section

variable [(Φ.atlasFunctor X).Additive]

variable (X) in
/-- **A coordinate functor on `K⁰`.** The additive homomorphism `K⁰(X; 𝕜) →+ K⁰(X; 𝕜')` sending
the class of a bundle to the class of its image under the bundle operation of `Φ`. -/
noncomputable def kZeroMap : TopologicalKZero 𝕜 X →+ TopologicalKZero 𝕜' X :=
  SplitK0.map (Φ.atlasFunctor X)

/-- `Φ.kZeroMap X` sends the class of a bundle to the class of its image under `Φ`. -/
@[simp]
theorem kZeroMap_of (A : FiniteRankAtlas 𝕜 X) :
    Φ.kZeroMap X (SplitK0.of A) = SplitK0.of (Φ.mapAtlas A) :=
  SplitK0.map_of _ A

/-- When `Φ` multiplies ranks by `c`, so does `Φ.kZeroMap X`. -/
theorem rankHom_kZeroMap (c : ℕ) (hΦ : ∀ n, Φ.rank n = c * n) (a : TopologicalKZero 𝕜 X) :
    rankHom 𝕜' X (Φ.kZeroMap X a) = c • rankHom 𝕜 X a := by
  induction a using SplitK0.induction_on with
  | zero => rw [map_zero, map_zero, map_zero, smul_zero]
  | of A =>
    ext x
    simp only [kZeroMap_of, rankHom_of_apply, LocallyConstant.smul_apply, rank_mapAtlas_apply, hΦ]
    rw [nsmul_eq_mul, Nat.cast_mul]
  | add a b ha hb => simp only [map_add, ha, hb, smul_add]
  | neg a ha => simp only [map_neg, ha, smul_neg]

/-- Multiplying a locally constant integer by `c` multiplies its positive part by `c`. -/
private theorem map_toNat_nsmul (c : ℕ) (s : LocallyConstant X ℤ) :
    (s.map Int.toNat).map (c * ·) = (c • s).map Int.toNat :=
  LocallyConstant.ext fun x ↦ by
    simp only [LocallyConstant.map_apply, Function.comp_apply, LocallyConstant.smul_apply]
    rw [nsmul_eq_mul]
    rcases le_total 0 (s x) with h | h
    · rw [Int.toNat_mul (Int.natCast_nonneg c) h, Int.toNat_natCast]
    · rw [Int.toNat_eq_zero.2 h, Int.toNat_eq_zero.2 (Int.mul_nonpos_of_nonneg_of_nonpos
        (Int.natCast_nonneg c) h), mul_zero]

/-- When `Φ` multiplies ranks by `c`, `Φ.kZeroMap X` sends the difference of trivial bundles of
locally constant rank `r` to the difference of trivial bundles of rank `c • r`. -/
theorem kZeroMap_trivialHom (c : ℕ) (hΦ : ∀ n, Φ.rank n = c * n) (r : LocallyConstant X ℤ) :
    Φ.kZeroMap X (trivialHom 𝕜 X r) = trivialHom 𝕜' X (c • r) := by
  have h (s : LocallyConstant X ℤ) :
      Φ.kZeroMap X (SplitK0.of (trivial 𝕜 X (s.map Int.toNat))) =
        SplitK0.of (trivial 𝕜' X ((c • s).map Int.toNat)) := by
    rw [kZeroMap_of, SplitK0.of_congr (Φ.mapAtlasTrivialIso _), funext hΦ, map_toNat_nsmul]
  rw [trivialHom_apply, trivialHom_apply, map_sub, h, h, smul_neg]

end

/-- `Φ.kZeroMap` commutes with pullback along every continuous map. -/
@[simp]
theorem pullback_kZeroMap [(Φ.atlasFunctor X).Additive] [(Φ.atlasFunctor Y).Additive]
    (f : C(X, Y)) (a : TopologicalKZero 𝕜 Y) :
    pullback 𝕜' f (Φ.kZeroMap Y a) = Φ.kZeroMap X (pullback 𝕜 f a) := by
  induction a using SplitK0.induction_on with
  | zero => simp only [map_zero]
  | of A =>
    rw [kZeroMap_of, pullback_of, pullback_of, kZeroMap_of]
    exact SplitK0.of_congr (Φ.pullbackMapAtlasIso f A).symm
  | add a b ha hb => simp only [map_add, ha, hb]
  | neg a ha => simp only [map_neg, ha]

end TauCeti.CoordinateFunctor
