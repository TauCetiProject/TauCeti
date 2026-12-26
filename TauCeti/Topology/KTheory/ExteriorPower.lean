/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.GrothendieckGroup.Monoidal.Lambda
public import TauCeti.RingTheory.LambdaRing.LocallyConstant
public import TauCeti.Topology.KTheory.Ring
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.ExteriorPower
import TauCeti.Topology.LocallyConstant.Algebra

/-!
# Exterior-power operations on topological `K⁰`

The exterior powers of a finite-rank vector bundle satisfy `⋀⁰ E ≅ 1`, `⋀¹ E ≅ E` and

```text
⋀ⁿ (E ⊕ F) ≅ ⨁ i + j = n, ⋀ⁱ E ⊗ ⋀ʲ F
```

(`TauCeti.FiniteRankAtlas.exteriorPowerWhitneySumIso`). In `K⁰(X)` the series
`λ_t [E] = ∑ₙ [⋀ⁿ E] tⁿ` therefore has constant coefficient `1` and turns Whitney sums into
products. It extends to virtual classes by formal inversion,
`λ_t ([E] - [F]) = λ_t [E] / λ_t [F]`, and the coefficients of the extension are the operations
`λⁿ` of a pre-λ structure on `K⁰(X)`, `TauCeti.TopologicalKZero.exteriorLambda 𝕜 X`. Its sum law
`λⁿ (a + b) = ∑ i + j = n, λⁱ a λʲ b` is `TauCeti.PreLambdaStructure.lambda_add`.

The class of a bundle of rank at most one is a line element, `λ_t [L] = 1 + [L] t`. The rank
`K⁰(X) → LocallyConstant X ℤ` and its section by trivial bundles commute with the operations, where
`λⁿ` of a locally constant integer function `r` is the pointwise binomial coefficient
`x ↦ (r x choose n)`. Pullback along every continuous map commutes with the operations.

The base is an arbitrary topological space, ranks need not be bounded, and the scalars are any
nontrivially normed field, so the operations are defined on real and on complex `K⁰`.

## Main definitions

* `TauCeti.TopologicalKZero.exteriorLambda 𝕜 X`: the exterior pre-λ structure on `K⁰(X)`.
* `TauCeti.TopologicalKZero.rankLambdaHom 𝕜 X`: the rank, as a morphism to the pointwise binomial
  structure on `LocallyConstant X ℤ`.
* `TauCeti.TopologicalKZero.trivialLambdaHom 𝕜 X`: its section by trivial bundles, as a morphism of
  pre-λ structures.
* `TauCeti.TopologicalKZero.pullbackLambdaHom 𝕜 f`: pullback along `f`, as a morphism of pre-λ
  structures.

## Main results

* `TauCeti.TopologicalKZero.of_exteriorPower_zero` and
  `TauCeti.TopologicalKZero.of_exteriorPower_one`: `[⋀⁰ E] = 1` and `[⋀¹ E] = [E]`.
* `TauCeti.TopologicalKZero.exteriorLambda_lambda_of`: `λⁿ [E] = [⋀ⁿ E]`.
* `TauCeti.TopologicalKZero.eq_exteriorLambda`: this determines the pre-λ structure.
* `TauCeti.TopologicalKZero.exteriorLambda_lambda_of_eq_zero_of_rank_lt`: `λⁿ [E] = 0` when
  `n` exceeds the rank of `E` at every point.
* `TauCeti.TopologicalKZero.isLine_exteriorLambda_of_rank_le_one`: classes of bundles of rank at
  most one are line elements.
* `TauCeti.TopologicalKZero.pullback_exteriorLambda_lambda`: `f* (λⁿ a) = λⁿ (f* a)`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §3.1, for the operations `λⁿ` and the total
  exterior power `λ_t` on `K(X)`.
* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), §2.3, for the sum formula
  and `λ_t`.
-/

public section

namespace TauCeti.TopologicalKZero

open CategoryTheory CategoryTheory.Limits FiniteRankAtlas PowerSeries

universe u v w

variable (𝕜 : Type v) [NontriviallyNormedField 𝕜] (X : Type u) [TopologicalSpace X]

/-! ### The operations -/

variable {𝕜 X} in
/-- The class of the zeroth exterior power is `1`. -/
@[simp]
theorem of_exteriorPower_zero (A : FiniteRankAtlas 𝕜 X) :
    (SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 0).mapAtlas A) : TopologicalKZero 𝕜 X) = 1 :=
  (SplitK0.of_congr (exteriorPowerZeroIso A)).trans SplitK0.one_def.symm

variable {𝕜 X} in
/-- The class of the first exterior power is the class of the bundle. -/
@[simp]
theorem of_exteriorPower_one (A : FiniteRankAtlas 𝕜 X) :
    (SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 1).mapAtlas A) : TopologicalKZero 𝕜 X) =
      SplitK0.of A :=
  SplitK0.of_congr (exteriorPowerOneIso A)

variable {𝕜 X} in
/-- The sum formula: `[⋀ⁿ (E ⊕ F)] = ∑ i + j = n, [⋀ⁱ E] [⋀ʲ F]`. -/
theorem of_exteriorPower_whitneySum (n : ℕ) (A D : FiniteRankAtlas 𝕜 X) :
    (SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas (whitneySum A D)) :
        TopologicalKZero 𝕜 X) =
      ∑ p ∈ Finset.antidiagonal n,
        SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 p.1).mapAtlas A) *
          SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 p.2).mapAtlas D) := by
  rw [← SplitK0.of_congr (exteriorPowerWhitneySumIso n A D), SplitK0.of_biproduct,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j ↦
      (SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 i).mapAtlas A) *
        SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 j).mapAtlas D) : TopologicalKZero 𝕜 X)),
    ← Fin.sum_univ_eq_sum_range]
  simp only [SplitK0.of_mul_of]

/-- **The exterior pre-λ structure on topological `K⁰`**: `λⁿ [E] = [⋀ⁿ E]` on the class of a vector
bundle `E`, extended to virtual classes by the sum law `λ_t (a + b) = λ_t a λ_t b`. -/
noncomputable def exteriorLambda : PreLambdaStructure (TopologicalKZero 𝕜 X) :=
  SplitK0.preLambda (fun n A ↦ SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas A))
    (fun n _ _ e ↦ SplitK0.of_congr
      (((CoordinateFunctor.exteriorPower 𝕜 n).atlasFunctor X).mapIso e))
    of_exteriorPower_zero of_exteriorPower_one
    fun n A D ↦ (SplitK0.of_congr (((CoordinateFunctor.exteriorPower 𝕜 n).atlasFunctor X).mapIso
      (biprodIsoWhitneySum A D))).trans (of_exteriorPower_whitneySum n A D)

variable {𝕜 X}

/-- The exterior operations on the class of a bundle are the classes of its exterior powers. -/
@[simp]
theorem exteriorLambda_lambda_of (n : ℕ) (A : FiniteRankAtlas 𝕜 X) :
    (exteriorLambda 𝕜 X).lambda n (SplitK0.of A) =
      SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas A) :=
  SplitK0.preLambda_lambda_of _ _ _ _ _ n A

/-- The total exterior operation on the class of a bundle: `λ_t [E] = ∑ₙ [⋀ⁿ E] tⁿ`. -/
theorem totalSeries_exteriorLambda_of (A : FiniteRankAtlas 𝕜 X) :
    (exteriorLambda 𝕜 X).totalSeries (SplitK0.of A) =
      PowerSeries.mk fun n ↦ SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas A) := by
  ext n
  simp

/-- The exterior pre-λ structure is the only pre-λ structure on `K⁰(X)` whose operations on the
class of every bundle are the classes of its exterior powers. -/
theorem eq_exteriorLambda {Λ : PreLambdaStructure (TopologicalKZero 𝕜 X)}
    (h : ∀ n (A : FiniteRankAtlas 𝕜 X),
      Λ.lambda n (SplitK0.of A) = SplitK0.of ((CoordinateFunctor.exteriorPower 𝕜 n).mapAtlas A)) :
    Λ = exteriorLambda 𝕜 X :=
  SplitK0.eq_preLambda _ _ _ _ _ h

/-- The exterior operations vanish above the rank: `λⁿ [E] = 0` when `n` exceeds the rank of `E` at
every point. -/
theorem exteriorLambda_lambda_of_eq_zero_of_rank_lt {n : ℕ} {A : FiniteRankAtlas 𝕜 X}
    (h : ∀ x, A.rank x < n) : (exteriorLambda 𝕜 X).lambda n (SplitK0.of A) = 0 := by
  rw [exteriorLambda_lambda_of]
  exact SplitK0.of_eq_zero_of_isZero (isZero_mapAtlas_exteriorPower_iff.2 h)

/-- The class of a bundle of rank at most one at every point is a line element:
`λ_t [L] = 1 + [L] t`. -/
theorem isLine_exteriorLambda_of_rank_le_one {A : FiniteRankAtlas 𝕜 X} (h : ∀ x, A.rank x ≤ 1) :
    (exteriorLambda 𝕜 X).IsLine (SplitK0.of A) :=
  (PreLambdaStructure.isLine_iff _).2 fun _ hn ↦
    exteriorLambda_lambda_of_eq_zero_of_rank_lt fun x ↦ (h x).trans_lt hn

variable (𝕜 X) in
/-- The unit of `K⁰(X)`, the class of the trivial line, is a line element: `λ_t 1 = 1 + t`. -/
@[simp]
theorem isLine_exteriorLambda_one : (exteriorLambda 𝕜 X).IsLine 1 := by
  rw [one_def]
  exact isLine_exteriorLambda_of_rank_le_one fun x ↦ by simp

/-! ### The rank and trivial bundles -/

variable (𝕜 X) in
/-- The rank `K⁰(X) →+* LocallyConstant X ℤ` is a morphism from the exterior pre-λ structure to the
pointwise binomial structure: the rank of `λⁿ a` at `x` is `(rank a x choose n)`. -/
noncomputable def rankLambdaHom : PreLambdaHom (exteriorLambda 𝕜 X)
    ((PreLambdaStructure.binomial ℤ).locallyConstant X) :=
  PreLambdaHom.ofClosure (rankRingHom 𝕜 X) SplitK0.closure_range_of <| by
    rintro _ ⟨A, rfl⟩
    ext n x
    simp [Ring.choose_natCast]

@[simp]
theorem coe_rankLambdaHom : ⇑(rankLambdaHom 𝕜 X) = rankHom 𝕜 X :=
  (PreLambdaHom.coe_ofClosure _ _ _).trans (funext rankRingHom_apply)

/-- The rank of `λⁿ a` at `x` is the binomial coefficient `(rank a x choose n)`. -/
@[simp]
theorem rankHom_exteriorLambda_lambda_apply (n : ℕ) (a : TopologicalKZero 𝕜 X) (x : X) :
    rankHom 𝕜 X ((exteriorLambda 𝕜 X).lambda n a) x = Ring.choose (rankHom 𝕜 X a x) n := by
  rw [← coe_rankLambdaHom, PreLambdaHom.map_lambda]
  simp

variable (𝕜 X) in
/-- The section of the rank by trivial bundles is a morphism from the pointwise binomial structure
to the exterior pre-λ structure: `⋀ⁿ` of the trivial bundle of rank `r` is the trivial bundle of
rank `x ↦ (r x choose n)`. -/
noncomputable def trivialLambdaHom :
    PreLambdaHom ((PreLambdaStructure.binomial ℤ).locallyConstant X) (exteriorLambda 𝕜 X) :=
  PreLambdaHom.ofClosure (trivialRingHom 𝕜 X) LocallyConstant.closure_range_map_natCast <| by
    rintro _ ⟨r, rfl⟩
    ext n
    have h : ((PreLambdaStructure.binomial ℤ).locallyConstant X).lambda n (r.map (↑)) =
        (r.map (·.choose n)).map (↑) :=
      LocallyConstant.ext fun x ↦ by simp [Ring.choose_natCast]
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries, h,
      trivialRingHom_apply, trivialHom_map_natCast, exteriorLambda_lambda_of]
    exact (SplitK0.of_congr ((CoordinateFunctor.exteriorPower 𝕜 n).mapAtlasTrivialIso r)).symm

@[simp]
theorem coe_trivialLambdaHom : ⇑(trivialLambdaHom 𝕜 X) = trivialHom 𝕜 X :=
  (PreLambdaHom.coe_ofClosure _ _ _).trans (funext trivialRingHom_apply)

/-- The exterior operations on the class of a trivial bundle are pointwise binomial coefficients:
`λⁿ` of the class of rank `r` is the class of rank `x ↦ (r x choose n)`. -/
@[simp]
theorem exteriorLambda_lambda_trivialHom (n : ℕ) (r : LocallyConstant X ℤ) :
    (exteriorLambda 𝕜 X).lambda n (trivialHom 𝕜 X r) =
      trivialHom 𝕜 X (((PreLambdaStructure.binomial ℤ).locallyConstant X).lambda n r) := by
  rw [← coe_trivialLambdaHom, PreLambdaHom.map_lambda]

variable (𝕜 X) in
/-- Trivial bundles split the rank as morphisms of pre-λ structures. -/
@[simp]
theorem rankLambdaHom_comp_trivialLambdaHom :
    (rankLambdaHom 𝕜 X).comp (trivialLambdaHom 𝕜 X) = PreLambdaHom.id _ :=
  PreLambdaHom.ext fun r ↦ by simp

/-- The Adams operations `ψᵏ`, `k ≥ 1`, of the exterior pre-λ structure fix the classes of trivial
bundles. -/
@[simp]
theorem adams_trivialHom {k : ℕ} (hk : k ≠ 0) (r : LocallyConstant X ℤ) :
    (exteriorLambda 𝕜 X).adams k (trivialHom 𝕜 X r) = trivialHom 𝕜 X r := by
  rw [← coe_trivialLambdaHom, ← PreLambdaHom.map_adams,
    PreLambdaStructure.binomial_locallyConstant_adams_apply hk]

/-! ### Pullback -/

variable {Y : Type w} [TopologicalSpace Y]

variable (𝕜) in
/-- **Pullback is a morphism of exterior pre-λ structures**, since `f* (⋀ⁿ E) ≅ ⋀ⁿ (f* E)`. -/
noncomputable def pullbackLambdaHom (f : C(X, Y)) :
    PreLambdaHom (exteriorLambda 𝕜 Y) (exteriorLambda 𝕜 X) :=
  PreLambdaHom.ofClosure (pullbackRingHom 𝕜 f) SplitK0.closure_range_of <| by
    rintro _ ⟨A, rfl⟩
    ext n
    simp only [coeff_map, PreLambdaStructure.coeff_totalSeries,
      pullbackRingHom_apply, pullback_of, exteriorLambda_lambda_of]
    exact (SplitK0.of_congr ((CoordinateFunctor.exteriorPower 𝕜 n).pullbackMapAtlasIso f A)).symm

@[simp]
theorem coe_pullbackLambdaHom (f : C(X, Y)) : ⇑(pullbackLambdaHom 𝕜 f) = pullback 𝕜 f :=
  (PreLambdaHom.coe_ofClosure _ _ _).trans (funext (pullbackRingHom_apply f))

/-- The exterior operations commute with pullback. -/
@[simp]
theorem pullback_exteriorLambda_lambda (f : C(X, Y)) (n : ℕ) (a : TopologicalKZero 𝕜 Y) :
    pullback 𝕜 f ((exteriorLambda 𝕜 Y).lambda n a) =
      (exteriorLambda 𝕜 X).lambda n (pullback 𝕜 f a) := by
  rw [← coe_pullbackLambdaHom, PreLambdaHom.map_lambda]

end TauCeti.TopologicalKZero
