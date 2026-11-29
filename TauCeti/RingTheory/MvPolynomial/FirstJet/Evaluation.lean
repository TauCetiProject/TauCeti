/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Rank
public import TauCeti.LinearAlgebra.HermiteInterpolation
public import TauCeti.RingTheory.MvPolynomial.HasseDeriv.JetEvaluation
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.NormNum
import TauCeti.Algebra.MvPolynomial.Equiv
import TauCeti.Data.Finsupp.Weight
import TauCeti.LinearAlgebra.Pi
import TauCeti.Logic.Function.Basic
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Interpolation of values and first derivatives by bounded-degree polynomials

Let `P : ι → σ → R` be a family of points and `d` a degree bound. The first-jet map
`TauCeti.firstJetMap P d` sends a polynomial `f` of total degree at most `d` to the family of its
values `f (P i)` and first partial derivatives `∂ⱼ f (P i)` at the points, with the rows of a
point indexed by `Option σ`: `none` selects the value and `some j` the `j`-th partial derivative.
It is the jet evaluation map `MvPolynomial.jetEval` with the Hasse derivative orders `0` and `eⱼ`
at each point. The family `P` is *well poised* in degree `d`, `TauCeti.WellPoised P d`, when every
prescription of values and first derivatives at the points is attained, that is, when the first-jet
map is surjective. This is Hermite interpolation with double points in several variables.

Surjectivity splits into two steps: the values can be prescribed, by
`TauCeti.firstJetValueMap`, and the derivatives of the polynomials vanishing at the points can be
prescribed, by `TauCeti.firstJetDerivMap` on the kernel of the value map. In the monomial
coordinates of `MvPolynomial.basisRestrictTotalDegree` the first-jet map is represented by the
matrix `TauCeti.firstJetMatrix P d`, the jet matrix `MvPolynomial.jetMatrix` of these orders,
whose `(i, none)` row lists the values `P i ^ α` of the monomials and whose `(i, some j)` row lists
their derivatives `αⱼ P i ^ (α - eⱼ)`. Its rank equals
`Module.finrank R (LinearMap.range (firstJetMap P d))`
(`TauCeti.rank_firstJetMatrix_eq_finrank_range`). Over a commutative semiring satisfying
`StrongRankCondition`, the rank is bounded above by
`min ((d + card σ).choose (card σ)) (card ι * (card σ + 1))` and well-poisedness requires
`card ι * (card σ + 1) ≤ (d + card σ).choose (card σ)` (already under `RankCondition`); over a
field, well-poisedness is full row rank `|ι| (|σ| + 1)`.

In one variable (`[Unique σ]`), identifying `firstJetMap P d` with `Polynomial.hasseJet` of
uniform multiplicity `2` via `MvPolynomial.uniqueAlgEquiv` yields Hermite interpolation for
double points: over a commutative ring with unit node differences, `firstJetMap P d` is injective
when `d + 1 ≤ 2 * card ι` and surjective when `2 * card ι ≤ d + 1`; under `[StrongRankCondition R]`
for unit node differences (and over any integral domain for injective `P`, see
`TauCeti.rank_firstJetMatrix_univariate` in `TauCeti.RingTheory.MvPolynomial.FirstJet.Rank`),
`firstJetMatrix P d` has exact rank `min (d + 1) (2 * card ι)`.

## Main definitions

* `TauCeti.firstJetMap P d`: values and first partial derivatives at the points `P i` of the
  polynomials of total degree at most `d`.
* `TauCeti.firstJetValueMap P d`, `TauCeti.firstJetDerivMap P d`: its value rows, and its
  derivative rows on the polynomials vanishing at every point.
* `TauCeti.firstJetMatrix P d`: the monomial matrix of the first-jet map.
* `TauCeti.WellPoised P d`: the first-jet map is surjective.
* `TauCeti.firstJetRowsEquivFinTwo`: reindexes the rows of a univariate first jet from `Option σ`
  to `Fin 2`.

## Main results

* `TauCeti.mem_ker_firstJetMap`: characterization of `LinearMap.ker (firstJetMap P d)`.
* `TauCeti.firstJetMap_map`, `TauCeti.firstJetMatrix_map`: base-change naturality for the
  first-jet map and matrix.
* `TauCeti.firstJetMap_surjective_iff`: the first-jet map is onto iff the value map is onto and
  the derivative map on its kernel is onto.
* `TauCeti.toMatrix_firstJetMap`, `TauCeti.toLin_firstJetMatrix`,
  `TauCeti.firstJetMatrix_mulVec`, `TauCeti.firstJetMatrix_mulVec_comp_equivFun`,
  `TauCeti.firstJetMap_injective_iff_mulVec_injective`,
  `TauCeti.firstJetMap_surjective_iff_mulVec_surjective`: `firstJetMatrix P d` is the matrix of
  the uncurried first-jet map in the monomial basis.
* `TauCeti.rank_firstJetMatrix_eq_finrank_range`, `TauCeti.rank_firstJetMatrix_comp_equiv`:
  matrix rank equals range `finrank` and is invariant under reindexing.
* `TauCeti.rank_firstJetMatrix_le`, `TauCeti.WellPoised.rank_firstJetMatrix`,
  `TauCeti.WellPoised.card_mul_le_choose`: rank bounds over `StrongRankCondition` / `RankCondition`
  semirings.
* `TauCeti.wellPoised_iff`, `TauCeti.wellPoised_iff_rank`: well-poisedness and, over a field,
  its full-row-rank characterization.
* `TauCeti.firstJetMap_comp`, `TauCeti.firstJetValueMap_comp`, `TauCeti.firstJetDerivMap_comp`,
  `TauCeti.WellPoised.mono`, `TauCeti.WellPoised.comp_injective`,
  `TauCeti.wellPoised_comp_equiv`, `TauCeti.WellPoised.injective`,
  `TauCeti.wellPoised_of_isEmpty`, `TauCeti.wellPoised_of_subsingleton`,
  `TauCeti.not_wellPoised_zero`: structural properties and small-tuple characterizations of
  well-poisedness.
* `TauCeti.firstJetRowsEquivFinTwo_comp_firstJetMap`, `TauCeti.firstJetMap_injective_of_unique`,
  `TauCeti.wellPoised_of_unique`, `TauCeti.rank_firstJetMatrix_of_unique`,
  `TauCeti.wellPoised_iff_of_unique`, `TauCeti.wellPoised_iff_of_unique_of_injective`: univariate
  double-point Hermite interpolation and exact rank `min (d + 1) (2 * card ι)`.

## References

* J.-M. Couveignes, *Enumerating number fields*, Ann. of Math. 192 (2020), no. 2, 487–497, §3.
* M. C. Brambilla and G. Ottaviani, *On the Alexander–Hirschowitz Theorem*, J. Pure Appl. Algebra
  212 (2008), 1229–1251 (arXiv:math/0701409v2), §§1–2.
-/

public section

namespace TauCeti

open Matrix MvPolynomial

open scoped Matrix

variable {ι κ σ R S : Type*}

section CommSemiring

variable [CommSemiring R] (P : ι → σ → R) (d : ℕ)

/-- The first-jet map of the points `P i` in degree `d`: a polynomial `f` of total degree at
most `d` is sent to the family whose `(i, none)` entry is the value `f (P i)` and whose
`(i, some j)` entry is the partial derivative `∂ⱼ f (P i)`. It is `MvPolynomial.jetEval` with the
Hasse derivative orders `0` and `eⱼ`, curried in the row index. -/
noncomputable def firstJetMap : restrictTotalDegree σ R d →ₗ[R] ι → Option σ → R :=
  (LinearEquiv.curry R R ι (Option σ)).toLinearMap ∘ₗ
    jetEval {s : σ →₀ ℕ | s.degree ≤ d} (fun z ↦ P z.1) (fun z ↦ z.2.elim 0 (Finsupp.single · 1)) ∘ₗ
      (LinearEquiv.ofEq _ _ (restrictTotalDegree_eq_restrictSupport σ R d)).toLinearMap

/-- Defining equation of `firstJetMap` in terms of `MvPolynomial.jetEval`. -/
theorem firstJetMap_def :
    firstJetMap P d =
      (LinearEquiv.curry R R ι (Option σ)).toLinearMap ∘ₗ
        jetEval {s : σ →₀ ℕ | s.degree ≤ d} (fun z ↦ P z.1)
          (fun z ↦ z.2.elim 0 (Finsupp.single · 1)) ∘ₗ
        (LinearEquiv.ofEq _ _ (restrictTotalDegree_eq_restrictSupport σ R d)).toLinearMap :=
  (rfl)

/-- The value row of the first jet at a point. -/
@[simp]
theorem firstJetMap_apply_none (f : restrictTotalDegree σ R d) (i : ι) :
    firstJetMap P d f i none = eval (P i) (f : MvPolynomial σ R) := by
  simp [firstJetMap]

/-- The `j`-th derivative row of the first jet at a point. -/
@[simp]
theorem firstJetMap_apply_some (f : restrictTotalDegree σ R d) (i : ι) (j : σ) :
    firstJetMap P d f i (some j) = eval (P i) (pderiv j (f : MvPolynomial σ R)) := by
  simp [firstJetMap]

/-- A bounded polynomial lies in `LinearMap.ker (firstJetMap P d)` if and only if its value and
all first partial derivatives vanish at every point `P i`. -/
theorem mem_ker_firstJetMap {P : ι → σ → R} {d : ℕ} {f : restrictTotalDegree σ R d} :
    f ∈ LinearMap.ker (firstJetMap P d) ↔
      ∀ i, eval (P i) (f : MvPolynomial σ R) = 0 ∧
        ∀ j, eval (P i) (pderiv j (f : MvPolynomial σ R)) = 0 := by
  rw [LinearMap.mem_ker, _root_.funext_iff]
  simp only [Pi.zero_apply, _root_.funext_iff, Option.forall, firstJetMap_apply_none,
    firstJetMap_apply_some]

/-- Reindexing the points reindexes the first jets. -/
theorem firstJetMap_comp (e : κ → ι) :
    firstJetMap (P ∘ e) d = LinearMap.funLeft R (Option σ → R) e ∘ₗ firstJetMap P d := by
  ext f i z
  cases z <;> simp

/-- Raising the degree bound does not change the first jets. -/
@[simp]
theorem firstJetMap_comp_inclusion {d e : ℕ} (h : d ≤ e) :
    firstJetMap P e ∘ₗ Submodule.inclusion (restrictTotalDegree_mono σ R h) = firstJetMap P d := by
  ext f i z
  cases z <;> simp

/-- Naturality of `firstJetMap` under a change of coefficients `φ : R →+* S`. -/
theorem firstJetMap_map [CommSemiring S] (φ : R →+* S) (f : restrictTotalDegree σ R d)
    (i : ι) (z : Option σ) :
    firstJetMap (fun i ↦ φ ∘ P i) d (mapRestrictTotalDegree σ φ d f) i z =
      φ (firstJetMap P d f i z) := by
  cases z with
  | none =>
    rw [firstJetMap_apply_none, coe_mapRestrictTotalDegree_apply, eval_map,
      firstJetMap_apply_none]
    exact (hom_eval₂ (f : MvPolynomial σ R) (RingHom.id R) φ (P i)).symm
  | some j =>
    rw [firstJetMap_apply_some, coe_mapRestrictTotalDegree_apply, pderiv_map, eval_map,
      firstJetMap_apply_some]
    exact (hom_eval₂ (pderiv j (f : MvPolynomial σ R)) (RingHom.id R) φ (P i)).symm

/-- The value map of the points `P i` in degree `d`: a polynomial `f` of total degree at most `d`
is sent to its values `f (P i)`. These are the `none` rows of `TauCeti.firstJetMap P d`. -/
noncomputable def firstJetValueMap : restrictTotalDegree σ R d →ₗ[R] ι → R :=
  LinearMap.compLeft (LinearMap.proj none) ι ∘ₗ firstJetMap P d

/-- The value map consists of the `none` rows of the first-jet map. -/
theorem firstJetValueMap_apply_eq_firstJetMap (f : restrictTotalDegree σ R d) (i : ι) :
    firstJetValueMap P d f i = firstJetMap P d f i none := (rfl)

@[simp]
theorem firstJetValueMap_apply (f : restrictTotalDegree σ R d) (i : ι) :
    firstJetValueMap P d f i = eval (P i) (f : MvPolynomial σ R) := by
  rw [firstJetValueMap_apply_eq_firstJetMap, firstJetMap_apply_none]

/-- Reindexing the points reindexes the values. -/
theorem firstJetValueMap_comp (e : κ → ι) :
    firstJetValueMap (P ∘ e) d = LinearMap.funLeft R R e ∘ₗ firstJetValueMap P d := by
  ext f k
  simp

/-- A polynomial lies in the kernel of the value map iff it vanishes at every point. -/
theorem mem_ker_firstJetValueMap {f : restrictTotalDegree σ R d} :
    f ∈ LinearMap.ker (firstJetValueMap P d) ↔ ∀ i, eval (P i) (f : MvPolynomial σ R) = 0 := by
  simp [funext_iff]

/-- The derivative map of the points `P i` in degree `d`: a polynomial `f` of total degree at
most `d` vanishing at every point is sent to its first partial derivatives `∂ⱼ f (P i)`. These are
the `some` rows of `TauCeti.firstJetMap P d` on the kernel of `TauCeti.firstJetValueMap P d`. -/
noncomputable def firstJetDerivMap :
    LinearMap.ker (firstJetValueMap P d) →ₗ[R] ι → σ → R :=
  LinearMap.compLeft (LinearMap.funLeft R R some) ι ∘ₗ firstJetMap P d ∘ₗ
    (LinearMap.ker (firstJetValueMap P d)).subtype

/-- The derivative map consists of the `some` rows of the first-jet map on the kernel of the value
map. -/
theorem firstJetDerivMap_apply_eq_firstJetMap (f : LinearMap.ker (firstJetValueMap P d)) (i : ι)
    (j : σ) : firstJetDerivMap P d f i j = firstJetMap P d f i (some j) := (rfl)

@[simp]
theorem firstJetDerivMap_apply (f : LinearMap.ker (firstJetValueMap P d)) (i : ι) (j : σ) :
    firstJetDerivMap P d f i j =
      eval (P i) (pderiv j ((f : restrictTotalDegree σ R d) : MvPolynomial σ R)) := by
  rw [firstJetDerivMap_apply_eq_firstJetMap, firstJetMap_apply_some]

/-- A polynomial vanishing at the points `P i` vanishes at the points of a reindexed family. -/
theorem ker_firstJetValueMap_le_comp (e : κ → ι) :
    LinearMap.ker (firstJetValueMap P d) ≤ LinearMap.ker (firstJetValueMap (P ∘ e) d) := by
  rw [firstJetValueMap_comp]
  exact LinearMap.ker_le_ker_comp _ _

/-- Reindexing the points along a surjection, for instance a permutation, does not change the
polynomials vanishing at them. -/
theorem ker_firstJetValueMap_comp_of_surjective {e : κ → ι} (he : Function.Surjective e) :
    LinearMap.ker (firstJetValueMap (P ∘ e) d) = LinearMap.ker (firstJetValueMap P d) := by
  refine le_antisymm (fun f hf ↦ ?_) (ker_firstJetValueMap_le_comp P d e)
  rw [mem_ker_firstJetValueMap] at hf ⊢
  intro i
  obtain ⟨k, rfl⟩ := he i
  exact hf k

/-- Reindexing the points reindexes the derivatives of the polynomials vanishing at the points. For
a surjection `e`, the inclusion of kernels is the identification
`TauCeti.ker_firstJetValueMap_comp_of_surjective`. -/
theorem firstJetDerivMap_comp (e : κ → ι) :
    firstJetDerivMap (P ∘ e) d ∘ₗ Submodule.inclusion (ker_firstJetValueMap_le_comp P d e) =
      LinearMap.funLeft R (σ → R) e ∘ₗ firstJetDerivMap P d := by
  refine LinearMap.ext fun f ↦ ?_
  funext k j
  simp

/-- The monomial matrix of the first-jet map of the points `P i` in degree `d`. Its rows are
indexed by a point and an element of `Option σ`, its columns by the exponents `α` of degree at
most `d`; the `(i, none)` entry is `P i ^ α` and the `(i, some j)` entry is `αⱼ P i ^ (α - eⱼ)`,
see `TauCeti.firstJetMatrix_apply_none` and `TauCeti.firstJetMatrix_apply_some`. It is
`MvPolynomial.jetMatrix` with the Hasse derivative orders `0` and `eⱼ`. -/
noncomputable def firstJetMatrix : Matrix (ι × Option σ) {s : σ →₀ ℕ // s.degree ≤ d} R :=
  jetMatrix {s : σ →₀ ℕ | s.degree ≤ d} (fun z ↦ P z.1) (fun z ↦ z.2.elim 0 (Finsupp.single · 1))

/-- A value entry of the first-jet matrix is the value of the monomial at the point. -/
@[simp]
theorem firstJetMatrix_apply_none (i : ι) (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    firstJetMatrix P d (i, none) s = s.val.prod fun j e ↦ P i j ^ e := by
  simp [firstJetMatrix, eval_monomial]

/-- A derivative entry of the first-jet matrix is the exponent-weighted value of the monomial of
one lower degree in that variable; it vanishes when the exponent does. -/
@[simp]
theorem firstJetMatrix_apply_some (i : ι) (j : σ) (s : {s : σ →₀ ℕ // s.degree ≤ d}) :
    firstJetMatrix P d (i, some j) s =
      s.val j * (s.val - Finsupp.single j 1).prod fun k e ↦ P i k ^ e := by
  rw [firstJetMatrix, jetMatrix_apply]
  simp

/-- The columns of the first-jet matrix are the first jets of the monomials. -/
theorem firstJetMap_basisRestrictTotalDegree (s : {s : σ →₀ ℕ // s.degree ≤ d}) (i : ι)
    (z : Option σ) :
    firstJetMap P d (basisRestrictTotalDegree σ R d s) i z = firstJetMatrix P d (i, z) s := by
  cases z <;> simp [firstJetMatrix]

/-- `firstJetMatrix P d` is the matrix of `firstJetMap P d` (uncurried) in the monomial basis of
`restrictTotalDegree σ R d` and the standard basis of `ι × Option σ → R`. -/
theorem toMatrix_firstJetMap [Finite (ι × Option σ)] {d : ℕ}
    [Fintype {a : σ →₀ ℕ // a.degree ≤ d}] [DecidableEq {a : σ →₀ ℕ // a.degree ≤ d}]
    (P : ι → σ → R) :
    LinearMap.toMatrix (basisRestrictTotalDegree σ R d) (Pi.basisFun R (ι × Option σ))
      ((LinearEquiv.curry R R ι (Option σ)).symm.toLinearMap ∘ₗ firstJetMap P d) =
      firstJetMatrix P d := by
  have hcur :
      ((LinearEquiv.curry R R ι (Option σ)).symm.toLinearMap ∘ₗ firstJetMap P d) ∘ₗ
        (LinearEquiv.ofEq _ _ (restrictTotalDegree_eq_restrictSupport σ R d).symm).toLinearMap =
        jetEval {s : σ →₀ ℕ | s.degree ≤ d} (fun z ↦ P z.1)
          (fun z ↦ z.2.elim 0 (Finsupp.single · 1)) := by
    ext f ⟨i, z⟩
    cases z <;> simp
  rw [basisRestrictTotalDegree_def, LinearMap.toMatrix_map_left, hcur, firstJetMatrix]
  exact toMatrix_jetEval _ _ _

/-- Reindexing points transforms the rows of `firstJetMatrix`. -/
theorem firstJetMatrix_comp (P : ι → σ → R) (e : κ → ι) (d : ℕ) :
    firstJetMatrix (P ∘ e) d = (firstJetMatrix P d).submatrix (Prod.map e id) id := by
  ext ⟨j, z⟩ a
  cases z <;> simp

/-- The rank of `firstJetMatrix P d` equals the `finrank` of the range of `firstJetMap P d`. -/
theorem rank_firstJetMatrix_eq_finrank_range {d : ℕ} (P : ι → σ → R) :
    (firstJetMatrix P d).rank = Module.finrank R (LinearMap.range (firstJetMap P d)) := by
  let e : (ι × Option σ → R) ≃ₗ[R] (ι → Option σ → R) := LinearEquiv.curry R R ι (Option σ)
  have hcol :
      firstJetMap P d ∘ basisRestrictTotalDegree σ R d =
        e ∘ (firstJetMatrix P d).col := by
    funext s i z
    exact firstJetMap_basisRestrictTotalDegree P d s i z
  have hrange : LinearMap.range (firstJetMap P d) =
      Submodule.map e.toLinearMap (Submodule.span R (Set.range (firstJetMatrix P d).col)) := by
    rw [LinearMap.range_eq_map, ← (basisRestrictTotalDegree σ R d).span_eq,
      Submodule.map_span, ← Set.range_comp, hcol, Set.range_comp]
    exact (Submodule.map_span e.toLinearMap _).symm
  rw [hrange, ← Matrix.finrank_span_range_col]
  exact (Submodule.equivMapOfInjective e.toLinearMap e.injective _).finrank_eq

/-- Reindexing points along an equivalence preserves the rank of `firstJetMatrix`. -/
@[simp]
theorem rank_firstJetMatrix_comp_equiv {d : ℕ} (P : ι → σ → R) (e : κ ≃ ι) :
    (firstJetMatrix (P ∘ e) d).rank = (firstJetMatrix P d).rank := by
  rw [firstJetMatrix_comp]
  exact Matrix.rank_submatrix _ (e.prodCongr (Equiv.refl _)) (Equiv.refl _)

/-- In monomial coordinates the first-jet map is multiplication by the first-jet matrix. -/
theorem firstJetMatrix_mulVec [Fintype {s : σ →₀ ℕ // s.degree ≤ d}]
    (f : restrictTotalDegree σ R d) :
    firstJetMatrix P d *ᵥ (basisRestrictTotalDegree σ R d).equivFun f =
      Function.uncurry (firstJetMap P d f) := by
  simp only [firstJetMap, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
    LinearEquiv.coe_curry, Function.uncurry_curry, jetEval_eq_mulVec]
  rw [firstJetMatrix]
  congr 1
  ext μ
  simp

/-- In monomial coordinates, `firstJetMap P d` equals multiplication by `firstJetMatrix P d`. -/
theorem firstJetMatrix_mulVec_comp_equivFun [Fintype {s : σ →₀ ℕ // s.degree ≤ d}] :
    (firstJetMatrix P d).mulVec ∘ (basisRestrictTotalDegree σ R d).equivFun =
      (Equiv.curry ι (Option σ) R).symm ∘ firstJetMap P d :=
  funext (firstJetMatrix_mulVec P d)

variable {P d} in
/-- The first-jet map is injective iff multiplication by the first-jet matrix is injective. -/
theorem firstJetMap_injective_iff_mulVec_injective [Fintype {s : σ →₀ ℕ // s.degree ≤ d}] :
    Function.Injective (firstJetMap P d) ↔ (firstJetMatrix P d).mulVec.Injective := by
  rw [← Function.Injective.of_comp_iff' _ (basisRestrictTotalDegree σ R d).equivFun.bijective,
    firstJetMatrix_mulVec_comp_equivFun, EquivLike.comp_injective]

variable {P d} in
/-- The first-jet map is onto iff multiplication by the first-jet matrix is onto. -/
theorem firstJetMap_surjective_iff_mulVec_surjective [Fintype {s : σ →₀ ℕ // s.degree ≤ d}] :
    Function.Surjective (firstJetMap P d) ↔ (firstJetMatrix P d).mulVec.Surjective := by
  rw [← Function.Surjective.of_comp_iff _ (basisRestrictTotalDegree σ R d).equivFun.surjective,
    firstJetMatrix_mulVec_comp_equivFun, EquivLike.comp_surjective]

/-- Mapping the entries of `firstJetMatrix P d` along a ring homomorphism `φ : R →+* S` produces
the first-jet matrix of the image configuration `fun i s ↦ φ (P i s)`. -/
@[simp]
theorem firstJetMatrix_map {S : Type*} [CommSemiring S] (φ : R →+* S) :
    (firstJetMatrix P d).map φ = firstJetMatrix (fun i s ↦ φ (P i s)) d := by
  simp only [firstJetMatrix]
  exact (jetMatrix_map _ _ _ φ).symm

/-- In the monomial basis `basisRestrictTotalDegree σ R d` and the standard row basis
`Pi.basisFun R (ι × Option σ)`, `firstJetMatrix P d` represents `firstJetMap P d` (up to
uncurrying the target). -/
theorem toLin_firstJetMatrix [Finite ι] [Finite σ]
    [Fintype {s : σ →₀ ℕ // s.degree ≤ d}] [DecidableEq {s : σ →₀ ℕ // s.degree ≤ d}] :
    Matrix.toLin (basisRestrictTotalDegree σ R d) (Pi.basisFun R (ι × Option σ))
      (firstJetMatrix P d) =
      (LinearEquiv.curry R R ι (Option σ)).symm.toLinearMap.comp (firstJetMap P d) := by
  have := Fintype.ofFinite ι
  have := Fintype.ofFinite σ
  rw [← toMatrix_firstJetMap (d := d) P, Matrix.toLin_toMatrix]

/-- The rank of `firstJetMatrix P d` is bounded above by both the number of admissible monomials
`(d + card σ).choose (card σ)` and the number of jet conditions `card ι * (card σ + 1)`. -/
theorem rank_firstJetMatrix_le [StrongRankCondition R] [Fintype ι] [Fintype σ] :
    (firstJetMatrix P d).rank ≤
      min ((d + Fintype.card σ).choose (Fintype.card σ))
        (Fintype.card ι * (Fintype.card σ + 1)) := by
  classical
  have _ : Fintype {s : σ →₀ ℕ // s.degree ≤ d} := Finsupp.fintypeDegreeLe d
  refine le_min ?_ ?_
  · exact (Matrix.rank_le_card_width _).trans_eq <| by
      rw [← Nat.card_eq_fintype_card, Finsupp.card_degree_le_eq_choose]
  · exact (Matrix.rank_le_card_height _).trans_eq (by rw [Fintype.card_prod, Fintype.card_option])

/-- The points `P i` are *well poised* in degree `d` when every family of values and first
partial derivatives at the points is attained by a polynomial of total degree at most `d`. -/
def WellPoised : Prop :=
  Function.Surjective (firstJetMap P d)

variable {P d}

/-- Well-poisedness is surjectivity of the first-jet map. The definition of
`TauCeti.WellPoised` is not exposed, so importing modules introduce and eliminate it here. -/
theorem wellPoised_iff : WellPoised P d ↔ Function.Surjective (firstJetMap P d) :=
  Iff.rfl

/-- Points well poised in some degree are well poised in every higher degree. -/
theorem WellPoised.mono (hP : WellPoised P d) {e : ℕ} (h : d ≤ e) : WellPoised P e := by
  intro t
  obtain ⟨f, rfl⟩ := hP t
  exact ⟨Submodule.inclusion (restrictTotalDegree_mono σ R h) f,
    LinearMap.congr_fun (firstJetMap_comp_inclusion P h) f⟩

/-- A subfamily of well poised points is well poised. -/
theorem WellPoised.comp_injective (hP : WellPoised P d) {e : κ → ι}
    (he : Function.Injective e) : WellPoised (P ∘ e) d := by
  intro t
  obtain ⟨f, hf⟩ := hP (Function.extend e t 0)
  refine ⟨f, ?_⟩
  rw [firstJetMap_comp, LinearMap.comp_apply, hf]
  funext k
  rw [LinearMap.funLeft_apply]
  exact he.extend_apply t 0 k

/-- Well-poisedness does not depend on the indexing of the points. -/
@[simp]
theorem wellPoised_comp_equiv (e : κ ≃ ι) : WellPoised (P ∘ e) d ↔ WellPoised P d := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_injective e.injective⟩
  simpa [Function.comp_assoc] using h.comp_injective e.symm.injective

/-- Over a nontrivial commutative semiring, a well-poised tuple must consist of distinct points. -/
theorem WellPoised.injective [Nontrivial R] (h : WellPoised P d) :
    Function.Injective P := by
  have hsurj : Function.Surjective (LinearMap.funLeft R (Option σ → R) P ∘
      firstJetMap (id : (σ → R) → σ → R) d) := by
    rw [← LinearMap.coe_comp, ← firstJetMap_comp (P := id) (d := d) P]
    exact wellPoised_iff.1 h
  exact Function.surjective_comp_right_iff_injective.1 (Function.Surjective.of_comp hsurj)

/-- The empty tuple is well poised in every degree. -/
@[simp]
theorem wellPoised_of_isEmpty [IsEmpty ι] (P : ι → σ → R) (d : ℕ) : WellPoised P d :=
  wellPoised_iff.2 fun _ ↦ ⟨0, _root_.funext fun i ↦ isEmptyElim i⟩

variable (P) in
/-- A nonempty tuple over a nontrivial commutative semiring with at least one variable cannot be
well poised in degree zero: the partial derivatives of a constant vanish. -/
theorem not_wellPoised_zero [Nontrivial R] [Nonempty ι] [Nonempty σ] : ¬WellPoised P 0 := by
  intro hP
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨j⟩ := ‹Nonempty σ›
  obtain ⟨f, hf⟩ := hP fun _ _ ↦ 1
  have hf' := congr_fun (congr_fun hf i) (some j)
  have hC := totalDegree_eq_zero_iff_eq_C.1
    (Nat.le_zero.1 ((mem_restrictTotalDegree σ 0 _).1 f.property))
  rw [firstJetMap_apply_some, hC, pderiv_C, map_zero] at hf'
  exact zero_ne_one hf'

/-- Over a commutative semiring with the strong rank condition, a well-poised configuration has
full row rank `card ι * (card σ + 1)`. -/
theorem WellPoised.rank_firstJetMatrix [StrongRankCondition R] [Fintype ι] [Fintype σ]
    (h : WellPoised P d) :
    (firstJetMatrix P d).rank = Fintype.card ι * (Fintype.card σ + 1) := by
  rw [rank_firstJetMatrix_eq_finrank_range, LinearMap.range_eq_top.mpr h, finrank_top,
    (LinearEquiv.curry R R ι (Option σ)).symm.finrank_eq, Module.finrank_pi, Fintype.card_prod,
    Fintype.card_option]

/-- Over a commutative semiring with the rank condition, a well-poised configuration of `card ι`
points in `card σ` variables of degree `d` satisfies
`card ι * (card σ + 1) ≤ (d + card σ).choose (card σ)`. -/
theorem WellPoised.card_mul_le_choose [RankCondition R] [Fintype ι] [Fintype σ]
    (h : WellPoised P d) :
    Fintype.card ι * (Fintype.card σ + 1) ≤ (d + Fintype.card σ).choose (Fintype.card σ) := by
  classical
  let _ : Fintype {s : σ →₀ ℕ // s.degree ≤ d} := Finsupp.fintypeDegreeLe d
  have hsurj : Function.Surjective (firstJetMatrix P d).mulVecLin := by
    rw [Matrix.coe_mulVecLin]
    exact (firstJetMap_surjective_iff_mulVec_surjective (P := P) (d := d)).mp h
  have hle := card_le_of_surjective R (firstJetMatrix P d).mulVecLin hsurj
  rwa [Fintype.card_prod, Fintype.card_option,
    ← Nat.card_eq_fintype_card (α := {s : σ →₀ ℕ // s.degree ≤ d}),
    Finsupp.card_degree_le_eq_choose] at hle

end CommSemiring

section CommRing

variable [CommRing R] {P : ι → σ → R} {d : ℕ}

/-- The first-jet map is onto iff the values can be prescribed and the derivatives of the
polynomials vanishing at the points can be prescribed. -/
theorem firstJetMap_surjective_iff :
    Function.Surjective (firstJetMap P d) ↔
      Function.Surjective (firstJetValueMap P d) ∧ Function.Surjective (firstJetDerivMap P d) := by
  refine ⟨fun h ↦ ⟨fun v ↦ ?_, fun w ↦ ?_⟩, fun ⟨hv, hw⟩ t ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h fun i z ↦ z.elim (v i) 0
    exact ⟨f, funext fun i ↦ by simpa using congr_fun (congr_fun hf i) none⟩
  · obtain ⟨f, hf⟩ := h fun i z ↦ z.elim 0 (w i)
    have hf' (i : ι) (z : Option σ) := congr_fun (congr_fun hf i) z
    refine ⟨⟨f, (mem_ker_firstJetValueMap P d).2 fun i ↦ by simpa using hf' i none⟩, ?_⟩
    funext i j
    simpa using hf' i (some j)
  · obtain ⟨g, hg⟩ := hv fun i ↦ t i none
    obtain ⟨h, hh⟩ := hw fun i j ↦ t i (some j) - eval (P i) (pderiv j (g : MvPolynomial σ R))
    have hh0 := (mem_ker_firstJetValueMap P d).1 h.property
    refine ⟨g + h, funext fun i ↦ funext fun z ↦ ?_⟩
    cases z with
    | none => simpa [hh0 i] using congr_fun hg i
    | some j =>
      have hj := congr_fun (congr_fun hh i) j
      rw [firstJetDerivMap_apply] at hj
      simp [hj]

/-- A single point is well poised in every positive degree: the affine polynomial
`a + ∑ⱼ bⱼ (Xⱼ - xⱼ)` has value `a` and gradient `b` at `x`. -/
theorem wellPoised_of_subsingleton [Finite σ] [Subsingleton ι] (P : ι → σ → R) (hd : 1 ≤ d) :
    WellPoised P d := by
  classical
  have := Fintype.ofFinite σ
  refine WellPoised.mono (fun t ↦ ?_) hd
  rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
  · exact ⟨0, funext hι.elim⟩
  have hX (j : σ) : (X j : MvPolynomial σ R) ∈ restrictTotalDegree σ R 1 := by
    rw [← one_mul (X j), ← C_1, C_mul_X_eq_monomial]
    exact monomial_mem_restrictTotalDegree (by simp) 1
  have hC (a : R) : (C a : MvPolynomial σ R) ∈ restrictTotalDegree σ R 1 :=
    (mem_restrictTotalDegree σ 1 _).2 (by simp)
  refine ⟨⟨C (t i₀ none) + ∑ j, t i₀ (some j) • (X j - C (P i₀ j)),
    add_mem (hC _) (Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (sub_mem (hX j) (hC _)))⟩, ?_⟩
  funext i z
  obtain rfl := Subsingleton.elim i i₀
  cases z <;> simp [Pi.single_apply]

end CommRing

section Field

variable {k : Type*} [Field k]

/-- Over a field, points are well poised iff their first-jet matrix has full row rank. -/
theorem wellPoised_iff_rank [Fintype ι] [Fintype σ] {P : ι → σ → k} {d : ℕ} :
    WellPoised P d ↔ (firstJetMatrix P d).rank = Fintype.card ι * (Fintype.card σ + 1) := by
  classical
  rw [WellPoised, firstJetMap_surjective_iff_mulVec_surjective,
    Matrix.mulVec_surjective_iff_rank_eq_card, Fintype.card_prod, Fintype.card_option]

end Field

/-! ### Examples -/

/-- For `f = X 0 ^ 2` at `P = 3` in `𝔸¹`, the first jet is `(9, 6)`. -/
example :
    let P : Fin 1 → Fin 1 → ℚ := fun _ _ ↦ 3
    let f : restrictTotalDegree (Fin 1) ℚ 2 :=
      ⟨X 0 ^ 2, (mem_restrictTotalDegree (Fin 1) 2 _).2 <|
        (totalDegree_pow _ _).trans (by simp [totalDegree_X])⟩
    firstJetMap P 2 f 0 none = 9 ∧ firstJetMap P 2 f 0 (some 0) = 6 := by
  intro P f
  refine ⟨?_, ?_⟩
  · simp [P, f]
    norm_num
  · simp [P, f, sq]
    norm_num

/-- One point at the origin in `𝔸²` is well poised in degree `1` and has first-jet rank `3`. -/
example :
    let P : Fin 1 → Fin 2 → ℚ := fun _ _ ↦ 0
    WellPoised P 1 ∧ (firstJetMatrix P 1).rank = 3 := by
  intro P
  have hw : WellPoised P 1 := wellPoised_of_subsingleton P le_rfl
  exact ⟨hw, by simpa using (wellPoised_iff_rank).1 hw⟩

section Univariate

/-- Reindexes the rows of a univariate first jet from `Option σ` to `Fin 2`. -/
noncomputable def firstJetRowsEquivFinTwo (ι σ R : Type*) [CommSemiring R] [Unique σ] :
    (ι → Option σ → R) ≃ₗ[R] (ι → Fin 2 → R) :=
  LinearEquiv.piCongrRight fun _ ↦ LinearEquiv.funOptionEquivFinTwo R R σ

@[simp]
theorem firstJetRowsEquivFinTwo_apply_zero {ι σ R : Type*} [CommSemiring R] [Unique σ]
    (v : ι → Option σ → R) (i : ι) :
    firstJetRowsEquivFinTwo ι σ R v i 0 = v i none := by
  simp [firstJetRowsEquivFinTwo]

@[simp]
theorem firstJetRowsEquivFinTwo_apply_one {ι σ R : Type*} [CommSemiring R] [Unique σ]
    (v : ι → Option σ → R) (i : ι) :
    firstJetRowsEquivFinTwo ι σ R v i 1 = v i (some default) := by
  simp [firstJetRowsEquivFinTwo]

@[simp]
theorem firstJetRowsEquivFinTwo_symm_apply_none {ι σ R : Type*} [CommSemiring R] [Unique σ]
    (y : ι → Fin 2 → R) (i : ι) :
    (firstJetRowsEquivFinTwo ι σ R).symm y i none = y i 0 := by
  simp [firstJetRowsEquivFinTwo]

@[simp]
theorem firstJetRowsEquivFinTwo_symm_apply_some {ι σ R : Type*} [CommSemiring R] [Unique σ]
    (y : ι → Fin 2 → R) (i : ι) (s : σ) :
    (firstJetRowsEquivFinTwo ι σ R).symm y i (some s) = y i 1 := by
  simp [firstJetRowsEquivFinTwo]

/-- In one variable, `firstJetRowsEquivFinTwo` identifies `firstJetMap P d` with
`Polynomial.hasseJet` of uniform multiplicity `2` on `Polynomial.degreeLT R (d + 1)`. -/
theorem firstJetRowsEquivFinTwo_comp_firstJetMap {σ ι R : Type*} [CommSemiring R] [Unique σ]
    (P : ι → σ → R) (d : ℕ) :
    (firstJetRowsEquivFinTwo ι σ R).toLinearMap ∘ₗ firstJetMap P d =
      (Polynomial.hasseJet (fun i ↦ P i default) (fun _ ↦ 2)).comp
          (Polynomial.degreeLT R (d + 1)).subtype ∘ₗ
        (restrictTotalDegreeEquivDegreeLT σ R d).toLinearMap := by
  ext f i k
  fin_cases k
  · simp [-uniqueAlgEquiv_apply, eval_uniqueAlgEquiv]
  · simp [-uniqueAlgEquiv_apply, ← uniqueAlgEquiv_pderiv (default : σ), eval_uniqueAlgEquiv]

private theorem firstJetRowsEquivFinTwo_comp_firstJetMap_comp_inclusion
    [CommSemiring R] [Unique σ] [Fintype ι] (P : ι → σ → R) {d : ℕ}
    (hd : ∑ _ : ι, 2 ≤ d + 1) :
    ((firstJetRowsEquivFinTwo ι σ R).toLinearMap ∘ₗ firstJetMap P d) ∘ₗ
        ((restrictTotalDegreeEquivDegreeLT σ R d).symm.toLinearMap ∘ₗ
          Submodule.inclusion (Polynomial.degreeLT_mono hd)) =
      Polynomial.hermiteJet (fun i ↦ P i default) (fun _ ↦ 2) := by
  rw [firstJetRowsEquivFinTwo_comp_firstJetMap]
  ext f i k
  simp [Polynomial.hermiteJet_apply]

private theorem sum_const_two (ι : Type*) [Fintype ι] :
    ∑ _ : ι, 2 = 2 * Fintype.card ι := by
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

/-- **Univariate Hermite injectivity** for double points over a commutative ring: when the node
differences are units and `d + 1 ≤ 2 * card ι`, `firstJetMap P d` is injective. -/
theorem firstJetMap_injective_of_unique [CommRing R] [Unique σ] [Fintype ι] {P : ι → σ → R}
    (hP : Pairwise fun i j ↦ IsUnit (P i default - P j default)) {d : ℕ}
    (hd : d + 1 ≤ 2 * Fintype.card ι) :
    Function.Injective (firstJetMap P d) := by
  rw [injective_iff_map_eq_zero]
  intro f hf
  have hsum : d + 1 ≤ ∑ _ : ι, 2 := hd.trans_eq (sum_const_two ι).symm
  let q : Polynomial.degreeLT R (∑ _ : ι, 2) :=
    Submodule.inclusion (Polynomial.degreeLT_mono hsum) (restrictTotalDegreeEquivDegreeLT σ R d f)
  have hq : Polynomial.hermiteJet (fun i ↦ P i default) (fun _ ↦ 2) q = 0 := by
    have hcomp := LinearMap.congr_fun (firstJetRowsEquivFinTwo_comp_firstJetMap P d) f
    rw [LinearMap.comp_apply, hf, map_zero] at hcomp
    ext i k
    simpa [q, Polynomial.hermiteJet_apply] using (congr_fun (congr_fun hcomp i) k).symm
  have hq0 := (Polynomial.hermiteJet_bijective_of_pairwise_isUnit_sub hP (fun _ ↦ 2)).injective
    (hq.trans (map_zero _).symm)
  have hf0 : uniqueAlgEquiv R σ f.val = 0 := by
    simpa [q] using congrArg Subtype.val hq0
  exact Subtype.ext ((uniqueAlgEquiv R σ).injective (hf0.trans (map_zero _).symm))

/-- **Univariate Hermite surjectivity** for double points over a commutative ring: when the node
differences are units and `2 * card ι ≤ d + 1`, `P` is well poised in degree `d`. -/
theorem wellPoised_of_unique [CommRing R] [Unique σ] [Fintype ι] {P : ι → σ → R}
    (hP : Pairwise fun i j ↦ IsUnit (P i default - P j default)) {d : ℕ}
    (hd : 2 * Fintype.card ι ≤ d + 1) :
    WellPoised P d := by
  have hle : ∑ _ : ι, 2 ≤ d + 1 := (sum_const_two ι).trans_le hd
  have hsurj : Function.Surjective
      (((firstJetRowsEquivFinTwo ι σ R).toLinearMap ∘ₗ firstJetMap P d) ∘ₗ
        ((restrictTotalDegreeEquivDegreeLT σ R d).symm.toLinearMap ∘ₗ
          Submodule.inclusion (Polynomial.degreeLT_mono hle))) := by
    rw [firstJetRowsEquivFinTwo_comp_firstJetMap_comp_inclusion P hle]
    exact (Polynomial.hermiteJet_bijective_of_pairwise_isUnit_sub hP (fun _ ↦ 2)).surjective
  rw [wellPoised_iff, ← EquivLike.comp_surjective (firstJetMap P d) (firstJetRowsEquivFinTwo ι σ R)]
  exact Function.Surjective.of_comp hsurj

/-- **Univariate Hermite interpolation rank.** Over any commutative ring with the strong rank
condition, for univariate points `P : ι → σ → R` (`[Unique σ]`) whose pairwise differences are
units, the monomial first-jet matrix in degree `d` has exact rank `min (d + 1) (2 * card ι)`. -/
theorem rank_firstJetMatrix_of_unique [CommRing R] [StrongRankCondition R] [Unique σ] [Fintype ι]
    {P : ι → σ → R} (hP : Pairwise fun i j ↦ IsUnit (P i default - P j default)) (d : ℕ) :
    (firstJetMatrix P d).rank = min (d + 1) (2 * Fintype.card ι) := by
  rcases le_total (d + 1) (2 * Fintype.card ι) with hle | hge
  · rw [min_eq_left hle, rank_firstJetMatrix_eq_finrank_range,
      LinearMap.finrank_range_of_inj (firstJetMap_injective_of_unique hP hle),
      finrank_restrictTotalDegree, Fintype.card_unique (α := σ), Nat.choose_one_right]
  · rw [min_eq_right hge, (wellPoised_of_unique hP hge).rank_firstJetMatrix,
      Fintype.card_unique (α := σ), mul_comm]

/-- Over any nontrivial commutative ring, univariate double points `P : ι → σ → R` (`[Unique σ]`)
with pairwise unit differences are well poised in degree `d` if and only if `2 * card ι ≤ d + 1`. -/
theorem wellPoised_iff_of_unique [CommRing R] [Nontrivial R] [Unique σ] [Fintype ι]
    {P : ι → σ → R} (hP : Pairwise fun i j ↦ IsUnit (P i default - P j default)) (d : ℕ) :
    WellPoised P d ↔ 2 * Fintype.card ι ≤ d + 1 := by
  refine ⟨fun h ↦ ?_, wellPoised_of_unique hP⟩
  have hle := h.card_mul_le_choose
  rw [Fintype.card_unique (α := σ), Nat.choose_one_right] at hle
  omega

/-- Over any field, distinct univariate double points `P : ι → σ → k` (`[Unique σ]`) are
well poised in degree `d` if and only if `2 * card ι ≤ d + 1`. -/
theorem wellPoised_iff_of_unique_of_injective {k : Type*} [Field k] [Unique σ] [Fintype ι]
    {P : ι → σ → k} (hP : Function.Injective P) (d : ℕ) :
    WellPoised P d ↔ 2 * Fintype.card ι ≤ d + 1 :=
  wellPoised_iff_of_unique
    (fun _ _ hij ↦
      (sub_ne_zero.2 (((Function.injective_apply_default_iff P).2 hP).ne hij)).isUnit) d

end Univariate

end TauCeti
