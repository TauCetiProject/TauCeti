/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.RingTheory.NoetherNormalization.Cone
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Affine dehomogenization and fiber projections for cone Noether normalizations

Given linear forms `Λ : Fin (n + 1) → ι → k` forming a Noether normalization
(`TauCeti.IsNoetherNormalization`) of `κ ∘ w` with `∑ i, Λ 0 i • w i = 1`, we establish:

* `TauCeti.homogenizeWith`, `TauCeti.isHomogeneous_homogenizeWith`, `TauCeti.map_homogenizeWith`:
  homogenizing a multivariate polynomial to degree `d` using a degree-`1` form `L`.
* `TauCeti.IsNoetherNormalization.algebraicIndependent_succ`,
  `TauCeti.IsNoetherNormalization.injective_aeval_succ`,
  `TauCeti.IsNoetherNormalization.isIntegral_adjoin_succ`: algebraic independence of the affine
  projection coordinates `∑ i, Λ j.succ i • w i` and integrality of cone coordinates over them.
* `TauCeti.exists_fiber_aeval_ne_zero`, `TauCeti.exists_fiber_aeval_ne_zero_of_isAlgebraic`: over
  an infinite field `k`, a polynomial whose value at `w` is nonzero and algebraic over the affine
  projection stays nonzero on the entire fiber of the cone above `[1 : q]` for some `q : Fin n → k`.

## References

* [ShortProof]: `grh-lean`, https://github.com/lsernau/grh-lean, file
  `src/Lib/Cohomology/PointClass/LinearIndependence.lean`
  (`New.Variety.injective_aeval_of_isNoetherNormalization`,
  `New.Variety.exists_fiber_mem_of_isOpenSubfunctor`);
  Apache 2.0, Copyright 2026 Anthropic, PBC.
-/

public section
open MvPolynomial
namespace TauCeti

variable {σ R : Type*} [CommSemiring R]

/-- Homogenize `p` to degree `d` by multiplying `p.homogeneousComponent m` by `L ^ (d - m)`. -/
noncomputable def homogenizeWith (L : MvPolynomial σ R) (d : ℕ) (p : MvPolynomial σ R) :
    MvPolynomial σ R :=
  ∑ m ∈ Finset.range (d + 1), L ^ (d - m) * p.homogeneousComponent m

/-- If `L` is homogeneous of degree `1`, then `homogenizeWith L d p` is homogeneous of degree
`d`. -/
theorem isHomogeneous_homogenizeWith {L p : MvPolynomial σ R} {d : ℕ} (hL : L.IsHomogeneous 1) :
    (homogenizeWith L d p).IsHomogeneous d :=
  IsHomogeneous.sum _ _ _ fun m hm ↦ by
    have hdeg : 1 * (d - m) + m = d := by
      have := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      omega
    simpa only [hdeg] using (hL.pow (d - m)).mul (homogeneousComponent_isHomogeneous m p)

/-- Any `R`-algebra map sending `L` to `1` agrees on `homogenizeWith L d p` and `p` when
`p.totalDegree ≤ d`. -/
theorem map_homogenizeWith {S : Type*} [CommSemiring S] [Algebra R S] {L p : MvPolynomial σ R}
    {d : ℕ} (φ : MvPolynomial σ R →ₐ[R] S) (hL : φ L = 1) (hd : p.totalDegree ≤ d) :
    φ (homogenizeWith L d p) = φ p := by
  simp only [homogenizeWith, map_sum, map_mul, map_pow, hL, one_pow, one_mul]
  rw [← map_sum, sum_homogeneousComponent_of_totalDegree_le hd]

section AlgebraicIndependence

universe w
variable {k ι A L : Type*} {n : ℕ} [CommRing k] [Fintype ι] [CommRing A] [Algebra k A]
  [CommRing L] [Algebra k L] {Λ : Fin (n + 1) → ι → k}

/-- If `Λ` is a Noether normalization of `κ ∘ w` and `Λ 0` evaluates to `1` at `w`, then
`Λ 1 (w), …, Λ n (w)` are algebraically independent over `k`. -/
theorem IsNoetherNormalization.algebraicIndependent_succ {w : ι → A} {κ : A →ₐ[k] L}
    (hw₀ : ∑ i, Λ 0 i • w i = 1) (hΛ : IsNoetherNormalization.{w} k Λ (κ ∘ w)) :
    AlgebraicIndependent k (fun j : Fin n ↦ ∑ i, Λ j.succ i • w i) := by
  refine algebraicIndependent_iff.mpr fun P hP ↦ ?_
  let Q : MvPolynomial (Fin (n + 1)) k := MvPolynomial.rename Fin.succ P
  let G : MvPolynomial (Fin (n + 1)) k := homogenizeWith (X 0) Q.totalDegree Q
  have hG : G.IsHomogeneous Q.totalDegree := isHomogeneous_homogenizeWith (isHomogeneous_X k 0)
  have hGw : aeval (fun j ↦ ∑ i, Λ j i • (κ ∘ w) i) G = 0 := by
    have hcomp : aeval (fun j ↦ ∑ i, Λ j i • (κ ∘ w) i) =
        κ.comp (aeval (fun j ↦ ∑ i, Λ j i • w i)) :=
      algHom_ext fun j ↦ by simp [Function.comp_apply, map_sum, map_smul]
    rw [hcomp, AlgHom.comp_apply, map_homogenizeWith _ (by simpa using hw₀) le_rfl]
    have hQ : aeval (fun j ↦ ∑ i, Λ j i • w i) Q = 0 := by
      simpa [Q, aeval_rename, Function.comp_def] using hP
    rw [hQ, map_zero]
  have hG0 : G = 0 := (isNoetherNormalization_iff.mp hΛ).left G Q.totalDegree hG hGw
  have hdehom := map_homogenizeWith (L := X 0) (p := Q) (d := Q.totalDegree)
    (aeval (R := k) (Fin.cons (1 : MvPolynomial (Fin n) k) X)) (by simp) le_rfl
  dsimp only [G] at hG0
  rw [hG0, map_zero] at hdehom
  simpa [Q, aeval_rename, Function.comp_def, aeval_X_left_apply] using hdehom.symm

/-- If `Λ` is a Noether normalization of `κ ∘ w` and `Λ 0` evaluates to `1` at `w`, then
`aeval` at `Λ 1 (w), …, Λ n (w)` is injective on `MvPolynomial (Fin n) k`. -/
theorem IsNoetherNormalization.injective_aeval_succ {w : ι → A} {κ : A →ₐ[k] L}
    (hw₀ : ∑ i, Λ 0 i • w i = 1) (hΛ : IsNoetherNormalization.{w} k Λ (κ ∘ w)) :
    Function.Injective (aeval (R := k) (fun j : Fin n ↦ ∑ i, Λ j.succ i • w i)) :=
  algebraicIndependent_iff_injective_aeval.mp (hΛ.algebraicIndependent_succ hw₀)

/-- Every coordinate of a field-valued point `v` on the cone of `g` with `∑ i, Λ 0 i • v i = 1`
is integral over `Algebra.adjoin k (Set.range fun j ↦ ∑ l, Λ j.succ l • v l)`. -/
theorem IsNoetherNormalization.isIntegral_adjoin_succ {K : Type w} [Field K] [Algebra k K]
    {g : ι → L} {v : ι → K} (hΛ : IsNoetherNormalization.{w} k Λ g)
    (hv : LiesOnCone k g v) (hv₀ : ∑ i, Λ 0 i • v i = 1) (i : ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j : Fin n ↦ ∑ l, Λ j.succ l • v l)) (v i) :=
  (isNoetherNormalization_iff.mp hΛ).right K v hv _
    (Fin.cases (hv₀.symm ▸ one_mem _) fun j ↦ Algebra.subset_adjoin ⟨j, rfl⟩) i

end AlgebraicIndependence

universe u
variable {k ι A L : Type*} {n : ℕ} [Field k] [Infinite k] [Fintype ι] [CommRing A] [Algebra k A]
  [CommRing L] [Algebra k L] {κ : A →ₐ[k] L} {w : ι → A} {Λ : Fin (n + 1) → ι → k}

/-- Over an infinite field `k`, if `aeval w b` satisfies a polynomial relation `P` with nonzero
constant term over `Λ 1 (w), …, Λ n (w)` (where `Λ 0 (w) = 1`), then there exists `q : Fin n → k`
such that `aeval v b ≠ 0` at every field-valued point `v` on the cone of `κ ∘ w` over `[1 : q]`. -/
theorem exists_fiber_aeval_ne_zero (hw₀ : ∑ i, Λ 0 i • w i = 1) (b : MvPolynomial ι k)
    (P : Polynomial (MvPolynomial (Fin n) k)) (hP₀ : P.coeff 0 ≠ 0)
    (hP : P.eval₂ (aeval (R := k) (fun j : Fin n ↦ ∑ i, Λ j.succ i • w i)).toRingHom
      (aeval w b) = 0) :
    ∃ q : Fin n → k, ∀ {K : Type u} [Field K] [Algebra k K] (v : ι → K),
      LiesOnCone k (κ ∘ w) v → ∑ i, Λ 0 i • v i = 1 →
      (∀ j : Fin n, ∑ i, Λ j.succ i • v i = algebraMap k K (q j)) → aeval v b ≠ 0 := by
  obtain ⟨q, hq⟩ : ∃ q : Fin n → k, MvPolynomial.eval q (P.coeff 0) ≠ 0 := by
    by_contra! h_all
    exact hP₀ (MvPolynomial.funext h_all)
  let Lform (j : Fin (n + 1)) : MvPolynomial ι k := ∑ i, Λ j i • X i
  have hL₀ : (Lform 0).IsHomogeneous 1 := IsHomogeneous.sum _ _ _ fun i _ ↦ by
    rw [smul_eq_C_mul]
    simpa using (isHomogeneous_C (R := k) (σ := ι) (Λ 0 i)).mul (isHomogeneous_X k i)
  let Q : MvPolynomial ι k := P.eval₂ (aeval (R := k) (fun j : Fin n ↦ Lform j.succ)).toRingHom b
  let G : MvPolynomial ι k := homogenizeWith (Lform 0) Q.totalDegree Q
  have hG : G.IsHomogeneous Q.totalDegree := isHomogeneous_homogenizeWith hL₀
  have hGw : aeval w G = 0 := by
    rw [map_homogenizeWith _ (by simp [Lform, hw₀]) le_rfl, ← hP]
    simp only [Q, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow]
    refine Finset.sum_congr rfl fun m _ ↦ congrArg (· * aeval w b ^ m) ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comp_aeval_apply]
    exact congrArg (aeval · (P.coeff m)) (funext fun j ↦ by simp [Lform, map_sum, map_smul])
  have hGκw : aeval (κ ∘ w) G = 0 := by rw [Function.comp_def, ← comp_aeval_apply, hGw, map_zero]
  refine ⟨q, fun {K} _ _ v hv hv₀ hqv hbv ↦ ?_⟩
  have hGv : aeval v G = 0 := (liesOnCone_iff.mp hv) G Q.totalDegree hG hGκw
  have hGv_eval : aeval v G = algebraMap k K (MvPolynomial.eval q (P.coeff 0)) := by
    rw [map_homogenizeWith _ (by simp [Lform, hv₀]) le_rfl]
    simp only [Q, Polynomial.eval₂_eq_sum_range, map_sum, map_mul, map_pow, hbv]
    rw [Finset.sum_range_succ']
    simp only [pow_zero, mul_one, zero_pow (Nat.succ_ne_zero _), mul_zero, Finset.sum_const_zero,
      zero_add, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comp_aeval_apply]
    have hq_comp : (fun j : Fin n ↦ aeval v (Lform j.succ)) = algebraMap k K ∘ q :=
      funext fun j ↦ by simp [Lform, map_sum, map_smul, hqv j]
    rw [hq_comp, aeval_algebraMap_apply, MvPolynomial.aeval_eq_eval]
  exact hq ((algebraMap k K).injective (by rw [← hGv_eval, hGv, map_zero]))

/-- Over an infinite field `k`, if `A` is a domain, `aeval w b ≠ 0`, and `aeval w b` is algebraic
over `MvPolynomial (Fin n) k` acting via `X j ↦ ∑ i, Λ j.succ i • w i` (with `Λ 0 (w) = 1`), then
`aeval v b ≠ 0` on the entire fiber of the cone of `κ ∘ w` over `[1 : q]` for some `q`. -/
theorem exists_fiber_aeval_ne_zero_of_isAlgebraic [IsDomain A] [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A] (hw₀ : ∑ i, Λ 0 i • w i = 1)
    (hmap : ∀ j : Fin n, algebraMap (MvPolynomial (Fin n) k) A (X j) = ∑ i, Λ j.succ i • w i)
    (b : MvPolynomial ι k) (hb : aeval w b ≠ 0)
    (halg : IsAlgebraic (MvPolynomial (Fin n) k) (aeval w b)) :
    ∃ q : Fin n → k, ∀ {K : Type u} [Field K] [Algebra k K] (v : ι → K),
      LiesOnCone k (κ ∘ w) v → ∑ i, Λ 0 i • v i = 1 →
      (∀ j : Fin n, ∑ i, Λ j.succ i • v i = algebraMap k K (q j)) → aeval v b ≠ 0 := by
  obtain ⟨P, hP₀, hP⟩ :=
    halg.exists_coeff_ne_zero_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hb)
  have hhom : IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) A =
      aeval (R := k) (fun j : Fin n ↦ ∑ i, Λ j.succ i • w i) :=
    MvPolynomial.algHom_ext fun j ↦ by simp [hmap j]
  exact exists_fiber_aeval_ne_zero hw₀ b P hP₀ (by rwa [← congrArg AlgHom.toRingHom hhom])

end TauCeti
