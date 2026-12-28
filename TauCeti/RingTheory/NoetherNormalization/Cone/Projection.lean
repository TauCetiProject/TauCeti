/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.Basic
public import TauCeti.RingTheory.NoetherNormalization.Cone.Basic
import Mathlib.RingTheory.MvPolynomial.Tower
import TauCeti.Algebra.MvPolynomial.Funext
import TauCeti.RingTheory.MvPolynomial.Dehomogenization
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Affine dehomogenization and fiber projections on a cone

Let `Λ : Fin (n + 1) → ι → k` be linear forms with `∑ i, Λ 0 i • w i = 1`, so that `w` lies in
the affine chart `Λ 0 = 1`. We establish:

* `TauCeti.evalTail Λ w`: the map `k[X_1, …, X_n] → A` sending `X l` to the value
  `∑ i, Λ l.succ i • w i` of the form `Λ l.succ` at `w` (`algebraMap_evalTail_X`).

* `TauCeti.IsNoetherNormalization.algebraicIndependent_succ`: if `Λ` is a Noether normalization
  (`TauCeti.IsNoetherNormalization`) of `κ ∘ w`, the affine projection coordinates
  `∑ i, Λ j.succ i • w i` are algebraically independent.
* `TauCeti.IsNoetherNormalization.isIntegral_adjoin_succ`: if `Λ` is a Noether normalization of
  `g`, the coordinates of a point `v` on the cone of `g` with `∑ i, Λ 0 i • v i = 1` are integral
  over its affine projection coordinates.
* `TauCeti.exists_fiber_aeval_ne_zero`, `TauCeti.exists_fiber_aeval_ne_zero_of_isAlgebraic`: over
  an infinite field `k`, with no Noether normalization hypothesis, a polynomial whose value at `w`
  is nonzero and algebraic over the affine projection stays nonzero at every field-valued point
  of the fiber of the cone of `w` (`TauCeti.LiesOnCone k w`) above `[1 : q]`, for some
  `q : Fin n → k`.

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

section EvalTail

variable {k ι A : Type*} {n : ℕ} [CommRing k] [Fintype ι] [CommRing A] [Algebra k A]

/-- The map from the polynomial ring in `n` variables sending `X l` to `∑ j, Λ l.succ j • w j`, the
values of the forms `Λ 1, …, Λ n` at `w`. -/
noncomputable abbrev evalTail (Λ : Fin (n + 1) → ι → k) (w : ι → A) :
    MvPolynomial (Fin n) k →ₐ[k] A :=
  aeval fun l ↦ ∑ j, Λ l.succ j • w j

/-- With the algebra structure given by `evalTail Λ w`, the variable `X l` maps to the value
`∑ j, Λ l.succ j • w j` of `Λ l.succ` at `w`. -/
theorem algebraMap_evalTail_X (Λ : Fin (n + 1) → ι → k) (w : ι → A) (l : Fin n) :
    letI := (evalTail Λ w).toRingHom.toAlgebra
    algebraMap (MvPolynomial (Fin n) k) A (X l) = ∑ j, Λ l.succ j • w j := by
  rw [RingHom.algebraMap_toAlgebra, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
  exact aeval_X _ l

end EvalTail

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
  obtain ⟨G, hG, hGP⟩ :=
    exists_isHomogeneous_dehomogenize_eq (0 : Fin (n + 1)) (le_refl P.totalDegree)
  have hGw : aeval (fun j ↦ ∑ i, Λ j i • (κ ∘ w) i) G = 0 := by
    have hcomp : aeval (fun j ↦ ∑ i, Λ j i • (κ ∘ w) i) =
        κ.comp (aeval (fun j ↦ ∑ i, Λ j i • w i)) :=
      algHom_ext fun j ↦ by simp [Function.comp_apply, map_sum, map_smul]
    -- the point `Λ (w)` has first coordinate `1`, so it is the chart point of `Λ 1 (w), …`
    have hpt : (fun j ↦ ∑ i, Λ j i • w i) =
        (0 : Fin (n + 1)).insertNth 1 fun j : Fin n ↦ ∑ i, Λ j.succ i • w i := by
      funext j
      refine Fin.cases ?_ (fun j ↦ ?_) j <;> simp [hw₀]
    rw [hcomp, AlgHom.comp_apply, hpt, ← aeval_dehomogenize, hGP, hP, map_zero]
  have hG0 : G = 0 := (isNoetherNormalization_iff.mp hΛ).left G P.totalDegree hG hGw
  rw [← hGP, hG0, map_zero]

/-- Every coordinate of a field-valued point `v` on the cone of `g` with `∑ i, Λ 0 i • v i = 1`
is integral over `Algebra.adjoin k (Set.range fun j ↦ ∑ l, Λ j.succ l • v l)`. -/
theorem IsNoetherNormalization.isIntegral_adjoin_succ {K : Type w} [Field K] [Algebra k K]
    {g : ι → L} {v : ι → K} (hΛ : IsNoetherNormalization.{w} k Λ g)
    (hv : LiesOnCone k g v) (hv₀ : ∑ i, Λ 0 i • v i = 1) (i : ι) :
    IsIntegral (Algebra.adjoin k (Set.range fun j : Fin n ↦ ∑ l, Λ j.succ l • v l)) (v i) :=
  (isNoetherNormalization_iff.mp hΛ).right K v hv _
    (Fin.cases (hv₀.symm ▸ one_mem _) fun j ↦ Algebra.subset_adjoin ⟨j, rfl⟩) i

/-- Evaluating `P.eval₂ (aeval fun j ↦ Λ j.succ (X)) b` at a point `u` evaluates `P` at the
affine coordinates `Λ j.succ (u)` and at `aeval u b`. -/
private theorem aeval_eval₂_aeval_succ {B : Type*} [CommRing B] [Algebra k B]
    (P : Polynomial (MvPolynomial (Fin n) k)) (b : MvPolynomial ι k) (u : ι → B) :
    aeval u (P.eval₂ (aeval fun j : Fin n ↦ ∑ i, Λ j.succ i • X i).toRingHom b) =
      P.eval₂ (aeval fun j : Fin n ↦ ∑ i, Λ j.succ i • u i).toRingHom (aeval u b) := by
  -- an algebra map commutes with `eval₂`, and composing with `aeval` substitutes
  have hcomp :
      (aeval (R := k) u).toRingHom.comp
        (aeval fun j : Fin n ↦ ∑ i, Λ j.succ i • (X i : MvPolynomial ι k)).toRingHom =
      (aeval (R := k) fun j : Fin n ↦ ∑ i, Λ j.succ i • u i).toRingHom := by
    refine RingHom.ext fun x ↦ ?_
    simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, comp_aeval_apply]
    exact congrArg (aeval · x) (funext fun j ↦ by simp [map_sum, map_smul])
  rw [← hcomp]
  exact Polynomial.hom_eval₂ P _ (aeval u).toRingHom b

end AlgebraicIndependence

universe u
variable {k ι A : Type*} {n : ℕ} [Field k] [Infinite k] [Fintype ι] [CommRing A] [Algebra k A]
  {w : ι → A} {Λ : Fin (n + 1) → ι → k}

/-- Over an infinite field `k`, if `aeval w b` satisfies a polynomial relation `P` with nonzero
constant term over `Λ 1 (w), …, Λ n (w)` (where `Λ 0 (w) = 1`), then there exists `q : Fin n → k`
such that `aeval v b ≠ 0` at every field-valued point `v` on the cone of `w` over `[1 : q]`. -/
theorem exists_fiber_aeval_ne_zero (hw₀ : ∑ i, Λ 0 i • w i = 1) (b : MvPolynomial ι k)
    (P : Polynomial (MvPolynomial (Fin n) k)) (hP₀ : P.coeff 0 ≠ 0)
    (hP : P.eval₂ (aeval (R := k) (fun j : Fin n ↦ ∑ i, Λ j.succ i • w i)).toRingHom
      (aeval w b) = 0) :
    ∃ q : Fin n → k, ∀ {K : Type u} [Field K] [Algebra k K] (v : ι → K),
      LiesOnCone k w v → ∑ i, Λ 0 i • v i = 1 →
      (∀ j : Fin n, ∑ i, Λ j.succ i • v i = algebraMap k K (q j)) → aeval v b ≠ 0 := by
  obtain ⟨q, hq⟩ := MvPolynomial.exists_eval_ne_zero hP₀
  let Lform (j : Fin (n + 1)) : MvPolynomial ι k := ∑ i, Λ j i • X i
  have hL₀ : (Lform 0).IsHomogeneous 1 := by
    simpa using (mem_homogeneousSubmodule 1 _).mp (sum_smul_X_pow_mem_homogeneousSubmodule (Λ 0) 1)
  let Q : MvPolynomial ι k :=
    P.eval₂ (aeval fun j : Fin n ↦ ∑ i, Λ j.succ i • (X i : MvPolynomial ι k)).toRingHom b
  let G : MvPolynomial ι k := Q.homogenizeWith (Lform 0) Q.totalDegree
  have hG : G.IsHomogeneous Q.totalDegree := isHomogeneous_homogenizeWith hL₀
  have hGw : aeval w G = 0 := by
    rw [apply_homogenizeWith_eq_of_map_eq_one _ (by simp [Lform, hw₀]) le_rfl,
      aeval_eval₂_aeval_succ]
    exact hP
  refine ⟨q, fun {K} _ _ v hv hv₀ hqv hbv ↦ ?_⟩
  have hGv : aeval v G = 0 := (liesOnCone_iff.mp hv) G Q.totalDegree hG hGw
  have hGv_eval : aeval v G = algebraMap k K (MvPolynomial.eval q (P.coeff 0)) := by
    rw [apply_homogenizeWith_eq_of_map_eq_one _ (by simp [Lform, hv₀]) le_rfl,
      aeval_eval₂_aeval_succ, hbv, Polynomial.eval₂_at_zero]
    have hq_comp : (fun j : Fin n ↦ ∑ i, Λ j.succ i • v i) = algebraMap k K ∘ q := funext hqv
    rw [hq_comp, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, aeval_algebraMap_apply,
      MvPolynomial.aeval_eq_eval]
  exact hq ((algebraMap k K).injective (by rw [← hGv_eval, hGv, map_zero]))

/-- Over an infinite field `k`, if `A` is a domain, `aeval w b ≠ 0`, and `aeval w b` is algebraic
over `MvPolynomial (Fin n) k` acting via `X j ↦ ∑ i, Λ j.succ i • w i` (with `Λ 0 (w) = 1`), then
`aeval v b ≠ 0` at every field-valued point `v` on the cone of `w` over `[1 : q]`, for some
`q`. -/
theorem exists_fiber_aeval_ne_zero_of_isAlgebraic [IsDomain A] [Algebra (MvPolynomial (Fin n) k) A]
    [IsScalarTower k (MvPolynomial (Fin n) k) A] (hw₀ : ∑ i, Λ 0 i • w i = 1)
    (hmap : ∀ j : Fin n, algebraMap (MvPolynomial (Fin n) k) A (X j) = ∑ i, Λ j.succ i • w i)
    (b : MvPolynomial ι k) (hb : aeval w b ≠ 0)
    (halg : IsAlgebraic (MvPolynomial (Fin n) k) (aeval w b)) :
    ∃ q : Fin n → k, ∀ {K : Type u} [Field K] [Algebra k K] (v : ι → K),
      LiesOnCone k w v → ∑ i, Λ 0 i • v i = 1 →
      (∀ j : Fin n, ∑ i, Λ j.succ i • v i = algebraMap k K (q j)) → aeval v b ≠ 0 := by
  obtain ⟨P, hP₀, hP⟩ :=
    halg.exists_coeff_ne_zero_and_aeval_eq_zero (mem_nonZeroDivisors_of_ne_zero hb)
  have hhom : IsScalarTower.toAlgHom k (MvPolynomial (Fin n) k) A =
      aeval (R := k) (fun j : Fin n ↦ ∑ i, Λ j.succ i • w i) :=
    MvPolynomial.algHom_ext fun j ↦ by simp [hmap j]
  exact exists_fiber_aeval_ne_zero hw₀ b P hP₀ (by rwa [← congrArg AlgHom.toRingHom hhom])

end TauCeti
