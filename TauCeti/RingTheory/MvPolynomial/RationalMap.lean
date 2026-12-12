/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure
import Mathlib.Algebra.MvPolynomial.Eval

/-!
# Affine rational maps represented by polynomials with a common denominator

An affine rational map from `σ → R` to `τ → R` is presented by a denominator
`denom : MvPolynomial σ R` and numerators `num : τ → MvPolynomial σ R`. Over a field `K`,
`AffineRationalMap.dom` is the basic Zariski-open locus where `denom ≠ 0`, whose complement is
Zariski-closed (`AffineRationalMap.isClosed_compl_dom`). Composition uses homogenized
substitution `MvPolynomial.substHomog` and scales by `f.denom` so
`(g.comp f).dom = {x ∈ f.dom | f.eval x ∈ g.dom}`.

## Main definitions

* `MvPolynomial.substHomog`: homogenized polynomial substitution clearing a common denominator.
* `TauCeti.AffineRationalMap`: rational map `σ → τ` with common polynomial denominator.
* `TauCeti.AffineRationalMap.dom`, `TauCeti.AffineRationalMap.eval`,
  `TauCeti.AffineRationalMap.id`, `TauCeti.AffineRationalMap.comp`: domain, evaluation, identity,
  and composition over a field.
-/

public section

namespace MvPolynomial

open Finset

/-- Homogenized substitution into `p`: replacing each variable `t` by `g t / d` and clearing
denominators by `d ^ N`. When `p.totalDegree ≤ N` and `eval x d ≠ 0`, this evaluates to
`eval x d ^ N * eval (fun t ↦ eval x (g t) / eval x d) p`. -/
noncomputable def substHomog {σ τ R : Type*} [CommSemiring R] (p : MvPolynomial τ R)
    (g : τ → MvPolynomial σ R) (d : MvPolynomial σ R) (N : ℕ) : MvPolynomial σ R :=
  ∑ m ∈ p.support, C (p.coeff m) * d ^ (N - m.sum fun _ e ↦ e) * ∏ t ∈ m.support, g t ^ m t

theorem eval_substHomog {σ τ K : Type*} [Field K] (p : MvPolynomial τ K)
    (g : τ → MvPolynomial σ K) (d : MvPolynomial σ K) {N : ℕ} (hN : p.totalDegree ≤ N)
    {x : σ → K} (hd : eval x d ≠ 0) :
    eval x (p.substHomog g d N) = eval x d ^ N * eval (fun t ↦ eval x (g t) / eval x d) p := by
  rw [substHomog, map_sum, eval_eq _ p, mul_sum]; refine sum_congr rfl fun m hm ↦ ?_
  have hprod : (∏ t ∈ m.support, (eval x (g t) / eval x d) ^ m t) =
      (∏ t ∈ m.support, eval x (g t) ^ m t) / eval x d ^ (m.sum fun _ e ↦ e) := by
    simp_rw [div_pow, prod_div_distrib, prod_pow_eq_pow_sum, Finsupp.sum]
  simp only [map_mul, map_pow, eval_C, map_prod, hprod]
  rw [mul_left_comm, mul_div_assoc', mul_div_right_comm, div_eq_mul_inv,
    ← pow_sub₀ _ hd ((le_totalDegree hm).trans hN)]; ring

end MvPolynomial

namespace TauCeti

open MvPolynomial

/-- A presentation of a rational map from `σ`-tuples to `τ`-tuples by a single polynomial
denominator `denom` and numerator polynomials `num`. -/
@[ext]
structure AffineRationalMap (σ τ R : Type*) [CommSemiring R] where
  /-- Common denominator polynomial. -/
  denom : MvPolynomial σ R
  /-- Numerator polynomial for each target coordinate. -/
  num : τ → MvPolynomial σ R

namespace AffineRationalMap

section Field

variable {σ τ K : Type*} [Field K]

/-- The basic Zariski-open domain where the common denominator does not vanish. -/
def dom (f : AffineRationalMap σ τ K) : Set (σ → K) :=
  {x | MvPolynomial.eval x f.denom ≠ 0}

theorem mem_dom_iff (f : AffineRationalMap σ τ K) (x : σ → K) :
    x ∈ f.dom ↔ MvPolynomial.eval x f.denom ≠ 0 := Iff.rfl
theorem compl_dom_eq_zeroLocus (f : AffineRationalMap σ τ K) :
    f.domᶜ = MvPolynomial.zeroLocus K (Ideal.span {f.denom}) := by
  ext x; simp [mem_dom_iff, MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]
theorem isClosed_compl_dom (f : AffineRationalMap σ τ K) :
    (MvPolynomial.zariskiClosure K).IsClosed f.domᶜ := by
  rw [compl_dom_eq_zeroLocus]; exact MvPolynomial.zariskiClosure_isClosed_zeroLocus _
/-- Evaluate an affine rational map at a point `x` as `x ↦ (num t)(x) / denom(x)`. -/
noncomputable def eval (f : AffineRationalMap σ τ K) (x : σ → K) : τ → K :=
  fun t ↦ MvPolynomial.eval x (f.num t) / MvPolynomial.eval x f.denom
@[simp] theorem eval_apply (f : AffineRationalMap σ τ K) (x : σ → K) (t : τ) :
    f.eval x t = MvPolynomial.eval x (f.num t) / MvPolynomial.eval x f.denom := (rfl)
end Field
/-- The identity affine rational map. -/
noncomputable def id (σ R : Type*) [CommSemiring R] : AffineRationalMap σ σ R where
  denom := 1; num := MvPolynomial.X
@[simp] theorem dom_id {σ K : Type*} [Field K] : (id σ K).dom = Set.univ := by
  ext x; simp [mem_dom_iff, id]
@[simp] theorem eval_id {σ K : Type*} [Field K] (x : σ → K) : (id σ K).eval x = x := by
  ext t; simp [id]

/-- Composition of affine rational maps by homogenized substitution into `g` with denominator
`f.denom`, scaled by `f.denom` so that `x ∈ (g.comp f).dom ↔ x ∈ f.dom ∧ f.eval x ∈ g.dom`. -/
noncomputable def comp {σ τ υ R : Type*} [CommSemiring R] [Fintype υ]
    (g : AffineRationalMap τ υ R) (f : AffineRationalMap σ τ R) : AffineRationalMap σ υ R :=
  let N := max g.denom.totalDegree (Finset.univ.sup fun u ↦ (g.num u).totalDegree)
  { denom := f.denom * g.denom.substHomog f.num f.denom N
    num := fun u ↦ f.denom * (g.num u).substHomog f.num f.denom N }

@[simp] theorem mem_dom_comp_iff {σ τ υ K : Type*} [Field K] [Fintype υ]
    (g : AffineRationalMap τ υ K) (f : AffineRationalMap σ τ K) (x : σ → K) :
    x ∈ (g.comp f).dom ↔ x ∈ f.dom ∧ f.eval x ∈ g.dom := by
  dsimp [comp]; rw [mem_dom_iff, map_mul, mul_ne_zero_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [MvPolynomial.eval_substHomog _ _ _ (le_max_left _ _) hx, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ hx), mem_dom_iff]; rfl

theorem eval_comp {σ τ υ K : Type*} [Field K] [Fintype υ]
    (g : AffineRationalMap τ υ K) (f : AffineRationalMap σ τ K) {x : σ → K}
    (hx : x ∈ (g.comp f).dom) : (g.comp f).eval x = g.eval (f.eval x) := by
  obtain ⟨hxf, hxg⟩ := (mem_dom_comp_iff g f x).1 hx; ext u; dsimp [comp, eval]
  rw [map_mul, map_mul, MvPolynomial.eval_substHomog _ _ _ (le_max_left _ _) hxf,
    MvPolynomial.eval_substHomog _ _ _ ((Finset.le_sup (f := fun v ↦ (g.num v).totalDegree)
      (Finset.mem_univ u)).trans (le_max_right _ _)) hxf]
  simp_rw [← f.eval_apply]
  have hpow := pow_ne_zero
    (max g.denom.totalDegree (Finset.univ.sup fun v ↦ (g.num v).totalDegree)) hxf
  rw [mem_dom_iff] at hxf hxg
  field_simp [hxf, hpow, hxg]

end AffineRationalMap

end TauCeti
