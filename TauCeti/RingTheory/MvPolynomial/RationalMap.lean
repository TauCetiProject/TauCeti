/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Affine rational maps represented by polynomials with a common denominator

An affine rational map from `σ → R` to `τ → R` is presented by a denominator
`denom : MvPolynomial σ R` and numerators `num : τ → MvPolynomial σ R`. Over a field `K`,
`AffineRationalMap.dom` is the basic Zariski-open locus where `denom ≠ 0`, whose complement is
Zariski-closed (`AffineRationalMap.isClosed_compl_dom`). Composition uses homogenized
substitution via `MvPolynomial.homogenizeEquiv` and scales by `f.denom` so
`(g.comp f).dom = {x ∈ f.dom | f.eval x ∈ g.dom}`.

## Main definitions

* `TauCeti.AffineRationalMap`: rational map `σ → τ` with common polynomial denominator.
* `TauCeti.AffineRationalMap.dom`, `TauCeti.AffineRationalMap.eval`,
  `TauCeti.AffineRationalMap.id`, `TauCeti.AffineRationalMap.comp`: domain, evaluation, identity,
  and composition over a field.
-/

public section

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
  let h := MvPolynomial.aeval (Option.elim' f.denom f.num)
  { denom := f.denom * h ((MvPolynomial.homogenizeEquiv τ R N
      ⟨g.denom, (MvPolynomial.mem_restrictTotalDegree τ N g.denom).2 (le_max_left _ _)⟩ :
        MvPolynomial (Option τ) R))
    num := fun u ↦ f.denom * h ((MvPolynomial.homogenizeEquiv τ R N
      ⟨g.num u, (MvPolynomial.mem_restrictTotalDegree τ N (g.num u)).2
        ((Finset.le_sup (f := fun v ↦ (g.num v).totalDegree) (Finset.mem_univ u)).trans
          (le_max_right _ _))⟩ : MvPolynomial (Option τ) R)) }

private theorem eval_aeval_homogenizeEquiv {σ τ K : Type*} [Field K] {N : ℕ}
    (p : MvPolynomial.restrictTotalDegree τ K N) (g : τ → MvPolynomial σ K)
    (d : MvPolynomial σ K) {x : σ → K} (hd : MvPolynomial.eval x d ≠ 0) :
    MvPolynomial.eval x (MvPolynomial.aeval (Option.elim' d g)
      (MvPolynomial.homogenizeEquiv τ K N p : MvPolynomial (Option τ) K)) =
      MvPolynomial.eval x d ^ N *
        MvPolynomial.eval (fun t ↦ MvPolynomial.eval x (g t) / MvPolynomial.eval x d)
          (p : MvPolynomial τ K) := by
  have hcomp : (fun o ↦ MvPolynomial.aeval x (Option.elim' d g o)) = MvPolynomial.eval x d •
      Option.elim' 1 (fun t ↦ MvPolynomial.eval x (g t) / MvPolynomial.eval x d) := by
    ext (_ | t) <;> simp [MvPolynomial.aeval_eq_eval, mul_div_cancel₀ _ hd]
  conv_lhs =>
    rw [← MvPolynomial.aeval_eq_eval, MvPolynomial.comp_aeval_apply, hcomp,
      MvPolynomial.aeval_eq_eval, (MvPolynomial.homogenizeEquiv τ K N p).property.eval_smul,
      ← MvPolynomial.eval_aeval_option_elim_one_X, MvPolynomial.aeval_homogenizeEquiv_one_X]

@[simp] theorem mem_dom_comp_iff {σ τ υ K : Type*} [Field K] [Fintype υ]
    (g : AffineRationalMap τ υ K) (f : AffineRationalMap σ τ K) (x : σ → K) :
    x ∈ (g.comp f).dom ↔ x ∈ f.dom ∧ f.eval x ∈ g.dom := by
  dsimp [comp]; rw [mem_dom_iff, map_mul, mul_ne_zero_iff]
  refine and_congr_right fun hx ↦ ?_
  rw [eval_aeval_homogenizeEquiv _ _ _ hx, mul_ne_zero_iff,
    and_iff_right (pow_ne_zero _ hx), mem_dom_iff]; rfl

theorem eval_comp {σ τ υ K : Type*} [Field K] [Fintype υ]
    (g : AffineRationalMap τ υ K) (f : AffineRationalMap σ τ K) {x : σ → K}
    (hx : x ∈ (g.comp f).dom) : (g.comp f).eval x = g.eval (f.eval x) := by
  obtain ⟨hxf, hxg⟩ := (mem_dom_comp_iff g f x).1 hx; ext u; dsimp [comp, eval]
  rw [map_mul, map_mul, eval_aeval_homogenizeEquiv _ _ _ hxf,
    eval_aeval_homogenizeEquiv _ _ _ hxf]
  simp_rw [← f.eval_apply]
  have hpow := pow_ne_zero
    (max g.denom.totalDegree (Finset.univ.sup fun v ↦ (g.num v).totalDegree)) hxf
  rw [mem_dom_iff] at hxf hxg
  field_simp [hxf, hpow, hxg]

end AffineRationalMap

end TauCeti
