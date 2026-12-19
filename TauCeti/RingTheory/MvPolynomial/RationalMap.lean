/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.HomogenizeEquiv
public import TauCeti.RingTheory.MvPolynomial.ZariskiClosure

/-!
# Polynomial presentations of affine rational maps with a common denominator

A polynomial presentation `TauCeti.RationalMapPresentation σ τ R` of an affine rational map from
`σ → R` to `τ → R` consists of a common denominator `denom : MvPolynomial σ R` and numerators
`num : τ → MvPolynomial σ R`. Over a semifield `K`, `RationalMapPresentation.dom` is the
locus where the denominator does not vanish, and `RationalMapPresentation.eval` gives
totalized evaluation. Over a field, the complement is a Zariski-closed zero locus
(`RationalMapPresentation.isClosed_compl_dom` and `RationalMapPresentation.compl_dom_eq_zeroLocus`).
A zero denominator gives an empty domain.
Composition uses homogenized substitution via
`MvPolynomial.homogenizeEquiv` and scales by `f.denom`. Over a semifield,
`(g.comp f).dom = {x ∈ f.dom | f.eval x ∈ g.dom}`.

## Main definitions

* `TauCeti.RationalMapPresentation`: polynomial presentation `σ → τ` with common denominator.
* `TauCeti.RationalMapPresentation.dom`, `TauCeti.RationalMapPresentation.eval`: domain and
  totalized evaluation over a semifield.
* `TauCeti.RationalMapPresentation.id`, `TauCeti.RationalMapPresentation.comp`: identity and
  composition over a commutative semiring.
-/

public section

namespace TauCeti

open MvPolynomial

/-- A presentation of a rational map from `σ`-tuples to `τ`-tuples by a single polynomial
denominator `denom` and numerator polynomials `num`. The denominator may be zero, in which
case the presentation has empty domain over a field. -/
@[ext]
structure RationalMapPresentation (σ τ R : Type*) [CommSemiring R] where
  /-- Common denominator polynomial. -/
  denom : MvPolynomial σ R
  /-- Numerator polynomial for each target coordinate. -/
  num : τ → MvPolynomial σ R

namespace RationalMapPresentation

section Domain

variable {σ τ K : Type*} [Semifield K]

/-- The basic Zariski-open domain where the common denominator does not vanish. -/
def dom (f : RationalMapPresentation σ τ K) : Set (σ → K) :=
  {x | MvPolynomial.eval x f.denom ≠ 0}

/-- A point belongs to `f.dom` if and only if `f.denom` does not vanish at that point. -/
theorem mem_dom_iff (f : RationalMapPresentation σ τ K) (x : σ → K) :
    x ∈ f.dom ↔ MvPolynomial.eval x f.denom ≠ 0 := Iff.rfl

end Domain

section Geometry

variable {σ τ K : Type*} [Field K]

/-- The complement of `f.dom` is the zero locus of `Ideal.span {f.denom}`. -/
theorem compl_dom_eq_zeroLocus (f : RationalMapPresentation σ τ K) :
    f.domᶜ = MvPolynomial.zeroLocus K (Ideal.span {f.denom}) := by
  ext x; simp [mem_dom_iff, MvPolynomial.zeroLocus_span, MvPolynomial.aeval_def]

/-- The complement of `f.dom` is Zariski-closed. -/
theorem isClosed_compl_dom (f : RationalMapPresentation σ τ K) :
    (MvPolynomial.zariskiClosure K).IsClosed f.domᶜ := by
  rw [compl_dom_eq_zeroLocus]; exact MvPolynomial.zariskiClosure_isClosed_zeroLocus _

end Geometry

section Evaluation

variable {σ τ K : Type*} [Semifield K]

/-- Evaluate a rational map presentation at a point `x` as `t ↦ (num t)(x) / denom(x)`.
Division by zero in the semifield makes this totalized evaluation zero outside `dom`. -/
noncomputable def eval (f : RationalMapPresentation σ τ K) (x : σ → K) : τ → K :=
  fun t ↦ MvPolynomial.eval x (f.num t) / MvPolynomial.eval x f.denom

theorem eval_def (f : RationalMapPresentation σ τ K) (x : σ → K) :
    f.eval x = fun t ↦ MvPolynomial.eval x (f.num t) / MvPolynomial.eval x f.denom := (rfl)

/-- Coordinatewise evaluation formula for `RationalMapPresentation.eval`. -/
@[simp] theorem eval_apply (f : RationalMapPresentation σ τ K) (x : σ → K) (t : τ) :
    f.eval x t = MvPolynomial.eval x (f.num t) / MvPolynomial.eval x f.denom := (rfl)

/-- Totalized evaluation is zero off the domain of the presentation. -/
theorem eval_eq_zero_of_notMem_dom (f : RationalMapPresentation σ τ K) {x : σ → K}
    (hx : x ∉ f.dom) : f.eval x = 0 := by
  rw [mem_dom_iff, not_ne_iff] at hx
  ext t
  simp [hx]

end Evaluation

/-- The identity rational map presentation. -/
noncomputable def id (σ R : Type*) [CommSemiring R] : RationalMapPresentation σ σ R where
  denom := 1; num := MvPolynomial.X

/-- The identity presentation has denominator `1`. -/
@[simp] theorem id_denom (σ R : Type*) [CommSemiring R] : (id σ R).denom = 1 := (rfl)

/-- Each numerator of the identity presentation is the corresponding coordinate variable. -/
@[simp] theorem id_num {σ R : Type*} [CommSemiring R] (s : σ) :
    (id σ R).num s = MvPolynomial.X s := (rfl)

/-- The domain of the identity presentation is `Set.univ`. -/
@[simp] theorem dom_id {σ K : Type*} [Semifield K] : (id σ K).dom = Set.univ := by
  ext x; simp [mem_dom_iff]

/-- Evaluating the identity presentation at `x` returns `x`. -/
@[simp] theorem eval_id {σ K : Type*} [Semifield K] (x : σ → K) : (id σ K).eval x = x := by
  ext t; simp

section Degree

variable {τ υ R : Type*} [CommSemiring R] [Fintype υ]

/-- A common degree for homogenizing all coordinates and the denominator. -/
noncomputable def compDegree (g : RationalMapPresentation τ υ R) : ℕ :=
  max g.denom.totalDegree (Finset.univ.sup fun u ↦ (g.num u).totalDegree)

theorem denom_mem_restrictTotalDegree (g : RationalMapPresentation τ υ R) :
    g.denom ∈ MvPolynomial.restrictTotalDegree τ R g.compDegree :=
  (MvPolynomial.mem_restrictTotalDegree τ _ _).2 (le_max_left _ _)

theorem num_mem_restrictTotalDegree (g : RationalMapPresentation τ υ R) (u : υ) :
    g.num u ∈ MvPolynomial.restrictTotalDegree τ R g.compDegree :=
  (MvPolynomial.mem_restrictTotalDegree τ _ _).2
    ((Finset.le_sup (f := fun v ↦ (g.num v).totalDegree) (Finset.mem_univ u)).trans
      (le_max_right _ _))

end Degree

/-- Composition of rational map presentations by homogenized substitution into `g` with
denominator `f.denom`, scaled by `f.denom`. Over a semifield,
`x ∈ (g.comp f).dom ↔ x ∈ f.dom ∧ f.eval x ∈ g.dom`. -/
noncomputable def comp {σ τ υ R : Type*} [CommSemiring R] [Fintype υ]
    (g : RationalMapPresentation τ υ R) (f : RationalMapPresentation σ τ R) :
    RationalMapPresentation σ υ R :=
  let h := MvPolynomial.aeval (Option.elim' f.denom f.num)
  { denom := f.denom * h ((MvPolynomial.homogenizeEquiv τ R g.compDegree
      ⟨g.denom, g.denom_mem_restrictTotalDegree⟩ :
        MvPolynomial (Option τ) R))
    num := fun u ↦ f.denom * h ((MvPolynomial.homogenizeEquiv τ R g.compDegree
      ⟨g.num u, g.num_mem_restrictTotalDegree u⟩ : MvPolynomial (Option τ) R)) }

/-- The composite denominator is the homogenized substitution into `g.denom`,
multiplied by `f.denom`. -/
theorem comp_denom {σ τ υ R : Type*} [CommSemiring R] [Fintype υ]
    (g : RationalMapPresentation τ υ R) (f : RationalMapPresentation σ τ R) :
    (g.comp f).denom = f.denom * MvPolynomial.aeval (Option.elim' f.denom f.num)
      (MvPolynomial.homogenizeEquiv τ R g.compDegree
        ⟨g.denom, g.denom_mem_restrictTotalDegree⟩ :
          MvPolynomial (Option τ) R) := (rfl)

/-- Each composite numerator is the homogenized substitution into the corresponding
numerator of `g`, multiplied by `f.denom`. -/
theorem comp_num {σ τ υ R : Type*} [CommSemiring R] [Fintype υ]
    (g : RationalMapPresentation τ υ R) (f : RationalMapPresentation σ τ R) (u : υ) :
    (g.comp f).num u = f.denom * MvPolynomial.aeval (Option.elim' f.denom f.num)
      (MvPolynomial.homogenizeEquiv τ R g.compDegree
        ⟨g.num u, g.num_mem_restrictTotalDegree u⟩ : MvPolynomial (Option τ) R) := (rfl)

/-- Composing on the right with the identity preserves the polynomial presentation. -/
@[simp] theorem comp_id {σ τ R : Type*} [CommSemiring R] [Fintype τ]
    (g : RationalMapPresentation σ τ R) : g.comp (id σ R) = g := by
  ext <;> simp [comp_denom, comp_num, show (id σ R).num = MvPolynomial.X from funext id_num]

/-- Evaluating the composite denominator on the inner domain extracts the common factor. -/
theorem eval_comp_denom {σ τ υ K : Type*} [Semifield K] [Fintype υ]
    (g : RationalMapPresentation τ υ K) (f : RationalMapPresentation σ τ K) {x : σ → K}
    (hx : x ∈ f.dom) :
    MvPolynomial.eval x (g.comp f).denom =
      MvPolynomial.eval x f.denom * MvPolynomial.eval x f.denom ^ g.compDegree *
        MvPolynomial.eval (f.eval x) g.denom := by
  rw [comp_denom, map_mul, eval_aeval_homogenizeEquiv _ _ _ ((f.mem_dom_iff x).mp hx),
    mul_assoc, f.eval_def]

/-- Evaluating the composite numerator on the inner domain extracts the common factor. -/
theorem eval_comp_num {σ τ υ K : Type*} [Semifield K] [Fintype υ]
    (g : RationalMapPresentation τ υ K) (f : RationalMapPresentation σ τ K) {x : σ → K}
    (hx : x ∈ f.dom) (u : υ) :
    MvPolynomial.eval x ((g.comp f).num u) =
      MvPolynomial.eval x f.denom * MvPolynomial.eval x f.denom ^ g.compDegree *
        MvPolynomial.eval (f.eval x) (g.num u) := by
  rw [comp_num, map_mul, eval_aeval_homogenizeEquiv _ _ _ ((f.mem_dom_iff x).mp hx),
    mul_assoc, f.eval_def]

/-- The domain of the composite `g.comp f` is `f.dom ∩ f.eval ⁻¹' g.dom`. -/
@[simp] theorem mem_dom_comp_iff {σ τ υ K : Type*} [Semifield K] [Fintype υ]
    (g : RationalMapPresentation τ υ K) (f : RationalMapPresentation σ τ K) (x : σ → K) :
    x ∈ (g.comp f).dom ↔ x ∈ f.dom ∧ f.eval x ∈ g.dom := by
  by_cases hx : x ∈ f.dom
  · have hd := (f.mem_dom_iff x).mp hx
    rw [mem_dom_iff, eval_comp_denom g f hx, and_iff_right hx, mem_dom_iff]
    rw [mul_ne_zero_iff, and_iff_right (mul_ne_zero hd (pow_ne_zero _ hd))]
  · have hd := not_ne_iff.mp (mt (f.mem_dom_iff x).mpr hx)
    simp [mem_dom_iff, comp_denom, hd]

/-- A composite is defined on the part of the inner domain mapping to the outer domain. -/
theorem dom_comp {σ τ υ K : Type*} [Semifield K] [Fintype υ]
    (g : RationalMapPresentation τ υ K) (f : RationalMapPresentation σ τ K) :
    (g.comp f).dom = f.dom ∩ f.eval ⁻¹' g.dom :=
  Set.ext (mem_dom_comp_iff g f)

/-- On the domain of `f`, evaluating the composite equals `g.eval (f.eval x)`. -/
theorem eval_comp {σ τ υ K : Type*} [Semifield K] [Fintype υ]
    (g : RationalMapPresentation τ υ K) (f : RationalMapPresentation σ τ K) {x : σ → K}
    (hx : x ∈ f.dom) : (g.comp f).eval x = g.eval (f.eval x) := by
  have hxf := (f.mem_dom_iff x).mp hx
  ext u
  rw [eval_apply, eval_apply, eval_comp_num g f hx, eval_comp_denom g f hx]
  exact mul_div_mul_left _ _ (mul_ne_zero hxf (pow_ne_zero _ hxf))

/-- Composing on the left with the identity preserves the domain. -/
@[simp] theorem dom_id_comp {σ τ K : Type*} [Semifield K] [Fintype τ]
    (f : RationalMapPresentation σ τ K) : ((id τ K).comp f).dom = f.dom := by
  ext x
  simp

/-- Composing on the left with the identity preserves totalized evaluation. -/
@[simp]
theorem eval_id_comp {σ τ K : Type*} [Semifield K] [Fintype τ]
    (f : RationalMapPresentation σ τ K) (x : σ → K) :
    ((id τ K).comp f).eval x = f.eval x := by
  by_cases hx : x ∈ f.dom
  · rw [eval_comp _ f hx, eval_id]
  rw [eval_eq_zero_of_notMem_dom _ (by simpa using hx), f.eval_eq_zero_of_notMem_dom hx]

/-- Regrouping a composition of three presentations preserves the domain. -/
theorem dom_comp_assoc {σ τ υ ω K : Type*} [Semifield K] [Fintype υ] [Fintype ω]
    (h : RationalMapPresentation υ ω K) (g : RationalMapPresentation τ υ K)
    (f : RationalMapPresentation σ τ K) : (h.comp (g.comp f)).dom = ((h.comp g).comp f).dom := by
  ext x
  simp only [mem_dom_comp_iff, ← and_assoc]
  refine and_congr_right fun hfg ↦ ?_
  rw [eval_comp g f hfg.1]

/-- Regrouping a composition of three presentations preserves totalized evaluation. -/
theorem eval_comp_assoc {σ τ υ ω K : Type*} [Semifield K] [Fintype υ] [Fintype ω]
    (h : RationalMapPresentation υ ω K) (g : RationalMapPresentation τ υ K)
    (f : RationalMapPresentation σ τ K) (x : σ → K) :
    (h.comp (g.comp f)).eval x = ((h.comp g).comp f).eval x := by
  by_cases hx : x ∈ (h.comp (g.comp f)).dom
  case neg =>
    rw [eval_eq_zero_of_notMem_dom _ hx, eval_eq_zero_of_notMem_dom _ (by
      rwa [← dom_comp_assoc])]
  obtain ⟨hgf, _⟩ := (mem_dom_comp_iff h (g.comp f) x).1 hx
  obtain ⟨hf, hg⟩ := (mem_dom_comp_iff g f x).1 hgf
  rw [eval_comp h _ hgf, eval_comp g f hf, eval_comp _ f hf, eval_comp h g hg]

end RationalMapPresentation

end TauCeti
