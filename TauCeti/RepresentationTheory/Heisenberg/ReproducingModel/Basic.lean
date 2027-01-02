/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
public import Mathlib.Analysis.Complex.Basic

/-!
# Heisenberg data and their vacua

This file sets up the abstract data for the reproducing `L¹` model of a Heisenberg representation,
the model that covers the real places and the adeles uniformly. The data are a topological abelian
group `W` with a measure `μ`, a continuous alternating bicharacter `β` on `W` (the cocycle of a
Heisenberg group), and a vacuum `e` for the pair `(β, μ)`.

## Main definitions

* `TauCeti.Heisenberg W`: a continuous function `β : W → W → ℂ`, multiplicative in each variable,
  with values of modulus one and `β x x = 1`; the cocycle of a Heisenberg group.
* `TauCeti.Heisenberg.Rep`: a representation of `β` on a complex normed space `X`, a family of
  linear isometries `ρ x` with `ρ x ∘ ρ y = β x y • ρ (x + y)` and `(x, v) ↦ ρ x v` continuous.
* `TauCeti.Heisenberg.IsVacuum`: a continuous, integrable, even, real-valued `e` with `e 0 = 1`
  playing the part of the matrix coefficient of a vacuum vector (a Gaussian, or a lattice indicator
  times a semicharacter), pinned down by a twisted convolution identity.

## Main results

* `TauCeti.Heisenberg.IsVacuum.integral_norm_sq_eq_one`, `TauCeti.Heisenberg.IsVacuum.norm_le_one`:
  a vacuum has `L²` norm one and is bounded by one.
* `TauCeti.Heisenberg.IsVacuum.integrable_mul_kernel`: the reproducing kernel `β y x * e (x - y)`
  is a continuous contraction, so multiplying an integrable function by it keeps it integrable;
  this is the kernel of the reproducing identity that the model is built on.

The reproducing `L¹` model itself, the Heisenberg representation on it and Schur's lemma are built
on these data in the files that follow.

## References

The abstract reproducing-model setup (a Heisenberg datum, its vacua and the associated `L¹`
model) is adapted from the `grh` Lean development at <https://github.com/lsernau/grh-lean>.
-/

public section

noncomputable section

section Heisenberg

open MeasureTheory ComplexConjugate

variable (W : Type*) [AddCommGroup W] [TopologicalSpace W]

/-- A continuous function `β` on `W × W`, with `W` an abelian group with a topology, with values of
modulus one, multiplicative in each variable, and `β x x = 1`; the cocycle of a Heisenberg
group. -/
structure TauCeti.Heisenberg where
  /-- The bicharacter `β x y`, a complex-valued function on `W × W`. -/
  β : W → W → ℂ
  /-- `β` is multiplicative in its first variable. -/
  add_left (x x' y : W) : β (x + x') y = β x y * β x' y
  /-- `β` is multiplicative in its second variable. -/
  add_right (x y y' : W) : β x (y + y') = β x y * β x y'
  /-- `β` is alternating: it is `1` on the diagonal. -/
  self_eq_one (x : W) : β x x = 1
  /-- The values of `β` have modulus one. -/
  norm_eq_one (x y : W) : ‖β x y‖ = 1
  /-- `β` is jointly continuous on `W × W`. -/
  cont : Continuous fun p : W × W ↦ β p.1 p.2

namespace TauCeti.Heisenberg

variable {W} [MeasurableSpace W]
  (H : Heisenberg W) (μ : outParam (Measure W)) (e : outParam (W → ℂ))

/-- A representation of the Heisenberg datum `H`: linear isometries `ρ x`, `x : W`, of a complex
normed space `X`, with `ρ x ∘ ρ y = β x y • ρ (x + y)` and `(x, v) ↦ ρ x v` continuous. -/
structure Rep (X : Type*) [NormedAddCommGroup X] [NormedSpace ℂ X] where
  /-- The operator `ρ x` on `X` attached to the vector `x` of `W`. -/
  ρ : W → X →L[ℂ] X
  /-- The Heisenberg relation `ρ x ∘ ρ y = β x y • ρ (x + y)`. -/
  mul (x y : W) (v : X) : ρ x (ρ y v) = β H x y • ρ (x + y) v
  /-- Each `ρ x` is an isometry. -/
  norm_map (x : W) (v : X) : ‖ρ x v‖ = ‖v‖
  /-- The map `(x, v) ↦ ρ x v` is jointly continuous on `W × X`. -/
  cont : Continuous fun p : W × X ↦ ρ p.1 p.2

/-- The function `e : W → ℂ` is a vacuum for `β` and `μ`: continuous, integrable, even,
real-valued, `e 0 = 1`, and `∫ e z * e (x - y - z) * β z y * β (z + y) x dμ z = e y * e x`. -/
class IsVacuum where
  /-- `e` is continuous. -/
  cont : Continuous e
  /-- `e` is normalized to take the value `1` at the origin. -/
  apply_zero : e 0 = 1
  /-- `e` is even. -/
  apply_neg (x : W) : e (-x) = e x
  /-- `e` is real-valued. -/
  conj_apply (x : W) : conj (e x) = e x
  /-- The key identity: the convolution of `e` with itself at `x - y`, twisted by
  `β z y * β (z + y) x`, is `e y * e x`. -/
  twisted_conv (y x : W) :
      ∫ z : W, e z * (β H z y * (β H (z + y) x * e (x - (z + y)))) ∂μ = e y * e x
  /-- `e` is integrable for `μ`. -/
  integrable : Integrable e μ

end TauCeti.Heisenberg

end Heisenberg

section HeisenbergBasic

open MeasureTheory Complex

namespace TauCeti.Heisenberg

section Bicharacter

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W} (x y : W)

attribute [fun_prop] cont Rep.cont

/-- The bicharacter `β` is continuous in its first variable. -/
@[fun_prop]
lemma continuous_beta_left (z : W) : Continuous fun w : W ↦ H.β w z :=
  H.cont.comp (continuous_id.prodMk continuous_const)

@[simp]
lemma beta_ne_zero : H.β x y ≠ 0 := by simp [← norm_pos_iff, norm_eq_one]

@[simp]
lemma beta_zero_left : H.β 0 y = 1 := by simpa using H.add_left 0 0 y

@[simp]
lemma beta_mul_beta : H.β x y * H.β y x = 1 := by
  -- Expand `β (x + y) (x + y) = 1` in both variables.
  have h_diag : H.β (x + y) (x + y) = 1 := H.self_eq_one _
  simpa [H.add_left, H.add_right, H.self_eq_one] using h_diag

@[simp]
lemma beta_zero_right : H.β y 0 = 1 := by simpa using beta_mul_beta 0 y

@[simp]
lemma beta_neg_left : H.β (-x) y = H.β y x := by
  -- Both sides are inverse to `β x y`.
  have h_inv : H.β x y * H.β (-x) y = 1 := by
    rw [← H.add_left, add_neg_cancel, beta_zero_left]
  exact inv_unique h_inv (beta_mul_beta x y)

@[simp]
lemma beta_neg_right : H.β x (-y) = H.β y x := by rw [← beta_neg_left, neg_neg]

@[simp]
lemma conj_beta : starRingEnd ℂ (H.β x y) = H.β y x := by
  rw [← Complex.inv_eq_conj (H.norm_eq_one x y)]
  exact inv_eq_of_mul_eq_one_right (beta_mul_beta x y)

end Bicharacter

section Rep

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] (R : H.Rep X) (w : X)

/-- In a Heisenberg representation, `ρ 0` is the identity. -/
@[simp]
lemma Rep.rho_zero_apply : R.ρ 0 w = w := by
  -- `ρ 0` is idempotent by the Heisenberg relation and an isometry, so it is the identity.
  have h_idem : R.ρ 0 (R.ρ 0 w) = R.ρ 0 w := by rw [R.mul, beta_zero_left, one_smul, add_zero]
  rw [← sub_eq_zero, ← norm_eq_zero, ← R.norm_map 0, map_sub, h_idem, sub_self, norm_zero]

end Rep

section Vacuum

variable {W : Type*} [AddCommGroup W] [TopologicalSpace W] {H : Heisenberg W}
  {mW : MeasurableSpace W} {μ : Measure W} {e : W → ℂ}

/-- A vacuum has `L²` norm one. -/
lemma IsVacuum.integral_norm_sq_eq_one (he : H.IsVacuum μ e) : ∫ x : W, ‖e x‖ ^ 2 ∂μ = 1 := by
  -- Take the convolution identity at `x = y = 0`: `e` is even and real, with `e 0 = 1`.
  have h_conv : ∫ z : W, e z * e z ∂μ = 1 := by
    simpa [he.apply_zero, he.apply_neg] using he.twisted_conv 0 0
  have h_sq (z : W) : e z * e z = (‖e z‖ : ℂ) ^ 2 := by rw [← mul_conj', he.conj_apply]
  rw [← ofReal_inj, ← integral_complex_ofReal]
  simpa [← h_sq] using h_conv

/-- A vacuum is bounded by one in absolute value. -/
lemma IsVacuum.norm_le_one (he : H.IsVacuum μ e) (x : W) : ‖e x‖ ≤ 1 := by
  -- `e x * e x` is the integral of a function of norm `‖e z‖ ^ 2`, whose integral is one.
  have h_integrand (z : W) :
      ‖e z * (H.β z x * (H.β (z + x) x * e (x - (z + x))))‖ = ‖e z‖ ^ 2 := by
    have hzx : x - (z + x) = -z := by abel
    rw [hzx]
    simp [H.norm_eq_one, he.apply_neg, sq]
  refine (sq_le_one_iff₀ (norm_nonneg _)).1 ?_
  calc ‖e x‖ ^ 2 = ‖∫ z : W, e z * (H.β z x * (H.β (z + x) x * e (x - (z + x)))) ∂μ‖ := by
        rw [he.twisted_conv, norm_mul, sq]
    _ ≤ ∫ z : W, ‖e z * (H.β z x * (H.β (z + x) x * e (x - (z + x))))‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = 1 := by simpa only [h_integrand] using he.integral_norm_sq_eq_one

/-- The kernel `β y x * e (x - y)` of the reproducing identity of a vacuum has norm at most one. -/
lemma IsVacuum.norm_beta_mul_le_one (he : H.IsVacuum μ e) (x y : W) :
    ‖H.β y x * e (x - y)‖ ≤ 1 := by
  simpa [H.norm_eq_one] using he.norm_le_one (x - y)

/-- Multiplication by the kernel `β y x * e (x - y)` does not increase the absolute value. -/
lemma IsVacuum.norm_mul_beta_mul_le (he : H.IsVacuum μ e) (x y : W) (a : ℂ) :
    ‖a * (H.β y x * e (x - y))‖ ≤ ‖a‖ := by
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg a) (he.norm_beta_mul_le_one x y)

variable [IsTopologicalAddGroup W] [BorelSpace W]

/-- For an integrable `f`, the function `y ↦ f y * (β y x * e (x - y))`, that is `f` times the
kernel of the reproducing identity, is integrable: the kernel is continuous and of norm at most
one. -/
lemma IsVacuum.integrable_mul_kernel (he : H.IsVacuum μ e) (x : W) {f : W → ℂ}
    (hf : Integrable f μ) :
    Integrable (fun y : W ↦ f y * (H.β y x * e (x - y))) μ := by
  -- The kernel `H.β y x * e (x - y)` is continuous and of norm at most one.
  have h_cont : Continuous e := he.cont
  have hker : Continuous fun y : W ↦ H.β y x * e (x - y) :=
    (continuous_beta_left x).mul (h_cont.comp (continuous_const.sub continuous_id))
  exact hf.mono (hf.aestronglyMeasurable.mul hker.aestronglyMeasurable)
    (.of_forall fun y ↦ he.norm_mul_beta_mul_le x y (f y))

end Vacuum

end TauCeti.Heisenberg

end HeisenbergBasic
