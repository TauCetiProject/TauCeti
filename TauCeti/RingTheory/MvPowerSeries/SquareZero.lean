/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import TauCeti.RingTheory.MvPowerSeries.Derivative

import TauCeti.RingTheory.MvPowerSeries.Substitution

/-!
# Substitution of square-zero perturbations

Let `I` be an ideal of a commutative ring `R`. A multivariate power series has *coefficients in
`I`* when its image under the coefficientwise reduction `R → R ⧸ I` vanishes. This file collects
how substitution interacts with such series, for use in first-order deformation theory.

* **First-order Taylor formula.** If the perturbations `αₛ` pairwise multiply to zero, then
  `f(a + α) = f(a) + ∑ₛ αₛ · (∂ₛ f)(a)` for every power series `f` in finitely many variables
  (`MvPowerSeries.subst_add_eq_add_sum_mul_subst_pderiv`). For polynomials this is the Leibniz
  rule, and both sides are continuous in `f`.
* **First-order expansion in two variables.** The case of two variables, with explicit
  increments: `f(u + δ₀, v + δ₁) = f(u, v) + δ₀ · (∂₀ f)(u, v) + δ₁ · (∂₁ f)(u, v)`
  (`MvPowerSeries.subst_add_add_eq_add_mul_subst_pderiv`).
* If `I * J = ⊥`, the product of a series with coefficients in `I` and one with coefficients in
  `J` vanishes (`MvPowerSeries.mul_eq_zero_of_map_eq_zero`). Combined with the Taylor formula,
  a series with coefficients in a square-zero ideal `I` takes the same value at two
  substitutions congruent modulo `I`. More generally, if `I * J = ⊥`, a series with coefficients
  in `I` takes the same value at two substitutions congruent modulo `J`
  (`MvPowerSeries.subst_eq_subst_of_map_eq_zero`), without any square-zero hypothesis on `J`.
* Substitution and partial derivatives keep series whose coefficients a ring homomorphism `φ`
  kills, such as series with coefficients in `I` for `φ = R → R ⧸ I`
  (`MvPowerSeries.map_subst_eq_zero`, `MvPowerSeries.map_pderiv_eq_zero`).

In Lubin–Tate deformation theory these are applied with `J` the maximal ideal of a local ring and
`I` a square-zero ideal killed by `J`: a correction with coefficients in `I` only sees the
reduction of the formal group law it is substituted into.
-/

public section

namespace MvPowerSeries

variable {σ τ R : Type*} [CommRing R]

open WithPiTopology in
/-- **The first-order Taylor formula for substitution.** If the perturbations `α s` pairwise
multiply to zero, then `f(a + α) = f(a) + ∑ₛ α s · (∂ₛ f)(a)`. -/
theorem subst_add_eq_add_sum_mul_subst_pderiv [Fintype σ] {a α : σ → MvPowerSeries τ R}
    (ha : HasSubst a) (hαα : ∀ s t, α s * α t = 0) (f : MvPowerSeries σ R) :
    subst (a + α) f = subst a f + ∑ s, α s * subst a (pderiv s f) := by
  classical
  have hα : HasSubst α :=
    hasSubst_of_constantCoeff_nilpotent fun s ↦ ⟨2, by rw [sq, ← map_mul, hαα, map_zero]⟩
  let : UniformSpace R := ⊥
  have : DiscreteUniformity R := ⟨rfl⟩
  have haα := ha.add hα
  revert f
  rw [← funext_iff]
  -- Both sides are continuous in `f`, so it suffices to check the identity on polynomials.
  refine Continuous.ext_on denseRange_toMvPowerSeries (continuous_subst haα)
    ((continuous_subst ha).add (continuous_finsetSum _ fun s _ ↦
      continuous_const.mul ((continuous_subst ha).comp (continuous_pderiv s)))) ?_
  have h0 : subst a (0 : MvPowerSeries σ R) = 0 := by rw [← coe_substAlgHom ha, map_zero]
  have h1 : subst a (1 : MvPowerSeries σ R) = 1 := by rw [← coe_substAlgHom ha, map_one]
  rintro _ ⟨p, rfl⟩
  induction p using MvPolynomial.induction_on with
  | C r =>
    simp only [MvPolynomial.coe_C, subst_C, pderiv_C, h0, mul_zero,
      Finset.sum_const_zero, add_zero]
  | add p q hp hq =>
    simp only [MvPolynomial.coe_add, subst_add haα, subst_add ha,
      map_add] at hp hq ⊢
    rw [hp, hq]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  | mul_X p n hp =>
    simp only [MvPolynomial.coe_mul, MvPolynomial.coe_X, subst_mul haα,
      subst_mul ha, subst_X haα, subst_X ha, Derivation.leibniz, smul_eq_mul, subst_add ha,
      pderiv_X, Pi.add_apply] at hp ⊢
    rw [hp]
    -- the product of the first-order part of `p` with `α n` vanishes
    have hz : (∑ s, α s * subst a (pderiv s (p : MvPowerSeries σ R))) * α n = 0 := by
      rw [Finset.sum_mul]
      exact Finset.sum_eq_zero fun s _ ↦ by rw [mul_right_comm, hαα, zero_mul]
    have h₁ : ∑ x, α x * (subst a (p : MvPowerSeries σ R) *
        subst a ((Pi.single x (1 : MvPowerSeries σ R) : σ → MvPowerSeries σ R) n)) =
        α n * subst a (p : MvPowerSeries σ R) := by
      rw [Finset.sum_eq_single n (fun x _ hx ↦ by simp [Ne.symm hx, h0]) (by simp)]
      simp [h1]
    have h₂ : ∑ x, α x * (a n * subst a (pderiv x (p : MvPowerSeries σ R))) =
        (∑ x, α x * subst a (pderiv x (p : MvPowerSeries σ R))) * a n := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    simp only [mul_add, Finset.sum_add_distrib, h₁, h₂]
    linear_combination hz

/-- **First-order expansion in two variables.** If the increments `δ₀`, `δ₁` pairwise multiply to
zero, then `f(u + δ₀, v + δ₁) = f(u, v) + δ₀ · (∂₀ f)(u, v) + δ₁ · (∂₁ f)(u, v)`. -/
theorem subst_add_add_eq_add_mul_subst_pderiv {u v δ₀ δ₁ : MvPowerSeries τ R}
    (hu : PowerSeries.HasSubst u) (hv : PowerSeries.HasSubst v) (h₀₀ : δ₀ * δ₀ = 0)
    (h₀₁ : δ₀ * δ₁ = 0) (h₁₁ : δ₁ * δ₁ = 0) (f : MvPowerSeries (Fin 2) R) :
    f.subst ![u + δ₀, v + δ₁] =
      f.subst ![u, v] + δ₀ * (pderiv 0 f).subst ![u, v] + δ₁ * (pderiv 1 f).subst ![u, v] := by
  have e : ![u, v] + ![δ₀, δ₁] = ![u + δ₀, v + δ₁] := by
    funext s; fin_cases s <;> simp
  have := subst_add_eq_add_sum_mul_subst_pderiv (α := ![δ₀, δ₁]) (hasSubst_finTwo hu hv)
    (fun s t ↦ by fin_cases s <;> fin_cases t <;> simp [h₀₀, h₀₁, h₁₁, mul_comm δ₁ δ₀]) f
  rw [e] at this
  rw [this, Fin.sum_univ_two, add_assoc, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]

variable {I J : Ideal R}

/-- If `I * J = ⊥`, the product of a power series with coefficients in `I` and one with
coefficients in `J` vanishes. -/
theorem mul_eq_zero_of_map_eq_zero (hIJ : I * J = ⊥) {f g : MvPowerSeries σ R}
    (hf : f.map (Ideal.Quotient.mk I) = 0) (hg : g.map (Ideal.Quotient.mk J) = 0) : f * g = 0 := by
  classical
  have hmem {K : Ideal R} {h : MvPowerSeries σ R} (hh : h.map (Ideal.Quotient.mk K) = 0)
      (n : σ →₀ ℕ) : coeff n h ∈ K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hh, map_zero]
  ext n
  rw [coeff_mul, map_zero]
  refine Finset.sum_eq_zero fun x _ ↦ ?_
  have := Ideal.mul_mem_mul (hmem hf x.1) (hmem hg x.2)
  rwa [hIJ, Ideal.mem_bot] at this

section Map

variable {S : Type*} [CommRing S] {φ : R →+* S}

/-- If applying `φ` to the coefficients of `f` gives `0`, the same holds for every substitution
into `f`. For `φ = R → R ⧸ I`: substitution keeps series with coefficients in `I`. -/
theorem map_subst_eq_zero {a : σ → MvPowerSeries τ R} (ha : HasSubst a) {f : MvPowerSeries σ R}
    (hf : f.map φ = 0) : (subst a f).map φ = 0 := by
  rw [map_subst ha, hf, ← MvPolynomial.coe_zero, subst_coe, map_zero]

/-- If applying `φ` to the coefficients of `f` gives `0`, the same holds for every partial
derivative of `f`. -/
theorem map_pderiv_eq_zero {f : MvPowerSeries σ R} (hf : f.map φ = 0) (s : σ) :
    (pderiv s f).map φ = 0 := by
  rw [← pderiv_map, hf, map_zero]

end Map

/-- **A series with coefficients in `I` only sees substitutions modulo `J` when `I * J = ⊥`.** If
`f` has coefficients in `I` and `a`, `b` are congruent modulo `J`, then `f(a) = f(b)`. This is
`MvPowerSeries.subst_eq_subst_of_coeff_mem` phrased with reductions modulo ideals. -/
theorem subst_eq_subst_of_map_eq_zero (hIJ : I * J = ⊥) {a b : σ → MvPowerSeries τ R}
    (ha : HasSubst a) (hb : HasSubst b) {f : MvPowerSeries σ R}
    (hf : f.map (Ideal.Quotient.mk I) = 0)
    (hab : ∀ s, (a s).map (Ideal.Quotient.mk J) = (b s).map (Ideal.Quotient.mk J)) :
    subst a f = subst b f :=
  subst_eq_subst_of_coeff_mem ha hb (J := J)
    (fun s e ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, hab, sub_self, map_zero])
    fun d x hx ↦ by
      have := Ideal.mul_mem_mul
        (by rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, hf, map_zero] : coeff d f ∈ I) hx
      rwa [hIJ, Ideal.mem_bot] at this

end MvPowerSeries
