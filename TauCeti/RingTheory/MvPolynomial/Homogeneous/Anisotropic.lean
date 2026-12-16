/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.UniqueFactorizationDomain.Defs
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.Localization.Integer
import Mathlib.RingTheory.UniqueFactorizationDomain.Multiplicity

/-!
# Anisotropic forms of arbitrary degree

A polynomial in several variables is *anisotropic* when the origin is its only zero. For a
quadratic form this is `QuadraticMap.Anisotropic`; here the degree is arbitrary, as is needed for
the cubic forms that replace quadratic forms over fields of characteristic two.

For a homogeneous polynomial over a domain, anisotropy does not change on passing to the fraction
field, and it can be tested modulo a nonunit `π`: a zero whose coordinates are all
divisible by `π` can be divided by `π`, and only the origin survives this process indefinitely.

## Main declarations

* `MvPolynomial.Anisotropic`: the origin is the only zero.
* `MvPolynomial.IsHomogeneous.anisotropic_map_algebraMap_iff`: a form over a domain is anisotropic
  exactly when it is anisotropic over the fraction field.
* `MvPolynomial.IsHomogeneous.anisotropic_of_forall_dvd`: a form is anisotropic if `π` divides
  every coordinate of every zero.
* `MvPolynomial.IsHomogeneous.anisotropic_of_quotient_span_singleton`: a form that is anisotropic
  modulo `π` is anisotropic.
-/

public section

namespace MvPolynomial

variable {σ τ R S : Type*}

section CommSemiring

variable [CommSemiring R] [CommSemiring S]

/-- A polynomial is *anisotropic* when the origin is its only zero. -/
def Anisotropic (f : MvPolynomial σ R) : Prop :=
  ∀ x : σ → R, eval x f = 0 → x = 0

theorem anisotropic_iff {f : MvPolynomial σ R} :
    f.Anisotropic ↔ ∀ x : σ → R, eval x f = 0 → x = 0 :=
  Iff.rfl

theorem Anisotropic.eq_zero {f : MvPolynomial σ R} (h : f.Anisotropic) {x : σ → R}
    (hx : eval x f = 0) : x = 0 :=
  h x hx

theorem not_anisotropic_iff_exists {f : MvPolynomial σ R} :
    ¬f.Anisotropic ↔ ∃ x : σ → R, x ≠ 0 ∧ eval x f = 0 := by
  simp [anisotropic_iff, and_comm]

/-- A polynomial that is anisotropic over a larger ring is anisotropic. -/
theorem Anisotropic.of_map {f : MvPolynomial σ R} {φ : R →+* S} (hφ : Function.Injective φ)
    (h : (map φ f).Anisotropic) : f.Anisotropic := fun x hx ↦ by
  have := h (φ ∘ x) (by rw [← map_eval, hx, map_zero])
  exact _root_.funext fun i ↦ hφ (by simpa using congrFun this i)

/-- Renaming the variables along a bijection preserves anisotropy. -/
@[simp]
theorem anisotropic_rename_equiv_iff (e : σ ≃ τ) {f : MvPolynomial σ R} :
    (rename e f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have := h (x ∘ e.symm) (by simpa [eval_rename, Function.comp_assoc] using hx)
    exact _root_.funext fun i ↦ by simpa using congrFun this (e i)
  · rw [eval_rename] at hx
    exact _root_.funext fun i ↦ by simpa using congrFun (h _ hx) (e.symm i)

end CommSemiring

section IsDomain

variable [CommRing R] [IsDomain R] {f : MvPolynomial σ R} {n : ℕ}

/-- A form over a domain is anisotropic exactly when it is anisotropic over the fraction field:
the denominators of a zero can be cleared. -/
theorem IsHomogeneous.anisotropic_map_algebraMap_iff [Finite σ] (hf : f.IsHomogeneous n)
    (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K] :
    (map (algebraMap R K) f).Anisotropic ↔ f.Anisotropic := by
  refine ⟨.of_map (IsFractionRing.injective R K), fun h x hx ↦ ?_⟩
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors R) x
  choose y hy using hb
  have hy' : algebraMap R K ∘ y = algebraMap R K b • x := _root_.funext fun i ↦ by
    simpa [Algebra.smul_def, Submonoid.smul_def] using hy i
  have hb0 : algebraMap R K b ≠ 0 := IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property
  have hy0 : y = 0 := h y <| IsFractionRing.injective R K <| by
    rw [map_eval, hy', (hf.map _).eval_smul, hx, mul_zero, map_zero]
  refine (smul_eq_zero.mp ?_).resolve_left hb0
  rw [← hy', hy0]
  ext i
  simp

/-- **Infinite descent for forms.** If a nonzero nonunit `π` divides every coordinate of every
zero of a form, then the form is anisotropic. -/
theorem IsHomogeneous.anisotropic_of_forall_dvd [WfDvdMonoid R] (hf : f.IsHomogeneous n) {π : R}
    (h0 : π ≠ 0) (hu : ¬IsUnit π) (h : ∀ x : σ → R, eval x f = 0 → ∀ i, π ∣ x i) :
    f.Anisotropic := by
  have key (m : ℕ) : ∀ x : σ → R, eval x f = 0 → ∀ i, π ^ m ∣ x i := by
    induction m with
    | zero => simp
    | succ m ih =>
      intro x hx i
      choose y hy using h x hx
      obtain rfl : x = π • y := _root_.funext hy
      rw [hf.eval_smul, mul_eq_zero_iff_left (pow_ne_zero n h0)] at hx
      simpa [pow_succ'] using mul_dvd_mul_left π (ih y hx i)
  refine fun x hx ↦ _root_.funext fun i ↦ by_contra fun hxi ↦ ?_
  exact FiniteMultiplicity.not_iff_forall.mpr (fun m ↦ key m x hx i)
    (FiniteMultiplicity.of_not_isUnit hu hxi)

/-- A form over a domain that is anisotropic modulo a nonunit is anisotropic. -/
theorem IsHomogeneous.anisotropic_of_quotient_span_singleton [WfDvdMonoid R]
    (hf : f.IsHomogeneous n) {π : R} (hu : ¬IsUnit π)
    (h : (map (Ideal.Quotient.mk (Ideal.span {π})) f).Anisotropic) : f.Anisotropic := by
  rcases eq_or_ne π 0 with rfl | h0
  · exact h.of_map ((RingHom.injective_iff_ker_eq_bot _).mpr (by simp))
  refine hf.anisotropic_of_forall_dvd h0 hu fun x hx i ↦ ?_
  have := congrFun (h.eq_zero (x := Ideal.Quotient.mk _ ∘ x) (by rw [← map_eval, hx, map_zero])) i
  exact Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp this)

end IsDomain

end MvPolynomial
