/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Expand
public import TauCeti.RingTheory.PowerSeries.Coordinate.Basic
-- Proof-only: substitutions agreeing modulo an ideal that kills the coefficients, and
-- injectivity of expansion.
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.RingTheory.PowerSeries.Expand

/-!
# Substitution of a series congruent to an expanded coordinate

Let `u` be a formal coordinate over a commutative ring `R`, let `q ≠ 0`, and let `φ` be a power
series congruent modulo an ideal `K` to `u(X ^ q)`. If the coefficients of a power series `D`
are killed by `K`, then `D ∘ φ = D ∘ u(X ^ q)`, and both expansion `X ↦ X ^ q` and substitution
of `u` are injective. Hence `D ∘ φ = 0` forces `D = 0`
(`TauCeti.FormalCoordinate.eq_zero_of_subst_eq_zero`).

This is the last step of the rigidity of homomorphisms of formal group laws, where `φ` is an
endomorphism such as `[p]` or `[π]` and `D` is the difference of two homomorphisms that agree
modulo `J`, reduced modulo `I J`.
-/

public section

namespace TauCeti.FormalCoordinate

open PowerSeries

variable {R : Type*} [CommRing R]

/-- Let `φ` be congruent modulo `K` to a formal coordinate `u` composed with `X ↦ X ^ q`. If the
coefficients of `D` are killed by `K` and `D ∘ φ = 0`, then `D = 0`. -/
theorem eq_zero_of_subst_eq_zero (u : FormalCoordinate R) {q : ℕ} (hq : q ≠ 0) {K : Ideal R}
    {φ D : R⟦X⟧} (hφs : HasSubst φ) (hφ : ∀ k, coeff k (φ - expand q hq u.toPowerSeries) ∈ K)
    (hD : ∀ e, ∀ x ∈ K, coeff e D * x = 0) (h : D.subst φ = 0) : D = 0 := by
  -- `D ∘ φ` only sees `φ` modulo `K`, where it is `u (X ^ q)`.
  have hu0 : constantCoeff (expand q hq u.toPowerSeries) = 0 := by
    rw [constantCoeff_expand, u.constantCoeff_toPowerSeries]
  have hcongr : D.subst φ = D.subst (expand q hq u.toPowerSeries) :=
    MvPowerSeries.subst_eq_subst_of_coeff_mem (HasSubst.const hφs)
      (HasSubst.const (HasSubst.of_constantCoeff_zero' hu0)) (J := K)
      (fun _ e ↦ by rw [← coeff_def rfl]; exact hφ _)
      (fun e x hx ↦ by rw [← coeff_def rfl]; exact hD _ x hx)
  rw [hcongr] at h
  -- `X ↦ X ^ q` and substitution of the coordinate `u` are both injective.
  have hd0 : u.substAlgEquiv D = 0 := by
    refine expand_injective q hq ?_
    rw [substAlgEquiv_apply, map_zero]
    exact (expand_subst q hq u.hasSubst _).trans h
  rwa [map_eq_zero_iff _ u.substAlgEquiv.injective] at hd0

end TauCeti.FormalCoordinate
