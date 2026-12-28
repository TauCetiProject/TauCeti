/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Action
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.AdicCompletion.Perfection
import TauCeti.RingTheory.AdicCompletion.Principal
import TauCeti.RingTheory.WittVector.Complete

/-!
# Adic completeness and endomorphism invariance for chart rings

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`,
and let `c : TauCeti.Perfectoid.Chart p A f` be a chart in `A_inf = W(A♭)` with constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)`, uniformizer `z = [ϖ♭]`, Eisenstein element `E`, and chart
ring `S ⊆ A_inf`.

From `θ(z) ^ e θ(A(z)) = -p` with `θ(A(z))` a unit, `p` divides `ϖ♭.untilt ^ e` in `A`, so `A♭`
is `(ϖ♭)`-adically complete without further completeness hypotheses on `A`, and `A_inf` is
complete and separated for the `(z)`-adic filtration. Together with `s = a + z * t` (`a ∈ Λ`,
`t ∈ S`), any ring endomorphism `σ : A_inf →+* A_inf` fixing `Λ` pointwise satisfies `δ ∣ σ s - s`
for every `s ∈ S` whenever `δ ∣ σ z - z`. Consequently, any `τ : A →+* A` commuting with `σ` via
`θ` (such as `WittVector.map (PreTilt.map p τ)`) that fixes `Λ` and `θ(z)` fixes `θ(s)` on `S`.

## Main results

* `TauCeti.Perfectoid.Chart.isAdicComplete_span_z`: `(z)`-adic completeness of `A_inf`, from the
  `(ϖ♭)`-adic completeness of `A♭` (the instance
  `TauCeti.Perfectoid.Chart.isAdicComplete_span_uniformizer`).
* `TauCeti.Perfectoid.Chart.dvd_map_sub`: if `σ : A_inf →+* A_inf` fixes `Λ` pointwise and
  `δ ∣ σ z - z`, then `δ ∣ σ s - s` for every `s ∈ S`.
* `TauCeti.Perfectoid.Chart.map_fontaineTheta_eq_of_commute`,
  `TauCeti.Perfectoid.Chart.map_fontaineTheta_eq`: an endomorphism of `A` fixing `Λ` and `θ(z)`
  fixes `θ(s)` for every `s ∈ S`.
* `TauCeti.Perfectoid.Chart.associated_E_smul`: `E` is a unit multiple of `g(E)` for every element
  `g` of a group acting on `A` by ring automorphisms.

## Provenance

Adapted from `New.Lift.Chart.dvd_smul_sub_of_fixesLambda` and
`New.Lift.Chart.smul_theta_of_fixesThetaZ` in `src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary ring endomorphisms.
`associated_E_smul` is adapted from `New.Lift.Chart.associated_smul_E` in
`src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
Copyright 2026 Anthropic, PBC), generalized to any group acting on `A`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, Progr. Math. 253 (2006).
* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, Publ. Math. IHÉS 128 (2018),
  §4.
-/

public section

open Ideal PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A] {f : ℕ} (c : Chart p A f)

/-- The ring `A_inf = W(A♭)` is `(z)`-adically complete for every chart `c`. -/
theorem isAdicComplete_span_z :
    IsAdicComplete (span {c.z}) (WittVector p (PreTilt A p)) := by
  have hcoeff : c.uniformizer ∣ c.z.coeff 0 := by rw [c.z_def, teichmuller_coeff_zero]
  simpa [Set.pair_eq_singleton] using
    WittVector.isAdicComplete_span_pair_of_dvd_coeff_zero hcoeff hcoeff

/-- **Divisibility along an endomorphism fixing constants.** If `σ : A_inf →+* A_inf` fixes the
constants `Λ` pointwise and `δ ∣ σ z - z`, then `δ ∣ σ s - s` for every `s ∈ S`. -/
theorem dvd_map_sub (σ : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p))
    {δ : WittVector p (PreTilt A p)}
    (hconst : ∀ a, σ (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a)
    (hz : δ ∣ σ c.z - c.z) {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    δ ∣ σ s - s := by
  obtain ⟨F, rfl⟩ := c.mem_S.mp hs
  obtain ⟨r, hr⟩ := hz
  have := c.isAdicComplete_span_z
  let tail : ℕ → (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))⟦X⟧ :=
    fun k ↦ PowerSeries.mk fun j ↦ coeff (j + k) F
  refine IsAdicComplete.dvd_of_forall_eq_mul_add_pow_mul (I := span {c.z})
    (mem_span_singleton_self c.z) (fun k ↦ r * σ (c.seriesMap (tail (k + 1))))
    (fun n ↦ σ (c.seriesMap (tail n)) - c.seriesMap (tail n)) fun n ↦ ?_
  induction n with
  | zero =>
    have ht0 : tail 0 = F := PowerSeries.ext fun j ↦ by simp [tail]
    simp [ht0]
  | succ n ih =>
    have hstep : c.seriesMap (tail n) =
        WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype
          (constantCoeff (tail n)) + c.z * c.seriesMap (tail (n + 1)) := by
      simpa [tail, add_assoc, add_comm 1] using c.seriesMap_eq_const_add_z_mul (tail n)
    have hdiff : σ (c.seriesMap (tail n)) - c.seriesMap (tail n) =
        δ * (r * σ (c.seriesMap (tail (n + 1)))) +
          c.z * (σ (c.seriesMap (tail (n + 1))) - c.seriesMap (tail (n + 1))) := by
      rw [hstep, map_add, map_mul, hconst]
      linear_combination σ (c.seriesMap (tail (n + 1))) * hr
    rw [ih, hdiff, Finset.sum_range_succ]; ring

/-- If `τ : A →+* A` and `σ : A_inf →+* A_inf` commute with Fontaine's map `θ`, `σ` fixes the
constants `Λ` pointwise, and `τ` fixes `θ(z)`, then `τ` fixes `θ(s)` for every `s ∈ S`. -/
theorem map_fontaineTheta_eq_of_commute (τ : A →+* A)
    (σ : WittVector p (PreTilt A p) →+* WittVector p (PreTilt A p))
    (hcomm : ∀ x, fontaineTheta A p (σ x) = τ (fontaineTheta A p x))
    (hconst : ∀ a, σ (WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a) =
      WittVector.map (frobeniusFixedSubring (PreTilt A p) p f).subtype a)
    (hz : τ (fontaineTheta A p c.z) = fontaineTheta A p c.z)
    {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    τ (fontaineTheta A p s) = fontaineTheta A p s := by
  have hiff (x : WittVector p (PreTilt A p)) :
      τ (fontaineTheta A p x) = fontaineTheta A p x ↔ c.E ∣ σ x - x := by
    rw [← mem_span_singleton, ← c.ker_fontaineTheta_eq_span_E, RingHom.mem_ker, map_sub, hcomm,
      sub_eq_zero]
  exact (hiff s).mpr (c.dvd_map_sub σ hconst ((hiff c.z).mp hz) hs)

/-- If a ring endomorphism `τ : A →+* A` induces a map on the tilt fixing `𝔽_{p^f}` pointwise and
fixes `θ(z)`, then `τ` fixes `θ(s)` for every `s ∈ S`. -/
theorem map_fontaineTheta_eq (τ : A →+* A)
    (hconst : ∀ x : frobeniusFixedSubring (PreTilt A p) p f, PreTilt.map p τ x = x)
    (hz : τ (fontaineTheta A p c.z) = fontaineTheta A p c.z)
    {s : WittVector p (PreTilt A p)} (hs : s ∈ c.S) :
    τ (fontaineTheta A p s) = fontaineTheta A p s :=
  c.map_fontaineTheta_eq_of_commute τ (WittVector.map (PreTilt.map p τ))
    (WittVector.theta_natural τ) (WittVector.map_map_subtype_eq _ _ hconst) hz hs

/-- **`E` is a unit multiple of `g(E)`**, for every element `g` of a group acting on `A` by ring
automorphisms: `g` preserves the kernel of Fontaine's map, which `E` generates. -/
theorem associated_E_smul [IsDomain (PreTilt A p)] {G : Type*} [Group G] [MulSemiringAction G A]
    (g : G) : Associated c.E (g • c.E) := by
  have hdvd (h : G) : c.E ∣ h • c.E := by
    rw [← Ideal.mem_span_singleton, ← c.ker_fontaineTheta_eq_span_E, RingHom.mem_ker]
    simp
  refine associated_of_dvd_dvd (hdvd g) ?_
  simpa [smul_smul] using map_dvd (MulSemiringAction.toRingHom G _ g) (hdvd g⁻¹)

end TauCeti.Perfectoid.Chart
