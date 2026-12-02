/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

import TauCeti.RingTheory.AdicCompletion.Perfection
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

* `TauCeti.Perfectoid.Chart.isAdicComplete_span_uniformizer`,
  `TauCeti.Perfectoid.Chart.isAdicComplete_span_z`: `(ϖ♭)`-adic completeness of `A♭` and
  `(z)`-adic completeness of `A_inf`.
* `TauCeti.Perfectoid.Chart.dvd_map_sub`: if `σ : A_inf →+* A_inf` fixes `Λ` pointwise and
  `δ ∣ σ z - z`, then `δ ∣ σ s - s` for every `s ∈ S`.
* `TauCeti.Perfectoid.Chart.map_fontaineTheta_eq_of_commute`,
  `TauCeti.Perfectoid.Chart.map_fontaineTheta_eq`: an endomorphism of `A` fixing `Λ` and `θ(z)`
  fixes `θ(s)` for every `s ∈ S`.

## Provenance

Adapted from `New.Lift.Chart.dvd_smul_sub_of_fixesLambda` and
`New.Lift.Chart.smul_theta_of_fixesThetaZ` in `src/Lib/PadicHodge/Kisin/Charts.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary ring endomorphisms.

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

/-- The tilt `A♭` is `(ϖ♭)`-adically complete, since `p` divides `ϖ♭.untilt ^ e` in `A`. -/
theorem isAdicComplete_span_uniformizer :
    IsAdicComplete (span {c.uniformizer}) (PreTilt A p) := by
  refine PreTilt.isAdicComplete_span_singleton_of_dvd_untilt_pow (n := c.e) ?_
  obtain ⟨u, hu⟩ := c.isUnit_fontaineTheta_unitSeries
  refine ⟨-(u⁻¹ : Aˣ), ?_⟩
  have h := congrArg (· * (-(u⁻¹ : Aˣ) : A)) c.untilt_pow_mul_fontaineTheta_unitSeries
  rw [mul_neg]; exact neg_eq_iff_eq_neg.mp (by simpa [← hu, mul_assoc] using h)

/-- The ring `A_inf = W(A♭)` is `(z)`-adically complete for every chart `c`. -/
theorem isAdicComplete_span_z :
    IsAdicComplete (span {c.z}) (WittVector p (PreTilt A p)) := by
  have := c.isAdicComplete_span_uniformizer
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
  let u : ℕ → WittVector p (PreTilt A p) :=
    fun n ↦ ∑ k ∈ Finset.range n, c.z ^ k * (r * σ (c.seriesMap (tail (k + 1))))
  have happrox : ∀ n, σ (c.seriesMap F) - c.seriesMap F =
      δ * u n + c.z ^ n * (σ (c.seriesMap (tail n)) - c.seriesMap (tail n)) := by
    intro n
    induction n with
    | zero =>
      have ht0 : tail 0 = F := PowerSeries.ext fun j ↦ by simp [tail]
      simp [u, ht0]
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
      rw [ih, hdiff]; dsimp only [u]; rw [Finset.sum_range_succ]; ring
  obtain ⟨L, hL⟩ := IsPrecomplete.prec (I := span {c.z}) inferInstance (f := u) fun {m n} hmn ↦ by
    rw [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow]
    have hsub : u m - u n = -(∑ k ∈ Finset.Ico m n,
        c.z ^ k * (r * σ (c.seriesMap (tail (k + 1))))) := by
      rw [Finset.sum_Ico_eq_sub _ hmn, neg_sub]
    rw [hsub]
    exact neg_mem (Ideal.sum_mem _ fun k hk ↦ Ideal.mul_mem_right _ _
      (mem_span_singleton.mpr (pow_dvd_pow c.z (Finset.mem_Ico.mp hk).left)))
  refine ⟨L, sub_eq_zero.mp (IsHausdorff.haus (I := span {c.z}) inferInstance _ fun n ↦ ?_)⟩
  rw [SModEq.sub_mem, sub_zero, smul_eq_mul, mul_top, span_singleton_pow]
  have hrew : σ (c.seriesMap F) - c.seriesMap F - δ * L =
      δ * (u n - L) + c.z ^ n * (σ (c.seriesMap (tail n)) - c.seriesMap (tail n)) := by
    rw [happrox n]; ring
  rw [hrew]
  exact add_mem (Ideal.mul_mem_left _ _ <| by
    simpa [SModEq.sub_mem, smul_eq_mul, mul_top, span_singleton_pow] using hL n)
    (Ideal.mul_mem_right _ _ (mem_span_singleton_self _))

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
    τ (fontaineTheta A p s) = fontaineTheta A p s := by
  refine c.map_fontaineTheta_eq_of_commute τ (WittVector.map (PreTilt.map p τ))
    (WittVector.theta_natural τ) (fun a ↦ ?_) hz hs
  have hcomp : (PreTilt.map p τ).comp (frobeniusFixedSubring (PreTilt A p) p f).subtype =
      (frobeniusFixedSubring (PreTilt A p) p f).subtype := RingHom.ext hconst
  rw [← RingHom.comp_apply, ← WittVector.map_comp, hcomp]

end TauCeti.Perfectoid.Chart
