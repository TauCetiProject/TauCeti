/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Chart.Constants
public import TauCeti.RingTheory.Perfectoid.Chart.Frobenius
public import TauCeti.RingTheory.Perfectoid.ShiftedFontaineTheta

/-!
# Shifted Fontaine maps and `φⁿ(E)`-divisibility on a chart

For a chart `c : TauCeti.Perfectoid.Chart p A f` in `W(A♭)` with constant ring
`Λ = W(frobeniusFixedSubring A♭ p f)`, chart ring `c.S`, and iterated Eisenstein elements
`c.frobE n = (c.frobenius ^ n) E ∈ c.S`, this file links `c.frobE n` to the `n`-fold
Frobenius-shifted Fontaine map `θ_n = θ ∘ φ⁻ⁿ : W(A♭) → A`
(`TauCeti.WittVector.fontaineThetaShifted`).

## Main results

* `TauCeti.Perfectoid.Chart.not_frobE_dvd_natCast_prime`,
  `TauCeti.Perfectoid.Chart.not_natCast_prime_dvd_frobE`:
  non-divisibility between `c.frobE n` and `p` in `W(A♭)`.
* `TauCeti.Perfectoid.Chart.exists_sub_smul_eq_frobE_smul_of_dvd`,
  `TauCeti.Perfectoid.Chart.exists_frobE_dvd_sub_of_dvd`:
  lifting `θ_n`-divisibility along a `c.S`-linear map modulo `c.frobE n`.
* `TauCeti.Perfectoid.Chart.exists_eq_C_mul_of_dvd_fontaineThetaShifted`:
  divisibility of polynomials over `Λ` of degree `< p ^ n * c.e` from `θ_n`-divisibility via
  Weierstrass division (`Chart.existsUnique_frobE_dvd_sub`).
* `TauCeti.Perfectoid.Chart.fontaineThetaShifted_eq_of_frobE_dvd_sub`: elements of `c.S`
  congruent modulo `c.frobE n` have the same value under `θ_n`.
* `TauCeti.Perfectoid.Chart.exists_fontaineThetaShifted_seriesMap_C_eq`,
  `TauCeti.Perfectoid.Chart.exists_fontaineThetaShifted_eq_sum`: the values of `θ_n` on the
  constants are values of `θ` on the constants (`TauCeti.Perfectoid.Chart.thetaConst`), and the
  value `θ_n(s)` of `s ∈ c.S` is a polynomial of degree `< p ^ n * c.e` in `θ_n(z)` with
  coefficients values of `θ_n` on the constants.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean at commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), files
`src/Lib/PadicHodge/Kisin/Charts.lean` (`exists_frobE_dvd_sub_of_dvd`) and
`src/Lib/PadicHodge/Kisin/KummerChartDeRham.lean` (`not_p_dvd_val_frobE`, `not_frobE_dvd_p`,
`exists_eq_smul_of_dvd_theta`), generalized from `O_C`, `A_inf`, and `p ^ m` to arbitrary charts
`Chart p A f`, `c.S`-modules, and scalars `α ∈ Λ`.
-/

public section

open PowerSeries _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]
  [IsAdicComplete (Ideal.span {(p : A)}) A] [Fact ¬IsUnit (p : A)] {f : ℕ} (c : Chart p A f)

/-- If `(p : A) ≠ 0`, then `c.frobE n` does not divide `p` in `W(A♭)`. -/
theorem not_frobE_dvd_natCast_prime (hp : (p : A) ≠ 0) (n : ℕ) :
    ¬(c.frobE n : WittVector p (PreTilt A p)) ∣ (p : WittVector p (PreTilt A p)) := by
  rw [c.coe_frobE_eq_frobeniusEquiv_pow n, c.frobeniusEquiv_pow_E_dvd_iff n, map_natCast]
  exact hp

/-- If `c.uniformizer ^ c.e ≠ 0` in `A♭`, then `p` does not divide `c.frobE n` in `W(A♭)`. -/
theorem not_natCast_prime_dvd_frobE (hϖ : c.uniformizer ^ c.e ≠ 0) (n : ℕ) :
    ¬(p : WittVector p (PreTilt A p)) ∣ (c.frobE n : WittVector p (PreTilt A p)) := by
  intro hdvd
  rw [c.coe_frobE_eq_frobeniusEquiv_pow n] at hdvd
  have hE : (p : WittVector p (PreTilt A p)) ∣ c.E := by
    have h := map_dvd (frobeniusEquiv p (PreTilt A p) ^ n).symm hdvd
    simpa only [map_natCast, RingEquiv.symm_apply_apply] using h
  have hzu : (p : WittVector p (PreTilt A p)) ∣ c.z ^ c.e * c.seriesMap c.unitSeries := by
    simpa [Chart.E_def] using dvd_sub hE dvd_rfl
  obtain ⟨y, hy⟩ := (c.unitSeries.isUnit.map c.seriesMap).dvd_mul_right.mp hzu
  have h0 := congrArg (WittVector.constantCoeff (p := p) (R := PreTilt A p)) hy
  simp only [Chart.z_def, map_pow, map_mul, map_natCast, constantCoeff_apply,
    teichmuller_coeff_zero, CharP.cast_eq_zero, zero_mul] at h0
  exact hϖ h0

/-- Lifting `θ_n`-divisibility along a `c.S`-linear map `g : W(A♭) →ₗ[c.S] M`: if `θ` is
surjective and `θ_n(α) ∣ θ_n(r)` in `A`, then `g r - α • x = c.frobE n • y` for some `x, y : M`. -/
theorem exists_sub_smul_eq_frobE_smul_of_dvd {M : Type*} [AddCommGroup M] [Module c.S M]
    (hθ : Function.Surjective (fontaineTheta A p)) (n : ℕ)
    (g : WittVector p (PreTilt A p) →ₗ[c.S] M) (α : c.S) (r : WittVector p (PreTilt A p))
    (h : TauCeti.WittVector.fontaineThetaShifted A p n α ∣
      TauCeti.WittVector.fontaineThetaShifted A p n r) :
    ∃ x y : M, g r - α • x = c.frobE n • y := by
  obtain ⟨q, hq⟩ := h
  obtain ⟨a, ha⟩ := (TauCeti.WittVector.surjective_fontaineThetaShifted_iff (p := p) (A := A) n).mpr
    hθ q
  have hker : TauCeti.WittVector.fontaineThetaShifted A p n (r - α • a) = 0 := by
    simp [Subring.smul_def, ha, hq]
  obtain ⟨b, hb⟩ := (c.frobeniusEquiv_pow_E_dvd_iff n).mpr hker
  have hb' : r - α • a = c.frobE n • b := by
    simpa [c.coe_frobE_eq_frobeniusEquiv_pow n, Subring.smul_def] using hb
  exact ⟨g a, g b, by simpa only [map_sub, map_smul] using congrArg g hb'⟩

/-- Lifting `θ_n`-divisibility along `g : W(A♭) →ₗ[c.S] c.S`: if `θ` is surjective and
`θ_n(α) ∣ θ_n(r)` in `A`, then `c.frobE n ∣ g r - α * x` in `c.S` for some `x : c.S`. -/
theorem exists_frobE_dvd_sub_of_dvd (hθ : Function.Surjective (fontaineTheta A p)) (n : ℕ)
    (g : WittVector p (PreTilt A p) →ₗ[c.S] c.S) (α : c.S) (r : WittVector p (PreTilt A p))
    (h : TauCeti.WittVector.fontaineThetaShifted A p n α ∣
      TauCeti.WittVector.fontaineThetaShifted A p n r) :
    ∃ x : c.S, c.frobE n ∣ g r - α * x := by
  obtain ⟨x, y, hxy⟩ := c.exists_sub_smul_eq_frobE_smul_of_dvd hθ n g α r h
  exact ⟨x, y, by simpa only [smul_eq_mul] using hxy⟩

/-- If `A♭` is a domain, `(p : A) ≠ 0`, `θ` is surjective, and `g : W(A♭) →ₗ[c.S] c.S` fixes
`c.seriesMap Q` for a polynomial `Q` over `Λ` of degree `< p ^ n * c.e`, then
`θ_n(α) ∣ θ_n(c.seriesMap Q)` for `α ∈ Λ` implies `Q = C α * Q'` for some `Q'` of degree
`< p ^ n * c.e`. -/
theorem exists_eq_C_mul_of_dvd_fontaineThetaShifted [IsDomain (PreTilt A p)] (hpA : (p : A) ≠ 0)
    (hθ : Function.Surjective (fontaineTheta A p)) (n : ℕ)
    (g : WittVector p (PreTilt A p) →ₗ[c.S] c.S)
    (α : WittVector p (frobeniusFixedSubring (PreTilt A p) p f))
    {Q : Polynomial (WittVector p (frobeniusFixedSubring (PreTilt A p) p f))}
    (hQ : Q ∈ Polynomial.degreeLT
      (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) (p ^ n * c.e))
    (hgQ : g (c.seriesMap (Q : _⟦X⟧)) = c.seriesEquiv hpA (Q : _⟦X⟧))
    (h : TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C α)) ∣
      TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (Q : _⟦X⟧))) :
    ∃ Q' ∈ Polynomial.degreeLT
        (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) (p ^ n * c.e),
      Q = Polynomial.C α * Q' := by
  set αS : c.S := c.seriesEquiv hpA (PowerSeries.C α)
  have h' : TauCeti.WittVector.fontaineThetaShifted A p n αS ∣
      TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (Q : _⟦X⟧)) := by
    simpa [αS, coe_seriesEquiv_apply] using h
  obtain ⟨x, hx⟩ := c.exists_frobE_dvd_sub_of_dvd hθ n g αS (c.seriesMap (Q : _⟦X⟧)) h'
  rw [hgQ] at hx
  obtain ⟨r, hr, -⟩ := c.existsUnique_frobE_dvd_sub hpA n x
  have hQ' : Polynomial.C α * r.val ∈ Polynomial.degreeLT
      (WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) (p ^ n * c.e) := by
    rw [← Polynomial.smul_eq_C_mul]
    exact Submodule.smul_mem _ α r.property
  have h_right : c.frobE n ∣ αS * x -
      c.seriesEquiv hpA ((Polynomial.C α * r.val : Polynomial _) : _⟦X⟧) := by
    simpa [αS, mul_sub, Polynomial.coe_mul, Polynomial.coe_C, map_mul] using hr.mul_left αS
  have heq : (⟨Q, hQ⟩ : Polynomial.degreeLT _ (p ^ n * c.e)) = ⟨Polynomial.C α * r.val, hQ'⟩ :=
    (c.existsUnique_frobE_dvd_sub hpA n (αS * x)).unique (dvd_sub_comm.mp hx) h_right
  exact ⟨r.val, r.property, congrArg Subtype.val heq⟩

/-- Elements of `c.S` congruent modulo `c.frobE n` have the same value under `θ_n`. -/
theorem fontaineThetaShifted_eq_of_frobE_dvd_sub {n : ℕ} {s t : c.S} (h : c.frobE n ∣ s - t) :
    TauCeti.WittVector.fontaineThetaShifted A p n s =
      TauCeti.WittVector.fontaineThetaShifted A p n t := by
  obtain ⟨k, hk⟩ := h
  have h := congrArg (fun x : c.S ↦
    TauCeti.WittVector.fontaineThetaShifted A p n (x : WittVector p (PreTilt A p))) hk
  simp only [AddSubgroupClass.coe_sub, MulMemClass.coe_mul, map_sub, map_mul,
    c.fontaineThetaShifted_frobE, zero_mul] at h
  exact sub_eq_zero.mp h

/-- The values of `θ_n` on the constants of a chart are values of `θ` on the constants. -/
theorem exists_fontaineThetaShifted_seriesMap_C_eq (n : ℕ)
    (a : WittVector p (frobeniusFixedSubring (PreTilt A p) p f)) :
    ∃ b : WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C a)) =
        thetaConst p A f b := by
  let : PerfectRing (frobeniusFixedSubring (PreTilt A p) p f) p :=
    perfectRing_frobeniusFixedSubring (PreTilt A p) p f c.f_ne_zero
  obtain ⟨b, rfl⟩ := ((frobenius_bijective p
    (frobeniusFixedSubring (PreTilt A p) p f)).surjective.iterate n) a
  refine ⟨b, ?_⟩
  rw [c.seriesMap_C, Function.Semiconj.iterate_right (map_frobenius _) n b,
    TauCeti.WittVector.fontaineThetaShifted_iterate_frobenius, thetaConst_apply]

/-- The value `θ_n(s)` of `s ∈ c.S` is a polynomial of degree `< p ^ n * c.e` in `θ_n(z)` with
coefficients the values of `θ_n` on constants. -/
theorem exists_fontaineThetaShifted_eq_sum [IsDomain (PreTilt A p)] (hpA : (p : A) ≠ 0) (n : ℕ)
    (s : c.S) :
    ∃ w : Fin (p ^ n * c.e) → WittVector p (frobeniusFixedSubring (PreTilt A p) p f),
      TauCeti.WittVector.fontaineThetaShifted A p n s = ∑ i : Fin (p ^ n * c.e),
        TauCeti.WittVector.fontaineThetaShifted A p n (c.seriesMap (PowerSeries.C (w i))) *
          TauCeti.WittVector.fontaineThetaShifted A p n c.z ^ i.val := by
  obtain ⟨w, hw⟩ := c.exists_frobE_dvd_sub_sum_z_pow hpA n s
  refine ⟨w, ?_⟩
  rw [c.fontaineThetaShifted_eq_of_frobE_dvd_sub hw]
  push_cast
  simp only [map_sum, map_mul, map_pow, coe_seriesEquiv_apply]

end TauCeti.Perfectoid.Chart
