/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.Hilbert90.TameLevel
public import TauCeti.RingTheory.ProfiniteRing
import Mathlib.Algebra.BigOperators.Pi
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map

/-!
# Hilbert's Theorem 90 at a congruence level over profinite rings

Let `R` be a profinite ring (`TauCeti.IsProfiniteRing R`) and `σ : R →+* R` tame at level `m`
with exponent `p` (`TauCeti.TameHilbert90.IsTameAtLevel σ p m`). This file extends the three
statements of `TauCeti.RingTheory.Hilbert90.TameLevel` from Artinian and finite rings to `R`:

* `TauCeti.TameHilbert90.IsTameAtLevel.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing`:
  if `c : GL n R` satisfies `c = 1 + m • Y` and has twisted norm `1`, then `c * σ k = k` for some
  `k : GL n R` with `k = 1 + m • W`.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_mul_map_eq_of_prod_eq_one_of_isProfiniteRing`:
  if a unit `x ≡ 1 [mod m]` has orbit product `1`, then `x * σ g = g` for a unit `g ≡ 1 [mod m]`.
* `TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_eq_of_isProfiniteRing`: a `σ`-fixed
  unit `x ≡ 1 [mod m]` is the orbit product of a unit `z` with `z ≡ 1` and `z⁻¹ ≡ 1 [mod m]`.

Along a ring homomorphism `f : R →+* K` semiconjugating `σ` to `θ`, the last statement gives local
norms: `f x` is the `θ`-orbit product of `f z`
(`TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_eq_of_semiconj`), and of a unit `y`
of `K` with `v (y - 1) ≤ v (f m)` for a valuation `v` at most `1` on the image of `f`
(`TauCeti.TameHilbert90.IsTameAtLevel.exists_valuation_sub_one_le_prod_range_pow_eq_of_semiconj`).

As applications, `TauCeti.TameHilbert90.exists_fixed_mul_mul_map_eq_one` splits a unit `ξ` fixed
by commuting endomorphisms `θ` (of finite order, with an element of trace `1`) and `ρ` (an
involution, with a `θ`-fixed `γ` such that `γ - ρ γ` is a unit) as `g * ξ * ρ g = 1` with `g`
fixed by `θ`, and `TauCeti.TameHilbert90.exists_fixed_unit_mul_map_eq_self` splits a `θ`-fixed unit
`ξ ≡ 1 [mod m]` with `ξ * ρ ξ = 1` as `ξ * ρ g = g` with `g ≡ 1 [mod m]` fixed by `θ`: both apply
to the restriction of `ρ` to the fixed subring of `θ`, which is profinite
(`TauCeti.isProfiniteRing_eqLocus`) and tame
(`TauCeti.TameHilbert90.isTameAtLevel_restrictEqLocusOfComm`).

The quotients `R ⧸ N! R` are finite (`TauCeti.IsProfiniteRing.finite_quotient`), hence Artinian,
and tameness passes to them (`TauCeti.TameHilbert90.IsTameAtLevel.quotientMap`). A solution over
each quotient gives a solution over the product of the quotients, and the ring homomorphism
`TauCeti.IsProfiniteRing.ultralimRingHom` from that product to `R` carries it to a solution over
`R`: it retracts the diagonal and commutes with `σ`.

## References

* J.-P. Serre, *Local Fields*, Chapter X, §1.
* P. Scholze, *The Langlands–Kottwitz approach for some simple Shimura varieties*, Invent. Math.
  192 (2013), Lemma 2.2.
* The reduction of the profinite case to the finite quotients follows L. Alpöge and L. Sernau,
  Lean formalization of the Riemann Hypothesis for Dirichlet L-functions
  (`https://github.com/lsernau/grh-lean`, commit `72fead1`),
  `grh/src/Lib/GaloisRep/Hilbert90/TameActions.lean` (`New.IsTameAtLevel.hilbert90_gl`,
  `New.IsTameAtLevel.hilbert90_unit`, `New.IsTameAtLevel.exists_prod_range_pow_apply_eq`).
  `TauCeti.TameHilbert90.exists_fixed_mul_mul_map_eq_one` follows the frame construction of
  `New.exists_fixed_orthonormal_frame` and
  `TauCeti.TameHilbert90.exists_fixed_unit_mul_map_eq_self` follows the Hilbert 90 step in
  `New.exists_isTwistedRoot_of_charpoly_eq` in `grh/src/Lib/GaloisRep/Hilbert90/UnitaryGroups.lean`
  of the same commit (Apache 2.0, Copyright 2026 Anthropic, PBC).

## Provenance

* `TauCeti.TameHilbert90.IsTameAtLevel.exists_prod_range_pow_eq_of_semiconj` and
  `TauCeti.TameHilbert90.IsTameAtLevel.exists_valuation_sub_one_le_prod_range_pow_eq_of_semiconj`
  are adapted from grh-lean (https://github.com/lsernau/grh-lean at commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC),
  `New.exists_local_norm_eq` in `src/Lib/GaloisRep/BaseChange/IwahoriEigenforms.lean`. They port
  the approach of @weiwensangsang,
  [Tau Ceti PR #54301](https://github.com/TauCetiProject/TauCeti/pull/54301).
-/

public section

open Finset Matrix TauCeti.IsProfiniteRing

namespace TauCeti.TameHilbert90

variable {R : Type*} [CommRing R] [IsProfiniteRing R] {σ : R →+* R} {p : ℕ} {m : R}

variable (R) in
/-- The ideal `N! R`. -/
private abbrev facIdeal (N : ℕ) : Ideal R := Ideal.span {(N.factorial : R)}

variable (R) in
/-- The quotient `R ⧸ N! R`. -/
private abbrev FacQuot (N : ℕ) : Type _ := R ⧸ facIdeal R N

/-- The reduction map `R → R ⧸ N! R`. -/
private abbrev facMk (N : ℕ) : R →+* FacQuot R N := Ideal.Quotient.mk (facIdeal R N)

/-- The endomorphism of `R ⧸ N! R` induced by `σ`. -/
private noncomputable abbrev quotSigma (σ : R →+* R) (N : ℕ) : FacQuot R N →+* FacQuot R N :=
  Ideal.quotientMap _ σ Ideal.span_natCast_le_comap

private theorem isArtinianRing_quotient (N : ℕ) : IsArtinianRing (FacQuot R N) :=
  have := finite_quotient (R := R) N.factorial_ne_zero
  isArtinian_of_finite

/-- Hilbert's Theorem 90 for `GL n` over each quotient `R ⧸ N! R`. -/
private theorem exists_mul_map_eq_of_twistedNorm_eq_one_quotient {n : Type*} [Fintype n]
    [DecidableEq n] (h_tame : IsTameAtLevel σ p m) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p c = 1)
    (N : ℕ) :
    ∃ k : GL n (FacQuot R N), ∃ W : Matrix n n (FacQuot R N),
      GeneralLinearGroup.map (facMk N) c * GeneralLinearGroup.map (quotSigma σ N) k = k ∧
        k.val = 1 + facMk N m • W := by
  have := isArtinianRing_quotient (R := R) N
  refine (h_tame.quotientMap _ _).exists_mul_map_eq_of_twistedNorm_eq_one _
    (Y := Y.map (facMk N)) ?_ ?_
  · ext i j
    simp [hY, Matrix.one_apply, apply_ite (facMk N)]
  · rw [← MonoidHom.map_twistedNorm (GeneralLinearGroup.map (facMk N))
      (τ := GeneralLinearGroup.map σ) (τ' := GeneralLinearGroup.map (quotSigma σ N))
      (fun g ↦ by ext i j; simp [Ideal.quotientMap_mk]), hc, map_one]

/-- **Hilbert's Theorem 90 for `GL n` at congruence level `m` over a profinite ring.** If `σ` is
tame at level `m` with exponent `p` and `c : GL n R` satisfies `c.val = 1 + m • Y` and
`MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p c = 1`, then
`c * GeneralLinearGroup.map σ k = k` for some `k : GL n R` with `k.val = 1 + m • W`. -/
theorem IsTameAtLevel.exists_mul_map_eq_of_twistedNorm_eq_one_of_isProfiniteRing {n : Type*}
    [Fintype n] [DecidableEq n] (h_tame : IsTameAtLevel σ p m) (c : GL n R) {Y : Matrix n n R}
    (hY : c.val = 1 + m • Y) (hc : MonoidHom.twistedNorm (GeneralLinearGroup.map σ) p c = 1) :
    ∃ k : GL n R, ∃ W : Matrix n n R,
      c * GeneralLinearGroup.map σ k = k ∧ k.val = 1 + m • W := by
  choose k W hk hW using exists_mul_map_eq_of_twistedNorm_eq_one_quotient h_tame c hY hc
  -- Assemble the solutions over the quotients into one over their product, and map it to `R`.
  let Λ : (∀ N, FacQuot R N) →+* R := ultralimRingHom
  let δ : R →+* ∀ N, FacQuot R N := RingHom.pi fun N ↦ facMk N
  let σP : (∀ N, FacQuot R N) →+* ∀ N, FacQuot R N :=
    RingHom.pi fun N ↦ (quotSigma σ N).comp (Pi.evalRingHom (FacQuot R) N)
  let kP : GL n (∀ N, FacQuot R N) := (GeneralLinearGroup.piEquiv (FacQuot R)).symm k
  have h_eval (N : ℕ) : GeneralLinearGroup.map (Pi.evalRingHom (FacQuot R) N) kP = k N := by
    simpa only [GeneralLinearGroup.piEquiv_apply_eq_map_eval] using
      congrFun ((GeneralLinearGroup.piEquiv (FacQuot R)).apply_symm_apply k) N
  have hkP : GeneralLinearGroup.map δ c * GeneralLinearGroup.map σP kP = kP := by
    refine (GeneralLinearGroup.piEquiv (FacQuot R)).injective (funext fun N ↦ ?_)
    have h_δ : (Pi.evalRingHom (FacQuot R) N).comp δ = facMk N := RingHom.ext fun _ ↦ by simp [δ]
    have h_σ : (Pi.evalRingHom (FacQuot R) N).comp σP =
        (quotSigma σ N).comp (Pi.evalRingHom (FacQuot R) N) := RingHom.ext fun _ ↦ by simp [σP]
    simp only [GeneralLinearGroup.piEquiv_apply_eq_map_eval, map_mul]
    simp only [← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp, h_δ, h_σ]
    simp only [GeneralLinearGroup.map_comp, GeneralLinearGroup.map_comp_apply, h_eval, hk]
  have hΛδ : Λ.comp δ = RingHom.id R := RingHom.ext ultralimRingHom_mk
  have hΛσ : Λ.comp σP = σ.comp Λ := RingHom.ext fun a ↦ (RingHom.map_ultralimRingHom σ a).symm
  let WP : Matrix n n (∀ N, FacQuot R N) := Matrix.of fun i j N ↦ W N i j
  refine ⟨GeneralLinearGroup.map Λ kP, WP.map Λ, ?_, ?_⟩
  · simpa only [map_mul, ← GeneralLinearGroup.map_comp_apply, ← GeneralLinearGroup.map_comp,
      hΛδ, hΛσ, GeneralLinearGroup.map_id, MonoidHom.id_apply] using
      congrArg (GeneralLinearGroup.map Λ) hkP
  · ext i j
    have h_kP : kP i j = (1 : Matrix n n (∀ N, FacQuot R N)) i j + δ m * WP i j := by
      funext N
      have h_entry : (1 + facMk N m • W N) i j = (k N : Matrix n n (FacQuot R N)) i j := by
        rw [hW N]
      rw [← h_eval N, GeneralLinearGroup.map_apply, Pi.evalRingHom_apply] at h_entry
      rw [← h_entry]
      simp [Matrix.one_apply, apply_ite (fun f : ∀ N, FacQuot R N ↦ f N), δ, WP]
    rw [GeneralLinearGroup.map_apply, h_kP, map_add, map_mul, ← RingHom.comp_apply Λ δ, hΛδ]
    simp [Matrix.one_apply, apply_ite Λ, WP]

/-- **Hilbert's Theorem 90 for units at congruence level `m` over a profinite ring.** If `σ` is
tame at level `m` with exponent `p` and `x : Rˣ` satisfies `m ∣ (x : R) - 1` and
`∏ i ∈ range p, (σ ^ i) x = 1`, then `x * Units.map (σ : R →* R) g = g` for some `g : Rˣ` with
`m ∣ (g : R) - 1`. -/
theorem IsTameAtLevel.exists_mul_map_eq_of_prod_eq_one_of_isProfiniteRing
    (h_tame : IsTameAtLevel σ p m) {x : Rˣ} (hx_one : m ∣ (x : R) - 1)
    (hx_norm : ∏ i ∈ range p, (σ ^ i) (x : R) = 1) :
    ∃ g : Rˣ, m ∣ (g : R) - 1 ∧ x * Units.map (σ : R →* R) g = g := by
  have key (N : ℕ) : ∃ g : (FacQuot R N)ˣ, facMk N m ∣ (g : FacQuot R N) - 1 ∧
      facMk N (x : R) * quotSigma σ N g = g := by
    have := isArtinianRing_quotient (R := R) N
    obtain ⟨g, hg_one, hg⟩ :=
      (h_tame.quotientMap _ Ideal.span_natCast_le_comap).exists_mul_map_eq_of_prod_eq_one
        (x := Units.map (facMk (R := R) N : R →* FacQuot R N) x)
        (by simpa using map_dvd (facMk N) hx_one)
        (by simpa [map_prod] using congrArg (facMk (R := R) N) hx_norm)
    exact ⟨g, hg_one, by simpa using congrArg Units.val hg⟩
  choose g hg_one hg using key
  let Λ : (∀ N, FacQuot R N) →+* R := ultralimRingHom
  let G : Rˣ := ultralimUnitsHom g
  have hG : (G : R) = Λ fun N ↦ (g N : FacQuot R N) := coe_ultralimUnitsHom g
  refine ⟨G, ?_, Units.ext ?_⟩
  · exact dvd_ultralimUnitsHom_sub_one hg_one
  · calc ((x * Units.map (σ : R →* R) G : Rˣ) : R)
        = Λ (fun N ↦ facMk N (x : R)) * Λ (fun N ↦ quotSigma σ N (g N)) := by
          simp [hG, Λ, RingHom.map_ultralimRingHom]
      _ = G := by rw [← map_mul, hG]; exact congrArg Λ (funext hg)

/-- **Surjectivity of the orbit product on `σ`-fixed units at congruence level `m` over a profinite
ring.** If `σ` is tame at level `m` with exponent `p` and `x : Rˣ` is `σ`-fixed with
`m ∣ (x : R) - 1`, then `x = ∏ i ∈ range p, (σ ^ i) z` for a unit `z : Rˣ` with
`m ∣ (z : R) - 1` and `m ∣ ((z⁻¹ : Rˣ) : R) - 1`. -/
theorem IsTameAtLevel.exists_prod_range_pow_eq_of_isProfiniteRing (h_tame : IsTameAtLevel σ p m)
    {x : Rˣ} (hσx : σ x = x) (hx_one : m ∣ (x : R) - 1) :
    ∃ z : Rˣ, m ∣ (z : R) - 1 ∧ m ∣ ((z⁻¹ : Rˣ) : R) - 1 ∧
      ∏ i ∈ range p, (σ ^ i) (z : R) = x := by
  have key (N : ℕ) : ∃ z : (FacQuot R N)ˣ, facMk N m ∣ (z : FacQuot R N) - 1 ∧
      facMk N m ∣ ((z⁻¹ : (FacQuot R N)ˣ) : FacQuot R N) - 1 ∧
      ∏ i ∈ range p, (quotSigma σ N)^[i] (z : FacQuot R N) = facMk N (x : R) := by
    have := finite_quotient (R := R) N.factorial_ne_zero
    obtain ⟨z, hz_one, hz_inv, hz⟩ :=
      (h_tame.quotientMap _ Ideal.span_natCast_le_comap).exists_prod_range_pow_eq_of_finite
        (x := Units.map (facMk (R := R) N : R →* FacQuot R N) x)
        (by simpa [Ideal.quotientMap_mk] using congrArg (facMk N) hσx)
        (by simpa using map_dvd (facMk N) hx_one)
    exact ⟨z, hz_one, hz_inv, by simpa using hz⟩
  choose z hz_one hz_inv hz using key
  let Λ : (∀ N, FacQuot R N) →+* R := ultralimRingHom
  let Z : Rˣ := ultralimUnitsHom z
  have hZ : (Z : R) = Λ fun N ↦ (z N : FacQuot R N) := coe_ultralimUnitsHom z
  refine ⟨Z, ?_, ?_, ?_⟩
  · exact dvd_ultralimUnitsHom_sub_one hz_one
  · simpa only [← Pi.inv_def, map_inv] using dvd_ultralimUnitsHom_sub_one hz_inv
  · calc ∏ i ∈ range p, (σ ^ i) (Z : R)
        = Λ (∏ i ∈ range p, fun N ↦ (quotSigma σ N)^[i] (z N : FacQuot R N)) := by
          simp only [RingHom.coe_pow, hZ, Λ, RingHom.iterate_ultralimRingHom, map_prod]
      _ = Λ (fun N ↦ facMk N (x : R)) := by
          congr 1
          funext N
          rw [Finset.prod_apply, hz N]
      _ = x := ultralimRingHom_mk _

/-- **Transport along a semiconjugacy.** If `f : R →+* K` semiconjugates `σ` to `θ`, then in
`exists_prod_range_pow_eq_of_isProfiniteRing` the image `f x` is the `θ`-orbit product of the image
`f z` of the unit `z`. -/
theorem IsTameAtLevel.exists_prod_range_pow_eq_of_semiconj {K : Type*} [CommSemiring K]
    (h_tame : IsTameAtLevel σ p m) {x : Rˣ} (hσx : σ x = x) (hx_one : m ∣ (x : R) - 1)
    {f : R →+* K} {θ : K →+* K} (h : Function.Semiconj f σ θ) :
    ∃ z : Rˣ, m ∣ (z : R) - 1 ∧ m ∣ ((z⁻¹ : Rˣ) : R) - 1 ∧
      ∏ i ∈ range p, (θ ^ i) (f z) = f x := by
  obtain ⟨z, hz_one, hz_inv, hz⟩ := h_tame.exists_prod_range_pow_eq_of_isProfiniteRing hσx hx_one
  refine ⟨z, hz_one, hz_inv, ?_⟩
  simpa only [map_prod, RingHom.coe_pow, (h.iterate_right _).eq] using congrArg f hz

/-- **Local norms close to `1`.** If moreover `v` is a valuation on `K` that is at most `1` on the
image of `f`, then `f x` is the `θ`-orbit product of a unit `y` of `K` with `v (y - 1) ≤ v (f m)`.
When `v (f m) < 1`, this gives local norms of the shape of the hypothesis `h_norms` of
`TauCeti.exists_iwahoriMatchingPolynomial`. -/
theorem IsTameAtLevel.exists_valuation_sub_one_le_prod_range_pow_eq_of_semiconj {K Γ₀ : Type*}
    [CommRing K] [LinearOrderedCommMonoidWithZero Γ₀] (v : Valuation K Γ₀)
    (h_tame : IsTameAtLevel σ p m) {x : Rˣ} (hσx : σ x = x) (hx_one : m ∣ (x : R) - 1)
    {f : R →+* K} (hf : ∀ r, v (f r) ≤ 1) {θ : K →+* K} (h : Function.Semiconj f σ θ) :
    ∃ y : Kˣ, v ((y : K) - 1) ≤ v (f m) ∧ ∏ i ∈ range p, (θ ^ i) (y : K) = f x := by
  obtain ⟨z, ⟨b, hb⟩, -, hz⟩ := h_tame.exists_prod_range_pow_eq_of_semiconj hσx hx_one h
  obtain ⟨y, hy⟩ := z.isUnit.map f
  refine ⟨y, ?_, hy ▸ hz⟩
  calc v ((y : K) - 1) = v (f m) * v (f b) := by
        rw [hy, ← map_one f, ← map_sub, hb, map_mul, map_mul]
    _ ≤ v (f m) := mul_le_of_le_one_right' (hf b)

/-- **Norms along an involution of a fixed subring.** Let `θ` and `ρ` be commuting ring
endomorphisms of a profinite commutative ring `R`, with `θ ^ p = 1`, an element `e` of trace
`∑ i < p, θ ^ i e = 1`, `ρ` an involution, and `γ` fixed by `θ` with `γ - ρ γ` a unit. Then a unit
`ξ` fixed by `θ` and `ρ` satisfies `g * ξ * ρ g = 1` for some `g = 1 + (ξ - 1) * y` fixed by `θ`. -/
theorem exists_fixed_mul_mul_map_eq_one {θ ρ : R →+* R} (hθ : θ ^ p = 1) {e : R}
    (he : ∑ i ∈ range p, (θ ^ i) e = 1)
    (hρρ : ρ.comp ρ = RingHom.id R) (h_comm : θ.comp ρ = ρ.comp θ) {γ : R} (hγ : θ γ = γ)
    (hγ_unit : IsUnit (γ - ρ γ)) {ξ : R} (hξ_unit : IsUnit ξ) (hθξ : θ ξ = ξ) (hρξ : ρ ξ = ξ) :
    ∃ g y : R, θ g = g ∧ g = 1 + (ξ - 1) * y ∧ g * ξ * ρ g = 1 := by
  let F := θ.eqLocus (RingHom.id R)
  have : IsProfiniteRing F := isProfiniteRing_eqLocus hθ he
  let ξF : F := ⟨ξ, hθξ⟩
  have hrξ : RingHom.restrictEqLocusOfComm ρ h_comm.symm ξF = ξF := Subtype.ext (by simp [ξF, hρξ])
  have hr_tame : IsTameAtLevel (RingHom.restrictEqLocusOfComm ρ h_comm.symm) 2 (ξF - 1) :=
    isTameAtLevel_restrictEqLocusOfComm hρρ h_comm hγ hγ_unit (by simp [ξF, hρξ])
  obtain ⟨ξu, hξu⟩ := IsUnit.of_map F.subtype ξF hξ_unit
  obtain ⟨z, -, ⟨y, hy⟩, hz⟩ := hr_tame.exists_prod_range_pow_eq_of_isProfiniteRing (x := ξu)
    (by rw [hξu, hrξ]) (by rw [hξu])
  have h_norm : ((z⁻¹ : Fˣ) : F) * ξF *
      RingHom.restrictEqLocusOfComm ρ h_comm.symm ((z⁻¹ : Fˣ) : F) = 1 := by
    rw [← hξu, ← hz]
    simp [prod_range_succ, ← map_mul]
  refine ⟨((z⁻¹ : Fˣ) : F), y, ((z⁻¹ : Fˣ) : F).property, ?_, ?_⟩
  · simpa [ξF] using congrArg Subtype.val (eq_add_of_sub_eq' hy)
  · simpa [ξF] using congrArg Subtype.val h_norm

/-- **Hilbert's Theorem 90 along an involution of a fixed subring.** Let `θ` and `ρ` be commuting
ring endomorphisms of a profinite commutative ring `R`, with `θ ^ p = 1`, an element `e` of trace
`∑ i < p, (θ ^ i) e = 1`, `ρ` an involution, and `γ` fixed by `θ` with `γ - ρ γ` a unit. For any
`θ`- and `ρ`-fixed level `m`, every `θ`-fixed unit `ξ` congruent to `1` modulo `m` with
`ξ * ρ ξ = 1` splits as `ξ * ρ g = g` for a `θ`-fixed unit `g` congruent to `1` modulo `m`. -/
theorem exists_fixed_unit_mul_map_eq_self {θ ρ : R →+* R} (hθ : θ ^ p = 1) {e : R}
    (he : ∑ i ∈ range p, (θ ^ i) e = 1) (hρρ : ρ.comp ρ = RingHom.id R)
    (h_comm : θ.comp ρ = ρ.comp θ) {γ : R} (hγ : θ γ = γ) (hγ_unit : IsUnit (γ - ρ γ))
    (hθm : θ m = m) (hρm : ρ m = m) {ξ : Rˣ} (hθξ : θ ξ = ξ) (hξ_one : m ∣ (ξ : R) - 1)
    (hξ_norm : (ξ : R) * ρ ξ = 1) :
    ∃ g : Rˣ, θ g = g ∧ m ∣ (g : R) - 1 ∧ (ξ : R) * ρ g = g := by
  let F := θ.eqLocus (RingHom.id R)
  have : IsProfiniteRing F := isProfiniteRing_eqLocus hθ he
  let mF : F := ⟨m, hθm⟩
  have hr_tame : IsTameAtLevel (RingHom.restrictEqLocusOfComm ρ h_comm.symm) 2 mF :=
    isTameAtLevel_restrictEqLocusOfComm hρρ h_comm hγ hγ_unit hρm
  obtain ⟨ξF, hξF⟩ := IsUnit.of_map F.subtype (⟨(ξ : R), hθξ⟩ : F) ξ.isUnit
  have hξ_sub : mF ∣ (ξF : F) - 1 :=
    dvd_eqLocus_of_coe_dvd hθ he (m := mF) (x := (ξF : F) - 1)
      (by simpa [mF, hξF] using hξ_one)
  have hξ_prod : ∏ i ∈ range 2, (RingHom.restrictEqLocusOfComm ρ h_comm.symm ^ i) (ξF : F) = 1 :=
    Subtype.ext (by simpa [prod_range_succ, hξF] using hξ_norm)
  obtain ⟨g, hg_one, hg⟩ := hr_tame.exists_mul_map_eq_of_prod_eq_one_of_isProfiniteRing
    hξ_sub hξ_prod
  refine ⟨Units.map F.subtype.toMonoidHom g, g.val.property,
    by simpa [mF] using map_dvd F.subtype hg_one,
    by simpa [hξF] using congrArg (fun u : Fˣ ↦ (u.val : R)) hg⟩

end TauCeti.TameHilbert90
