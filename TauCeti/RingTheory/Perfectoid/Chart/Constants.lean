/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import TauCeti.RingTheory.Perfectoid.Chart
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map
public import TauCeti.RingTheory.WittVector.PadicInt
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic
import TauCeti.RingTheory.WittVector.FiniteField
import TauCeti.RingTheory.WittVector.Units

/-!
# Constant ring `Λ = W(𝔽_{p^f})` of a chart and its embedding via `θ`

For a `p`-adically complete ring `A` with `¬IsUnit (p : A)` and `f ≠ 0`, restricting `θ` to
`Λ = W(𝔽_{p^f})` gives an injective map `thetaConst p A f : Λ →+* A` when `A♭` is a domain and no
power of `p` vanishes in `A`. Across `K ↪ L` with `K` algebraically closed (e.g. `ℚ̄_p ↪ ℂ_p`),
`θ|_Λ` lifts uniquely to an injective `thetaConstLift : Λ →+* K`. When `#𝔽_{p^f} = p ^ f`, fixing
`Λ` pointwise in `A_inf` is equivalent to fixing all `(p ^ f - 1)`-th roots of unity.

## Main results

* `TauCeti.Perfectoid.Chart.ringHom_wittConst_injective`: injectivity of ring maps out of `Λ`.
* `TauCeti.Perfectoid.Chart.thetaConst`, `thetaConst_apply`, `thetaConst_injective`: `θ|_Λ`.
* `TauCeti.Perfectoid.Chart.exists_thetaConst_lift`, `thetaConstLift`, `map_thetaConstLift`,
  `thetaConstLift_injective`: unique injective lift of `θ|_Λ` into an algebraically closed `K ↪ L`.
* `TauCeti.Perfectoid.Chart.fixes_roots_iff_fixes_wittConst`, `map_wittConst_eq_iff_lift`,
  `fixes_roots_lift_iff_fixes_wittConst`: fixing `Λ` in `A_inf` iff fixing `(p ^ f - 1)`-th roots.

## Attribution

Adapted from `New.Lift.wittToQpBar`, `New.Lift.wittToQpBar_injective`,
`New.Lift.smul_algebraMap_wittFq_eq_iff`, and `New.Lift.fixes_roots_iff_fixesLambda` in
`src/Lib/PadicHodge/Kisin/KummerChartExistence.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary `p`-adically complete rings.
-/

public section

open Ideal Polynomial _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]

local notation "𝔽_[" A ", " p ", " f "]" => frobeniusFixedSubring (PreTilt A p) p f
local notation "𝕎" => _root_.WittVector p

/-- Any ring homomorphism from `Λ = W(𝔽_{p^f})` into a ring where no power of `p` vanishes is
injective. -/
theorem ringHom_wittConst_injective [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    {R : Type*} [CommRing R] (φ : 𝕎 𝔽_[A, p, f] →+* R) (hp : ∀ n : ℕ, (p : R) ^ n ≠ 0) :
    Function.Injective φ := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  refine (injective_iff_map_eq_zero _).mpr fun w hw ↦ by_contra fun hw0 ↦ ?_
  have hex : ∃ n, w.coeff n ≠ 0 := by_contra fun h ↦ by
    push Not at h; exact hw0 (WittVector.ext fun n ↦ by simpa using h n)
  classical
  obtain ⟨u, hu⟩ := (WittVector.associated_p_pow_iff (p := p)).mpr
    ⟨fun m hm ↦ not_not.mp (Nat.find_min hex hm), (Nat.find_spec hex).isUnit⟩
  have hmul : (p : R) ^ Nat.find hex * φ u = 0 := by
    simpa [map_mul, map_pow, map_natCast] using (congrArg φ hu).trans hw
  exact hp _ (by simpa [mul_assoc, ← map_mul] using congrArg (· * φ (u⁻¹ : _)) hmul)

/-- For `φ : Λ →+* R` into a domain and endomorphisms `τ, g` where fixing `c ∈ Λ` in `A_inf`
matches `g (φ c) = φ c`, `g` fixes `(p ^ f - 1)`-th roots in `R` iff `τ` fixes `Λ` in `A_inf`. -/
theorem fixes_roots_iff_fixes_wittConst [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    (hcard : Nat.card 𝔽_[A, p, f] = p ^ f) {R : Type*} [CommRing R] [IsDomain R]
    (φ : 𝕎 𝔽_[A, p, f] →+* R) (g : R →+* R) (τ : A →+* A)
    (hcomm : ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c ↔
      g (φ c) = φ c) :
    (∀ ζ : R, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : Finite 𝔽_[A, p, f] := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  refine ⟨fun hroots c ↦ WittVector.ext fun n ↦ ?_, fun hfix ζ hζ ↦ ?_⟩
  · have hteich (a : 𝔽_[A, p, f]) : WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype (teichmuller p a)) =
        WittVector.map 𝔽_[A, p, f].subtype (teichmuller p a) := (hcomm _).mpr <| by
      rcases eq_or_ne a 0 with rfl | ha
      · simp
      · refine hroots _ ?_
        have hpow : a ^ (p ^ f - 1) = 1 := mul_left_cancel₀ ha <| by
          have ha1 : a ^ p ^ f = a := Subtype.ext (mem_frobeniusFixedSubring.mp a.property)
          rw [← pow_succ', Nat.sub_add_cancel (Nat.one_le_pow f p (Fact.out : p.Prime).pos), ha1,
            mul_one]
        rw [← map_pow, ← map_pow, hpow, map_one, map_one]
    simpa [WittVector.map_coeff, teichmuller_coeff_zero] using
      congrArg (fun w : 𝕎 (PreTilt A p) ↦ w.coeff 0) (hteich (c.coeff n))
  · rw [← hcard] at hζ
    obtain ⟨u, rfl⟩ := (RingHom.pow_natCard_sub_one_eq_one_iff_exists_teichmuller φ ζ).mp hζ
    exact (hcomm (teichmuller p (u : 𝔽_[A, p, f]))).mp (hfix _)

variable [IsAdicComplete (span {(p : A)}) A]

/-- The restriction of Fontaine's map `θ : W(A♭) →+* A` to the constant ring `Λ = W(𝔽_{p^f})`. -/
noncomputable def thetaConst (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] (f : ℕ) :
    WittVector p 𝔽_[A, p, f] →+* A :=
  (fontaineTheta A p).comp (WittVector.map 𝔽_[A, p, f].subtype)

@[simp]
theorem thetaConst_apply (f : ℕ) (c : 𝕎 𝔽_[A, p, f]) :
    thetaConst p A f c = fontaineTheta A p (WittVector.map 𝔽_[A, p, f].subtype c) := by rfl

/-- **Injectivity of `θ|_Λ`.** -/
theorem thetaConst_injective [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    (hp : ∀ n : ℕ, (p : A) ^ n ≠ 0) : Function.Injective (thetaConst p A f) :=
  ringHom_wittConst_injective hf (thetaConst p A f) hp

section Lift

variable [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0) {K L : Type*} [Field K] [IsAlgClosed K]
  [CommRing L] [IsDomain L] (ι : K →+* L) (j : A →+* L) (ψ : ℤ_[p] →+* K)
  (hψ : ι.comp ψ = (j.comp (thetaConst p A f)).comp (TauCeti.WittVector.padicIntHom p _))
include hf ψ hψ

/-- Every element of `Λ = W(𝔽_{p^f})` maps under `j ∘ θ|_Λ` into the image of `ι : K →+* L`. -/
theorem exists_thetaConst_lift (c : 𝕎 𝔽_[A, p, f]) : ∃ y : K, ι y = j (thetaConst p A f c) := by
  let _ : Algebra ℤ_[p] (𝕎 𝔽_[A, p, f]) := (TauCeti.WittVector.padicIntHom p _).toAlgebra
  have _ := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  have _ := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  have _ := TauCeti.WittVector.instFinitePadicInt p 𝔽_[A, p, f]
  obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) c
  have hP_eval' : eval₂ (TauCeti.WittVector.padicIntHom p _) c P = 0 := hP_eval
  have hzero : eval (j (thetaConst p A f c)) ((P.map ψ).map ι) = 0 := by
    rw [Polynomial.map_map, hψ, ← Polynomial.map_map, eval_map, eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (j.comp (thetaConst p A f)) c).symm.trans (by simp [hP_eval'])
  have h1 := (IsAlgClosed.splits (P.map ψ)).eq_prod_roots
  rw [(hP_monic.map ψ).leadingCoeff, map_one, one_mul] at h1
  have hprod : (P.map ψ).map ι = ((P.map ψ).roots.map fun r ↦ X - C (ι r)).prod := by
    simpa [Polynomial.map_multiset_prod, Multiset.map_map, Function.comp_def] using
      congrArg (Polynomial.map ι) h1
  rw [hprod, eval_multiset_prod, Multiset.prod_eq_zero_iff, Multiset.mem_map] at hzero
  obtain ⟨_, hq, hq0⟩ := hzero; obtain ⟨y, _, rfl⟩ := Multiset.mem_map.mp hq
  exact ⟨y, (sub_eq_zero.mp (by simpa using hq0)).symm⟩

/-- The unique ring homomorphism `Λ →+* K` lifting `j ∘ thetaConst p A f : Λ →+* L` across `ι`. -/
noncomputable def thetaConstLift : 𝕎 𝔽_[A, p, f] →+* K :=
  let liftFn c := (exists_thetaConst_lift hf ι j ψ hψ c).choose
  have hspec c : ι (liftFn c) = j (thetaConst p A f c) :=
    (exists_thetaConst_lift hf ι j ψ hψ c).choose_spec
  { toFun := liftFn, map_one' := ι.injective (by simp [hspec])
    map_mul' _ _ := ι.injective (by simp [hspec]), map_zero' := ι.injective (by simp [hspec])
    map_add' _ _ := ι.injective (by simp [hspec]) }

@[simp]
theorem map_thetaConstLift (c : 𝕎 𝔽_[A, p, f]) :
    ι (thetaConstLift hf ι j ψ hψ c) = j (thetaConst p A f c) :=
  (exists_thetaConst_lift hf ι j ψ hψ c).choose_spec

/-- The lifted map `thetaConstLift : Λ →+* K` is injective whenever `K` has characteristic zero. -/
theorem thetaConstLift_injective [CharZero K] : Function.Injective (thetaConstLift hf ι j ψ hψ) :=
  ringHom_wittConst_injective hf _ fun n ↦
    pow_ne_zero n (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

/-- Compatible endomorphisms `g, σ, τ` fix `c ∈ Λ` in `A_inf` iff `g` fixes `thetaConstLift c`. -/
theorem map_wittConst_eq_iff_lift [CharZero K] (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) (c : 𝕎 𝔽_[A, p, f]) :
    WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype c ↔
      g (thetaConstLift hf ι j ψ hψ c) = thetaConstLift hf ι j ψ hψ c := by
  let res := (PreTilt.map p τ).restrict 𝔽_[A, p, f] 𝔽_[A, p, f]
    fun _ hx ↦ map_mem_frobeniusFixedSubring _ hx
  have hsub : WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype (WittVector.map res c) := by
    rw [← RingHom.comp_apply, ← WittVector.map_comp, ← RingHom.comp_apply, ← WittVector.map_comp]
    rfl
  have hlift : thetaConstLift hf ι j ψ hψ (WittVector.map res c) =
      g (thetaConstLift hf ι j ψ hψ c) := ι.injective <| by
    rw [map_thetaConstLift, ← hι, map_thetaConstLift, hj, thetaConst_apply, ← hsub,
      WittVector.theta_natural, thetaConst_apply]
  rw [hsub, (WittVector.map_injective (p := p) _ Subtype.val_injective).eq_iff, ← hlift,
    (thetaConstLift_injective hf ι j ψ hψ).eq_iff]

/-- **Fixing `Λ` pointwise vs. fixing `(p ^ f - 1)`-th roots of unity (in `K ↪ L`).** -/
theorem fixes_roots_lift_iff_fixes_wittConst [CharZero K] (hcard : Nat.card 𝔽_[A, p, f] = p ^ f)
    (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) :
    (∀ ζ : K, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c :=
  fixes_roots_iff_fixes_wittConst hf hcard (thetaConstLift hf ι j ψ hψ) g τ
    (map_wittConst_eq_iff_lift hf ι j ψ hψ g σ τ hι hj)

end Lift

end TauCeti.Perfectoid.Chart
