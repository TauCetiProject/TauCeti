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
`Λ = W(𝔽_{p^f})` gives an injective map `thetaConst p A f : Λ →+* A` when `A♭` is a domain and
`(p : A)` is not nilpotent. Given `j : A →+* L` compatible on `ℤ_p` with `ι : K →+* L` for an
algebraically closed field `K` and a domain `L` (e.g. `ℚ̄_p ↪ ℂ_p`), `θ|_Λ` lifts uniquely to
`thetaConstLift : Λ →+* K`, which is injective when `K` has characteristic zero. When
`#𝔽_{p^f} = p ^ f`, fixing `Λ` pointwise in `A_inf` is equivalent to fixing all `(p ^ f - 1)`-th
roots of unity.

## Main results

* `TauCeti.Perfectoid.Chart.thetaConst`, `thetaConst_apply`, `thetaConst_injective`: `θ|_Λ` and
  its injectivity.
* `TauCeti.Perfectoid.Chart.exists_thetaConst_lift`, `thetaConstLift`, `thetaConstLift_spec`,
  `comp_thetaConstLift`, `eq_thetaConstLift`, `thetaConstLift_injective`: unique lift of `θ|_Λ`
  across `ι : K →+* L`, its existence when `K` is algebraically closed and `ℤ_p`-compatible, and
  its injectivity in characteristic zero.
* `TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq`,
  `map_map_subtype_eq_iff_map_thetaConstLift_eq`,
  `fixes_roots_iff_map_map_subtype_eq_of_lift`: fixing `Λ` in `A_inf` iff fixing
  `(p ^ f - 1)`-th roots.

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

/-- For `φ : Λ →+* R` into a domain and endomorphisms `τ, g` where fixing `c ∈ Λ` in `A_inf`
matches `g (φ c) = φ c`, `g` fixes `(p ^ f - 1)`-th roots in `R` iff `τ` fixes `Λ` in `A_inf`. -/
theorem fixes_roots_iff_map_map_subtype_eq [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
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
    (hp : ¬IsNilpotent (p : A)) : Function.Injective (thetaConst p A f) := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact (thetaConst p A f).injective_of_not_isNilpotent hp

/-- Every element of `Λ = W(𝔽_{p^f})` maps under `j ∘ θ|_Λ` into the image of `ι : K →+* L`
when `K` is algebraically closed, `L` is a domain, and `ι` and `j ∘ θ|_Λ` agree on `ℤ_p`. -/
theorem exists_thetaConst_lift [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0) {K L : Type*}
    [Field K] [IsAlgClosed K] [CommRing L] [IsDomain L] (ι : K →+* L) (j : A →+* L)
    (ψ : ℤ_[p] →+* K)
    (hψ : ι.comp ψ = (j.comp (thetaConst p A f)).comp (TauCeti.WittVector.padicIntHom p _))
    (c : 𝕎 𝔽_[A, p, f]) : ∃ y : K, ι y = j (thetaConst p A f c) := by
  let _ : Algebra ℤ_[p] (𝕎 𝔽_[A, p, f]) := (TauCeti.WittVector.padicIntHom p _).toAlgebra
  have _ := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  have _ := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  have _ := TauCeti.WittVector.instFinitePadicInt p 𝔽_[A, p, f]
  obtain ⟨P, hP_monic, hP_eval⟩ := Algebra.IsIntegral.isIntegral (R := ℤ_[p]) c
  have hP_eval' : eval₂ (TauCeti.WittVector.padicIntHom p _) c P = 0 := by
    simpa [Polynomial.aeval_def, RingHom.algebraMap_toAlgebra] using hP_eval
  have hzero : ((P.map ψ).map ι).IsRoot (j (thetaConst p A f c)) := by
    rw [IsRoot.def, Polynomial.map_map, hψ, ← Polynomial.map_map, eval_map, eval₂_map]
    exact (Polynomial.hom_eval₂ P _ (j.comp (thetaConst p A f)) c).symm.trans (by simp [hP_eval'])
  exact Splits.mem_range_of_isRoot (IsAlgClosed.splits (P.map ψ)) (hP_monic.map ψ).ne_zero hzero

section Lift

variable {f : ℕ} {K L : Type*} [Field K] [CommRing L] [Nontrivial L] (ι : K →+* L) (j : A →+* L)
  (h : ∀ c : WittVector p 𝔽_[A, p, f], ∃ y : K, ι y = j (thetaConst p A f c))
include h

/-- The unique ring homomorphism `Λ →+* K` lifting `j ∘ thetaConst p A f : Λ →+* L` across `ι`. -/
noncomputable def thetaConstLift : 𝕎 𝔽_[A, p, f] →+* K :=
  let liftFn c := (h c).choose
  have hspec c : ι (liftFn c) = j (thetaConst p A f c) := (h c).choose_spec
  { toFun := liftFn, map_one' := ι.injective (by simp [hspec])
    map_mul' _ _ := ι.injective (by simp [hspec]), map_zero' := ι.injective (by simp [hspec])
    map_add' _ _ := ι.injective (by simp [hspec]) }

/-- Pointwise defining property of `thetaConstLift`: `ι (thetaConstLift ι j h c) = j (θ|_Λ c)`. -/
@[simp]
theorem thetaConstLift_spec (c : 𝕎 𝔽_[A, p, f]) :
    ι (thetaConstLift ι j h c) = j (thetaConst p A f c) :=
  (h c).choose_spec

/-- Bundled lifting property of `thetaConstLift`: `ι ∘ thetaConstLift ι j h = j ∘ θ|_Λ`. -/
@[simp]
theorem comp_thetaConstLift : ι.comp (thetaConstLift ι j h) = j.comp (thetaConst p A f) :=
  RingHom.ext (thetaConstLift_spec ι j h)

/-- Uniqueness of `thetaConstLift`: any ring homomorphism `φ : Λ →+* K` with
`ι ∘ φ = j ∘ θ|_Λ` equals `thetaConstLift ι j h`. -/
theorem eq_thetaConstLift (φ : 𝕎 𝔽_[A, p, f] →+* K)
    (hφ : ι.comp φ = j.comp (thetaConst p A f)) : φ = thetaConstLift ι j h :=
  RingHom.ext fun c ↦ ι.injective <| by
    rw [thetaConstLift_spec, ← RingHom.comp_apply, hφ, RingHom.comp_apply]

/-- The lifted map `thetaConstLift : Λ →+* K` is injective whenever `K` has characteristic zero. -/
theorem thetaConstLift_injective [IsDomain (PreTilt A p)] (hf : f ≠ 0) [CharZero K] :
    Function.Injective (thetaConstLift ι j h) := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact (thetaConstLift ι j h).injective_of_not_isNilpotent (by simp [(Fact.out : p.Prime).ne_zero])

/-- Compatible endomorphisms `g, σ, τ` fix `c ∈ Λ` in `A_inf` iff `g` fixes `thetaConstLift c`. -/
theorem map_map_subtype_eq_iff_map_thetaConstLift_eq [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    [CharZero K] (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) (c : 𝕎 𝔽_[A, p, f]) :
    WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype c ↔
      g (thetaConstLift ι j h c) = thetaConstLift ι j h c := by
  let res := (PreTilt.map p τ).restrict 𝔽_[A, p, f] 𝔽_[A, p, f]
    fun _ hx ↦ map_mem_frobeniusFixedSubring _ hx
  have hsub : WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype (WittVector.map res c) := by
    rw [← RingHom.comp_apply, ← WittVector.map_comp, ← RingHom.comp_apply, ← WittVector.map_comp]
    exact congrArg (fun φ ↦ WittVector.map φ c) (RingHom.ext fun x ↦ by simp [res])
  have hlift : thetaConstLift ι j h (WittVector.map res c) =
      g (thetaConstLift ι j h c) := ι.injective <| by
    rw [thetaConstLift_spec, ← hι, thetaConstLift_spec, hj, thetaConst_apply, ← hsub,
      WittVector.theta_natural, thetaConst_apply]
  rw [hsub, (WittVector.map_injective (p := p) _ Subtype.val_injective).eq_iff, ← hlift,
    (thetaConstLift_injective ι j h hf).eq_iff]

/-- **Fixing `Λ` pointwise vs. fixing `(p ^ f - 1)`-th roots of unity (in `K ↪ L`).** -/
theorem fixes_roots_iff_map_map_subtype_eq_of_lift [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    [CharZero K] (hcard : Nat.card 𝔽_[A, p, f] = p ^ f) (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) :
    (∀ ζ : K, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c :=
  fixes_roots_iff_map_map_subtype_eq hf hcard (thetaConstLift ι j h) g τ
    (map_map_subtype_eq_iff_map_thetaConstLift_eq ι j h hf g σ τ hι hj)

end Lift

end TauCeti.Perfectoid.Chart
