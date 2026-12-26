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
import TauCeti.Algebra.Ring.Hom
import TauCeti.RingTheory.WittVector.FiniteField
import TauCeti.RingTheory.WittVector.Units

/-!
# Constant ring `Λ = W(𝔽_[A, p, f])` of a chart and its embedding via `θ`

For a `p`-adically complete ring `A` with `¬IsUnit (p : A)` and `f : ℕ`, let
`𝔽_[A, p, f] := frobeniusFixedSubring (PreTilt A p) p f` be the `p^f`-Frobenius-fixed subring of
the pretilt `A♭`, and let `Λ := W(𝔽_[A, p, f])` be its ring of `p`-typical Witt vectors.
Restricting Fontaine's map `θ : W(A♭) →+* A` to `Λ` gives `thetaConst p A f : Λ →+* A`, which is
injective when `A♭` is a domain, `f ≠ 0`, and `(p : A)` is not nilpotent.

Given a field `K`, a nontrivial commutative ring `L`, `ι : K →+* L`, `j : A →+* L`, and a range
witness `h : ∀ c : Λ, ∃ y : K, ι y = j (thetaConst p A f c)`, `thetaConstLift ι j h : Λ →+* K`
is the unique ring homomorphism lifting `j ∘ thetaConst p A f` across `ι`; it is injective when
`A♭` is a domain, `f ≠ 0`, and `(p : K)` is not nilpotent. The range witness is supplied by
`exists_thetaConst_lift` whenever `A♭` is a domain, `f ≠ 0`, `K` is algebraically closed, `L` is a
domain, and `ι` agrees with `j ∘ thetaConst p A f` on `ℤ_p` via `ψ : ℤ_[p] →+* K`.

When `A♭` is a domain, there are two fixed-point criteria on `Λ` inside `A_inf`:
* **General criterion** (`fixes_roots_iff_map_map_subtype_eq`): assuming
  `Nat.card 𝔽_[A, p, f] = p ^ f`, for any ring homomorphism `φ : Λ →+* R` into a domain `R`, an
  endomorphism `τ : PreTilt A p →+* PreTilt A p`,
  and an endomorphism `g : R →+* R` satisfying the pointwise equivalence `hcomm` on Teichmüller
  representatives (`τ` fixes `x ∈ 𝔽_[A, p, f]` iff `g` fixes `φ [x]`),
  `g` fixes all `(p ^ f - 1)`-th roots of unity in `R` iff `WittVector.map τ` fixes `Λ` pointwise in
  `A_inf`.
* **Lift-based criterion** (`map_map_subtype_eq_iff_map_thetaConstLift_eq`,
  `fixes_roots_iff_map_map_subtype_eq_of_lift`): for endomorphisms
  `g : K →+* K`, `σ : L →+* L`, and `τ : A →+* A` satisfying the two commuting squares
  `∀ x, σ (ι x) = ι (g x)` and `∀ a, σ (j a) = j (τ a)`, if `f ≠ 0` and `¬IsNilpotent (p : K)`
  then `WittVector.map (PreTilt.map p τ)` fixes `c ∈ Λ` in `A_inf` iff `g` fixes
  `thetaConstLift ι j h c`; if
  `Nat.card 𝔽_[A, p, f] = p ^ f`, `g` fixes all `(p ^ f - 1)`-th roots of unity in `K` iff
  `WittVector.map (PreTilt.map p τ)` fixes `Λ` pointwise in `A_inf`.

## Main results

* `TauCeti.Perfectoid.Chart.thetaConst`, `thetaConst_apply`, `thetaConst_injective`: `θ|_Λ`, its
  evaluation formula, and its injectivity when `A♭` is a domain, `f ≠ 0`, and `(p : A)` is not
  nilpotent.
* `TauCeti.Perfectoid.Chart.exists_thetaConst_lift`, `thetaConstLift`,
  `thetaConstLift_comp_apply`, `thetaConstLift_comp`, `eq_thetaConstLift`,
  `thetaConstLift_injective`: existence of the
  range witness when `A♭` is a domain, `f ≠ 0`, `K` is algebraically closed, `L` is a domain, and
  `ι` and `j ∘ θ|_Λ` agree on `ℤ_p` via `ψ : ℤ_[p] →+* K`; the resulting lift `thetaConstLift`
  across `ι : K →+* L`; and its injectivity when `A♭` is a domain, `f ≠ 0`, and
  `¬IsNilpotent (p : K)`.
* `TauCeti.Perfectoid.Chart.map_map_subtype_eq_iff_map_thetaConstLift_eq`: pointwise comparison
  between `WittVector.map (PreTilt.map p τ)` fixing `c ∈ Λ` in `A_inf` and `g` fixing
  `thetaConstLift ι j h c`, assuming `A♭` is a domain, `f ≠ 0`, `¬IsNilpotent (p : K)`, and the
  two commuting squares `∀ x, σ (ι x) = ι (g x)` and `∀ a, σ (j a) = j (τ a)`.
* `TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq`: for `φ : Λ →+* R` into a domain
  `R`, `τ : PreTilt A p →+* PreTilt A p`, and `g : R →+* R` satisfying the pointwise equivalence
  `hcomm` on Teichmüller representatives, `g` fixes all `(p ^ f - 1)`-th roots of unity in `R` iff
  `WittVector.map τ` fixes `Λ` pointwise in `A_inf`, assuming `A♭` is a domain and
  `Nat.card 𝔽_[A, p, f] = p ^ f`.
* `TauCeti.Perfectoid.Chart.fixes_roots_iff_map_map_subtype_eq_of_lift`: lift-based specialization
  for `g : K →+* K`, `σ : L →+* L`, and `τ : A →+* A` satisfying `∀ x, σ (ι x) = ι (g x)` and
  `∀ a, σ (j a) = j (τ a)`, assuming `A♭` is a domain and `Nat.card 𝔽_[A, p, f] = p ^ f`.

## Attribution

Adapted from `New.Lift.wittToQpBar`, `New.Lift.wittToQpBar_injective`,
`New.Lift.smul_algebraMap_wittFq_eq_iff`, and `New.Lift.fixes_roots_iff_fixesLambda` in
`grh/src/Lib/PadicHodge/Kisin/KummerChartExistence.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC), generalized to arbitrary `p`-adically complete rings.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]

local notation "𝔽_[" A ", " p ", " f "]" => frobeniusFixedSubring (PreTilt A p) p f
local notation "𝕎" => _root_.WittVector p

/-- Assuming `A♭` is a domain and `Nat.card 𝔽_[A, p, f] = p ^ f` (so that `f ≠ 0`), for any
`φ : W(𝔽_[A, p, f]) →+* R` into a domain and endomorphisms `τ, g` such that `τ` fixes
`x ∈ 𝔽_[A, p, f]` exactly when `g` fixes `φ [x]`, `g` fixes all `(p ^ f - 1)`-th roots of unity in
`R` iff `τ` fixes `W(𝔽_[A, p, f])` pointwise in `A_inf`. -/
theorem fixes_roots_iff_map_map_subtype_eq [IsDomain (PreTilt A p)] {f : ℕ}
    (hcard : Nat.card 𝔽_[A, p, f] = p ^ f) {R : Type*} [CommRing R] [IsDomain R]
    (φ : 𝕎 𝔽_[A, p, f] →+* R) (g : R →+* R) (τ : PreTilt A p →+* PreTilt A p)
    (hcomm : ∀ x : 𝔽_[A, p, f],
      τ x = x ↔ g (φ (teichmuller p x)) = φ (teichmuller p x)) :
    (∀ ζ : R, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map τ
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact not_subsingleton _ (Nat.card_eq_one_iff_unique.1 hcard).1
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : Finite 𝔽_[A, p, f] := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  -- `τ` fixes `W(𝔽_[A, p, f])` pointwise exactly when it fixes every coefficient.
  have hfix : (∀ c : 𝕎 𝔽_[A, p, f], WittVector.map τ (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype c) ↔ ∀ x : 𝔽_[A, p, f], τ x = x := by
    refine ⟨fun H x ↦ ?_, fun H c ↦ ?_⟩
    · simpa using congrArg (fun w ↦ w.coeff 0) (H (teichmuller p x))
    · ext n
      simp [H (c.coeff n)]
  simp_rw [hfix, hcomm, ← hcard]
  refine ⟨fun H x ↦ ?_, fun H ζ hζ ↦ ?_⟩
  · obtain rfl | hx := eq_or_ne x 0
    · simp [teichmuller_zero]
    exact H _ ((φ.pow_natCard_sub_one_eq_one_iff_exists_teichmuller _).2 ⟨Units.mk0 x hx, rfl⟩)
  · obtain ⟨u, rfl⟩ := (φ.pow_natCard_sub_one_eq_one_iff_exists_teichmuller ζ).1 hζ
    exact H u

variable [IsAdicComplete (span {(p : A)}) A]

/-- The restriction of Fontaine's map `θ : W(A♭) →+* A` to the Witt vectors `W(𝔽_[A, p, f])` of the
`p^f`-Frobenius-fixed subring `𝔽_[A, p, f]` of `A♭`. -/
noncomputable def thetaConst (p : ℕ) [Fact p.Prime] (A : Type*) [CommRing A]
    [Fact ¬IsUnit (p : A)] [IsAdicComplete (span {(p : A)}) A] (f : ℕ) :
    WittVector p 𝔽_[A, p, f] →+* A :=
  (fontaineTheta A p).comp (WittVector.map 𝔽_[A, p, f].subtype)

/-- Evaluating `thetaConst p A f` on `c : W(𝔽_[A, p, f])` applies Fontaine's `θ` after the
Witt-vector map induced by the inclusion `𝔽_[A, p, f] ↪ A♭`. -/
@[simp]
theorem thetaConst_apply (f : ℕ) (c : 𝕎 𝔽_[A, p, f]) :
    thetaConst p A f c = fontaineTheta A p (WittVector.map 𝔽_[A, p, f].subtype c) := by rfl

/-- **Injectivity of `θ|_Λ`:** when `A♭` is a domain, `f ≠ 0`, and `(p : A)` is not nilpotent,
`thetaConst p A f` is injective. -/
theorem thetaConst_injective [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : A)) : Function.Injective (thetaConst p A f) := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact (thetaConst p A f).injective_of_not_isNilpotent_natCast hp

/-- When `A♭` is a domain, `f ≠ 0`, `K` is algebraically closed, `L` is a domain, and `ι : K →+* L`
agrees with `j ∘ thetaConst p A f` on `ℤ_p` via `ψ : ℤ_[p] →+* K`, every element of `W(𝔽_[A, p, f])`
maps under `j ∘ thetaConst p A f` into the range of `ι`. -/
theorem exists_thetaConst_lift [IsDomain (PreTilt A p)] {f : ℕ} (hf : f ≠ 0) {K L : Type*}
    [Field K] [IsAlgClosed K] [CommRing L] [IsDomain L] (ι : K →+* L) (j : A →+* L)
    (ψ : ℤ_[p] →+* K)
    (hψ : ι.comp ψ = (j.comp (thetaConst p A f)).comp (TauCeti.WittVector.padicIntHom p _))
    (c : 𝕎 𝔽_[A, p, f]) : ∃ y : K, ι y = j (thetaConst p A f c) := by
  have _ := finite_frobeniusFixedSubring (PreTilt A p) p f hf
  have _ := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact ι.exists_lift_of_comp_padicIntHom (j.comp (thetaConst p A f)) ψ hψ c

section Lift

variable {f : ℕ} {K L : Type*} [Field K] [CommRing L] [Nontrivial L] (ι : K →+* L) (j : A →+* L)
  (h : ∀ c : WittVector p 𝔽_[A, p, f], ∃ y : K, ι y = j (thetaConst p A f c))
include h

/-- Given a range witness `h` that `j ∘ thetaConst p A f` lands in `ι.range`, the unique ring
homomorphism `W(𝔽_[A, p, f]) →+* K` lifting `j ∘ thetaConst p A f` across `ι`. -/
noncomputable def thetaConstLift : 𝕎 𝔽_[A, p, f] →+* K :=
  (j.comp (thetaConst p A f)).codRestrictOfInjective ι ι.injective h

/-- Pointwise defining property of `thetaConstLift`: `ι (thetaConstLift ι j h c) = j (θ|_Λ c)`. -/
@[simp]
theorem thetaConstLift_comp_apply (c : 𝕎 𝔽_[A, p, f]) :
    ι (thetaConstLift ι j h c) = j (thetaConst p A f c) :=
  (j.comp (thetaConst p A f)).codRestrictOfInjective_comp_apply ι ι.injective h c

/-- Bundled lifting property of `thetaConstLift`: `ι ∘ thetaConstLift ι j h = j ∘ θ|_Λ`. -/
@[simp]
theorem thetaConstLift_comp : ι.comp (thetaConstLift ι j h) = j.comp (thetaConst p A f) :=
  (j.comp (thetaConst p A f)).codRestrictOfInjective_comp ι ι.injective h

/-- Uniqueness of `thetaConstLift`: any ring homomorphism `φ : W(𝔽_[A, p, f]) →+* K` satisfying
`ι.comp φ = j.comp (thetaConst p A f)` equals `thetaConstLift ι j h`. -/
theorem eq_thetaConstLift (φ : 𝕎 𝔽_[A, p, f] →+* K)
    (hφ : ι.comp φ = j.comp (thetaConst p A f)) :
    φ = thetaConstLift ι j h :=
  RingHom.eq_codRestrictOfInjective _ ι ι.injective h φ hφ

/-- The lifted map `thetaConstLift : W(𝔽_[A, p, f]) →+* K` is injective when `A♭` is a domain,
`f ≠ 0`, and `(p : K)` is not nilpotent. -/
theorem thetaConstLift_injective [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : K)) :
    Function.Injective (thetaConstLift ι j h) := by
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  have _ : PerfectRing 𝔽_[A, p, f] p := perfectRing_frobeniusFixedSubring (PreTilt A p) p f hf
  exact (thetaConstLift ι j h).injective_of_not_isNilpotent_natCast hp

/-- An endomorphism `τ` of `A` compatible with `g` through `ι` and `j` restricts on
`𝔽_[A, p, f]` to an endomorphism `res` which computes the action of `τ` on `W(𝔽_[A, p, f])` inside
`A_inf` and which `thetaConstLift ι j h` intertwines with `g`. -/
private theorem exists_map_restrict_thetaConstLift (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) :
    ∃ res : 𝔽_[A, p, f] →+* 𝔽_[A, p, f], ∀ c : 𝕎 𝔽_[A, p, f],
      WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
          WittVector.map 𝔽_[A, p, f].subtype (WittVector.map res c) ∧
        thetaConstLift ι j h (WittVector.map res c) = g (thetaConstLift ι j h c) := by
  let res := (PreTilt.map p τ).restrict 𝔽_[A, p, f] 𝔽_[A, p, f]
    fun _ hx ↦ map_mem_frobeniusFixedSubring _ hx
  refine ⟨res, fun c ↦ ?_⟩
  have hsub : WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype (WittVector.map res c) := by
    rw [← RingHom.comp_apply, ← WittVector.map_comp, ← RingHom.comp_apply, ← WittVector.map_comp]
    exact congrArg (fun φ ↦ WittVector.map φ c) (RingHom.comp_restrict ..).symm
  have hnat : j (thetaConst p A f (WittVector.map res c)) = σ (j (thetaConst p A f c)) := by
    rw [thetaConst_apply, ← hsub, WittVector.theta_natural, ← hj, thetaConst_apply]
  exact ⟨hsub, ι.injective <| by
    rw [thetaConstLift_comp_apply, ← hι, thetaConstLift_comp_apply, hnat]⟩

/-- Assuming `A♭` is a domain, `f ≠ 0`, and `(p : K)` is not nilpotent, for `g : K →+* K`,
`σ : L →+* L`, and `τ : A →+* A` compatible with `ι` and `j` (`σ ∘ ι = ι ∘ g`, `σ ∘ j = j ∘ τ`),
the map induced by `τ` on `A_inf` fixes `c ∈ W(𝔽_[A, p, f])` if and only if `g` fixes
`thetaConstLift ι j h c`. -/
theorem map_map_subtype_eq_iff_map_thetaConstLift_eq [IsDomain (PreTilt A p)] (hf : f ≠ 0)
    (hp : ¬IsNilpotent (p : K)) (g : K →+* K) (σ : L →+* L) (τ : A →+* A)
    (hι : ∀ x : K, σ (ι x) = ι (g x)) (hj : ∀ a : A, σ (j a) = j (τ a)) (c : 𝕎 𝔽_[A, p, f]) :
    WittVector.map (PreTilt.map p τ) (WittVector.map 𝔽_[A, p, f].subtype c) =
      WittVector.map 𝔽_[A, p, f].subtype c ↔
      g (thetaConstLift ι j h c) = thetaConstLift ι j h c := by
  obtain ⟨res, hres⟩ := exists_map_restrict_thetaConstLift ι j h g σ τ hι hj
  obtain ⟨hsub, hlift⟩ := hres c
  rw [hsub, (WittVector.map_injective (p := p) _ Subtype.val_injective).eq_iff, ← hlift,
    (thetaConstLift_injective ι j h hf hp).eq_iff]

/-- **Fixing `W(𝔽_[A, p, f])` pointwise vs. fixing `(p ^ f - 1)`-th roots of unity (in `K ↪ L`):**
assuming `A♭` is a domain and
`Nat.card 𝔽_[A, p, f] = p ^ f`, for `g : K →+* K`, `σ : L →+* L`, and `τ : A →+* A` compatible with
`ι` and `j`, `g` fixes all `(p ^ f - 1)`-th roots of unity in `K` iff `τ` fixes `W(𝔽_[A, p, f])`
pointwise in `A_inf`. -/
theorem fixes_roots_iff_map_map_subtype_eq_of_lift [IsDomain (PreTilt A p)]
    (hcard : Nat.card 𝔽_[A, p, f] = p ^ f) (g : K →+* K)
    (σ : L →+* L) (τ : A →+* A) (hι : ∀ x : K, σ (ι x) = ι (g x))
    (hj : ∀ a : A, σ (j a) = j (τ a)) :
    (∀ ζ : K, ζ ^ (p ^ f - 1) = 1 → g ζ = ζ) ↔
      ∀ c : 𝕎 𝔽_[A, p, f], WittVector.map (PreTilt.map p τ)
        (WittVector.map 𝔽_[A, p, f].subtype c) = WittVector.map 𝔽_[A, p, f].subtype c := by
  have hf : f ≠ 0 := by
    rintro rfl
    exact not_subsingleton _ (Nat.card_eq_one_iff_unique.1 hcard).1
  let _ : Field 𝔽_[A, p, f] := (isField_frobeniusFixedSubring (PreTilt A p) p hf).toField
  obtain ⟨res, hres⟩ := exists_map_restrict_thetaConstLift ι j h g σ τ hι hj
  refine fixes_roots_iff_map_map_subtype_eq hcard (thetaConstLift ι j h) g (PreTilt.map p τ)
    fun x ↦ ?_
  obtain ⟨hsub, hlift⟩ := hres (teichmuller p x)
  simp only [WittVector.map_teichmuller] at hsub hlift
  -- `res` is the restriction of `PreTilt.map p τ`.
  have hres' : PreTilt.map p τ x = res x := by
    simpa using congrArg (fun w ↦ w.coeff 0) hsub
  rw [hres', ← Subtype.ext_iff, ← hlift]
  exact (thetaConstLift ι j h).injective_comp_teichmuller.eq_iff.symm

end Lift

end TauCeti.Perfectoid.Chart
