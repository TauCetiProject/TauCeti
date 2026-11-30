/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Integral.Tilt
public import TauCeti.RingTheory.Perfectoid.IteratedFontaineTheta

/-!
# The Frobenius-shifted Fontaine map on integral perfectoid rings

Let `A` be a `p`-adically complete ring in which `p` is not a unit, with tilt `A♭ = PreTilt A p`.
The Frobenius-shifted Fontaine map `θ_1 = θ ∘ φ⁻¹ : W(A♭) → A` is
`TauCeti.WittVector.fontaineThetaPow A p 1`. When `A` is integral perfectoid, `θ_1` is surjective,
its kernel is principal, and an element of `ker θ_1` generates it exactly when it is distinguished.

## Main results

* `TauCeti.WittVector.frobenius_mem_ker_fontaineThetaPow_one_iff`:
  `φ x ∈ ker θ_1 ↔ x ∈ ker θ`.
* `TauCeti.WittVector.ker_fontaineThetaPow_one_eq_span_frobenius_iff`:
  `ker θ_1 = (φ(ξ)) ↔ ker θ = (ξ)`.
* `TauCeti.Perfectoid.IsIntegralPerfectoid.surjective_fontaineThetaPow_one`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.ker_fontaineThetaPow_one_eq_span_iff_isDistinguished`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.exists_isDistinguished_ker_fontaineThetaPow_one_eq_span`,
  `TauCeti.Perfectoid.IsIntegralPerfectoid.isPrincipal_ker_fontaineThetaPow_one`:
  for an integral perfectoid ring, `θ_1` is surjective, `ker θ_1` is principal, and its generators
  are its distinguished elements.

## References

* B. Bhatt, M. Morrow, P. Scholze, *Integral `p`-adic Hodge theory*, §3.1, Lemmas 3.2–3.4 and
  the discussion following Lemma 3.2.
-/

public section

open Ideal _root_.WittVector

namespace TauCeti.WittVector

variable {A : Type*} [CommRing A] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (span {(p : A)}) A]

local notation "A♭" => PreTilt A p
local notation "𝕎" => _root_.WittVector p

/-- `φ x` lies in `ker θ_1` exactly when `x` lies in `ker θ`. -/
theorem frobenius_mem_ker_fontaineThetaPow_one_iff {x : 𝕎 A♭} :
    frobenius x ∈ RingHom.ker (fontaineThetaPow A p 1) ↔ x ∈ RingHom.ker (fontaineTheta A p) := by
  rw [RingHom.mem_ker, RingHom.mem_ker, fontaineThetaPow_succ_frobenius, fontaineThetaPow_zero]

/-- `ker θ_1 = (φ(ξ))` exactly when `ker θ = (ξ)`. -/
theorem ker_fontaineThetaPow_one_eq_span_frobenius_iff {ξ : 𝕎 A♭} :
    RingHom.ker (fontaineThetaPow A p 1) = span {frobenius ξ} ↔
      RingHom.ker (fontaineTheta A p) = span {ξ} := by
  refine ⟨fun h ↦ ?_, fun h ↦ by
    simpa [WittVector.frobeniusEquiv_apply] using ker_fontaineThetaPow_eq_span_frobenius_pow h 1⟩
  have hb := frobenius_bijective p A♭
  rw [ker_fontaineThetaPow, pow_one, WittVector.frobeniusEquiv_toRingHom, ← Set.image_singleton,
    ← map_span] at h
  rw [← comap_map_of_bijective _ hb (I := RingHom.ker (fontaineTheta A p)), h,
    comap_map_of_bijective _ hb]

end TauCeti.WittVector

namespace TauCeti.Perfectoid.IsIntegralPerfectoid

open TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [IsIntegralPerfectoid p A]
  [Fact ¬IsUnit (p : A)]

/-- The Frobenius-shifted Fontaine map `θ_1 : W(A♭) → A` of an integral perfectoid ring is
surjective. -/
theorem surjective_fontaineThetaPow_one : Function.Surjective (fontaineThetaPow A p 1) :=
  (surjective_fontaineThetaPow_iff 1).mpr surjective_fontaineTheta

/-- **Generators of `ker θ_1` are the distinguished elements of `ker θ_1`.** For an integral
perfectoid ring, an element of the kernel of `θ_1 = θ ∘ φ⁻¹` generates it if and only if its first
Witt coordinate is a unit; this is the Frobenius twist of
`ker_fontaineTheta_eq_span_iff_isDistinguished`. -/
theorem ker_fontaineThetaPow_one_eq_span_iff_isDistinguished {ξ : WittVector p (PreTilt A p)}
    (hξ : ξ ∈ RingHom.ker (fontaineThetaPow A p 1)) :
    RingHom.ker (fontaineThetaPow A p 1) = span {ξ} ↔ ξ.IsDistinguished := by
  obtain ⟨η, rfl⟩ := (frobenius_bijective p (PreTilt A p)).2 ξ
  rw [frobenius_mem_ker_fontaineThetaPow_one_iff] at hξ
  rw [ker_fontaineThetaPow_one_eq_span_frobenius_iff, isDistinguished_frobenius_iff,
    ker_fontaineTheta_eq_span_iff_isDistinguished hξ]

/-- `ker θ_1` has a distinguished generator, namely `φ(ξ)` for a distinguished generator `ξ` of
`ker θ`. -/
theorem exists_isDistinguished_ker_fontaineThetaPow_one_eq_span :
    ∃ g : WittVector p (PreTilt A p),
      g.IsDistinguished ∧ RingHom.ker (fontaineThetaPow A p 1) = span {g} := by
  obtain ⟨g, hg, hker⟩ := exists_isDistinguished_ker_fontaineTheta_eq_span (p := p) (A := A)
  exact ⟨frobenius g, isDistinguished_frobenius_iff.mpr hg,
    ker_fontaineThetaPow_one_eq_span_frobenius_iff.mpr hker⟩

/-- The kernel of the Frobenius-shifted Fontaine map of an integral perfectoid ring is principal. -/
theorem isPrincipal_ker_fontaineThetaPow_one :
    (RingHom.ker (fontaineThetaPow A p 1)).IsPrincipal :=
  have ⟨g, _, hg⟩ := exists_isDistinguished_ker_fontaineThetaPow_one_eq_span (p := p) (A := A)
  ⟨⟨g, hg⟩⟩

end TauCeti.Perfectoid.IsIntegralPerfectoid
