/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal
public import TauCeti.RingTheory.Perfectoid.PreTilt.Map

/-!
# Maps through Fontaine's `θ` into quotients by `factorialDvdPowIdeal`

Write `𝔡(D)` for `TauCeti.factorialDvdPowIdeal D`, the ideal of elements `x` with `n! ∣ x ^ n`
for every `n`. Let `A` be a `p`-adically complete ring with `¬IsUnit (p : A)` whose Fontaine map
`θ : W(A♭) →+* A` is surjective. Let `D` be a ring and `f : W(A♭) →+* D` a ring homomorphism
sending `ker θ` into `𝔡(D)`. Then the composite `W(A♭) → D → D ⧸ 𝔡(D)` kills `ker θ`, and it
factors uniquely through `θ`. This gives the ring homomorphism `A →+* D ⧸ 𝔡(D)` sending `θ a` to
the class of `f a`, and in particular the untilt `t♯` to the class of `f [t]`.

The hypothesis on `f` holds when `ker θ` lies in a principal ideal `(ξ)` with `p ∣ f ξ`: as
`W(A♭)` is `p`-adically complete, `p` lies in `𝔡(W(A♭))`, hence its image lies in `𝔡(D)`.

For example, `D` can be the period ring `A_max` with its structure map from `W(A♭)`, composed with a
power of the Frobenius of `W(A♭)`. Such composites are the subject of
`FontaineThetaReduction/Frobenius.lean`.

## Main definitions and results

* `TauCeti.ker_fontaineTheta_le_comap_factorialDvdPowIdeal`: `f` sends `ker θ` into `𝔡(D)` if
  `ker θ ≤ (ξ)` and `p ∣ f ξ`.
* `TauCeti.toQuotFactorialDvdPowIdealOfFontaineTheta`: the map `A →+* D ⧸ 𝔡(D)`.
* `TauCeti.toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta`: it sends `θ a` to
  the class of `f a`.
* `TauCeti.toQuotFactorialDvdPowIdealOfFontaineTheta_unique`: it is the only ring
  homomorphism with this property.
* `TauCeti.toQuotFactorialDvdPowIdealOfFontaineTheta_untilt`: it sends `t♯` to the
  class of `f [t]`.
* `TauCeti.toQuotFactorialDvdPowIdealOfFontaineTheta_natural`: it commutes with maps of source
  and target rings when their induced square of Witt-vector maps commutes.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.integersToPdQuotient`,
`New.Variety.integersToPdQuotient_untilt`).
-/

public section

open WittVector

namespace TauCeti

variable (p : ℕ) [Fact p.Prime] {A D : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] [CommRing D]
  (f : WittVector p (PreTilt A p) →+* D)

variable {p} in
/-- If `ker θ ≤ (ξ)` and `p ∣ f ξ`, then `f : W(A♭) →+* D` sends `ker θ` into
`factorialDvdPowIdeal D`. No completeness of `D` is needed, since `W(A♭)` is `p`-adically
complete. -/
theorem ker_fontaineTheta_le_comap_factorialDvdPowIdeal {ξ : WittVector p (PreTilt A p)}
    (hker : RingHom.ker (fontaineTheta A p) ≤ Ideal.span {ξ}) (hf : (p : D) ∣ f ξ) :
    RingHom.ker (fontaineTheta A p) ≤ (factorialDvdPowIdeal D).comap f := by
  -- `p ∈ 𝔡(W(A♭))` because `W(A♭)` is `p`-adically complete, so `p ∈ 𝔡(D)`.
  have hp : (p : D) ∈ factorialDvdPowIdeal D := by
    simpa only [map_natCast] using map_mem_factorialDvdPowIdeal f <|
      span_natCast_le_factorialDvdPowIdeal (WittVector p (PreTilt A p)) p
        (Ideal.mem_span_singleton_self _)
  exact hker.trans <| (Ideal.span_singleton_le_iff_mem _).mpr <|
    Ideal.mem_comap.mpr <| Ideal.mem_of_dvd _ hf hp

variable (hθ : Function.Surjective (fontaineTheta A p))
  (hf : RingHom.ker (fontaineTheta A p) ≤ (factorialDvdPowIdeal D).comap f)

/-- The ring homomorphism `A →+* D ⧸ factorialDvdPowIdeal D` sending `θ a` to the class of `f a`,
for `f : W(A♭) →+* D` sending `ker θ` into `factorialDvdPowIdeal D`. -/
noncomputable def toQuotFactorialDvdPowIdealOfFontaineTheta :
    A →+* D ⧸ factorialDvdPowIdeal D :=
  RingHom.liftOfSurjective (fontaineTheta A p) hθ
    ⟨(Ideal.Quotient.mk (factorialDvdPowIdeal D)).comp f, fun _ ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (hf ha)⟩

/-- `toQuotFactorialDvdPowIdealOfFontaineTheta` sends `θ a` to the class of `f a`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta (a : WittVector p (PreTilt A p)) :
    toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hf (fontaineTheta A p a) =
      Ideal.Quotient.mk (factorialDvdPowIdeal D) (f a) :=
  RingHom.liftOfSurjective_comp_apply (fontaineTheta A p) hθ _ a

/-- A ring homomorphism `A →+* D ⧸ factorialDvdPowIdeal D` sending `θ a` to the class of `f a`
for every `a` is `toQuotFactorialDvdPowIdealOfFontaineTheta`. -/
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_unique (g : A →+* D ⧸ factorialDvdPowIdeal D)
    (hg : ∀ a, g (fontaineTheta A p a) = Ideal.Quotient.mk (factorialDvdPowIdeal D) (f a)) :
    g = toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hf :=
  RingHom.eq_liftOfSurjective (fontaineTheta A p) hθ _ _ g (RingHom.ext hg)

/-- `toQuotFactorialDvdPowIdealOfFontaineTheta` sends the untilt `t♯` to the class of `f [t]`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_untilt (t : PreTilt A p) :
    toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hf t.untilt =
      Ideal.Quotient.mk (factorialDvdPowIdeal D) (f (teichmuller p t)) := by
  rw [← fontaineTheta_teichmuller, toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta]

/-- The maps descending through Fontaine's `θ` commute with a square of Witt-vector maps and
the induced map of factorial-divisibility quotients. -/
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_natural {B E : Type*}
    [CommRing B] [Fact ¬IsUnit (p : B)] [IsAdicComplete (Ideal.span {(p : B)}) B] [CommRing E]
    (g : A →+* B) (h : D →+* E) (f' : WittVector p (PreTilt B p) →+* E)
    (hθ' : Function.Surjective (fontaineTheta B p))
    (hf' : RingHom.ker (fontaineTheta B p) ≤ (factorialDvdPowIdeal E).comap f')
    (hcomm : h.comp f = f'.comp (WittVector.map (PreTilt.map p g))) :
    (Ideal.quotientMap _ h (factorialDvdPowIdeal_le_comap h)).comp
        (toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hf) =
      (toQuotFactorialDvdPowIdealOfFontaineTheta p f' hθ' hf').comp g := by
  apply (RingHom.cancel_right (f := fontaineTheta A p) hθ).mp
  refine RingHom.ext fun w ↦ ?_
  simp only [RingHom.comp_apply, ← theta_natural g w,
    toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta, Ideal.quotientMap_mk]
  exact congrArg (Ideal.Quotient.mk _) (DFunLike.congr_fun hcomm w)

end TauCeti
