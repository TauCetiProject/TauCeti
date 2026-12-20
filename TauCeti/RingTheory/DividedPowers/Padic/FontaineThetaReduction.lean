/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Perfectoid.FontaineTheta
public import TauCeti.RingTheory.DividedPowers.FactorialDvdPowIdeal

/-!
# Maps through Fontaine's `θ` into quotients by `factorialDvdPowIdeal`

Write `𝔡(D)` for `TauCeti.factorialDvdPowIdeal D`, the ideal of elements `x` with `n! ∣ x ^ n`
for every `n`. Let `A` be a `p`-adically complete ring with `¬IsUnit (p : A)` whose Fontaine map
`θ : W(A♭) →+* A` is surjective with kernel inside a principal ideal `(ξ)`. Let `D` be a ring and
`f : W(A♭) →+* D` a ring homomorphism with `p ∣ f ξ`. As `W(A♭)` is `p`-adically complete, `p`
lies in `𝔡(W(A♭))`, hence its image lies in `𝔡(D)`. So the composite `W(A♭) → D → D ⧸ 𝔡(D)`
kills `ker θ`, and it factors uniquely through `θ`. This gives the ring homomorphism
`A →+* D ⧸ 𝔡(D)` sending `θ a` to the class of `f a`, and in particular the untilt `t♯` to the
class of `f [t]`.

Crystalline comparisons use two cases: `D = A_max` with a Frobenius-twisted structure map, and the
completed base change `D` of `A_max` along `W(A♭) →+* W(S♭)` for a `p`-adic test `S`.

## Main definitions and results

* `TauCeti.WittVector.toQuotFactorialDvdPowIdealOfFontaineTheta`: the map `A →+* D ⧸ 𝔡(D)`.
* `TauCeti.WittVector.toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta`: it sends `θ a` to
  the class of `f a`.
* `TauCeti.WittVector.toQuotFactorialDvdPowIdealOfFontaineTheta_unique`: it is the only ring
  homomorphism with this property.
* `TauCeti.WittVector.toQuotFactorialDvdPowIdealOfFontaineTheta_untilt`: it sends `t♯` to the
  class of `f [t]`.

## Provenance

Adapted and generalized from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/PadicComparison/Crystalline/ComparisonMap.lean` (`New.Variety.integersToPdQuotient`,
`New.Variety.integersToPdQuotient_untilt`).
-/

public section

open _root_.WittVector

namespace TauCeti.WittVector

variable (p : ℕ) [Fact p.Prime] {A D : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] [CommRing D]
  (f : WittVector p (PreTilt A p) →+* D) {ξ : WittVector p (PreTilt A p)}
  (hθ : Function.Surjective (fontaineTheta A p))
  (hker : RingHom.ker (fontaineTheta A p) ≤ Ideal.span {ξ}) (hf : (p : D) ∣ f ξ)

/-- The ring homomorphism `A →+* D ⧸ factorialDvdPowIdeal D` sending `θ a` to the class of `f a`,
for `f : W(A♭) →+* D` with `p ∣ f ξ` and `ker θ ≤ (ξ)`. -/
noncomputable def toQuotFactorialDvdPowIdealOfFontaineTheta :
    A →+* D ⧸ factorialDvdPowIdeal D :=
  RingHom.liftOfSurjective (fontaineTheta A p) hθ
    ⟨(Ideal.Quotient.mk (factorialDvdPowIdeal D)).comp f, by
      intro a ha
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton.mp (hker ha)
      -- `p ∈ 𝔡(W(A♭))` because `W(A♭)` is `p`-adically complete, so `p ∈ 𝔡(D)`.
      have hp : (p : D) ∈ factorialDvdPowIdeal D := by
        simpa only [map_natCast] using map_mem_factorialDvdPowIdeal f <|
          natCast_mem_factorialDvdPowIdeal <| IsAdicComplete.le_jacobson _
            (Ideal.mem_span_singleton_self (p : WittVector p (PreTilt A p)))
      rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_of_dvd _ (map_mul f _ _ ▸ dvd_mul_of_dvd_left hf _) hp⟩

/-- `toQuotFactorialDvdPowIdealOfFontaineTheta` sends `θ a` to the class of `f a`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta (a : WittVector p (PreTilt A p)) :
    toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hker hf (fontaineTheta A p a) =
      Ideal.Quotient.mk (factorialDvdPowIdeal D) (f a) :=
  RingHom.liftOfSurjective_comp_apply (fontaineTheta A p) hθ _ a

/-- A ring homomorphism `A →+* D ⧸ factorialDvdPowIdeal D` sending `θ a` to the class of `f a`
for every `a` is `toQuotFactorialDvdPowIdealOfFontaineTheta`. -/
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_unique (g : A →+* D ⧸ factorialDvdPowIdeal D)
    (hg : ∀ a, g (fontaineTheta A p a) = Ideal.Quotient.mk (factorialDvdPowIdeal D) (f a)) :
    g = toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hker hf := by
  ext x
  obtain ⟨a, rfl⟩ := hθ x
  rw [hg, toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta]

/-- `toQuotFactorialDvdPowIdealOfFontaineTheta` sends the untilt `t♯` to the class of `f [t]`. -/
@[simp]
theorem toQuotFactorialDvdPowIdealOfFontaineTheta_untilt (t : PreTilt A p) :
    toQuotFactorialDvdPowIdealOfFontaineTheta p f hθ hker hf t.untilt =
      Ideal.Quotient.mk (factorialDvdPowIdeal D) (f (teichmuller p t)) := by
  rw [← fontaineTheta_teichmuller, toQuotFactorialDvdPowIdealOfFontaineTheta_fontaineTheta]

end TauCeti.WittVector
