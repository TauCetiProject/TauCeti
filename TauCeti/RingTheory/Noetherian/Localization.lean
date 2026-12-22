/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Noetherian.Basic

/-!
# Noetherianity on a principal open cover

The local finite generation criterion for ideals lets one test Noetherianity on an arbitrary
principal open cover, for example when gluing the conditions defining excellence.
-/

public section

namespace TauCeti

/-- A commutative semiring is Noetherian if its localizations at a family of
elements generating the unit ideal are Noetherian. -/
theorem isNoetherianRing_of_span_eq_top {R : Type*} [CommSemiring R] {s : Set R}
    (hs : Ideal.span s = ⊤)
    (h : ∀ f ∈ s, IsNoetherianRing (Localization.Away f)) : IsNoetherianRing R :=
  ⟨fun _ ↦ Ideal.fg_of_localizationSpan s hs fun f ↦ (h f f.property).noetherian _⟩

end TauCeti
