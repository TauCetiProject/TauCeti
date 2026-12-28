/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeRham.Pullback
public import TauCeti.RingTheory.Kaehler.DeRham.LieDerivative.Basic

/-!
# Lie derivatives of differential forms of fixed degree

* `Derivation.deRhamLieDerivForms` restricts the Lie derivative to relative forms of degree `p`.
* `Derivation.pullback_deRhamLieDerivForms` gives compatibility with pullback along an algebra
  homomorphism intertwining the two derivations.
-/

public section

open TauCeti

namespace Derivation

variable {k R S : Type*} [CommRing k] [CommRing R] [CommRing S] [Algebra k S] [Algebra R S]

/-- The additive Lie derivative on relative `p`-forms along a derivation preserving the
relations defining relative differentials. -/
noncomputable def deRhamLieDerivForms (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (p : ℕ) :
    DeRham.Forms R S p →+ DeRham.Forms R S p :=
  ((δ.deRhamLieDeriv hδ).toAddMonoidHom.comp
    (⋀[S]^p Ω[S⁄R]).subtype.toAddMonoidHom).codRestrict (⋀[S]^p Ω[S⁄R]).toAddSubmonoid
      fun ω ↦ δ.deRhamLieDeriv_mem_exteriorPower hδ ω.property

/-- On the exterior algebra this is the usual Lie derivative. -/
@[simp]
theorem coe_deRhamLieDerivForms (δ : Derivation k S S)
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0) (p : ℕ)
    (ω : DeRham.Forms R S p) :
    (δ.deRhamLieDerivForms hδ p ω : ExteriorAlgebra S Ω[S⁄R]) = δ.deRhamLieDeriv hδ ω :=
  (rfl)

/-- Pullback commutes with the Lie derivatives of intertwined derivations. -/
theorem pullback_deRhamLieDerivForms {k' T : Type*} [CommRing k'] [CommRing T]
    [Algebra k' T] [Algebra R T] (f : S →ₐ[R] T) {δ : Derivation k S S} {ε : Derivation k' T T}
    (hδ : ∀ r : R, KaehlerDifferential.D R S (δ (algebraMap R S r)) = 0)
    (hε : ∀ r : R, KaehlerDifferential.D R T (ε (algebraMap R T r)) = 0)
    (hf : ∀ s, f (δ s) = ε (f s)) {p : ℕ} (ω : DeRham.Forms R S p) :
    DeRham.pullback f p (δ.deRhamLieDerivForms hδ p ω) =
      ε.deRhamLieDerivForms hε p (DeRham.pullback f p ω) := by
  apply Subtype.ext
  rw [DeRham.coe_pullback, coe_deRhamLieDerivForms, coe_deRhamLieDerivForms, DeRham.coe_pullback]
  exact map_deRhamLieDeriv f hδ hε hf ω.val

end Derivation
