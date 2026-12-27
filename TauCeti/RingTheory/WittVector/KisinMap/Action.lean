/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Action
public import TauCeti.RingTheory.WittVector.KisinMap

/-!
# Actions fixing the image of the Kisin map

Let `R` be a perfect ring of characteristic `p`, complete for the `ϖ`-adic filtration, and let
`σ : k →+* R` be a ring homomorphism. An element `γ` of a monoid acting on `R` by ring endomorphisms
acts on `W(R)` through the Witt coordinates. If `γ` fixes `ϖ` and the image of `σ`, then it fixes
the image of the Kisin map `W(k)⟦u⟧ → W(R)`, `u ↦ [ϖ]`. In the main case `R = O_C♭` and
`ϖ = π♭` is a compatible system of `p`-power roots of a uniformizer `π` of `K`, whose stabilizer in
the absolute Galois group of `K` is the group `G_∞` of `K(π^{1/p^∞})`.

## Main results

* `TauCeti.WittVector.smul_kisinMap`: `γ` fixes the image of the Kisin map.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
-/

public section

open Ideal
open scoped PowerSeries

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {k R G : Type*} [CommRing k] [CommRing R] [CharP R p]
  [PerfectRing R p] [Monoid G] [MulSemiringAction G R]

/-- If `γ` fixes `ϖ` and the image of `σ : k →+* R`, then it fixes the image of the Kisin map
`W(k)⟦u⟧ → W(R)`, `u ↦ [ϖ]`. -/
theorem smul_kisinMap (σ : k →+* R) (ϖ : R) [IsAdicComplete (span {ϖ}) R] {γ : G}
    (hσ : ∀ a, γ • σ a = σ a) (hϖ : γ • ϖ = ϖ) (f : (_root_.WittVector p k)⟦X⟧) :
    γ • kisinMap p σ ϖ f = kisinMap p σ ϖ f := by
  -- `γ` composed with the Kisin map agrees with it on the constants and on `u`
  have h : (MulSemiringAction.toRingHom G (_root_.WittVector p R) γ).comp (kisinMap p σ ϖ) =
      kisinMap p σ ϖ := by
    refine eq_kisinMap σ ϖ (RingHom.ext fun a ↦ ?_) ?_
    · simp only [RingHom.comp_apply, kisinMap_C, MulSemiringAction.toRingHom_apply]
      ext n
      rw [_root_.WittVector.coeff_smul, _root_.WittVector.map_coeff, hσ]
    · rw [RingHom.comp_apply, kisinMap_X, MulSemiringAction.toRingHom_apply,
        _root_.WittVector.smul_teichmuller, hϖ]
  exact RingHom.congr_fun h f

end TauCeti.WittVector
