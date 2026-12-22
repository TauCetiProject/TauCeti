/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.XiAdicCompletion
public import TauCeti.RingTheory.Perfectoid.ACris.Basic
public import TauCeti.RingTheory.Perfectoid.BDeRham.Valuation
import TauCeti.RingTheory.Perfectoid.BDeRham.Thickening

/-!
# The map `A_cris → B_dR⁺`

Let `R` be a `p`-adically complete ring and `ξ ∈ A_inf = W(R♭)` a generator of the kernel of
Fontaine's map `θ` such that `(p, ξ)` is a weakly regular pair, as for a distinguished generator.
This file constructs the canonical ring homomorphism
`TauCeti.Perfectoid.ACris.toBDeRhamPlus : A_cris →+* B_dR⁺`
from `A_cris`, the `p`-adic completion of the divided-power envelope of `ξ`, to Mathlib's
`BDeRhamPlus R p`, the `ker θ[1/p]`-adic completion of `A_inf[1/p]`. It is the specialization of
`TauCeti.periodPDEnvelopeCompletion.toAdicCompletion`: a divided-power series
`∑ aₙ ξ ^ n / n!` with `aₙ → 0` `p`-adically converges `ker θ`-adically in `B_dR⁺`.

## Main results

* `TauCeti.Perfectoid.ACris.toBDeRhamPlus_comp_algebraMap`: on `A_inf` the map is the canonical
  map `TauCeti.toBDeRhamPlus`.
* `TauCeti.Perfectoid.ACris.toBDeRhamPlus_algebraMap_periodPDEnvelope`: on the divided-power
  envelope the map is the canonical map `A_inf[1/p] → B_dR⁺`.
* `TauCeti.Perfectoid.ACris.fontaineThetaBDeRhamPlus_toBDeRhamPlus`: `θ_dR` restricts to
  `θ_cris` on `A_cris`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §2.3.
* O. Brinon and B. Conrad, *CMI Summer School notes on p-adic Hodge theory*, §9.1.
-/

public section

open Ideal RingTheory.Sequence WittVector

namespace TauCeti.Perfectoid.ACris

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [Fact ¬IsUnit (p : R)]
  [IsAdicComplete (span {(p : R)}) R] {ξ : _root_.WittVector p (PreTilt R p)}

private theorem algebraMap_mem_ker (hξ : fontaineTheta R p ξ = 0) :
    algebraMap _ (Localization.Away (p : _root_.WittVector p (PreTilt R p))) ξ ∈
      RingHom.ker (fontaineThetaInvertP R p) := by
  rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap, hξ, map_zero]

/-- **The map `A_cris → B_dR⁺`**, for an element `ξ` of `A_inf` killed by Fontaine's `θ` such
that `(p, ξ)` is a weakly regular pair. On `A_inf` it is the canonical map
`TauCeti.toBDeRhamPlus` (`TauCeti.Perfectoid.ACris.toBDeRhamPlus_comp_algebraMap`). -/
noncomputable def toBDeRhamPlus (hξ : fontaineTheta R p ξ = 0)
    (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
      [(p : _root_.WittVector p (PreTilt R p)), ξ]) :
    ACris p ξ →+* BDeRhamPlus R p :=
  periodPDEnvelopeCompletion.toAdicCompletion hreg (algebraMap_mem_ker hξ)

variable (hξ : fontaineTheta R p ξ = 0)
  (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
    [(p : _root_.WittVector p (PreTilt R p)), ξ])

/-- On the divided-power envelope of `ξ` (for instance on `ξ ^ n / n!`), the map
`A_cris → B_dR⁺` is the canonical map `A_inf[1/p] → B_dR⁺`, applied to the envelope element
viewed in `A_inf[1/p]`. -/
@[simp]
theorem toBDeRhamPlus_algebraMap_periodPDEnvelope
    (d : periodPDEnvelope p (_root_.WittVector p (PreTilt R p)) ξ) :
    toBDeRhamPlus hξ hreg (algebraMap _ (ACris p ξ) d) =
      algebraMap (Localization.Away (p : _root_.WittVector p (PreTilt R p))) (BDeRhamPlus R p)
        (d : Localization.Away (p : _root_.WittVector p (PreTilt R p))) :=
  -- Mathlib defines `BDeRhamPlus R p` (a type, not an abbreviation) as the `ker θ[1/p]`-adic
  -- completion of `A_inf[1/p]`, which is the target of `toAdicCompletion`; `toBDeRhamPlus` only
  -- reads its values in `BDeRhamPlus R p`, so a rewrite cannot see through it and we use `exact`.
  periodPDEnvelopeCompletion.toAdicCompletion_algebraMap hreg _ d

/-- On `A_inf`, the map `A_cris → B_dR⁺` is the canonical map `A_inf → B_dR⁺`. -/
theorem toBDeRhamPlus_comp_algebraMap :
    (toBDeRhamPlus hξ hreg).comp (algebraMap _ (ACris p ξ)) = TauCeti.toBDeRhamPlus R p := by
  refine RingHom.ext fun w ↦ ?_
  rw [RingHom.comp_apply, IsScalarTower.algebraMap_apply _ (periodPDEnvelope p _ ξ),
    toBDeRhamPlus_algebraMap_periodPDEnvelope, TauCeti.toBDeRhamPlus_apply,
    Subalgebra.coe_algebraMap]

@[simp]
theorem toBDeRhamPlus_algebraMap (w : _root_.WittVector p (PreTilt R p)) :
    toBDeRhamPlus hξ hreg (algebraMap _ (ACris p ξ) w) = TauCeti.toBDeRhamPlus R p w :=
  RingHom.congr_fun (toBDeRhamPlus_comp_algebraMap hξ hreg) w

/-- **`θ_dR` restricts to `θ_cris`.** For a generator `ξ` of the kernel of `θ`, Fontaine's map
`B_dR⁺ → R[1/p]` composed with `A_cris → B_dR⁺` is the augmentation `θ : A_cris → R`
followed by `R → R[1/p]`. -/
theorem fontaineThetaBDeRhamPlus_toBDeRhamPlus
    (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) (hp : IsRegular (p : R))
    (x : ACris p ξ) :
    fontaineThetaBDeRhamPlus R p (toBDeRhamPlus hξ hreg x) =
      algebraMap R _ (theta p hker hp x) := by
  have h := periodPDEnvelopeCompletion.quotientLift_evalOneₐ_toAdicCompletion hreg
    (algebraMap_mem_ker hξ) (fontaineTheta R p) hξ hp (fontaineThetaInvertP R p)
    (fontaineThetaInvertP_algebraMap R p) le_rfl x
  obtain ⟨y, hy⟩ := Ideal.Quotient.mk_surjective
    (AdicCompletion.evalOneₐ (RingHom.ker (fontaineThetaInvertP R p))
      (periodPDEnvelopeCompletion.toAdicCompletion hreg (algebraMap_mem_ker hξ) x))
  rw [← hy] at h
  -- `hy` is about `toAdicCompletion`, whose values `toBDeRhamPlus` reads in the type
  -- `BDeRhamPlus R p`, which Mathlib defines as the same adic completion.
  rw [fontaineThetaBDeRhamPlus_eq_of_evalOneₐ R p (toBDeRhamPlus hξ hreg x) y hy.symm,
    theta_eq_augmentPeriodPDEnvelopeCompletion p hker hp hξ]
  exact h

end TauCeti.Perfectoid.ACris
