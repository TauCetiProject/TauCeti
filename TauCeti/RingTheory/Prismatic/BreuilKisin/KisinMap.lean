/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.BreuilKisin.Basic
public import TauCeti.RingTheory.WittVector.Action
public import TauCeti.RingTheory.WittVector.KisinMap.Eisenstein
import TauCeti.RingTheory.WittVector.KisinMap.Action

/-!
# The Kisin map on `𝔖[1/E]`

Let `k` be a perfect field of characteristic `p`, let `𝔖 = W(k)⟦u⟧` with its Frobenius `φ`, which
sends `u` to `u ^ p`, and let `E ∈ W(k)[u]` be an Eisenstein polynomial at `(p)`. Let `R` be a
perfect ring of characteristic `p`, complete for the `ϖ`-adic filtration of some `ϖ ∈ R`, let
`σ : k →+* R`, and let `i : R →+* C` be a ring homomorphism into a field with `i ϖ ≠ 0`. The
composite

`𝔖 → W(R) → W(C)`, `∑ aₙ uⁿ ↦ ∑ W(σ)(aₙ) [ϖ] ^ n`

sends `E` to a unit (`TauCeti.WittVector.isUnit_map_kisinMap`), so it extends to `𝔖[1/E]`. The
extension is compatible with the Frobenii, and it is fixed by every endomorphism of `W(C)` coming
from a compatible action on `R` and `C` that fixes `ϖ` and the image of `k`.

## Main definitions

* `TauCeti.BreuilKisin.awayKisinMap`: the map `𝔖[1/E] →+* W(C)`, `u ↦ [ϖ]`.

## Main results

* `TauCeti.BreuilKisin.awayKisinMap_comp_frobenius`: `awayKisinMap` is compatible with the
  Frobenii on `𝔖`.
* `TauCeti.BreuilKisin.smul_awayKisinMap`: it is fixed by compatible actions on `R` and `C`, that
  is, actions for which `i` is equivariant, which fix `ϖ` and the image of `k`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
-/

public section

noncomputable section

open Ideal
open scoped PowerSeries

namespace TauCeti.BreuilKisin

open TauCeti.WittVector (kisinMap isUnit_map_kisinMap smul_kisinMap)

variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p] [PerfectRing k p]
  {E : Polynomial (WittVector p k)}
  {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p] (σ : k →+* R) (ϖ : R)
  [IsAdicComplete (span {ϖ}) R] {C : Type*} [Field C] [CharP C p] (i : R →+* C)

variable {L : Type*} [CommRing L] [Algebra (WittVector p k)⟦X⟧ L]
  [IsLocalization.Away (E : (WittVector p k)⟦X⟧) L]
  (hE : E.IsEisensteinAt (span {(p : WittVector p k)})) (hϖ : i ϖ ≠ 0)

/-- The extension `𝔖[1/E] →+* W(C)` of the Kisin map `𝔖 → W(R) → W(C)`, `u ↦ [ϖ]`, for a
field `C` in which `ϖ` is nonzero. -/
def awayKisinMap : L →+* WittVector p C :=
  IsLocalization.Away.lift (E : (WittVector p k)⟦X⟧) (isUnit_map_kisinMap σ ϖ i hE hϖ)

@[simp]
theorem awayKisinMap_comp_algebraMap :
    (awayKisinMap (L := L) σ ϖ i hE hϖ).comp (algebraMap _ L) =
      (WittVector.map i).comp (kisinMap p σ ϖ) :=
  IsLocalization.Away.lift_comp _ _

@[simp]
theorem awayKisinMap_algebraMap (f : (WittVector p k)⟦X⟧) :
    awayKisinMap (L := L) σ ϖ i hE hϖ (algebraMap _ L f) =
      WittVector.map i (kisinMap p σ ϖ f) :=
  IsLocalization.Away.lift_eq _ _ f

/-- The map `𝔖[1/E] → W(C)` is compatible with the Frobenii on `𝔖`. -/
theorem awayKisinMap_comp_frobenius :
    ((awayKisinMap (L := L) σ ϖ i hE hϖ).comp (algebraMap _ L)).comp
        (DeltaRing.frobenius p (WittVector p k)⟦X⟧) =
      WittVector.frobenius.comp ((awayKisinMap (L := L) σ ϖ i hE hϖ).comp (algebraMap _ L)) := by
  rw [awayKisinMap_comp_algebraMap]
  refine RingHom.ext fun f ↦ ?_
  simp only [RingHom.comp_apply, RingHom.coe_coe, frobenius_powerSeries_wittVector,
    ← WittVector.map_frobenius, WittVector.frobenius_kisinMap]

variable {G : Type*} [Monoid G] [MulSemiringAction G R] [MulSemiringAction G C]

/-- Compatible actions on `R` and `C`, that is, actions for which `i` is equivariant, which fix `ϖ`
and the image of `k` in `R` fix the image of `𝔖[1/E]` in `W(C)`. -/
theorem smul_awayKisinMap (hi : ∀ (γ : G) (r : R), i (γ • r) = γ • i r)
    (hσ : ∀ (γ : G) (a : k), γ • σ a = σ a) (hγϖ : ∀ γ : G, γ • ϖ = ϖ) (γ : G) (s : L) :
    γ • awayKisinMap σ ϖ i hE hϖ s = awayKisinMap σ ϖ i hE hϖ s := by
  have h : (MulSemiringAction.toRingHom G (WittVector p C) γ).comp (awayKisinMap σ ϖ i hE hϖ) =
      awayKisinMap (L := L) σ ϖ i hE hϖ := by
    refine IsLocalization.ringHom_ext (Submonoid.powers (E : (WittVector p k)⟦X⟧)) ?_
    rw [RingHom.comp_assoc, awayKisinMap_comp_algebraMap]
    refine RingHom.ext fun f ↦ ?_
    rw [RingHom.comp_apply, RingHom.comp_apply, MulSemiringAction.toRingHom_apply,
      ← WittVector.map_smul_of_map_smul hi, smul_kisinMap σ ϖ (hσ γ) (hγϖ γ)]
  exact RingHom.congr_fun h s

end TauCeti.BreuilKisin
