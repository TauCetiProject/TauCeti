/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.Cyclotomic.Logarithm.Equivariance
public import TauCeti.RingTheory.Perfectoid.Cyclotomic.TateModule

/-!
# The crystalline logarithm on the Tate module

Let `O` be a `p`-adically complete ring in which `p` is not a unit, `ξ` a generator of the kernel
of Fontaine's map `θ : W(O♭) → O`, and `Dhat` the completed divided-power envelope of `(ξ)`. The
Tate module `ℤ_p(1) = TauCeti.TateModule p (Additive Oˣ)` is identified with the tilt units
untilting to one (`TauCeti.PreTilt.tateModuleEquiv`). This file defines the logarithm
`TauCeti.Perfectoid.tateLogarithm p hξ : ℤ_p(1) →ₗ[ℤ_[p]] Dhat` on the whole Tate module, sending
`x` to `log [x]` (`TauCeti.Perfectoid.logTeichmuller`) for the corresponding tilt element `x`. No
basis of `ℤ_p(1)` is chosen. If `ξ = xi p ε` for a tilt element `ε` untilting to one, the image
of `ε` is the cyclotomic period `log[ε]` (`TauCeti.Perfectoid.tateLogarithm_ofTateSubgroup`),
and the image of `c • ε` is `c · log[ε]` (`TauCeti.Perfectoid.tateLogarithm_smul_ofTateSubgroup`).

## Main definitions and results

* `TauCeti.Perfectoid.tateLogarithm`: the `ℤ_p`-linear logarithm `ℤ_p(1) → Dhat`.
* `TauCeti.Perfectoid.tateLogarithm_tateModuleEquiv`: its value at the image of a tilt unit `x`
  untilting to one is `logTeichmuller p hξ x`.
* `TauCeti.Perfectoid.tateLogarithm_ofTateSubgroup`: its value at `ε` is `cyclotomicLogarithm p ε`.
* `TauCeti.Perfectoid.tateLogarithm_smul_ofTateSubgroup`: its value at `c • ε` is `c · log[ε]`.

## References

* J.-M. Fontaine, *Le corps des périodes p-adiques*, Astérisque 223 (1994), §§2.3.3–2.3.4.
* O. Brinon and B. Conrad, *CMI summer school notes on p-adic Hodge theory*, §9.1.
-/

public noncomputable section

open Ideal _root_.WittVector

namespace TauCeti.Perfectoid

open TauCeti.PreTilt

variable (p : ℕ) [Fact p.Prime] {O : Type*} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (span {(p : O)}) O] [Algebra ℤ_[p] (_root_.WittVector p (PreTilt O p))]
  {ξ : _root_.WittVector p (PreTilt O p)}

local notation "Dhat" => periodPDEnvelopeCompletion p (_root_.WittVector p (PreTilt O p)) ξ

/-- **The crystalline logarithm on the Tate module.** The `ℤ_p`-linear map
`ℤ_p(1) → Dhat` sending an element of the Tate module of `O` to the logarithm of the Teichmüller
lift of the corresponding tilt element untilting to one. -/
def tateLogarithm (hξ : RingHom.ker (fontaineTheta O p) = span {ξ}) :
    TateModule p (Additive Oˣ) →ₗ[ℤ_[p]] Dhat where
  toFun x := logTeichmuller p hξ ((tateModuleEquiv O p).symm x).toMul.val.val
    (mem_tateSubgroup.mp ((tateModuleEquiv O p).symm x).toMul.property)
  map_add' x y := by
    simp only [map_add, toMul_add, Subgroup.coe_mul, Units.val_mul]
    exact logTeichmuller_mul p hξ _ _ _ _
  map_smul' c x := by
    rw [RingHom.id_apply, Algebra.smul_def]
    -- the levels of `c • x` are those of `x` raised to the residues of `c`
    exact logTeichmuller_eq_mul p hξ _ _ _ _ c (eq_smul_iff_untilt_iterate.mp rfl)

variable (hξ : RingHom.ker (fontaineTheta O p) = span {ξ})

/-- The logarithm of the element of the Tate module given by a tilt unit `x` untilting to one is
the logarithm of the Teichmüller lift of `x`. -/
@[simp]
theorem tateLogarithm_tateModuleEquiv (x : Additive (tateSubgroup O p)) :
    tateLogarithm p hξ (tateModuleEquiv O p x) =
      logTeichmuller p hξ x.toMul.val.val (mem_tateSubgroup.mp x.toMul.property) := by
  simp only [tateLogarithm, LinearMap.coe_mk, AddHom.coe_mk, AddEquiv.symm_apply_apply]

/-- The logarithm of the element of the Tate module given by a tilt element `ε` untilting to one
is the cyclotomic period `log[ε]`, computed in the completed envelope of `xi p ε`. -/
theorem tateLogarithm_ofTateSubgroup {ε : PreTilt O p} (hε : ε.untilt = 1)
    (hker : RingHom.ker (fontaineTheta O p) = span {xi p ε}) :
    tateLogarithm p hker (tateModuleEquiv O p (.ofMul (ε.toTateSubgroup hε))) =
      cyclotomicLogarithm p ε := by
  rw [tateLogarithm_tateModuleEquiv, ← logTeichmuller_eq_cyclotomicLogarithm p hε hker]
  simp only [toMul_ofMul, _root_.PreTilt.coe_toTateSubgroup]

/-- The logarithm of `c • ε` in the Tate module is `c · log[ε]`. -/
theorem tateLogarithm_smul_ofTateSubgroup {ε : PreTilt O p} (hε : ε.untilt = 1)
    (hker : RingHom.ker (fontaineTheta O p) = span {xi p ε}) (c : ℤ_[p]) :
    tateLogarithm p hker (c • tateModuleEquiv O p (.ofMul (ε.toTateSubgroup hε))) =
      algebraMap ℤ_[p] (periodPDEnvelopeCompletion p _ (xi p ε)) c * cyclotomicLogarithm p ε := by
  rw [map_smul, tateLogarithm_ofTateSubgroup, Algebra.smul_def]

end TauCeti.Perfectoid
