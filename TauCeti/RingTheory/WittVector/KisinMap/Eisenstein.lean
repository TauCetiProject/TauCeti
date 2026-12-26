/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
public import TauCeti.RingTheory.WittVector.KisinMap

/-!
# The Kisin map on Eisenstein polynomials

Let `E ∈ W(k)[u]` be a polynomial whose coefficients below its degree `e` are divisible by `p`, for
instance an Eisenstein polynomial at `(p)`. Modulo `p` it is `c u ^ e`, for `c` the reduction of its
leading coefficient. So the Kisin map `u ↦ [ϖ]`, followed by `W(i)` for a ring homomorphism
`i : R →+* C`, sends `E` to a Witt vector over `C` with constant coefficient `c ϖ ^ e`. If `E` is
Eisenstein and `C` is a field in which `ϖ` is nonzero, this Witt vector is a unit. The main case is
`R = O_C♭` with fraction field `C♭`, and `E` the Eisenstein polynomial of a uniformizer.

## Main results

* `TauCeti.WittVector.coeff_zero_map_kisinMap`: the constant coefficient of the image of `E`.
* `TauCeti.WittVector.isUnit_map_kisinMap`: an Eisenstein polynomial becomes a unit in `W(C)`.

## References

* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.
-/

public section

open Ideal
open scoped PowerSeries

namespace TauCeti.WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R] [CharP R p] [PerfectRing R p]

/-- The constant coefficient of the image under `u ↦ [ϖ]` of a polynomial `E` whose coefficients
below its degree `e` are divisible by `p` is `c ϖ ^ e`, where `c ∈ k` is the reduction of the
leading coefficient of `E`. -/
theorem coeff_zero_map_kisinMap {k C : Type*} [CommRing k] [CharP k p] [CommRing C]
    {E : Polynomial (_root_.WittVector p k)} (σ : k →+* R) (ϖ : R)
    [IsAdicComplete (span {ϖ}) R] (i : R →+* C)
    (hE : E.IsWeaklyEisensteinAt (span {(p : _root_.WittVector p k)})) :
    (_root_.WittVector.map i (kisinMap p σ ϖ E)).coeff 0 =
      i (σ (E.leadingCoeff.coeff 0)) * i ϖ ^ E.natDegree := by
  have hred : E.map (_root_.WittVector.constantCoeff : _root_.WittVector p k →+* k) =
      Polynomial.C (E.leadingCoeff.coeff 0) * Polynomial.X ^ E.natDegree := by
    ext n
    rw [Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow]
    split_ifs with hn
    · rw [hn, Polynomial.coeff_natDegree, _root_.WittVector.constantCoeff_apply]
    · rcases lt_or_gt_of_ne hn with hn | hn
      · obtain ⟨a, ha⟩ := mem_span_singleton.mp (hE.mem hn)
        rw [ha, map_mul, map_natCast, CharP.cast_eq_zero, zero_mul]
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hn, map_zero]
  have hcomp : (_root_.WittVector.constantCoeff : _root_.WittVector p R →+* R).comp
      (_root_.WittVector.map σ) = σ.comp _root_.WittVector.constantCoeff :=
    RingHom.ext fun a ↦ _root_.WittVector.map_coeff σ a 0
  rw [_root_.WittVector.map_coeff, ← _root_.WittVector.constantCoeff_apply, kisinMap_coe,
    Polynomial.hom_eval₂, hcomp, ← Polynomial.eval₂_map, hred]
  simp

/-- The Kisin map sends an Eisenstein polynomial to a unit of `W(C)`, for a field `C` in which
`ϖ` is nonzero. -/
theorem isUnit_map_kisinMap {k C : Type*} [Field k] [CharP k p] [PerfectRing k p] [Field C]
    [CharP C p] {E : Polynomial (_root_.WittVector p k)} (σ : k →+* R) (ϖ : R)
    [IsAdicComplete (span {ϖ}) R] (i : R →+* C)
    (hE : E.IsEisensteinAt (span {(p : _root_.WittVector p k)})) (hϖ : i ϖ ≠ 0) :
    IsUnit (((_root_.WittVector.map i).comp (kisinMap p σ ϖ))
      (E : (_root_.WittVector p k)⟦X⟧)) := by
  refine _root_.WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
  rw [RingHom.comp_apply, coeff_zero_map_kisinMap σ ϖ i hE.isWeaklyEisensteinAt]
  refine mul_ne_zero ((map_ne_zero (i.comp σ)).2 fun h ↦ hE.leading ?_) (pow_ne_zero _ hϖ)
  rwa [← _root_.WittVector.ker_constantCoeff, RingHom.mem_ker]

end TauCeti.WittVector
