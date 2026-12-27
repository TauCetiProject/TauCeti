/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Series
public import TauCeti.RingTheory.Perfectoid.ACris.BDeRhamPlus
public import TauCeti.RingTheory.Perfectoid.BDeRham.Series
import TauCeti.RingTheory.AdicCompletion.Denominators

/-!
# Factorization of the crystalline comparison through integral series

We identify the composite `A_cris → A_inf⟦X⟧ / (ξ - pX) → B_dR⁺` with the crystalline
comparison. Density of the algebraic envelope alone does not suffice since `p` is a unit in
the target. At de Rham level `n`, multiplying the difference by `n!` puts it in the image
of the series quotient modulo `Xⁿ`, where `p`-adic separation applies.

This completes the series comparison in Fontaine–Ouyang, *Theory of p-adic Galois
representations*, Lemma 6.12, pp. 119–121.
-/

public section

open Ideal PowerSeries WittVector RingTheory.Sequence Nat

namespace TauCeti.Perfectoid.ACris

variable {R : Type*} [CommRing R] {p : ℕ} [Fact p.Prime] [Fact ¬IsUnit (p : R)]
  {ξ : _root_.WittVector p (PreTilt R p)}
  (hreg : IsWeaklyRegular (_root_.WittVector p (PreTilt R p))
    [(p : _root_.WittVector p (PreTilt R p)), ξ])

local notation "W" => _root_.WittVector p (PreTilt R p)
local notation "S" => LinearQuotient (p : W) ξ
local notation "T" => Ideal.Quotient.mk (span {C ξ - C (p : W) * X}) X
local notation "D" => periodPDEnvelope p W ξ

variable [IsAdicComplete (span {(p : R)}) R]

open periodPDEnvelopeCompletion

/-- The crystalline comparison factors through the integral series ring in `ξ / p`. -/
theorem toBDeRhamPlus_eq_comp_toLinearQuotient
    (hker : RingHom.ker (fontaineTheta R p) = span {ξ}) :
    toBDeRhamPlus (RingHom.mem_ker.mp (hker.symm ▸ mem_span_singleton_self ξ)) hreg =
      (LinearQuotient.toBDeRhamPlus hker hreg).comp (toLinearQuotient hreg) := by
  have hξ : fontaineTheta R p ξ = 0 := RingHom.mem_ker.mp (hker.symm ▸ mem_span_singleton_self ξ)
  let f := toBDeRhamPlus hξ hreg
  let u := LinearQuotient.toBDeRhamPlus hker hreg
  let g := u.comp (toLinearQuotient hreg)
  let J := RingHom.ker (fontaineThetaInvertP R p)
  have hu (n : ℕ) : IsUnit (n ! : BDeRhamPlus R p) := by
    simpa only [map_natCast] using (PadicInt.isUnit_factorial_localizationAway p W n).map
      (algebraMap (Localization.Away (p : W)) (BDeRhamPlus R p))
  -- Agreement on the uncompleted envelope follows by cancelling factorials.
  have he : f.comp (algebraMap D (ACris p ξ)) = g.comp (algebraMap D (ACris p ξ)) := by
    refine periodPDEnvelope.ringHom_ext p W ξ (fun n ↦ (hu n).isRegular.left.isSMulRegular)
      fun a ↦ ?_
    simp only [RingHom.comp_apply, ← IsScalarTower.algebraMap_apply W D (ACris p ξ),
      f, g, u, toBDeRhamPlus_algebraMap, toLinearQuotient_algebraMap,
      LinearQuotient.toBDeRhamPlus_algebraMap]
  refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ (I := J) fun n ↦ ?_
  let e : BDeRhamPlus R p →+* Localization.Away (p : W) ⧸ J ^ n :=
    (AdicCompletion.evalₐ J n).toRingHom
  -- The integral image at this level is the p-adically separated quotient by Tⁿ.
  have hker' : RingHom.ker (e.comp u) = span {T ^ n} := by
    ext b
    rw [RingHom.mem_ker, mem_span_singleton]
    exact LinearQuotient.evalₐ_toBDeRhamPlus_eq_zero_iff hker hreg n b
  have : IsHausdorff (span {(p : S ⧸ RingHom.ker (e.comp u))}) (S ⧸ RingHom.ker (e.comp u)) := by
    rw [hker']
    have ht := isAdicComplete_quotient_mk_X_pow (f := C ξ - C (p : W) * X) (by simp) hreg n
    dsimp only at ht
    rw [map_natCast (algebraMap W S), map_natCast (Ideal.Quotient.mk _)] at ht
    exact ht.toIsHausdorff
  refine RingHom.congr_fun (AdicCompletion.ringHom_ext_of_bounded_difference p (e.comp u)
    (f := e.comp f) (g := e.comp g) (fun d ↦ congrArg e (RingHom.congr_fun he d))
    ((hu n).map e).isRegular.left (fun y ↦ ?_)) x
  -- Clear the denominator of the crystalline image. The series image is already integral.
  have hJ : algebraMap W (Localization.Away (p : W)) ξ ∈ J := by
    rw [RingHom.mem_ker, fontaineThetaInvertP_algebraMap, hξ, map_zero]
  obtain ⟨a, ha⟩ := exists_factorial_mul_evalₐ_toAdicCompletion hreg hJ n y
  refine ⟨algebraMap W S a - (n ! : S) * toLinearQuotient hreg y, ?_⟩
  dsimp only [RingHom.comp_apply, g]
  rw [map_sub u, map_mul u, map_natCast u, map_sub, map_mul e, mul_sub]
  dsimp only [u]
  rw [LinearQuotient.toBDeRhamPlus_algebraMap]
  congr 1
  dsimp only [f]
  rw [map_natCast, toBDeRhamPlus_eq_toAdicCompletion, TauCeti.toBDeRhamPlus_apply]
  exact ha.trans (AdicCompletion.evalₐ_of J n _).symm

end TauCeti.Perfectoid.ACris
