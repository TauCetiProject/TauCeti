/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Codex
-/
module

public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.Universal
public import TauCeti.RingTheory.DividedPowers.Padic.PrincipalEnvelope.XiAdic.Completion
public import TauCeti.RingTheory.DividedPowers.Padic.Canonical.Comparison
public import TauCeti.RingTheory.PowerSeries.Quotient.Linear
import TauCeti.NumberTheory.Padics.FractionField
import TauCeti.RingTheory.AdicCompletion.Algebra
import TauCeti.RingTheory.AdicCompletion.Regular.Pair

/-!
# Divided powers as integral series in `ξ / p`

The relation `ξ = pX` puts the generator of the principal envelope in the canonical
divided power ideal `(p)` of the series quotient. By its universal property the completed
envelope maps to this quotient, with `ξ^[n]` mapping to `(pⁿ / n!) Xⁿ`. The coefficient
is taken in the p-adic integers, so the formula works also at `p = 2`.

At level `n` of the `ξ`-adic completion of `A[1/p]`, multiplying by `n!` clears denominators
into the `p`-adically separated image of the series ring modulo `Xⁿ`. This proves that the
comparison from the completed envelope factors through integral series even though `p`
is invertible in the target.
-/

public section

open Ideal PowerSeries TauCeti.PowerSeries RingTheory.Sequence Nat

namespace TauCeti.periodPDEnvelopeCompletion

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Algebra ℤ_[p] A]
  [IsAdicComplete (span {(p : A)}) A] {ξ : A} (hreg : IsWeaklyRegular A [(p : A), ξ])

local notation "S" => LinearQuotient (p : A) ξ
local notation "T" => Ideal.Quotient.mk (span {C ξ - C (p : A) * X}) X
local notation "D" => periodPDEnvelope p A ξ
local notation "Dhat" => periodPDEnvelopeCompletion p A ξ
local notation "ι" => RingHom.comp (algebraMap A S) (algebraMap ℤ_[p] A)

/-- The `p`-adic extension of the divided-power substitution into the series quotient. -/
noncomputable def toLinearQuotient : Dhat →+* S :=
  have hc : IsAdicComplete (span {(p : S)}) S := by
    have h := isAdicComplete_quotient_algebraMap (f := C ξ - C (p : A) * X) (by simp) hreg
    rwa [map_natCast (algebraMap A S)] at h
  lift hreg (DividedPowers.spanNatCast p fun _ hm ↦ by
    simpa only [map_natCast] using (PadicInt.isUnit_natCast_of_coprime hm).map ι)
    (algebraMap A S) (by
      rw [LinearQuotient.algebraMap_eq_mul_mk_X, map_natCast (algebraMap A S)]
      exact mul_mem_right _ _ (mem_span_singleton_self _))

/-- Substitution respects the completed divided powers and the canonical ones on `(p)`. -/
theorem isDPMorphism_toLinearQuotient :
    (dividedPowers p A ξ).IsDPMorphism (DividedPowers.spanNatCast p fun _ hm ↦ by
      simpa only [map_natCast] using (PadicInt.isUnit_natCast_of_coprime hm).map ι)
      (toLinearQuotient hreg) := by
  let : Algebra ℤ_[p] S := (ι).toAlgebra
  unfold toLinearQuotient
  extract_lets hc
  refine isDPMorphism_lift hreg _ _ _ ?_ ?_
  · rw [PadicInt.dividedPowers_eq_spanNatCast]
    exact DividedPowers.isDPMorphism_spanNatCast p _ _ _
  · exact (RingHom.algebraMap_toAlgebra ι).symm

/-- The substitution is the coefficient map on `A`. -/
@[simp]
theorem toLinearQuotient_algebraMap (a : A) :
    toLinearQuotient hreg (algebraMap A Dhat a) = algebraMap A S a := by
  simp only [toLinearQuotient, lift_algebraMap]

/-- The image of the `n`-th divided power is the integral monomial `(pⁿ / n!) Xⁿ`. -/
@[simp]
theorem toLinearQuotient_dp (n : ℕ) :
    toLinearQuotient hreg (algebraMap D Dhat (periodPDEnvelope.dp p A ξ n)) =
      ι ((PadicInt.dividedPowers p).dpow n (p : ℤ_[p])) * T ^ n := by
  simp only [toLinearQuotient, lift_of, periodPDEnvelope.lift_dp]
  rw [LinearQuotient.algebraMap_eq_mul_mk_X,
    map_natCast (algebraMap A S), DividedPowers.spanNatCast_dpow_natCast_mul,
    PadicInt.dividedPowers_eq_spanNatCast, mul_comm]
  congr 1
  have hu (m : ℕ) (hm : p.Coprime m) : IsUnit (m : S) := by
    simpa only [map_natCast] using (PadicInt.isUnit_natCast_of_coprime hm).map ι
  simpa only [map_natCast] using (DividedPowers.isDPMorphism_spanNatCast p
    (fun _ hm ↦ PadicInt.isUnit_natCast_of_coprime hm) hu ι).dpow_comp (n := n) _
      (mem_span_singleton_self _)

local notation "L" => Localization.Away (p : A)

variable {J : Ideal (Localization.Away (p : A))} (hJ : J = span {algebraMap A _ ξ})

/-- For a weakly regular pair `[p, ξ]` in a `p`-complete algebra, the comparison with the
`ξ`-adic completion of `A[1/p]` factors through the integral series quotient. -/
theorem toAdicCompletion_eq_comp_toLinearQuotient :
    toAdicCompletion (J := J) hreg (hJ.ge (mem_span_singleton_self _)) =
      (LinearQuotient.toAdicCompletion hJ).comp (toLinearQuotient hreg) := by
  have hξ : algebraMap A L ξ ∈ J := hJ.ge (mem_span_singleton_self _)
  let f := toAdicCompletion hreg hξ
  let u := LinearQuotient.toAdicCompletion hJ
  let g := u.comp (toLinearQuotient hreg)
  have hu (n : ℕ) : IsUnit (n ! : AdicCompletion J L) := by
    simpa only [map_natCast] using (PadicInt.isUnit_factorial_localizationAway p A n).map
      (algebraMap L (AdicCompletion J L))
  -- Agreement on the algebraic envelope follows by cancelling factorials.
  have he : f.comp (algebraMap D Dhat) = g.comp (algebraMap D Dhat) := by
    refine periodPDEnvelope.ringHom_ext p A ξ (fun n ↦ (hu n).isRegular.left.isSMulRegular)
      fun a ↦ ?_
    dsimp only [RingHom.comp_apply, f, g, u]
    rw [toAdicCompletion_algebraMap, Subalgebra.coe_algebraMap,
      ← IsScalarTower.algebraMap_apply A D Dhat, toLinearQuotient_algebraMap,
      LinearQuotient.toAdicCompletion_algebraMap, AdicCompletion.algebraMap_apply,
      Algebra.algebraMap_self_apply]
  refine RingHom.ext fun x ↦ AdicCompletion.ext_evalₐ (I := J) fun n ↦ ?_
  let e : AdicCompletion J L →+* L ⧸ J ^ n := (AdicCompletion.evalₐ J n).toRingHom
  -- The integral image at this level is the p-adically separated quotient by Tⁿ.
  have hk : RingHom.ker (e.comp u) = span {T ^ n} := by
    ext b
    rw [RingHom.mem_ker, mem_span_singleton]
    exact LinearQuotient.evalₐ_toAdicCompletion_eq_zero_iff hJ hreg.swap_of_isHausdorff n b
  have : IsHausdorff (span {Ideal.Quotient.mk (RingHom.ker (e.comp u)) (p : S)})
      (S ⧸ RingHom.ker (e.comp u)) := by
    rw [hk]
    have ht := isAdicComplete_quotient_quotient_mk_X_pow_algebraMap
      (f := C ξ - C (p : A) * X) (by simp) hreg n
    rw [map_natCast (algebraMap A S)] at ht
    exact ht.toIsHausdorff
  refine RingHom.congr_fun (AdicCompletion.ringHom_ext_of_forall_exists_mul_sub_eq (e.comp u)
    (t := (p : D)) (s := (p : S)) (f := e.comp f) (g := e.comp g) (by simp only [map_natCast])
    (fun d ↦ congrArg e (RingHom.congr_fun he d))
    ((hu n).map e).isRegular.left (fun y ↦ ?_)) x
  obtain ⟨a, ha⟩ := exists_factorial_mul_evalₐ_toAdicCompletion hreg hξ n y
  refine ⟨algebraMap A S a - (n ! : S) * toLinearQuotient hreg y, ?_⟩
  dsimp only [RingHom.comp_apply, g]
  rw [map_sub u, map_mul u, map_natCast u, map_sub, map_mul e, mul_sub]
  dsimp only [u]
  rw [LinearQuotient.toAdicCompletion_algebraMap, map_natCast e]
  simp only [e, f, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, ha, AdicCompletion.evalₐ_of]

end TauCeti.periodPDEnvelopeCompletion
