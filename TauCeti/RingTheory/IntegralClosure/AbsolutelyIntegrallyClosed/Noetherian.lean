/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralClosure.AbsolutelyIntegrallyClosed
public import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.Order.OrderIsoNat
import TauCeti.RingTheory.Ideal.CompatibleRoots

/-!
# Noetherian absolutely integrally closed domains

An absolutely integrally closed domain is Noetherian exactly when it is a field.
For a nonzero nonunit, `Perfection.coeffMonoidHom_surjective` supplies compatible roots,
and `TauCeti.strictMono_span_singleton_of_compatible_roots` gives an infinite strictly
increasing chain of principal ideals.

In particular, the integral closure of a domain in an algebraically closed field is
Noetherian exactly when the original domain is a field. This detects the failure of
Noetherianity for the ring of all algebraic integers.
-/

public section

namespace TauCeti.IsAbsolutelyIntegrallyClosed

variable {A : Type*} [CommRing A] [IsDomain A] [IsAbsolutelyIntegrallyClosed A]

/-- In an absolutely integrally closed domain every nonzero nonunit starts a sequence of
compatible `p`-power roots whose principal ideals form a strictly increasing chain. -/
theorem exists_compatible_roots_strictMono_span_singleton {p : ℕ} (hp : 2 ≤ p)
    {x : A} (hx : x ≠ 0) (hu : ¬ IsUnit x) :
    ∃ r : ℕ → A, r 0 = x ∧ (∀ n, r (n + 1) ^ p = r n) ∧
      StrictMono fun n ↦ Ideal.span ({r n} : Set A) := by
  obtain ⟨r, hr⟩ := Perfection.coeffMonoidHom_surjective
    (fun a : A ↦ exists_pow_nat_eq a (by omega : 0 < p)) 0 x
  have h := Perfection.coeffMonoidHom_pow_p' r
  exact ⟨fun n ↦ Perfection.coeffMonoidHom A p n r, hr, h,
    strictMono_span_singleton_of_compatible_roots hp h (hr.trans_ne hx) (hr ▸ hu)⟩

/-- An absolutely integrally closed domain is Noetherian if and only if it is a field. -/
theorem isNoetherianRing_iff_isField : IsNoetherianRing A ↔ IsField A := by
  constructor
  · intro h
    by_contra hA
    obtain ⟨x, hx, hu⟩ := Ring.exists_not_isUnit_of_not_isField hA
    obtain ⟨r, _, _, hr⟩ := exists_compatible_roots_strictMono_span_singleton le_rfl hx hu
    exact not_strictMono_of_wellFoundedGT _ hr
  · intro h
    let := h.toField
    infer_instance

/-- The integral closure of a subring of an absolutely integrally closed domain is
Noetherian exactly when the subring is a field. -/
theorem isNoetherianRing_integralClosure_iff_isField {R : Type*} [CommRing R] [Algebra R A]
    [FaithfulSMul R A] : IsNoetherianRing (_root_.integralClosure R A) ↔ IsField R := by
  have : FaithfulSMul R (_root_.integralClosure R A) := .tower_bot R _ A
  rw [isNoetherianRing_iff_isField]
  exact (Algebra.IsIntegral.isField_iff_isField
    (FaithfulSMul.algebraMap_injective R (_root_.integralClosure R A))).symm

end TauCeti.IsAbsolutelyIntegrallyClosed
