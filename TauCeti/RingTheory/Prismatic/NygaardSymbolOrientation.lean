/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.NygaardSymbol
public import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Changing the orientation in the polynomial graded comparison

Scaling the generator of the prism ideal by a unit acts on the polynomial target by
an inverse rescaling of the variable. The formula keeps the twist in each degree
of the comparison of Bhatt and Scholze, Theorem 12.2.
-/

public section

namespace TauCeti.Prismatic.Nygaard

open Ideal Polynomial

variable {B : Type*} [CommRing B] (φ : B →+* B) {d : B} (hd : IsRegular d)
  (F : AlgFiltration B) (hF : ∀ n, F.ideal n ≤ fil φ (span {d}) n)

/-- Replacing the generator `d` by `u * d` sends the variable of the graded
symbol to `u⁻¹ X` under the canonical identification of the two residue rings. -/
theorem gradedSymbol_unit_mul (u : Bˣ) (x : F.AssociatedGraded) :
    gradedSymbol φ (u.isRegular.mul hd) F
        (fun n ↦ (hF n).trans (fil_span_singleton_unit_mul u n).ge) x =
      ((gradedSymbol φ hd F hF x).map
        (Ideal.quotEquivOfEq (span_singleton_mul_left_unit u.isUnit d).symm).toRingHom).comp
          (C (Ideal.Quotient.mk _ (↑u⁻¹ : B)) * X) := by
  ext n
  rw [Polynomial.comp_C_mul_X_coeff, Polynomial.coeff_map, coeff_gradedSymbol, coeff_gradedSymbol]
  obtain ⟨a, ha⟩ := Submodule.Quotient.mk_surjective
    (Submodule.comap (F.ideal n).subtype (F.ideal (n + 1))) (x n)
  rw [← ha, grDividedFrobeniusOfLE_mk, grDividedFrobeniusOfLE_mk,
    dividedFrobenius_unit_mul hd u _ (hF n a.property), Ideal.Quotient.mk_eq_mk,
    Ideal.Quotient.mk_eq_mk, RingEquiv.coe_toRingHom,
    Ideal.quotEquivOfEq_mk, map_mul, map_pow]
  exact mul_comm _ _


end TauCeti.Prismatic.Nygaard
