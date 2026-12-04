/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.WittVector.Complete
public import Mathlib.RingTheory.WittVector.Teichmuller
public import TauCeti.Algebra.Ring.Hom
public import TauCeti.RingTheory.Valuation.PeriodTruncation.Basic

/-!
# Residue field map into Witt-vector period truncations

When a valuation ring `v.integer` is equipped with a ring homomorphism `f : W(k) →+* v.integer`
where `k` is a perfect ring of characteristic `p`, `f` factors through `W(k) ⧸ (p) ≃+* k` to
yield a ring homomorphism `Valuation.residueToPeriodTruncation : k →+* v.PeriodTruncation p r`.

## Main definitions

* `Valuation.residueToPeriodTruncation`: the induced ring homomorphism
  `k →+* v.PeriodTruncation p r` factoring `W(k) → v.integer → v.PeriodTruncation p r`.

## Main results

* `Valuation.residueToPeriodTruncation_coeff_zero` and
  `Valuation.residueToPeriodTruncation_constantCoeff`: value of `residueToPeriodTruncation` on
  `w.coeff 0` and `WittVector.constantCoeff w`.
* `Valuation.residueToPeriodTruncation_eq_mk_teichmuller`: value of `residueToPeriodTruncation` via
  Teichmüller lifts.
* `Valuation.map_residueToPeriodTruncation`: functoriality under `Valuation.PeriodTruncation.map`.
-/

public section

namespace Valuation

variable {E Γ₀ : Type*} [Field E] [LinearOrderedCommGroupWithZero Γ₀] (v : Valuation E Γ₀)
  {p r : ℕ} [hp : Fact p.Prime] {k : Type*} [CommRing k] [CharP k p] [PerfectRing k p]
  (hp0 : (p : E) ≠ 0) (hp1 : v (p : E) < 1) (hr : r + 1 < p) (f : WittVector p k →+* v.integer)

/-- The canonical ring homomorphism `k →+* v.PeriodTruncation p r` induced by
`f : W(k) →+* v.integer` via `W(k) ⧸ (p) ≃+* k`. -/
noncomputable def residueToPeriodTruncation : k →+* v.PeriodTruncation p r :=
  (Ideal.Quotient.lift (Ideal.span {(p : WittVector p k)})
    ((Ideal.Quotient.mk (v.periodIdeal p r)).comp f) fun x hx => by
      rw [Ideal.mem_span_singleton] at hx
      obtain ⟨y, rfl⟩ := hx
      have hpz : ((p : v.integer) : v.PeriodTruncation p r) = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.2 (v.natCast_mem_periodIdeal hp0 hp1 hr)
      rw [RingHom.comp_apply, map_mul, map_natCast, map_mul, hpz, zero_mul]).comp
    WittVector.quotientPEquiv.symm.toRingHom

@[simp]
theorem residueToPeriodTruncation_coeff_zero (w : WittVector p k) :
    v.residueToPeriodTruncation hp0 hp1 hr f (w.coeff 0) =
      Ideal.Quotient.mk (v.periodIdeal p r) (f w) := by
  have hq : WittVector.quotientPEquiv.symm (WittVector.constantCoeff w) =
      Ideal.Quotient.mk (Ideal.span {(p : WittVector p k)}) w :=
    WittVector.quotientPEquiv.injective (by
      rw [WittVector.quotientPEquiv.apply_symm_apply]
      exact (WittVector.quotientPEquiv_mk w).symm)
  rw [residueToPeriodTruncation, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe,
    ← WittVector.constantCoeff_apply, hq]
  rfl

theorem residueToPeriodTruncation_constantCoeff (w : WittVector p k) :
    v.residueToPeriodTruncation hp0 hp1 hr f (WittVector.constantCoeff w) =
      Ideal.Quotient.mk (v.periodIdeal p r) (f w) := by
  rw [WittVector.constantCoeff_apply, residueToPeriodTruncation_coeff_zero]

theorem residueToPeriodTruncation_eq_mk_teichmuller (c : k) :
    v.residueToPeriodTruncation hp0 hp1 hr f c =
      Ideal.Quotient.mk (v.periodIdeal p r) (f (WittVector.teichmuller p c)) := by
  conv_lhs => rw [← WittVector.teichmuller_coeff_zero (p := p) c]
  rw [residueToPeriodTruncation_coeff_zero]

/-- Compatibility of `residueToPeriodTruncation` with `Valuation.PeriodTruncation.map`. -/
theorem map_residueToPeriodTruncation {E' Γ₀' : Type*} [Field E']
    [LinearOrderedCommGroupWithZero Γ₀'] {v' : Valuation E' Γ₀'}
    (f' : WittVector p k →+* v'.integer) (g : E →+* E')
    (hg : (v'.comap g).IsEquiv v)
    (hf : ∀ w : WittVector p k, (f' w : E') = g (f w)) (c : k) :
    PeriodTruncation.map p r g hg (v.residueToPeriodTruncation hp0 hp1 hr f c) =
      v'.residueToPeriodTruncation
        (RingHom.natCast_ne_zero_of_injective g.injective hp0)
        (hg.natCast_lt_one hp1) hr f' c := by
  rw [residueToPeriodTruncation_eq_mk_teichmuller, residueToPeriodTruncation_eq_mk_teichmuller,
    PeriodTruncation.map_mk]
  exact congrArg (Ideal.Quotient.mk _)
    (Subtype.ext ((coe_integerMap_apply g hg (f _)).trans (hf _).symm))

end Valuation
