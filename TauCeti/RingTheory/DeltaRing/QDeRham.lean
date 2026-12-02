/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.RingTheory.PowerSeries.Expand
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Algebra.Ring.QInteger
public import TauCeti.RingTheory.DeltaRing.Distinguished
public import TauCeti.RingTheory.DeltaRing.PadicInt

/-!
# The `δ`-structure of the `q`-de Rham prism

Write `t` for the variable of `A⟦t⟧` and `q = 1 + t`, so that `A⟦t⟧ = A⟦q - 1⟧`. For a Frobenius
lift `σ` on a commutative ring `A`, the ring endomorphism

`φ f = (σ f)((1 + t) ^ p - 1)`,

which applies `σ` to the coefficients and substitutes `(1 + t) ^ p - 1` for `t`, so that
`φ(q) = q ^ p`, is again a Frobenius lift (`TauCeti.DeltaRing.IsFrobeniusLift.qPowerSeries`):
modulo `p`, `(1 + t) ^ p - 1 = t ^ p`, and substituting `t ^ p` lifts Frobenius.

For `A = ℤ_[p]` with `σ = id`, `p` is a nonzerodivisor on the domain `ℤ_[p]⟦t⟧`, so `φ` is the
Frobenius of a `δ`-structure (`TauCeti.DeltaRing.qDeRham`), the `δ`-ring of the `q`-de Rham
prism. For it `δ(q) = 0`, the constant coefficient `ℤ_[p]⟦t⟧ → ℤ_[p]`, that is `q ↦ 1`, is a
`δ`-map, and the `q`-integer `[p]_q = 1 + q + ⋯ + q ^ (p - 1)` is distinguished
(`TauCeti.DeltaRing.isDistinguished_qInteger_qDeRham`), since its constant coefficient is `p`.

## Main definitions

* `TauCeti.DeltaRing.qFrobenius`: the endomorphism `f ↦ (σ f)((1 + t) ^ p - 1)` of `A⟦t⟧`.
* `TauCeti.DeltaRing.qDeRham`: the `δ`-structure on `ℤ_[p]⟦q - 1⟧` with `φ(q) = q ^ p`.

## Main results

* `TauCeti.DeltaRing.IsFrobeniusLift.qPowerSeries`: `qFrobenius` lifts Frobenius.
* `TauCeti.DeltaRing.frobenius_qDeRham`, `TauCeti.DeltaRing.delta_one_add_X_qDeRham`: `φ` and
  `δ(q) = 0`.
* `TauCeti.DeltaRing.isDeltaMap_constantCoeff_qDeRham`: `q ↦ 1` is a `δ`-map.
* `TauCeti.DeltaRing.isDistinguished_qInteger_qDeRham`: `[p]_q` is distinguished.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Example 2.20 (2) and Notation 16.1.
-/

public section

noncomputable section

open scoped PowerSeries

namespace TauCeti.DeltaRing

variable (p : ℕ) {A : Type*} [CommRing A]

/-- `(1 + t) ^ p - 1` has constant coefficient zero, so it can be substituted for `t`. -/
theorem hasSubst_one_add_X_pow_sub_one :
    PowerSeries.HasSubst ((1 + PowerSeries.X) ^ p - 1 : A⟦X⟧) :=
  PowerSeries.HasSubst.of_constantCoeff_zero' (by simp)

/-- The endomorphism `f ↦ (σ f)((1 + t) ^ p - 1)` of `A⟦t⟧`: apply `σ` to the coefficients and
substitute `(1 + t) ^ p - 1` for `t`, so that `1 + t ↦ (1 + t) ^ p`. -/
def qFrobenius (σ : A →+* A) : A⟦X⟧ →+* A⟦X⟧ :=
  (PowerSeries.substAlgHom (hasSubst_one_add_X_pow_sub_one p (A := A))).toRingHom.comp
    (PowerSeries.map σ)

variable {p}

/-- `qFrobenius p σ f` is `σ f` with `(1 + t) ^ p - 1` substituted for `t`. -/
theorem qFrobenius_apply (σ : A →+* A) (f : A⟦X⟧) :
    qFrobenius p σ f = (PowerSeries.map σ f).subst ((1 + PowerSeries.X) ^ p - 1 : A⟦X⟧) := by
  rw [qFrobenius, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
    PowerSeries.coe_substAlgHom]

/-- `qFrobenius` sends `t` to `(1 + t) ^ p - 1`. -/
@[simp]
theorem qFrobenius_X (σ : A →+* A) :
    qFrobenius p σ PowerSeries.X = (1 + PowerSeries.X) ^ p - 1 := by
  rw [qFrobenius_apply, PowerSeries.map_X, PowerSeries.subst_X (hasSubst_one_add_X_pow_sub_one p)]

/-- `qFrobenius` sends `q = 1 + t` to `q ^ p`. -/
@[simp]
theorem qFrobenius_one_add_X (σ : A →+* A) :
    qFrobenius p σ (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ p := by
  rw [map_add, map_one, qFrobenius_X, add_sub_cancel]

/-- `qFrobenius` applies `σ` to constant coefficients. -/
@[simp]
theorem constantCoeff_qFrobenius (σ : A →+* A) (f : A⟦X⟧) :
    PowerSeries.constantCoeff (qFrobenius p σ f) = σ (PowerSeries.constantCoeff f) := by
  have h := PowerSeries.constantCoeff_subst_of_constantCoeff_zero (S := A)
    (a := ((1 + PowerSeries.X) ^ p - 1 : A⟦X⟧))
    (show PowerSeries.constantCoeff ((1 + PowerSeries.X) ^ p - 1 : A⟦X⟧) = 0 by simp)
    (PowerSeries.map σ f)
  rw [qFrobenius_apply]
  refine h.trans ?_
  rw [Algebra.algebraMap_self, RingHom.id_apply, ← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff_apply]

variable [hp : Fact p.Prime]

/-- If `σ` is a Frobenius lift on `A`, then `f ↦ (σ f)((1 + t) ^ p - 1)` is a Frobenius lift on
`A⟦t⟧`. -/
theorem IsFrobeniusLift.qPowerSeries {σ : A →+* A} (hσ : IsFrobeniusLift p σ) :
    IsFrobeniusLift p (qFrobenius p σ) := by
  refine ⟨fun f ↦ ?_⟩
  by_cases hu : IsUnit (p : A)
  · exact (map_natCast (PowerSeries.C (R := A)) p ▸ hu.map PowerSeries.C).dvd
  have := CharP.quotient A p hu
  set q := Ideal.Quotient.mk (Ideal.span {(p : A)})
  have hq : q.comp σ = (_root_.frobenius _ p).comp q :=
    RingHom.ext fun a ↦ by simpa [q, frobenius_def] using hσ.mk_eq a
  have hp₀ : p ≠ 0 := hp.out.ne_zero
  have := charP_of_injective_ringHom (PowerSeries.C_injective (R := A ⧸ Ideal.span {(p : A)})) p
  -- Modulo `p`, `(1 + t) ^ p - 1` is `t ^ p`, so `φ f` is `(f mod p) ^ p`.
  have hs : PowerSeries.map q ((1 + PowerSeries.X) ^ p - 1 : A⟦X⟧) = PowerSeries.X ^ p := by
    rw [map_sub, map_pow, map_add, map_one, PowerSeries.map_X, add_pow_char, one_pow,
      add_sub_cancel_left]
  have hmap : PowerSeries.map q (qFrobenius p σ f) = PowerSeries.map q f ^ p := calc
    PowerSeries.map q (qFrobenius p σ f) =
        (PowerSeries.map q (PowerSeries.map σ f)).subst (PowerSeries.X ^ p) := by
      rw [qFrobenius_apply]
      exact (PowerSeries.map_subst (hasSubst_one_add_X_pow_sub_one p) _).trans
        (congrArg (fun s ↦ PowerSeries.subst s _) hs)
    _ = PowerSeries.map (_root_.frobenius _ p)
        (PowerSeries.expand p hp₀ (PowerSeries.map q f)) := by
      rw [← PowerSeries.expand_apply, ← RingHom.comp_apply (PowerSeries.map q),
        ← PowerSeries.map_comp, hq, PowerSeries.map_comp, RingHom.comp_apply,
        PowerSeries.map_expand]
    _ = PowerSeries.map q f ^ p := PowerSeries.map_frobenius_expand p hp₀
  have hcoeff (n : ℕ) : (p : A) ∣ PowerSeries.coeff n (qFrobenius p σ f - f ^ p) := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← PowerSeries.coeff_map,
      map_sub, map_pow, hmap, sub_self, map_zero]
  choose c hc using hcoeff
  refine ⟨PowerSeries.mk c, PowerSeries.ext fun n ↦ ?_⟩
  rw [hc, ← map_natCast (PowerSeries.C (R := A)) p, PowerSeries.coeff_C_mul, PowerSeries.coeff_mk]

/-! ### The `q`-de Rham `δ`-ring `ℤ_[p]⟦q - 1⟧` -/

private theorem isRegular_natCast_padicInt_powerSeries : IsRegular (p : ℤ_[p]⟦X⟧) :=
  isRegular_iff_ne_zero'.mpr (by
    rw [← map_natCast (PowerSeries.C (R := ℤ_[p])), ne_eq, map_eq_zero_iff _
      PowerSeries.C_injective]
    exact Nat.cast_ne_zero.2 hp.out.ne_zero)

variable (p) in
/-- **The `δ`-structure of the `q`-de Rham prism** on `ℤ_[p]⟦q - 1⟧`, with variable `t = q - 1`:
its Frobenius is `f(t) ↦ f((1 + t) ^ p - 1)`, so that `φ(q) = q ^ p`. -/
@[instance_reducible]
def qDeRham : DeltaRing p ℤ_[p]⟦X⟧ :=
  ofFrobeniusLift isRegular_natCast_padicInt_powerSeries _
    isFrobeniusLift_id_padicInt.qPowerSeries

/-- The Frobenius of `TauCeti.DeltaRing.qDeRham` substitutes `(1 + t) ^ p - 1` for `t`. -/
theorem frobenius_qDeRham :
    letI := qDeRham p
    frobenius p ℤ_[p]⟦X⟧ = qFrobenius p (RingHom.id ℤ_[p]) :=
  frobenius_ofFrobeniusLift _ _ _

/-- For `TauCeti.DeltaRing.qDeRham`, `φ(q) = q ^ p`. -/
theorem frobenius_one_add_X_qDeRham :
    letI := qDeRham p
    frobenius p ℤ_[p]⟦X⟧ (1 + PowerSeries.X) = (1 + PowerSeries.X) ^ p := by
  rw [frobenius_qDeRham, qFrobenius_one_add_X]

/-- For `TauCeti.DeltaRing.qDeRham`, `δ(q) = 0`. -/
theorem delta_one_add_X_qDeRham :
    letI := qDeRham p
    delta p (1 + PowerSeries.X : ℤ_[p]⟦X⟧) = 0 := by
  let := qDeRham p
  apply isRegular_natCast_padicInt_powerSeries.left
  dsimp only
  rw [mul_zero, natCast_mul_delta_ofFrobeniusLift, ← frobenius_qDeRham,
    frobenius_one_add_X_qDeRham, sub_self]

/-- For `TauCeti.DeltaRing.qDeRham`, the constant coefficient `ℤ_[p]⟦q - 1⟧ → ℤ_[p]`, that is
`q ↦ 1`, is a `δ`-map. -/
theorem isDeltaMap_constantCoeff_qDeRham :
    letI := qDeRham p
    IsDeltaMap p (PowerSeries.constantCoeff (R := ℤ_[p])) := by
  let := qDeRham p
  rw [isDeltaMap_iff_comp_frobenius PadicInt.isRegular_natCast_p, frobenius_qDeRham,
    frobenius_padicInt]
  ext f : 1
  simp

/-- For `TauCeti.DeltaRing.qDeRham`, a power series is distinguished exactly when its constant
coefficient is. -/
theorem isDistinguished_qDeRham_iff (f : ℤ_[p]⟦X⟧) :
    letI := qDeRham p
    IsDistinguished p f ↔ IsDistinguished p (PowerSeries.constantCoeff f) := by
  let := qDeRham p
  rw [isDistinguished_iff, isDistinguished_iff, PowerSeries.isUnit_iff_constantCoeff,
    ← isDeltaMap_constantCoeff_qDeRham.map_delta]

/-- **`[p]_q` is distinguished** for `TauCeti.DeltaRing.qDeRham`: its constant coefficient is
`p`, which is distinguished in `ℤ_[p]`. -/
theorem isDistinguished_qInteger_qDeRham :
    letI := qDeRham p
    IsDistinguished p (QCrys.qInteger (1 + PowerSeries.X : ℤ_[p]⟦X⟧) p) := by
  let := qDeRham p
  rw [isDistinguished_qDeRham_iff, QCrys.map_qInteger, map_add, map_one,
    PowerSeries.constantCoeff_X, add_zero, QCrys.qInteger_one_left]
  refine isDistinguished_natCast_self ?_
  rw [IsLocalRing.ringJacobson_eq_maximalIdeal, PadicInt.maximalIdeal_eq_span_p]
  exact Ideal.mem_span_singleton_self _

end TauCeti.DeltaRing
