/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Instances.AddCircle.Defs
public import TauCeti.Analysis.SpecialFunctions.Polylogarithm.Rogers
public import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Basic
import Mathlib.Algebra.CharZero.Infinite
import TauCeti.RingTheory.BlochGroup.ModifiedBloch.Comparison

/-!
# The Rogers regulator of the real pre-Bloch group

Let `R = TauCeti.Polylog.rogers` be the Rogers dilogarithm on the real line. The function
`L(x) = R(1 - x) = π² / 6 - R(x)` satisfies the five-term relation modulo `π²`. So it descends to a
homomorphism

`P(ℝ) → ℝ / π²ℤ`, `[x] ↦ L(x)`,

on the pre-Bloch group of the real numbers. Modulo `π² / 2` it also satisfies `L(x) + L(1 / x) = 0`.
With the value `L(∞) = -π² / 6` it then descends to a homomorphism

`ℤ[ℙ¹(ℝ)] / C → ℝ / (π² / 2)ℤ`, `[X] ↦ L(X)`,

on the extended pre-Bloch group of Calegari, Garoufalidis and Zagier, and hence on both of their
Bloch groups, which are `TauCeti.modifiedBlochGroup` and `TauCeti.projExteriorBlochGroup`. The
second homomorphism is the reduction of the first one.

The universal torsion class `c = [x] + [1 - x]` of `P(ℝ)` has the value `π² / 6`, which has order
six modulo `π²` and order three modulo `π² / 2`. So `c` has order exactly six in the pre-Bloch
group of every field that embeds in `ℝ`, and its image `[0]` in the extended pre-Bloch group has
order exactly three.

Unlike the Bloch–Wigner regulator, which vanishes on `P(ℝ)`, these homomorphisms detect torsion.

## Main definitions

* `TauCeti.preBloch.rogersRegulator`: the homomorphism `P(ℝ) → ℝ / π²ℤ`. Its negative is the
  homomorphism of Suslin.
* `TauCeti.extendedPreBloch.rogersRegulator`: the homomorphism `ℤ[ℙ¹(ℝ)] / C → ℝ / (π² / 2)ℤ`.

## Main results

* `TauCeti.preBloch.eq_rogersRegulator_iff`, `TauCeti.extendedPreBloch.eq_rogersRegulator_iff`: the
  values on symbols characterise the two homomorphisms.
* `TauCeti.extendedPreBloch.rogersRegulator_ofPreBloch`: the second homomorphism is the reduction of
  the first.
* `TauCeti.preBloch.exists_mul_eq_of_nsmul_eq_zero`,
  `TauCeti.extendedPreBloch.exists_mul_eq_of_nsmul_eq_zero`: the regulators of torsion elements are
  rational multiples of `π²`, with a bound for the denominator.
* `TauCeti.addOrderOf_blochC_of_ringHom_real`: the order of `c` is six.
* `TauCeti.extendedPreBloch.addOrderOf_mk_of_zero_of_ringHom_real`: the order of `[0]` is three.

## References

* F. Calegari, S. Garoufalidis, D. Zagier, *Bloch groups, algebraic K-theory, units, and Nahm's
  Conjecture*, Ann. Sci. Éc. Norm. Supér. 56 (2023), §7.1, equation (42).
* A. A. Suslin, *K₃ of a field and the Bloch group*, Proc. Steklov Inst. Math. 183 (1991),
  Lemma 1.6.
* D. Zagier, *The dilogarithm function*, in *Frontiers in Number Theory, Physics, and Geometry
  II*, Springer (2007), Chapter II, §1.A.
-/

public section

noncomputable section

open FreeAddCommGroup Real
open scoped Ring

namespace TauCeti

open Polylog

variable {F : Type*} [Field F]

/-! ### The pre-Bloch group -/

/-- Inversion for `L(x) = R(1 - x)`: the sum `L(x) + L(x⁻¹)` vanishes for `x > 0`. -/
private theorem rogers_one_sub_add_inv_of_pos {x : ℝ} (hx : 0 < x) :
    rogers (1 - x) + rogers (1 - x⁻¹) = 0 := by
  linarith [rogers_add_rogers_one_sub x, rogers_add_rogers_one_sub x⁻¹,
    rogers_add_rogers_inv_of_pos hx]

/-- Inversion for `L(x) = R(1 - x)`: the sum `L(x) + L(x⁻¹)` is `π² / 2` for `x < 0`. -/
private theorem rogers_one_sub_add_inv_of_neg {x : ℝ} (hx : x < 0) :
    rogers (1 - x) + rogers (1 - x⁻¹) = π ^ 2 / 2 := by
  linarith [rogers_add_rogers_one_sub x, rogers_add_rogers_one_sub x⁻¹,
    rogers_add_rogers_inv_of_neg hx]

/-- The five-term combination of `L(x) = R(1 - x)` is an integral multiple of `π²`. -/
private theorem exists_rogers_one_sub_fiveTerm_eq {x y : ℝ} (h : IsFiveTermAdmissible x y) :
    ∃ n : ℤ, rogers (1 - x) - rogers (1 - y) + rogers (1 - y * x⁻¹ʳ) -
      rogers (1 - (1 - x⁻¹ʳ) * (1 - y⁻¹ʳ)⁻¹ʳ) + rogers (1 - (1 - x) * (1 - y)⁻¹ʳ) =
        n * π ^ 2 := by
  obtain ⟨hx0, -, hy0, hy1, -⟩ := isFiveTermAdmissible_iff_ne.1 h
  obtain ⟨n, hn⟩ := exists_rogers_fiveTerm_eq hx0 hy0 hy1
  have hL (t : ℝ) : rogers (1 - t) = π ^ 2 / 6 - rogers t :=
    eq_sub_of_add_eq' (rogers_add_rogers_one_sub t)
  refine ⟨-n, ?_⟩
  simp only [Ring.inverse_eq_inv', ← div_eq_mul_inv, hL]
  push_cast
  linarith

namespace preBloch

private theorem coe_rogers_fiveTerm (x y : ℝ) (h : IsFiveTermAdmissible x y) :
    (rogers (1 - x) : AddCircle (π ^ 2)) - rogers (1 - y) +
        rogers (1 - y * x⁻¹ʳ) - rogers (1 - (1 - x⁻¹ʳ) * (1 - y⁻¹ʳ)⁻¹ʳ) +
      rogers (1 - (1 - x) * (1 - y)⁻¹ʳ) = 0 := by
  obtain ⟨n, hn⟩ := exists_rogers_one_sub_fiveTerm_eq h
  simp only [← AddCircle.coe_add, ← AddCircle.coe_sub]
  exact (AddCircle.coe_eq_zero_iff _).2 ⟨n, by rw [hn, zsmul_eq_mul]⟩

/-- **The Rogers regulator** `P(ℝ) → ℝ / π²ℤ` of the pre-Bloch group of the real numbers. It sends
`[x]` to the class of `L(x) = R(1 - x)`, where `R` is the Rogers dilogarithm
`TauCeti.Polylog.rogers` (`TauCeti.preBloch.rogersRegulator_preBlochSymbol`). -/
def rogersRegulator : preBloch ℝ →+ AddCircle (π ^ 2) :=
  liftOfFiveTerm (fun x ↦ (rogers (1 - x) : AddCircle (π ^ 2))) coe_rogers_fiveTerm

/-- The Rogers regulator sends `[x]` to the class of `R(1 - x)`, for `x ≠ 0`. For `x = 0` the symbol
vanishes, but `R(1) = π² / 6`. -/
@[simp]
theorem rogersRegulator_preBlochSymbol {x : ℝ} (hx : x ≠ 0) :
    rogersRegulator (preBlochSymbol x) = (rogers (1 - x) : AddCircle (π ^ 2)) :=
  liftOfFiveTerm_preBlochSymbol_of_ne_zero _ _ (by simp) hx

/-- The Rogers regulator is the only homomorphism with `[x] ↦ R(1 - x)` for `x ∉ {0, 1}`. -/
theorem eq_rogersRegulator_iff {φ : preBloch ℝ →+ AddCircle (π ^ 2)} :
    φ = rogersRegulator ↔
      ∀ x, x ≠ 0 → x ≠ 1 → φ (preBlochSymbol x) = (rogers (1 - x) : AddCircle (π ^ 2)) := by
  refine ⟨fun h x hx _ ↦ h ▸ rogersRegulator_preBlochSymbol hx, fun h ↦ hom_ext fun x hx ↦ ?_⟩
  obtain ⟨hx0, hx1⟩ := mem_exceptionalUnits_iff_ne.1 hx
  rw [h x hx0 hx1, rogersRegulator_preBlochSymbol hx0]

/-- The Rogers regulator of the universal torsion class `c = [x] + [1 - x]` is `π² / 6`. -/
@[simp]
theorem rogersRegulator_blochC :
    rogersRegulator (blochC ℝ) = ((π ^ 2 / 6 : ℝ) : AddCircle (π ^ 2)) := by
  rw [blochC_eq two_ne_zero (by norm_num), map_add, rogersRegulator_preBlochSymbol two_ne_zero,
    rogersRegulator_preBlochSymbol (by norm_num), ← AddCircle.coe_add,
    add_comm, sub_sub_cancel, rogers_add_rogers_one_sub]

/-- The inversion symbol `[x] + [x⁻¹]` has Rogers regulator `0` for `x ≥ 0`. -/
theorem rogersRegulator_preBlochInvSymbol_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    rogersRegulator (preBlochInvSymbol x) = 0 := by
  rcases hx.eq_or_lt with rfl | hx
  · simp [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv]
  rw [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv, map_add,
    rogersRegulator_preBlochSymbol hx.ne', rogersRegulator_preBlochSymbol (inv_ne_zero hx.ne'),
    ← AddCircle.coe_add, rogers_one_sub_add_inv_of_pos hx, AddCircle.coe_zero]

/-- The inversion symbol `[x] + [x⁻¹]` has Rogers regulator `π² / 2` for `x < 0`. -/
theorem rogersRegulator_preBlochInvSymbol_of_neg {x : ℝ} (hx : x < 0) :
    rogersRegulator (preBlochInvSymbol x) = ((π ^ 2 / 2 : ℝ) : AddCircle (π ^ 2)) := by
  rw [preBlochInvSymbol_eq_preBlochSymbol_add_preBlochSymbol_inv, map_add,
    rogersRegulator_preBlochSymbol hx.ne, rogersRegulator_preBlochSymbol (inv_ne_zero hx.ne),
    ← AddCircle.coe_add, rogers_one_sub_add_inv_of_neg hx]

/-- **Torsion relations.** If `r • z = 0` and the Rogers regulator of `z` is the class of the real
number `a`, then `r a` is an integral multiple of `π²`. -/
theorem exists_mul_eq_of_nsmul_eq_zero {z : preBloch ℝ} {a : ℝ} {r : ℕ}
    (hz : rogersRegulator z = (a : AddCircle (π ^ 2))) (hr : r • z = 0) :
    ∃ n : ℤ, r * a = n * π ^ 2 := by
  have h : ((r • a : ℝ) : AddCircle (π ^ 2)) = 0 := by
    rw [AddCircle.coe_nsmul, ← hz, ← map_nsmul, hr, map_zero]
  exact ((AddCircle.coe_eq_zero_iff _).1 h).imp fun n hn ↦ by simpa using hn.symm

end preBloch

/-- **The universal torsion class has order six** in the pre-Bloch group of every field that embeds
in the real numbers. -/
theorem addOrderOf_blochC_of_ringHom_real (σ : F →+* ℝ) : addOrderOf (blochC F) = 6 := by
  have : CharZero F := σ.charZero
  have hF : 4 ≤ ENat.card F := by simp
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero (six_nsmul_blochC hF)) ?_
  have h := addOrderOf_map_dvd (preBloch.rogersRegulator.comp (preBloch.map σ)) (blochC F)
  have : Fact (0 < π ^ 2) := ⟨by positivity⟩
  rwa [AddMonoidHom.comp_apply, preBloch.map_blochC σ (le_trans (by norm_num) hF),
    preBloch.rogersRegulator_blochC,
    show (π ^ 2 / 6 : ℝ) = π ^ 2 / (6 : ℕ) by norm_num,
    AddCircle.addOrderOf_period_div (by norm_num)] at h

/-! ### The extended pre-Bloch group -/

namespace extendedPreBloch

/-- A real number that is an integral multiple of `π²` vanishes modulo `π² / 2`. -/
private theorem zmultiples_sq_le : AddSubgroup.zmultiples (π ^ 2) ≤
    (AddSubgroup.zmultiples (π ^ 2 / 2)).comap (AddMonoidHom.id ℝ) := by
  rw [AddSubgroup.zmultiples_le]
  exact AddSubgroup.mem_zmultiples_iff.2 ⟨2, by simp; ring⟩

/-- **The projective Rogers regulator** `ℤ[ℙ¹(ℝ)] / C → ℝ / (π² / 2)ℤ` of the extended pre-Bloch
group. It sends `[x]` to the class of `L(x) = R(1 - x)`, where `R` is the Rogers dilogarithm
`TauCeti.Polylog.rogers`, and `[∞]` to the class of `-π² / 6`. -/
def rogersRegulator : extendedPreBloch ℝ →+ AddCircle (π ^ 2 / 2) :=
  lift (fun X ↦ X.elim ((-(π ^ 2 / 6) : ℝ) : AddCircle (π ^ 2 / 2))
    fun x ↦ (rogers (1 - x) : AddCircle (π ^ 2 / 2))) fun X Y h ↦ by
      refine lift_projFiveTerm_eq_zero (by simp) (by simp) ?_ (fun x hx0 _ ↦ ?_)
        (fun x _ _ ↦ ?_) (fun x y hxy ↦ ?_) h
      · -- `3 L(0) = π² / 2`.
        simp only [OnePoint.elim_some, sub_zero, rogers_one, ← AddCircle.coe_nsmul]
        exact (AddCircle.coe_eq_zero_iff _).2 ⟨1, by simp; ring⟩
      · -- `L(x⁻¹) = -L(x)` modulo `π² / 2`.
        simp only [OnePoint.elim_some, eq_neg_iff_add_eq_zero, ← AddCircle.coe_add]
        rw [add_comm]
        rcases hx0.lt_or_gt with hx | hx
        · rw [rogers_one_sub_add_inv_of_neg hx, AddCircle.coe_period]
        · rw [rogers_one_sub_add_inv_of_pos hx, AddCircle.coe_zero]
      · -- `L(1 - x) = L(0) - L(x)`.
        simp only [OnePoint.elim_some, sub_zero, rogers_one, ← AddCircle.coe_sub]
        rw [← rogers_add_rogers_one_sub x, sub_sub_cancel, add_sub_cancel_right]
      · -- The five-term relation modulo `π²` gives the one modulo `π² / 2`.
        obtain ⟨n, hn⟩ := exists_rogers_one_sub_fiveTerm_eq hxy
        simp only [OnePoint.elim_some, ← AddCircle.coe_add, ← AddCircle.coe_sub]
        exact (AddCircle.coe_eq_zero_iff _).2 ⟨n * 2, by rw [hn, zsmul_eq_mul]; push_cast; ring⟩

/-- The projective Rogers regulator sends `[x]` to the class of `R(1 - x)`, for every real `x`. -/
@[simp]
theorem rogersRegulator_mk_of_coe (x : ℝ) :
    rogersRegulator (mk ℝ (of (x : OnePoint ℝ))) =
      (rogers (1 - x) : AddCircle (π ^ 2 / 2)) := by
  simp [rogersRegulator]

/-- The projective Rogers regulator sends `[∞]` to the class of `-π² / 6`. -/
theorem rogersRegulator_mk_of_infty :
    rogersRegulator (mk ℝ (of OnePoint.infty)) = ((-(π ^ 2 / 6) : ℝ) : AddCircle (π ^ 2 / 2)) := by
  simp

/-- The projective Rogers regulator is the only homomorphism with `[x] ↦ R(1 - x)` for real `x`. -/
theorem eq_rogersRegulator_iff {φ : extendedPreBloch ℝ →+ AddCircle (π ^ 2 / 2)} :
    φ = rogersRegulator ↔
      ∀ x : ℝ, φ (mk ℝ (of (x : OnePoint ℝ))) =
        (rogers (1 - x) : AddCircle (π ^ 2 / 2)) := by
  refine ⟨fun h x ↦ h ▸ rogersRegulator_mk_of_coe x, fun h ↦ hom_ext fun X ↦ ?_⟩
  induction X using OnePoint.rec with
  | infty => simp [h]
  | coe x => rw [h, rogersRegulator_mk_of_coe]

/-- **Comparison of the two regulators.** On the image of the pre-Bloch group, the projective Rogers
regulator is the reduction modulo `π² / 2` of the Rogers regulator. -/
theorem rogersRegulator_ofPreBloch {z : preBloch ℝ} {r : ℝ}
    (h : preBloch.rogersRegulator z = (r : AddCircle (π ^ 2))) :
    rogersRegulator (ofPreBloch ℝ z) = (r : AddCircle (π ^ 2 / 2)) := by
  have hcomp : rogersRegulator.comp (ofPreBloch ℝ) =
      (QuotientAddGroup.map _ _ _ zmultiples_sq_le).comp preBloch.rogersRegulator :=
    preBloch.hom_ext fun x hx ↦ by
      have hx0 := (mem_exceptionalUnits_iff_ne.1 hx).1
      simp only [AddMonoidHom.comp_apply, ofPreBloch_preBlochSymbol hx0, rogersRegulator_mk_of_coe,
        preBloch.rogersRegulator_preBlochSymbol hx0]
      exact (QuotientAddGroup.map_mk _ _ _ zmultiples_sq_le _).symm
  have hz := congr($hcomp z)
  rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, h] at hz
  exact hz.trans (QuotientAddGroup.map_mk _ _ _ zmultiples_sq_le r)

/-- **Torsion relations.** If `r • w = 0` and the projective Rogers regulator of `w` is the class of
the real number `a`, then `r a` is an integral multiple of `π² / 2`. -/
theorem exists_mul_eq_of_nsmul_eq_zero {w : extendedPreBloch ℝ} {a : ℝ} {r : ℕ}
    (hw : rogersRegulator w = (a : AddCircle (π ^ 2 / 2))) (hr : r • w = 0) :
    ∃ n : ℤ, r * a = n * (π ^ 2 / 2) := by
  have h : ((r • a : ℝ) : AddCircle (π ^ 2 / 2)) = 0 := by
    rw [AddCircle.coe_nsmul, ← hw, ← map_nsmul, hr, map_zero]
  exact ((AddCircle.coe_eq_zero_iff _).1 h).imp fun n hn ↦ by simpa using hn.symm

/-- The symbol `[0]` has order three in the extended pre-Bloch group of every field that embeds in
the real numbers. -/
theorem addOrderOf_mk_of_zero_of_ringHom_real (σ : F →+* ℝ) :
    addOrderOf (mk F (of ((0 : F) : OnePoint F))) = 3 := by
  refine Nat.dvd_antisymm (addOrderOf_dvd_of_nsmul_eq_zero three_nsmul_mk_of_zero) ?_
  have h := addOrderOf_map_dvd (rogersRegulator.comp (map σ)) (mk F (of ((0 : F) : OnePoint F)))
  have : Fact (0 < π ^ 2 / 2) := ⟨by positivity⟩
  rwa [AddMonoidHom.comp_apply, map_mk, FreeAddCommGroup.map_of_apply, OnePoint.map_some, map_zero,
    rogersRegulator_mk_of_coe, sub_zero, rogers_one,
    show (π ^ 2 / 6 : ℝ) = π ^ 2 / 2 / (3 : ℕ) by norm_num; ring,
    AddCircle.addOrderOf_period_div (by norm_num)] at h

end extendedPreBloch

end TauCeti
