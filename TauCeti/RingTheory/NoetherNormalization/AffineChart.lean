/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import TauCeti.RingTheory.NoetherNormalization.Cone
import TauCeti.RingTheory.MvPolynomial.Homogeneous.Basic

/-!
# Affine charts and specialization on the homogeneous cone of a tuple

For a commutative `k`-algebra `A` and a tuple `g : ι → A` with a unit entry `g i`, scaling by
`(g i)⁻¹` normalizes the `i`-th coordinate to `1`, defining `TauCeti.coneChartEval k g hg` and the
*affine chart coordinate ring*
`TauCeti.ConeAffineChart k g hg := MvPolynomial ι k ⧸ RingHom.ker (coneChartEval k g hg)`.

The chart specializes uniquely (`ConeAffineChart.specialize`, `specialize_unique`) to every tuple
`w : ι → B` on the homogeneous cone `TauCeti.LiesOnCone k g` with `w i` a unit, and specializing to
`g` itself is an injective `k`-algebra embedding into `A` (`specialize_self_injective`). Lifting via
`TauCeti.coneChartHomogenize` represents every chart element up to a unit on all specializations
(`associated_aeval_coneChartHomogenize_out`), spreading basic open nonvanishing conditions out to
homogeneous unit conditions on the cone (`exists_homogeneous_isUnit_specialize`).

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, GTM 150, Springer,
  1995, Chapter 13.
* R. Hartshorne, *Algebraic Geometry*, GTM 52, Springer, 1977, Chapter I, Section 2.

## Provenance

* Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
  `72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
  `src/Lib/Cohomology/PointClass/NoetherNormalization.lean` (declarations
  `New.Variety.IsCoordsWithUnit.exists_universal_chart` and
  `New.Variety.IsCoordsWithUnit.exists_mem_open_of_isUnit`).
-/

public section

open MvPolynomial

namespace TauCeti

section Semiring
variable (k : Type*) {ι A : Type*} [CommSemiring k] [CommSemiring A] [Algebra k A]

/-- The `k`-algebra evaluation at `(g i)⁻¹ • g` on the affine chart `X i = 1`. -/
noncomputable def coneChartEval (g : ι → A) {i : ι} (hg : IsUnit (g i)) :
    MvPolynomial ι k →ₐ[k] A :=
  aeval ((↑(hg.unit⁻¹) : A) • g)

variable {k}

@[simp]
theorem coneChartEval_X (g : ι → A) {i : ι} (hg : IsUnit (g i)) (l : ι) :
    coneChartEval k g hg (X l) = (↑(hg.unit⁻¹) : A) * g l := by simp [coneChartEval]

/-- Homogenizing `P` with respect to `X i` in degree `P.totalDegree`. -/
noncomputable def coneChartHomogenize (i : ι) (P : MvPolynomial ι k) : MvPolynomial ι k :=
  ∑ n ∈ Finset.range (P.totalDegree + 1), X i ^ (P.totalDegree - n) * homogeneousComponent n P

/-- `coneChartHomogenize i P` is homogeneous of degree `P.totalDegree`. -/
theorem isHomogeneous_coneChartHomogenize (i : ι) (P : MvPolynomial ι k) :
    (coneChartHomogenize i P).IsHomogeneous P.totalDegree := by
  refine IsHomogeneous.sum _ _ _ fun n hn ↦ ?_
  have hle : n ≤ P.totalDegree := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  simpa [Nat.sub_add_cancel hle] using
    ((isHomogeneous_X k i).pow (P.totalDegree - n)).mul (homogeneousComponent_isHomogeneous n P)

/-- Evaluating `coneChartHomogenize i P` at `w` (with `w i` a unit) is associated to evaluating `P`
at `(w i)⁻¹ • w`. -/
theorem associated_aeval_coneChartHomogenize {w : ι → A} {i : ι} (hwi : IsUnit (w i))
    (P : MvPolynomial ι k) :
    Associated (aeval w (coneChartHomogenize i P)) (coneChartEval k w hwi P) := by
  have h_eval : coneChartEval k w hwi (coneChartHomogenize i P) = coneChartEval k w hwi P := by
    conv_rhs => rw [← MvPolynomial.sum_homogeneousComponent P]
    rw [coneChartHomogenize, map_sum, map_sum]
    exact Finset.sum_congr rfl fun n _ ↦ by simp [map_mul, map_pow]
  refine ⟨hwi.unit⁻¹ ^ P.totalDegree, ?_⟩
  rw [← h_eval, coneChartEval, (isHomogeneous_coneChartHomogenize i P).aeval_smul_of_algebra,
    smul_eq_mul, mul_comm, Units.val_pow_eq_pow_val]

end Semiring

section Ring
variable (k : Type*) {ι A : Type*} [CommRing k] [CommRing A] [Algebra k A]

/-- The coordinate ring of the standard affine chart `X i = 1` of the homogeneous cone of `g`. -/
abbrev ConeAffineChart (g : ι → A) {i : ι} (hg : IsUnit (g i)) : Type _ :=
  MvPolynomial ι k ⧸ RingHom.ker (coneChartEval k g hg)

variable {k}
namespace ConeAffineChart

/-- The `l`-th coordinate generator `⟦X l⟧` of `ConeAffineChart k g hg`. -/
noncomputable def coord (g : ι → A) {i : ι} (hg : IsUnit (g i)) (l : ι) :
    ConeAffineChart k g hg := Ideal.Quotient.mk _ (X l)

section Specialize
variable {B : Type*} [CommRing B] [Algebra k B] {g : ι → A} {i : ι} (hg : IsUnit (g i))
  {w : ι → B} (hw : LiesOnCone k g w) (hwi : IsUnit (w i))

/-- Specialization of `ConeAffineChart k g hg` to `w : ι → B` on the cone of `g` with `w i` a unit,
sending `⟦P⟧` to `P ((w i)⁻¹ • w)`. -/
noncomputable def specialize : ConeAffineChart k g hg →ₐ[k] B :=
  Ideal.Quotient.liftₐ _ (coneChartEval k w hwi) fun P hP ↦
    (associated_aeval_coneChartHomogenize hwi P).eq_zero_iff.mp <|
      (liesOnCone_iff.mp hw) _ _ (isHomogeneous_coneChartHomogenize i P) <|
        (associated_aeval_coneChartHomogenize hg P).eq_zero_iff.mpr hP

@[simp]
theorem specialize_mk (P : MvPolynomial ι k) :
    specialize hg hw hwi (Ideal.Quotient.mk _ P) = coneChartEval k w hwi P :=
  Ideal.Quotient.lift_mk _ _ _

@[simp]
theorem specialize_coord (l : ι) :
    specialize hg hw hwi (coord g hg l) = (↑(hwi.unit⁻¹) : B) * w l := by
  rw [coord, specialize_mk, coneChartEval_X]

/-- Scaling the specialized coordinates by `w i` recovers `w`. -/
theorem smul_specialize_coord : w i • (specialize hg hw hwi ∘ coord g hg) = w := by
  ext l; simp [← mul_assoc]

/-- Any `k`-algebra map `φ` whose coordinates scale by `w i` to `w` equals `specialize`. -/
theorem specialize_unique {φ : ConeAffineChart k g hg →ₐ[k] B}
    (hφ : w i • (φ ∘ coord g hg) = w) : φ = specialize hg hw hwi := by
  refine AlgHom.ext fun d ↦ Quotient.inductionOn d fun P ↦ ?_
  have hcomp : φ.comp (Ideal.Quotient.mkₐ k _) = coneChartEval k w hwi := by
    refine MvPolynomial.algHom_ext fun l ↦ ?_
    calc
      φ (coord g hg l) = (↑(hwi.unit⁻¹) : B) * (w i * φ (coord g hg l)) := by
        rw [← mul_assoc, hwi.val_inv_mul, one_mul]
      _ = (↑(hwi.unit⁻¹) : B) * w l := congrArg _ (congrFun hφ l)
      _ = coneChartEval k w hwi (X l) := (coneChartEval_X w hwi l).symm
  exact (AlgHom.congr_fun hcomp P).trans (specialize_mk hg hw hwi P).symm

/-- On every specialization `w` with `w i` a unit, `aeval w (coneChartHomogenize i d.out)` is
associated to `specialize hg hw hwi d`. -/
theorem associated_aeval_coneChartHomogenize_out (d : ConeAffineChart k g hg) :
    Associated (aeval w (coneChartHomogenize i d.out)) (specialize hg hw hwi d) := by
  conv_rhs => rw [← Quotient.out_eq d]
  exact associated_aeval_coneChartHomogenize hwi d.out

end Specialize

/-- Specializing `ConeAffineChart k g hg` to `g` itself is an injective `k`-algebra map into `A`. -/
theorem specialize_self_injective {g : ι → A} {i : ι} (hg : IsUnit (g i)) :
    Function.Injective (specialize (k := k) hg (liesOnCone_refl g) hg) :=
  (injective_iff_map_eq_zero _).mpr fun d hd ↦
    Quotient.inductionOn d (fun _ hP ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hP) hd

/-- **Spreading out basic open loci on a cone.** For nonzero `b : ConeAffineChart k g hg`,
`P = coneChartHomogenize i b.out * X i` is homogeneous, does not vanish at `g`, and for every `w`
on the cone of `g` where `aeval w P` is a unit, both `w i` and `specialize hg hw hwi b` are
units. -/
theorem exists_homogeneous_isUnit_specialize {g : ι → A} {i : ι} (hg : IsUnit (g i))
    {b : ConeAffineChart k g hg} (hb : b ≠ 0) :
    ∃ (P : MvPolynomial ι k) (n : ℕ), P.IsHomogeneous n ∧ aeval g P ≠ 0 ∧
      ∀ {C : Type*} [CommRing C] [Algebra k C] {w : ι → C} (hw : LiesOnCone k g w),
        IsUnit (aeval w P) → ∃ hwi : IsUnit (w i), IsUnit (specialize hg hw hwi b) := by
  refine ⟨coneChartHomogenize i b.out * X i, b.out.totalDegree + 1,
    (isHomogeneous_coneChartHomogenize i b.out).mul (isHomogeneous_X k i), ?_, fun hw hP ↦ ?_⟩
  · rw [map_mul, aeval_X]
    have h_ne : specialize hg (liesOnCone_refl g) hg b ≠ 0 :=
      fun h ↦ hb (specialize_self_injective hg (h.trans (map_zero _).symm))
    have h_assoc := associated_aeval_coneChartHomogenize_out hg (liesOnCone_refl g) hg b
    exact fun h ↦ (h_assoc.ne_zero_iff.mpr h_ne) (hg.mul_left_eq_zero.mp h)
  · rw [map_mul, aeval_X, IsUnit.mul_iff] at hP
    exact ⟨hP.right,
      (associated_aeval_coneChartHomogenize_out hg hw hP.right b).isUnit_iff.mp hP.left⟩

end ConeAffineChart
end Ring
end TauCeti
