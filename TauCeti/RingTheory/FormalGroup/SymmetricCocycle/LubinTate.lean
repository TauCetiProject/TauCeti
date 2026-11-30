/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.BaseChange
public import TauCeti.RingTheory.FormalGroup.Deformation.LubinTate
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Coboundary
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.FormalGroup.Basic
import TauCeti.RingTheory.FormalGroup.LazardRing.LeadingTerm
import TauCeti.RingTheory.FormalGroup.LazardRing.Polynomial
import TauCeti.RingTheory.FormalGroup.Logarithm.Basic
import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Deformation
import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height
import TauCeti.RingTheory.MvPolynomial.FirstJet
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Canonical Lubin–Tate symmetric 2-cocycles

Following §1 of Lubin and Tate (1966), this file constructs canonical symmetric 2-cocycles
(`FormalGroup.lubinTateCocycle`) with prescribed leading Lazard cocycle over every commutative ring,
building on the general square-zero deformation cocycle theory in
`TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Deformation` and the finite-height coboundary
analysis in `TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height`.

## Main definitions and results

* `FormalGroup.lubinTateCocycle`, `TauCeti.lubinTateIndex`,
  `FormalGroup.homogeneousComponent_lubinTateCocycle`,
  `FormalGroup.sum_smul_lubinTateCocycle_eq_homDefect_𝔾ₐ_iff`,
  `FormalGroup.IsSymmetricCocycle.existsUnique_sum_smul_lubinTateCocycle_add_homDefect_𝔾ₐ`:
  Lubin–Tate Lemma 1.3, constructing canonical symmetric 2-cocycles in degree `n + 1` via
  `DualNumber LazardRing` and establishing the Lubin–Tate cocycle basis decomposition.

## References

* J. Lubin and J. Tate, *Formal moduli for one-parameter formal Lie groups*, Bull. Soc. Math.
  France 94 (1966), §1.
* M. Hazewinkel, *Formal Groups and Applications*, Academic Press (1978), §22.
-/

public section

noncomputable section

open MvPowerSeries TauCeti

namespace FormalGroup

/-! ### Canonical Lubin–Tate symmetric 2-cocycles -/

section LubinTateCocycle

open TauCeti.LazardRing

private noncomputable def shiftGeneratorHom (n : ℕ+) : LazardRing →+* DualNumber LazardRing :=
  ((TrivSqZeroExt.map (LinearMap.proj n)).toRingHom.comp
    (TauCeti.jetAlgebra generator).toRingHom).comp
    ((MvPolynomial.map (Int.castRingHom LazardRing)).comp
      (mvPolynomialEquiv.symm : LazardRing →+* MvPolynomial ℕ+ ℤ))

private theorem shiftGeneratorHom_apply_generator (n m : ℕ+) :
    shiftGeneratorHom n (generator m) =
      algebraMap LazardRing (DualNumber LazardRing) (generator m) +
        if m = n then DualNumber.eps else 0 := by
  simp only [shiftGeneratorHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    mvPolynomialEquiv_symm_generator, MvPolynomial.map_X,
    jetAlgebra_X, map_add, TrivSqZeroExt.map_inl, TrivSqZeroExt.map_inr, LinearMap.proj_apply,
    TrivSqZeroExt.algebraMap_eq_inl]
  congr 1
  by_cases h : m = n
  · subst h; simp only [Pi.single_eq_same, ite_true, DualNumber.eps]
  · simp only [Pi.single_eq_of_ne (Ne.symm h), TrivSqZeroExt.inr_zero, h, ite_false]

private theorem fst_shiftGeneratorHom (n : ℕ+) (x : LazardRing) :
    (shiftGeneratorHom n x).fst = x := by
  simp only [shiftGeneratorHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    TrivSqZeroExt.fst_map, fst_jetAlgebra, MvPolynomial.eval_map]
  exact (mvPolynomialEquiv_apply _).symm.trans (mvPolynomialEquiv.apply_symm_apply x)

private noncomputable def universalShiftSeries (n : ℕ+) : MvPowerSeries (Fin 2) LazardRing :=
  fun d ↦ (shiftGeneratorHom n (coeff d formalGroup.toPowerSeries)).snd

@[simp]
private theorem coeff_universalShiftSeries (n : ℕ+) (d : Fin 2 →₀ ℕ) :
    coeff d (universalShiftSeries n) =
      (shiftGeneratorHom n (coeff d formalGroup.toPowerSeries)).snd := (rfl)

private theorem smul_eps_map_universalShiftSeries (n : ℕ+) :
    (DualNumber.eps : DualNumber LazardRing) •
        MvPowerSeries.map (algebraMap LazardRing (DualNumber LazardRing))
          (universalShiftSeries n) =
      (formalGroup.map (shiftGeneratorHom n)).toPowerSeries -
        (formalGroup.map (algebraMap LazardRing (DualNumber LazardRing))).toPowerSeries :=
  MvPowerSeries.ext fun d ↦ TrivSqZeroExt.ext
    (by simp [FormalGroup.map_toPowerSeries, fst_shiftGeneratorHom,
      TrivSqZeroExt.algebraMap_eq_inl])
    (by simp [FormalGroup.map_toPowerSeries, TrivSqZeroExt.algebraMap_eq_inl])

private theorem le_order_universalShiftSeries (n : ℕ+) :
    (((n : ℕ) + 1 : ℕ) : ℕ∞) ≤ (universalShiftSeries n).order := by
  have hord := succ_le_order_map_sub_map (n := n)
    (φ := shiftGeneratorHom n) (ψ := algebraMap LazardRing (DualNumber LazardRing))
    fun m hm ↦ by simp [shiftGeneratorHom_apply_generator, hm.ne]
  rw [← smul_eps_map_universalShiftSeries] at hord
  refine le_order fun d hd ↦ ?_
  have hd0 := coeff_of_lt_order (hd.trans_le hord)
  exact DualNumber.eps_mul_algebraMap_injective (by simpa [coeff_smul, smul_eq_mul] using hd0)

private theorem homogeneousComponent_universalShiftSeries (n : ℕ+) :
    homogeneousComponent ((n : ℕ) + 1) (universalShiftSeries n) =
      ↑(TauCeti.lazardCocycle ((n : ℕ) + 1) LazardRing) := by
  have hcomp := homogeneousComponent_map_sub_map_eq_smul_lazardCocycle (n := n)
    (φ := shiftGeneratorHom n) (ψ := algebraMap LazardRing (DualNumber LazardRing))
    fun m hm ↦ by simp [shiftGeneratorHom_apply_generator, hm.ne]
  rw [← smul_eps_map_universalShiftSeries, shiftGeneratorHom_apply_generator] at hcomp
  simp only [ite_true, add_sub_cancel_left] at hcomp
  have h1 : (DualNumber.eps : DualNumber LazardRing) •
      MvPowerSeries.map (algebraMap LazardRing (DualNumber LazardRing))
        (homogeneousComponent ((n : ℕ) + 1) (universalShiftSeries n)) =
      (DualNumber.eps : DualNumber LazardRing) •
        MvPowerSeries.map (algebraMap LazardRing (DualNumber LazardRing))
          (TauCeti.lazardCocycle ((n : ℕ) + 1) LazardRing : MvPowerSeries (Fin 2) LazardRing) := by
    rw [map_homogeneousComponent, ← _root_.map_smul, hcomp, MvPolynomial.coe_smul,
      ← map_lazardCocycle_coe (algebraMap LazardRing (DualNumber LazardRing))]
  exact (DualNumber.eps_mul_algebraMap_injective (R := LazardRing)).comp_left
    (α := Fin 2 →₀ ℕ) h1

private noncomputable def universalLubinTateCocycle (n : ℕ+) :
    MvPowerSeries (Fin 2) LazardRing :=
  PowerSeries.subst formalGroup.toPowerSeries formalGroup.invariantDifferential *
    universalShiftSeries n

private theorem deformationCocycle_universal_shiftGeneratorHom (n : ℕ+) :
    (formalGroup.map (algebraMap LazardRing (DualNumber LazardRing))).deformationCocycle
        (formalGroup.map (shiftGeneratorHom n)) =
      (DualNumber.eps : DualNumber LazardRing) •
        MvPowerSeries.map (algebraMap LazardRing (DualNumber LazardRing))
          (universalLubinTateCocycle n) := by
  rw [deformationCocycle_def, ← smul_eps_map_universalShiftSeries, universalLubinTateCocycle,
    map_mul, PowerSeries.map_subst (.of_constantCoeff_zero formalGroup.zero_constantCoeff),
    formalGroup.map_invariantDifferential, ← FormalGroup.map_toPowerSeries, mul_smul_comm]

private theorem isSymmetricCocycle_universalLubinTateCocycle (n : ℕ+) :
    formalGroup.IsSymmetricCocycle (universalLubinTateCocycle n) := by
  let inlR := algebraMap LazardRing (DualNumber LazardRing)
  have hcoc := (formalGroup.map inlR).isSymmetricCocycle_deformationCocycle
    (formalGroup.map (shiftGeneratorHom n))
    ((pow_two _).symm.trans (TrivSqZeroExt.kerIdeal_sq LazardRing LazardRing)) fun d ↦ by
      simp only [TrivSqZeroExt.kerIdeal, RingHom.mem_ker, TrivSqZeroExt.fstHom_apply]
      simp [inlR, FormalGroup.map_toPowerSeries, fst_shiftGeneratorHom,
        TrivSqZeroExt.algebraMap_eq_inl]
  rw [deformationCocycle_universal_shiftGeneratorHom] at hcoc
  exact hcoc.of_smul_map_injective DualNumber.eps_mul_algebraMap_injective

private theorem homogeneousComponent_universalLubinTateCocycle (n : ℕ+) :
    homogeneousComponent ((n : ℕ) + 1) (universalLubinTateCocycle n) =
      ↑(TauCeti.lazardCocycle ((n : ℕ) + 1) LazardRing) := by
  rw [universalLubinTateCocycle, ← _root_.zero_add ((n : ℕ) + 1),
    homogeneousComponent_mul_of_le_order zero_le (le_order_universalShiftSeries n)]
  simp [homogeneousComponent_zero,
    PowerSeries.constantCoeff_subst_of_constantCoeff_zero formalGroup.zero_constantCoeff,
    homogeneousComponent_universalShiftSeries]

private theorem le_order_universalLubinTateCocycle (n : ℕ+) :
    (((n : ℕ) + 1 : ℕ) : ℕ∞) ≤ (universalLubinTateCocycle n).order := by
  rw [universalLubinTateCocycle]
  exact le_order_mul_of_le_right (le_order_universalShiftSeries n)

/-- **Lubin–Tate, Lemma 1.3 (canonical symmetric 2-cocycle in degree `n + 1`).** For every
commutative formal group law `F` over a commutative ring `R` and every `n : ℕ+`,
`F.lubinTateCocycle n` is a symmetric 2-cocycle of `F` without constant term, vanishing below total
degree `n + 1`, with degree-`(n + 1)` homogeneous part equal to the Lazard cocycle `C_(n + 1)`. -/
noncomputable def lubinTateCocycle {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (n : ℕ+) : MvPowerSeries (Fin 2) R :=
  MvPowerSeries.map (LazardRing.lift ⟨F, inferInstance⟩) (universalLubinTateCocycle n)

/-- `FormalGroup.lubinTateCocycle` depends only on the formal group law, not on the proof of
commutativity. -/
theorem lubinTateCocycle_congr {R : Type*} [CommRing R] {F G : FormalGroup R}
    [F.IsComm] [G.IsComm] (h : F = G) (n : ℕ+) :
    F.lubinTateCocycle n = G.lubinTateCocycle n := by
  subst h; rfl

/-- `F.lubinTateCocycle n` is a symmetric 2-cocycle of `F`. -/
theorem isSymmetricCocycle_lubinTateCocycle {R : Type*} [CommRing R] (F : FormalGroup R)
    [F.IsComm] (n : ℕ+) : F.IsSymmetricCocycle (F.lubinTateCocycle n) := by
  simpa [lubinTateCocycle, LazardRing.map_lift] using
    (isSymmetricCocycle_universalLubinTateCocycle n).map (LazardRing.lift ⟨F, inferInstance⟩)

/-- `F.lubinTateCocycle n` vanishes below total degree `n + 1`. -/
theorem le_order_lubinTateCocycle {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (n : ℕ+) : (((n : ℕ) + 1 : ℕ) : ℕ∞) ≤ (F.lubinTateCocycle n).order := by
  rw [lubinTateCocycle]
  exact (le_order_universalLubinTateCocycle n).trans (MvPowerSeries.le_order_map _)

/-- `F.lubinTateCocycle n` has zero constant coefficient. -/
@[simp]
theorem constantCoeff_lubinTateCocycle {R : Type*} [CommRing R] (F : FormalGroup R) [F.IsComm]
    (n : ℕ+) : constantCoeff (F.lubinTateCocycle n) = 0 :=
  one_le_order_iff_constCoeff_eq_zero.mp <|
    (by simp : (1 : ℕ∞) ≤ (((n : ℕ) + 1 : ℕ) : ℕ∞)).trans (F.le_order_lubinTateCocycle n)

/-- The degree-`(n + 1)` homogeneous component of `F.lubinTateCocycle n` is the Lazard cocycle
`C_(n + 1)`. -/
@[simp]
theorem homogeneousComponent_lubinTateCocycle {R : Type*} [CommRing R] (F : FormalGroup R)
    [F.IsComm] (n : ℕ+) :
    homogeneousComponent ((n : ℕ) + 1) (F.lubinTateCocycle n) =
      ↑(TauCeti.lazardCocycle ((n : ℕ) + 1) R) := by
  rw [lubinTateCocycle, ← map_homogeneousComponent, homogeneousComponent_universalLubinTateCocycle,
    map_lazardCocycle_coe]

/-- `FormalGroup.lubinTateCocycle` commutes with base change of the coefficient ring. -/
@[simp]
theorem map_lubinTateCocycle {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (F : FormalGroup R) [F.IsComm] (n : ℕ+) :
    MvPowerSeries.map f (F.lubinTateCocycle n) = (F.map f).lubinTateCocycle n := by
  rw [lubinTateCocycle, lubinTateCocycle, ← RingHom.comp_apply, ← MvPowerSeries.map_comp,
    LazardRing.lift_map]

private theorem le_order_lubinTateCocycle_index {R : Type*} [CommRing R] (F : FormalGroup R)
    [F.IsComm] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    ((p ^ (j + 1) : ℕ) : ℕ∞) ≤ (F.lubinTateCocycle (lubinTateIndex hp.one_lt j)).order := by
  simpa [coe_lubinTateIndex_add_one] using F.le_order_lubinTateCocycle (lubinTateIndex hp.one_lt j)

private theorem homogeneousComponent_lubinTateCocycle_index {R : Type*} [CommRing R]
    (F : FormalGroup R) [F.IsComm] {p : ℕ} (hp : p.Prime) (j : ℕ) :
    homogeneousComponent (p ^ (j + 1)) (F.lubinTateCocycle (lubinTateIndex hp.one_lt j)) =
      ↑((1 : R) • TauCeti.lazardCocycle (p ^ (j + 1)) R) := by
  simpa [coe_lubinTateIndex_add_one] using
    F.homogeneousComponent_lubinTateCocycle (lubinTateIndex hp.one_lt j)

/-- **Linear independence of the canonical Lubin–Tate cocycles modulo coboundaries.** Let `p` be
a prime and let `[p]_F` have order at least `pʰ`. A linear combination
`∑ j : Fin (h - 1), c j • F.lubinTateCocycle (TauCeti.lubinTateIndex hp.one_lt j.val)` is a
coboundary `F.homDefect 𝔾ₐ g` if and only if `c = 0`. -/
theorem sum_smul_lubinTateCocycle_eq_homDefect_𝔾ₐ_iff
    {R : Type*} [CommRing R] {F : FormalGroup R} [F.IsComm] {p h : ℕ} (hp : p.Prime)
    (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order) {c : Fin (h - 1) → R} :
    (∃ g : PowerSeries R,
      ∑ j : Fin (h - 1), c j • F.lubinTateCocycle (lubinTateIndex hp.one_lt j.val) =
        F.homDefect 𝔾ₐ g) ↔ c = 0 :=
  F.sum_smul_eq_homDefect_𝔾ₐ_iff hp hF (u := fun _ ↦ 1)
    (fun j ↦ F.le_order_lubinTateCocycle_index hp j.val)
    (fun j ↦ F.homogeneousComponent_lubinTateCocycle_index hp j.val)
    (fun _ ↦ isUnit_one)

/-- **Canonical Lubin–Tate decomposition of symmetric 2-cocycles.** Let `p` be a prime with `p = 0`
in `R`, and let `F` be a commutative formal group law over `R` whose `p`-series has order at least
`pʰ` and a unit coefficient of `X^(pʰ)`. Then every symmetric 2-cocycle `Φ` of `F` without constant
term decomposes as
`∑ j : Fin (h - 1), c j • F.lubinTateCocycle (TauCeti.lubinTateIndex hp.one_lt j.val) +`
`F.homDefect 𝔾ₐ g`
for a *unique* tuple `c : Fin (h - 1) → R` and some power series `g` without constant term. -/
theorem IsSymmetricCocycle.existsUnique_sum_smul_lubinTateCocycle_add_homDefect_𝔾ₐ
    {R : Type*} [CommRing R] {F : FormalGroup R} [F.IsComm] {p h : ℕ} (hp : p.Prime)
    (hpR : (p : R) = 0) (hF : ((p ^ h : ℕ) : ℕ∞) ≤ (F.nsmulSeries p).order)
    (hv : IsUnit (PowerSeries.coeff (p ^ h) (F.nsmulSeries p)))
    {Φ : MvPowerSeries (Fin 2) R} (hΦ : F.IsSymmetricCocycle Φ) (hΦ₀ : constantCoeff Φ = 0) :
    ∃! c : Fin (h - 1) → R, ∃ g : PowerSeries R, PowerSeries.constantCoeff g = 0 ∧
      Φ = ∑ j : Fin (h - 1), c j • F.lubinTateCocycle (lubinTateIndex hp.one_lt j.val) +
        F.homDefect 𝔾ₐ g :=
  hΦ.existsUnique_sum_smul_add_homDefect_𝔾ₐ hp hpR hF hv (u := fun _ ↦ 1)
    (fun j ↦ F.isSymmetricCocycle_lubinTateCocycle (lubinTateIndex hp.one_lt j.val))
    (fun j ↦ F.le_order_lubinTateCocycle_index hp j.val)
    (fun j ↦ F.homogeneousComponent_lubinTateCocycle_index hp j.val)
    (fun _ ↦ isUnit_one) hΦ₀

end LubinTateCocycle

end FormalGroup
