/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.FormalGroup.BaseChange
public import TauCeti.RingTheory.FormalGroup.LazardRing.LubinTateIndex
public import TauCeti.RingTheory.FormalGroup.LazardRing.Polynomial
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Coboundary
public import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Deformation
import Mathlib.Algebra.DualNumber
import Mathlib.Algebra.TrivSqZeroExt.Ideal
import Mathlib.RingTheory.MvPowerSeries.Evaluation
import TauCeti.Algebra.DualNumber.Basic
import TauCeti.RingTheory.FormalGroup.Deformation.LubinTate
import TauCeti.RingTheory.FormalGroup.LazardRing.LeadingTerm
import TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.MvPowerSeries.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.Coeff
import TauCeti.RingTheory.MvPowerSeries.Order
import TauCeti.RingTheory.PowerSeries.Substitution

/-!
# Canonical Lubin–Tate symmetric 2-cocycles

Following §1 of Lubin and Tate (1966), this file constructs canonical symmetric 2-cocycles
(`FormalGroup.lubinTateCocycle`) with prescribed leading Lazard cocycle over every commutative ring,
building on the general square-zero deformation cocycle theory in
`TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Deformation` and the finite-height coboundary
analysis in `TauCeti.RingTheory.FormalGroup.SymmetricCocycle.Height`. It also computes the
deformation cocycle of a square-zero change of Lazard coordinates in terms of the canonical
cocycles (`FormalGroup.deformationCocycle_map_of_sub_generator_mem`).

## Main definitions and results

* `FormalGroup.lubinTateCocycle`,
  `FormalGroup.homogeneousComponent_lubinTateCocycle`,
  `FormalGroup.sum_smul_lubinTateCocycle_eq_homDefect_𝔾ₐ_iff`,
  `FormalGroup.IsSymmetricCocycle.existsUnique_sum_smul_lubinTateCocycle_add_homDefect_𝔾ₐ`:
  Lubin–Tate Lemma 1.3, constructing canonical symmetric 2-cocycles in degree `n + 1` via
  `DualNumber LazardRing` and establishing the Lubin–Tate cocycle basis decomposition.
* `FormalGroup.deformationCocycle_map_of_sub_generator_mem`: expresses the deformation cocycle
  comparing two square-zero-close homomorphisms out of the Lazard ring as a linear combination of
  canonical Lubin–Tate cocycles.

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

private noncomputable def shiftGeneratorDualEval :
    MvPowerSeries (Fin (2 - 1)) LazardRing →ₐ[LazardRing] DualNumber LazardRing :=
  let : UniformSpace LazardRing := ⊥
  have : DiscreteUniformity LazardRing := ⟨rfl⟩
  let : UniformSpace (DualNumber LazardRing) := ⊥
  have : DiscreteUniformity (DualNumber LazardRing) := ⟨rfl⟩
  have : ContinuousSMul LazardRing (DualNumber LazardRing) := ⟨continuous_of_discreteTopology⟩
  MvPowerSeries.aeval (R := LazardRing)
    ⟨fun _ ↦ (DualNumber.isNilpotent_eps (R := LazardRing)).isTopologicallyNilpotent, by simp⟩

private theorem shiftGeneratorDualEval_X (i : Fin (2 - 1)) :
    shiftGeneratorDualEval (X i) = DualNumber.eps := by
  let : UniformSpace LazardRing := ⊥
  have : DiscreteUniformity LazardRing := ⟨rfl⟩
  let : UniformSpace (DualNumber LazardRing) := ⊥
  have : DiscreteUniformity (DualNumber LazardRing) := ⟨rfl⟩
  have : ContinuousSMul LazardRing (DualNumber LazardRing) := ⟨continuous_of_discreteTopology⟩
  dsimp only [shiftGeneratorDualEval]
  rw [← MvPolynomial.coe_X]
  exact (aeval_coe _ (MvPolynomial.X i)).trans (MvPolynomial.aeval_X _ i)

private noncomputable def shiftGeneratorHom (n : ℕ+) : LazardRing →+* DualNumber LazardRing :=
  shiftGeneratorDualEval.toRingHom.comp
    (LazardRing.lift ⟨LazardRing.formalGroup.lubinTateLaw (Nat.succ_lt_succ n.pos) 2,
      inferInstance⟩)

private theorem shiftGeneratorHom_apply_generator (n m : ℕ+) :
    shiftGeneratorHom n (generator m) =
      algebraMap LazardRing (DualNumber LazardRing) (generator m) +
        if m = n then DualNumber.eps else 0 := by
  have hlt : lubinTateIndex (Nat.succ_lt_succ n.pos) (0 : Fin (2 - 1)) = n :=
    PNat.coe_injective (by rw [coe_lubinTateIndex, Fin.val_zero, Nat.zero_add, pow_one,
      Nat.succ_sub_one])
  have hlid : LazardRing.lift ⟨LazardRing.formalGroup, inferInstance⟩ =
      RingHom.id LazardRing := hom_ext (by simp)
  rw [shiftGeneratorHom, RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom]
  by_cases h : m = n
  · subst h
    have hgen := lift_lubinTateLaw_generator_lubinTateIndex formalGroup (Nat.succ_lt_succ m.pos)
      (h := 2) 0
    rw [hlt] at hgen
    rw [hgen, map_add, hlid, RingHom.id_apply, c_eq_algebraMap, AlgHom.commutes,
      shiftGeneratorDualEval_X, ite_eq_left rfl]
  · have hn : ∀ i : Fin (2 - 1), lubinTateIndex (Nat.succ_lt_succ n.pos) i ≠ m := fun i ↦ by
      rw [Fin.ext (by omega : i.val = (0 : Fin (2 - 1)).val), hlt]; exact Ne.symm h
    rw [lift_lubinTateLaw_generator_of_forall_ne formalGroup (Nat.succ_lt_succ n.pos) hn,
      hlid, RingHom.id_apply, c_eq_algebraMap, AlgHom.commutes, ite_eq_right h, _root_.add_zero]

private theorem fst_shiftGeneratorHom (n : ℕ+) (x : LazardRing) :
    (shiftGeneratorHom n x).fst = x := by
  have hcomp :
      (TrivSqZeroExt.fstHom LazardRing LazardRing LazardRing).toRingHom.comp
        (shiftGeneratorHom n) = RingHom.id LazardRing :=
    ringHom_ext fun m ↦ by
      simp only [RingHom.comp_apply, shiftGeneratorHom_apply_generator, RingHom.id_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, TrivSqZeroExt.fstHom_apply,
        TrivSqZeroExt.fst_add, TrivSqZeroExt.algebraMap_eq_inl, TrivSqZeroExt.fst_inl]
      split_ifs <;> simp
  exact RingHom.congr_fun hcomp x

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
a prime and `[p]_F` have order at least `pʰ`. A linear combination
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

private theorem deformationCocycle_map_of_single_generator_mem {A : Type*} [CommRing A]
    {I : Ideal A} (hI : I * I = ⊥) {φ ψ : LazardRing →+* A} (n : ℕ+)
    (hagree : ∀ m, m ≠ n → φ (generator m) = ψ (generator m))
    (hd : φ (generator n) - ψ (generator n) ∈ I) :
    (formalGroup.map ψ).deformationCocycle (formalGroup.map φ) =
      (φ (generator n) - ψ (generator n)) • (formalGroup.map ψ).lubinTateCocycle n := by
  let : Algebra LazardRing A := ψ.toAlgebra
  let χ : DualNumber LazardRing →+* A :=
    (DualNumber.lift ⟨(Algebra.ofId LazardRing A, φ (generator n) - ψ (generator n)),
      Ideal.mul_eq_zero_of_mul_eq_bot hI hd hd, fun _ ↦ Commute.all _ _⟩).toRingHom
  have hχ_inl : χ.comp (algebraMap LazardRing (DualNumber LazardRing)) = ψ :=
    RingHom.ext fun x ↦ by
      simp [χ, RingHom.algebraMap_toAlgebra]
  have hχ_shift : χ.comp (shiftGeneratorHom n) = φ :=
    ringHom_ext fun m ↦ by
      rw [RingHom.comp_apply, shiftGeneratorHom_apply_generator, map_add]
      by_cases hm : m = n
      · subst hm
        rw [ite_eq_left rfl, ← RingHom.comp_apply, hχ_inl]
        have hε : χ DualNumber.eps = φ (generator m) - ψ (generator m) := by simp [χ]
        rw [hε, add_sub_cancel]
      · rw [ite_eq_right hm, map_zero, _root_.add_zero, ← RingHom.comp_apply, hχ_inl, hagree m hm]
  have hl : LazardRing.lift ⟨formalGroup.map ψ, inferInstance⟩ = ψ := by
    rw [LazardRing.lift_map,
      show LazardRing.lift ⟨formalGroup, inferInstance⟩ = RingHom.id _ from hom_ext (by simp),
      RingHom.comp_id]
  have hmap := congrArg (MvPowerSeries.map χ) (deformationCocycle_universal_shiftGeneratorHom n)
  rw [map_deformationCocycle, FormalGroup.map_comp, FormalGroup.map_comp, hχ_inl, hχ_shift,
    MvPowerSeries.map_smul_ringHom, ← RingHom.comp_apply, ← MvPowerSeries.map_comp, hχ_inl] at hmap
  simpa [χ, lubinTateCocycle, hl] using hmap

/-- **Deformation cocycle of a square-zero Lazard coordinate perturbation.** If two ring
homomorphisms `φ, ψ : LazardRing →+* A` agree on all generators outside a finite set `s` and
differ by elements of a square-zero ideal `I` (`I * I = ⊥`) on `s`, then the deformation cocycle
of `LazardRing.formalGroup.map φ` relative to `LazardRing.formalGroup.map ψ` is
`∑ m ∈ s, (φ (generator m) - ψ (generator m)) •`
`(LazardRing.formalGroup.map ψ).lubinTateCocycle m`. -/
theorem deformationCocycle_map_of_sub_generator_mem {A : Type*} [CommRing A]
    {I : Ideal A} (hI : I * I = ⊥) {φ ψ : LazardRing →+* A} (s : Finset ℕ+)
    (hagree : ∀ m ∉ s, φ (generator m) = ψ (generator m))
    (hmem : ∀ m ∈ s, φ (generator m) - ψ (generator m) ∈ I) :
    (formalGroup.map ψ).deformationCocycle (formalGroup.map φ) =
      ∑ m ∈ s, (φ (generator m) - ψ (generator m)) •
        (formalGroup.map ψ).lubinTateCocycle m := by
  classical
  induction s using Finset.induction_on generalizing φ with
  | empty =>
    have hφψ : φ = ψ := ringHom_ext fun m ↦ hagree m (Finset.notMem_empty m)
    subst hφψ; simp
  | insert a s ha ih =>
    let θ : LazardRing →+* A :=
      homEquiv.symm fun m ↦ if m = a then ψ (generator a) else φ (generator m)
    have hθ_agree_ψ : ∀ m ∉ s, θ (generator m) = ψ (generator m) := fun m hm ↦ by
      simp only [θ, homEquiv_symm_apply_generator]
      split_ifs with hma
      · rw [hma]
      · exact hagree m (by simp [hma, hm])
    have hθ_mem : ∀ m ∈ s, θ (generator m) - ψ (generator m) ∈ I := fun m hm ↦ by
      have hma : m ≠ a := fun h ↦ ha (h ▸ hm)
      simpa [θ, hma] using hmem m (Finset.mem_insert_of_mem hm)
    have hφ_agree_θ : ∀ m, m ≠ a → φ (generator m) = θ (generator m) := fun m hm ↦ by
      simp [θ, hm]
    have hφ_diff_a : φ (generator a) - θ (generator a) = φ (generator a) - ψ (generator a) := by
      simp [θ]
    have hθψ_coc := ih hθ_agree_ψ hθ_mem
    have hφθ_coc := deformationCocycle_map_of_single_generator_mem hI a hφ_agree_θ
      (hφ_diff_a ▸ hmem a (Finset.mem_insert_self a s))
    rw [hφ_diff_a] at hφθ_coc
    have hmk_θψ : (Ideal.Quotient.mk I).comp θ = (Ideal.Quotient.mk I).comp ψ :=
      ringHom_ext fun m ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq]
        by_cases hms : m ∈ s
        · exact hθ_mem m hms
        · rw [hθ_agree_ψ m hms, sub_self]; exact I.zero_mem
    have hmk_φθ : (Ideal.Quotient.mk I).comp φ = (Ideal.Quotient.mk I).comp θ :=
      ringHom_ext fun m ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, Ideal.Quotient.eq]
        by_cases hma : m = a
        · subst hma; rw [hφ_diff_a]; exact hmem m (Finset.mem_insert_self m s)
        · rw [hφ_agree_θ m hma, sub_self]; exact I.zero_mem
    have hθψ_law : ∀ d, coeff d ((formalGroup.map θ).toPowerSeries -
        (formalGroup.map ψ).toPowerSeries) ∈ I := fun d ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub,
        ← FormalGroup.map_toPowerSeries, ← FormalGroup.map_toPowerSeries,
        FormalGroup.map_comp, FormalGroup.map_comp, hmk_θψ, sub_self, map_zero]
    have hφθ_law : ∀ d, coeff d ((formalGroup.map φ).toPowerSeries -
        (formalGroup.map θ).toPowerSeries) ∈ I := fun d ↦ by
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub,
        ← FormalGroup.map_toPowerSeries, ← FormalGroup.map_toPowerSeries,
        FormalGroup.map_comp, FormalGroup.map_comp, hmk_φθ, sub_self, map_zero]
    have hsmul_a :
        (φ (generator a) - ψ (generator a)) • (formalGroup.map θ).lubinTateCocycle a =
          (φ (generator a) - ψ (generator a)) • (formalGroup.map ψ).lubinTateCocycle a := by
      rw [← sub_eq_zero, ← smul_sub, smul_eq_C_mul]
      refine MvPowerSeries.mul_eq_zero_of_coeff_mem hI
        (fun d ↦ by
          by_cases hd : d = 0
          · subst hd; simpa using hmem a (Finset.mem_insert_self a s)
          · simp [coeff_C, hd])
        fun d ↦ ?_
      have heq : (formalGroup.map θ).map (Ideal.Quotient.mk I) =
          (formalGroup.map ψ).map (Ideal.Quotient.mk I) := by
        rw [FormalGroup.map_comp, FormalGroup.map_comp, hmk_θψ]
      rw [← Ideal.Quotient.eq_zero_iff_mem, ← coeff_map, map_sub, map_lubinTateCocycle,
        map_lubinTateCocycle, lubinTateCocycle_congr heq, sub_self, map_zero]
    rw [deformationCocycle_trans hI hθψ_law hφθ_law, hθψ_coc, hφθ_coc, hsmul_a,
      Finset.sum_insert ha, add_comm]
    congr 1
    exact Finset.sum_congr rfl fun m hm ↦ by rw [hφ_agree_θ m (fun h ↦ ha (h ▸ hm))]

end LubinTateCocycle

end FormalGroup
