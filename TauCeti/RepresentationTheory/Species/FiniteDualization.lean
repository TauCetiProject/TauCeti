/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Logic.Function.Iterate
public import TauCeti.RepresentationTheory.Species.BimoduleDual
public import TauCeti.RingTheory.Length.Free
import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix

/-!
# Finite dualization and ranks of iterated duals of a species arrow

Finite dualization is invariant under semilinear isomorphisms and passes to
both duals. For an arrow with a positive semilinear left-dual period, finite
right dimension throughout one period implies finiteness on both sides of all iterated
duals. For a period of length `m`, `rightDualIterateIsoOfLeftDualPeriod`
identifies the `k`th right dual with the `(m - 1) * k`th left dual under these
hypotheses. The finite test uses this isomorphism to cover the right-dual orbit.

For an arrow of finite length over a common central ring, passing to the right dual
preserves that length and exchanges the two ranks. Thus the left ranks of successive
right duals alternate, even without a chosen period.

## References

The finite dualization condition is from P. Dowbor, C. M. Ringel and
D. Simson, *Hereditary artinian rings of finite representation type*,
LNM 832 (1980), §1, pp. 232–233.
-/

public section

namespace TauCeti.Species.Arrow

universe u

open _root_.Module in
/-- Over a common central ring, the right dual of an arrow of finite length
again has finite length and exchanges the left and right ranks. -/
theorem isFiniteLength_and_finrank_rightDual (M : Arrow.{u}) (k : Type*) [CommRing k]
    [Algebra k M.left] [Algebra k M.right] [Module k M.carrier]
    [IsScalarTower k M.left M.carrier] [IsScalarTower k M.rightᵐᵒᵖ M.carrier]
    (hf : IsFiniteLength k M.carrier) :
    letI := M.rightDual.rightModule
    IsFiniteLength k M.rightDual.carrier ∧
      finrank M.rightDual.left M.rightDual.carrier = finrank M.rightᵐᵒᵖ M.carrier ∧
      finrank M.rightDual.rightᵐᵒᵖ M.rightDual.carrier = finrank M.left M.carrier := by
  have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
  let := M.rightDual.rightModule
  have := Module.Finite.of_restrictScalars_finite k M.rightᵐᵒᵖ M.carrier
  have := OppositeDual.rightDualModule_isScalarTower M.left M.right M.carrier k
  have hrank : Module.rank M.rightDual.left M.rightDual.carrier =
      Module.rank M.rightᵐᵒᵖ M.carrier := by
    simpa only [Cardinal.lift_id] using rank_linearMap_self M.rightᵐᵒᵖ M.right M.carrier
  -- Compare lengths over the ground ring via the source division ring.
  have hlength : Module.length k M.rightDual.carrier = Module.length k M.carrier := by
    rw [length_eq_rank_mul_length_of_free k M.rightDual.left M.rightDual.carrier, hrank,
      length_eq_rank_mul_length_of_free k M.rightᵐᵒᵖ M.carrier,
      ← (MulOpposite.opLinearEquiv k (M := M.right)).length_eq]
  have hfinite := Module.length_ne_top_iff.mpr hf
  have hfDual : IsFiniteLength k M.rightDual.carrier := by
    rwa [← Module.length_ne_top_iff, hlength]
  have hleft : finrank M.rightDual.left M.rightDual.carrier =
      finrank M.rightᵐᵒᵖ M.carrier := by
    simpa only [finrank] using congrArg Cardinal.toNat hrank
  refine ⟨hfDual, hleft, ?_⟩
  rcases subsingleton_or_nontrivial M.carrier with h | h
  · simp [finrank_eq_zero_of_subsingleton]
  -- A nonzero arrow forces the endpoint weight to be positive, so we can cancel it.
  have hp := ENat.toNat_pos Module.length_pos.ne' hfinite
  have hdim := congrArg ENat.toNat hlength
  rw [toNat_length_eq_finrank_mul_of_free k M.left M.carrier] at hp hdim
  apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_mul_pos_left hp)
  rw [toNat_length_eq_finrank_mul_of_free k M.leftᵐᵒᵖ M.rightDual.carrier,
    ← (MulOpposite.opLinearEquiv k (M := M.left)).length_eq] at hdim
  exact hdim

open _root_.Module in
/-- For an arrow of finite length over a common central ring, the left ranks
of its successive right duals alternate between its left and right dimensions. -/
theorem finiteLeft_and_finrank_rightDualIterate (M : Arrow.{u}) (k : Type*) [CommRing k]
    [Algebra k M.left] [Algebra k M.right] [Module k M.carrier]
    [IsScalarTower k M.left M.carrier] [IsScalarTower k M.rightᵐᵒᵖ M.carrier]
    (hf : IsFiniteLength k M.carrier) (n : ℕ) :
    (rightDual^[n] M).FiniteLeft ∧
      finrank (rightDual^[n] M).left (rightDual^[n] M).carrier =
        if Even n then finrank M.left M.carrier else finrank M.rightᵐᵒᵖ M.carrier := by
  induction n generalizing M with
  | zero =>
    have := (isFiniteLength_iff_isNoetherian_isArtinian.mp hf).1
    rw [Function.iterate_zero_apply]
    exact ⟨M.finiteLeft_def.mpr (Module.Finite.of_restrictScalars_finite k _ _), by simp⟩
  | succ n ih =>
    let := M.rightDual.rightModule
    have := OppositeDual.rightDualModule_isScalarTower M.left M.right M.carrier k
    obtain ⟨hf', hleft, hright⟩ := M.isFiniteLength_and_finrank_rightDual k hf
    rw [Function.iterate_succ_apply]
    simpa only [Nat.even_add_one, ite_not, hleft, hright] using ih M.rightDual hf'

/-- An arrow has finite dualization if every left and every right dual iterate
is finite-dimensional on both sides, including the arrow itself. -/
def HasFiniteDualization (X : Arrow.{u}) : Prop :=
  (∀ k : ℕ, (leftDual^[k] X).FiniteLeft ∧ (leftDual^[k] X).FiniteRight) ∧
    (∀ k : ℕ, (rightDual^[k] X).FiniteLeft ∧ (rightDual^[k] X).FiniteRight)

variable {X : Arrow.{u}} {m : ℕ}

/-- Finite dualization is finiteness on both sides throughout both dual orbits. -/
theorem hasFiniteDualization_def (X : Arrow.{u}) : X.HasFiniteDualization ↔
    (∀ k : ℕ, (leftDual^[k] X).FiniteLeft ∧ (leftDual^[k] X).FiniteRight) ∧
      (∀ k : ℕ, (rightDual^[k] X).FiniteLeft ∧ (rightDual^[k] X).FiniteRight) := Iff.rfl

/-- Finiteness on both sides of every dual iterate gives finite dualization. -/
theorem HasFiniteDualization.intro
    (hL : ∀ k : ℕ, (leftDual^[k] X).FiniteLeft ∧ (leftDual^[k] X).FiniteRight)
    (hR : ∀ k : ℕ, (rightDual^[k] X).FiniteLeft ∧ (rightDual^[k] X).FiniteRight) :
    X.HasFiniteDualization := (hasFiniteDualization_def X).mpr ⟨hL, hR⟩

/-- Each left dual iterate of an arrow with finite dualization is left finite. -/
theorem HasFiniteDualization.finiteLeft_leftDualIterate (h : X.HasFiniteDualization) (k : ℕ) :
    (leftDual^[k] X).FiniteLeft := ((hasFiniteDualization_def X).mp h |>.1 k).1

/-- Each left dual iterate of an arrow with finite dualization is right finite. -/
theorem HasFiniteDualization.finiteRight_leftDualIterate (h : X.HasFiniteDualization) (k : ℕ) :
    (leftDual^[k] X).FiniteRight := ((hasFiniteDualization_def X).mp h |>.1 k).2

/-- Each right dual iterate of an arrow with finite dualization is left finite. -/
theorem HasFiniteDualization.finiteLeft_rightDualIterate (h : X.HasFiniteDualization) (k : ℕ) :
    (rightDual^[k] X).FiniteLeft := ((hasFiniteDualization_def X).mp h |>.2 k).1

/-- Each right dual iterate of an arrow with finite dualization is right finite. -/
theorem HasFiniteDualization.finiteRight_rightDualIterate (h : X.HasFiniteDualization) (k : ℕ) :
    (rightDual^[k] X).FiniteRight := ((hasFiniteDualization_def X).mp h |>.2 k).2

/-- An arrow with finite dualization is left finite. -/
theorem HasFiniteDualization.finiteLeft (h : X.HasFiniteDualization) : X.FiniteLeft := by
  simpa only [Function.iterate_zero_apply] using h.finiteLeft_leftDualIterate 0

/-- An arrow with finite dualization is right finite. -/
theorem HasFiniteDualization.finiteRight (h : X.HasFiniteDualization) : X.FiniteRight := by
  simpa only [Function.iterate_zero_apply] using h.finiteRight_leftDualIterate 0

namespace Iso

variable {Y Z : Arrow}

-- Both recursions use the defining equation f^[k + 1] X = f (f^[k] X).
-- Taking the outermost dual last avoids casts in the identity and composition laws.

/-- Transport a semilinear isomorphism through repeated left dualization. -/
def leftDualIterate {X Y : Arrow} (e : X.Iso Y) :
    (k : ℕ) → (Arrow.leftDual^[k] X).Iso (Arrow.leftDual^[k] Y)
  | 0 => e
  | k + 1 => (leftDualIterate e k).leftDual

@[simp]
theorem leftDualIterate_zero (e : X.Iso Y) : e.leftDualIterate 0 = e := (rfl)

@[simp]
theorem leftDualIterate_succ (e : X.Iso Y) (k : ℕ) :
    e.leftDualIterate (k + 1) = (e.leftDualIterate k).leftDual := (rfl)

@[simp]
theorem leftDualIterate_refl (X : Arrow) (k : ℕ) :
    (refl X).leftDualIterate k = refl (Arrow.leftDual^[k] X) := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [leftDualIterate_succ, ih, leftDual_refl]
    -- `Arrow.leftDual^[k + 1] X` is `Arrow.leftDual (Arrow.leftDual^[k] X)` by definition of
    -- `Nat.iterate`, so the two sides have the same type and agree by definition.
    rfl

@[simp]
theorem leftDualIterate_trans (e : X.Iso Y) (f : Y.Iso Z) (k : ℕ) :
    (e.trans f).leftDualIterate k = (e.leftDualIterate k).trans (f.leftDualIterate k) := by
  induction k generalizing X Y Z with
  | zero => rfl
  | succ k ih =>
    rw [leftDualIterate_succ, ih, leftDual_trans]
    -- `Arrow.leftDual^[k + 1] X` is `Arrow.leftDual (Arrow.leftDual^[k] X)` by definition of
    -- `Nat.iterate`, so the two sides have the same type and agree by definition.
    rfl

@[simp]
theorem leftDualIterate_symm (e : X.Iso Y) (k : ℕ) :
    e.symm.leftDualIterate k = (e.leftDualIterate k).symm := by
  induction k generalizing X Y with
  | zero => rfl
  | succ k ih =>
    rw [leftDualIterate_succ, ih, leftDual_symm]
    -- `Arrow.leftDual^[k + 1] X` is `Arrow.leftDual (Arrow.leftDual^[k] X)` by definition of
    -- `Nat.iterate`, so the two sides have the same type and agree by definition.
    rfl

/-- Transport a semilinear isomorphism through repeated right dualization. -/
def rightDualIterate {X Y : Arrow} (e : X.Iso Y) :
    (k : ℕ) → (Arrow.rightDual^[k] X).Iso (Arrow.rightDual^[k] Y)
  | 0 => e
  | k + 1 => (rightDualIterate e k).rightDual

@[simp]
theorem rightDualIterate_zero (e : X.Iso Y) : e.rightDualIterate 0 = e := (rfl)

@[simp]
theorem rightDualIterate_succ (e : X.Iso Y) (k : ℕ) :
    e.rightDualIterate (k + 1) = (e.rightDualIterate k).rightDual := (rfl)

@[simp]
theorem rightDualIterate_refl (X : Arrow) (k : ℕ) :
    (refl X).rightDualIterate k = refl (Arrow.rightDual^[k] X) := by
  induction k generalizing X with
  | zero => rfl
  | succ k ih =>
    rw [rightDualIterate_succ, ih, rightDual_refl]
    -- `Arrow.rightDual^[k + 1] X` is `Arrow.rightDual (Arrow.rightDual^[k] X)` by definition of
    -- `Nat.iterate`, so the two sides have the same type and agree by definition.
    rfl

@[simp]
theorem rightDualIterate_trans (e : X.Iso Y) (f : Y.Iso Z) (k : ℕ) :
    (e.trans f).rightDualIterate k = (e.rightDualIterate k).trans (f.rightDualIterate k) := by
  induction k generalizing X Y Z with
  | zero => rfl
  | succ k ih =>
    rw [rightDualIterate_succ, ih, rightDual_trans]
    -- `Arrow.rightDual^[k + 1] X` is `Arrow.rightDual (Arrow.rightDual^[k] X)` by definition of
    -- `Nat.iterate`, so the two sides have the same type and agree by definition.
    rfl

@[simp]
theorem rightDualIterate_symm (e : X.Iso Y) (k : ℕ) :
    e.symm.rightDualIterate k = (e.rightDualIterate k).symm := by
  induction k generalizing X Y with
  | zero => rfl
  | succ k ih =>
    rw [rightDualIterate_succ, ih, rightDual_symm]
    -- `Arrow.rightDual^[k + 1] X` is `Arrow.rightDual (Arrow.rightDual^[k] X)` by definition of
    -- `Nat.iterate`, so the two sides have the same type and agree by definition.
    rfl

/-- Finite dualization is invariant under semilinear isomorphisms. -/
theorem hasFiniteDualization_iff (e : X.Iso Y) :
    X.HasFiniteDualization ↔ Y.HasFiniteDualization := by
  rw [hasFiniteDualization_def, hasFiniteDualization_def]
  exact and_congr
    (forall_congr' fun k ↦
      and_congr (e.leftDualIterate k).finiteLeft_iff (e.leftDualIterate k).finiteRight_iff)
    (forall_congr' fun k ↦
      and_congr (e.rightDualIterate k).finiteLeft_iff (e.rightDualIterate k).finiteRight_iff)

end Iso

-- In both orbit shifts `Function.iterate_succ_apply` (f^[k + 1] X = f^[k] (f X))
-- places the first dual next to X, where mixed evaluation cancels it.
/-- The left dual retains finite dualization. Its first right dual recovers the arrow. -/
theorem HasFiniteDualization.leftDual (h : X.HasFiniteDualization) :
    X.leftDual.HasFiniteDualization := by
  have hL := ((hasFiniteDualization_def X).mp h).1
  refine HasFiniteDualization.intro (fun k ↦ by
    simpa only [Function.iterate_succ_apply] using hL (k + 1)) ?_
  intro k
  cases k with
  | zero => exact hL 1
  | succ k =>
    have hLR := (X.leftRightIso h.finiteLeft).hasFiniteDualization_iff.mp h
    rw [Function.iterate_succ_apply]
    exact ((hasFiniteDualization_def _).mp hLR).2 k

/-- The right dual retains finite dualization. Its first left dual recovers the arrow. -/
theorem HasFiniteDualization.rightDual (h : X.HasFiniteDualization) :
    X.rightDual.HasFiniteDualization := by
  have hR := ((hasFiniteDualization_def X).mp h).2
  refine HasFiniteDualization.intro ?_ (fun k ↦ by
    simpa only [Function.iterate_succ_apply] using hR (k + 1))
  intro k
  cases k with
  | zero => exact hR 1
  | succ k =>
    have hRL := (X.rightLeftIso h.finiteRight).hasFiniteDualization_iff.mp h
    rw [Function.iterate_succ_apply]
    exact ((hasFiniteDualization_def _).mp hRL).1 k

/-- The left dual detects finite dualization via mixed evaluation. -/
@[simp]
theorem hasFiniteDualization_leftDual_iff (X : Arrow) :
    X.leftDual.HasFiniteDualization ↔ X.HasFiniteDualization := by
  refine ⟨fun h ↦ ?_, HasFiniteDualization.leftDual⟩
  have hL := X.finiteRight_leftDual_iff.mp h.finiteRight
  exact (X.leftRightIso hL).hasFiniteDualization_iff.mpr h.rightDual

/-- The right dual detects finite dualization via mixed evaluation. -/
@[simp]
theorem hasFiniteDualization_rightDual_iff (X : Arrow) :
    X.rightDual.HasFiniteDualization ↔ X.HasFiniteDualization := by
  refine ⟨fun h ↦ ?_, HasFiniteDualization.rightDual⟩
  have hR := X.finiteLeft_rightDual_iff.mp h.finiteLeft
  exact (X.rightLeftIso hR).hasFiniteDualization_iff.mpr h.leftDual

/-- A left-dual period isomorphism induces a period isomorphism at every
position in the left-dual orbit. -/
def leftDualIteratePeriodIso (e : (leftDual^[m] X).Iso X) (k : ℕ) :
    (leftDual^[k + m] X).Iso (leftDual^[k] X) :=
  (Iso.ofEq (Function.iterate_add_apply leftDual k m X)).trans (e.leftDualIterate k)

/-- Split the index at the end of the period and transport the period isomorphism. -/
theorem leftDualIteratePeriodIso_eq (e : (leftDual^[m] X).Iso X) (k : ℕ) :
    leftDualIteratePeriodIso e k =
      (Iso.ofEq (Function.iterate_add_apply leftDual k m X)).trans (e.leftDualIterate k) := (rfl)

@[simp]
theorem leftDualIteratePeriodIso_zero (e : (leftDual^[m] X).Iso X) :
    leftDualIteratePeriodIso e 0 =
      (Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) (Nat.zero_add m))).trans e := (rfl)

/-- Transporting the trivial period leaves each iterate unchanged. -/
@[simp]
theorem leftDualIteratePeriodIso_refl (X : Arrow) (k : ℕ) :
    leftDualIteratePeriodIso (m := 0) (Iso.refl X) k = Iso.refl (leftDual^[k] X) := by
  -- Both k + 0 and the zeroth iterate reduce by definition, so the split is reflexive.
  calc
    _ = (Iso.ofEq (rfl : leftDual^[k] X = leftDual^[k] X)).trans ((Iso.refl X).leftDualIterate k) :=
      leftDualIteratePeriodIso_eq (m := 0) (Iso.refl X) k
    _ = _ := by simp

/-- Every multiple of a semilinear left-dual period is a period.
The recursion uses the definitional equalities `m * 0 = 0` and `m * (q + 1) = m * q + m`. -/
def leftDualIterateMulIso (e : (leftDual^[m] X).Iso X) :
    (q : ℕ) → (leftDual^[m * q] X).Iso X
  | 0 => Iso.refl X
  | q + 1 => (leftDualIteratePeriodIso e (m * q)).trans (leftDualIterateMulIso e q)

@[simp]
theorem leftDualIterateMulIso_zero (e : (leftDual^[m] X).Iso X) :
    leftDualIterateMulIso e 0 = Iso.refl X := (rfl)

@[simp]
theorem leftDualIterateMulIso_succ (e : (leftDual^[m] X).Iso X) (q : ℕ) :
    leftDualIterateMulIso e (q + 1) =
      (leftDualIteratePeriodIso e (m * q)).trans (leftDualIterateMulIso e q) := (rfl)

@[simp↓]
theorem leftDualIterateMulIso_one (e : (leftDual^[m] X).Iso X) :
    leftDualIterateMulIso e 1 =
      (Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) (Nat.mul_one m))).trans e := by
  rw [leftDualIterateMulIso_succ, leftDualIterateMulIso_zero]
  simp only [Nat.mul_zero, leftDualIteratePeriodIso_zero]
  exact Iso.trans_refl _

/-- A left-dual iterate is semilinearly isomorphic to the iterate at its
index reduced modulo the period. -/
def leftDualIterateModIso (e : (leftDual^[m] X).Iso X) (k : ℕ) :
    (leftDual^[k] X).Iso (leftDual^[k % m] X) :=
  (Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) (Nat.mod_add_div k m).symm)).trans
    (leftDualIteratePeriodIso (leftDualIterateMulIso e (k / m)) (k % m))

/-- Expand reduction modulo a period using Euclidean division. -/
theorem leftDualIterateModIso_eq (e : (leftDual^[m] X).Iso X) (k : ℕ) :
    leftDualIterateModIso e k =
      (Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) (Nat.mod_add_div k m).symm)).trans
        (leftDualIteratePeriodIso (leftDualIterateMulIso e (k / m)) (k % m)) := (rfl)

/-- Reduction modulo the period only changes the index inside the first period. -/
@[simp]
theorem leftDualIterateModIso_of_lt (e : (leftDual^[m] X).Iso X) {k : ℕ} (hk : k < m) :
    leftDualIterateModIso e k =
      Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) (Nat.mod_eq_of_lt hk).symm) := by
  -- Keep the reindexing equality dependent on the quotient as we replace it by zero.
  have reduce (q : ℕ) (hq : q = 0) (a : k = k % m + m * q) :
      (Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) a)).trans
        (leftDualIteratePeriodIso (leftDualIterateMulIso e q) (k % m)) =
          Iso.ofEq (congrArg (fun i ↦ leftDual^[i] X) (Nat.mod_eq_of_lt hk).symm) := by
    subst q
    rw [leftDualIterateMulIso_zero, leftDualIteratePeriodIso_refl]
    exact Iso.trans_refl _
  exact (leftDualIterateModIso_eq e k).trans
    (reduce _ (Nat.div_eq_of_lt hk) (Nat.mod_add_div k m).symm)

/-- The left dimension at one position is finite exactly when the right
dimension at the next position, reduced modulo the period, is finite. -/
theorem finiteLeft_leftDualIterate_iff (e : (leftDual^[m] X).Iso X) (i : ℕ) :
    (leftDual^[i] X).FiniteLeft ↔ (leftDual^[(i + 1) % m] X).FiniteRight := by
  rw [← finiteRight_leftDual_iff, ← Function.iterate_succ_apply' leftDual i X]
  exact (leftDualIterateModIso e (i + 1)).finiteRight_iff

/-- An odd number of left duals exchanges the endpoints. The next pair of
duals leaves the endpoint rings unchanged. The index `2 * (n + 1) + 1`
reduces to `(2 * n + 1) + 2`, so the two outermost duals need no transport. -/
def leftDualIterateOddLeft (X : Arrow.{u}) :
    (n : ℕ) → X.right ≃+* (leftDual^[2 * n + 1] X).left
  | 0 => RingEquiv.refl _
  | n + 1 => leftDualIterateOddLeft X n

@[simp]
theorem leftDualIterateOddLeft_zero (X : Arrow) :
    leftDualIterateOddLeft X 0 = RingEquiv.refl X.right := (rfl)

@[simp]
theorem leftDualIterateOddLeft_succ (X : Arrow) (n : ℕ) :
    leftDualIterateOddLeft X (n + 1) = leftDualIterateOddLeft X n := (rfl)

/-- The endpoint rings of an arrow with an odd left-dual period are isomorphic. -/
def rightEquivLeftOfOddPeriod (n : ℕ) (e : (leftDual^[2 * n + 1] X).Iso X) :
    X.right ≃+* X.left :=
  (leftDualIterateOddLeft X n).trans e.left

@[simp]
theorem rightEquivLeftOfOddPeriod_apply (n : ℕ) (e : (leftDual^[2 * n + 1] X).Iso X)
    (b : X.right) :
    rightEquivLeftOfOddPeriod n e b = e.left (leftDualIterateOddLeft X n b) := (rfl)

/-- Cancel a string of left duals by right dualization. It suffices that
each bimodule to which a left dual was applied is finite on the left. -/
noncomputable def rightDualIterateIso {Y : Arrow} (k : ℕ) (e : (leftDual^[k] X).Iso Y)
    (h : ∀ i < k, (leftDual^[i] X).FiniteLeft) : (rightDual^[k] Y).Iso X :=
  match k with
  | 0 => e.symm
  | k + 1 =>
    let ev := (leftDual^[k] X).leftRightIso (h k (Nat.lt_succ_self k))
    let step := (Iso.ofEq (Function.iterate_succ_apply' leftDual k X).symm).trans e
    (Iso.ofEq (Function.iterate_succ_apply rightDual k Y)).trans
      (rightDualIterateIso k (ev.trans step.rightDual) fun i hi ↦ h i (Nat.lt_succ_of_lt hi))

@[simp]
theorem rightDualIterateIso_zero {Y : Arrow} (e : (leftDual^[0] X).Iso Y)
    (h : ∀ i < 0, (leftDual^[i] X).FiniteLeft) :
    rightDualIterateIso (X := X) 0 e h = e.symm := (rfl)

@[simp]
theorem rightDualIterateIso_succ {Y : Arrow} (k : ℕ) (e : (leftDual^[k + 1] X).Iso Y)
    (h : ∀ i < k + 1, (leftDual^[i] X).FiniteLeft) :
    rightDualIterateIso (k + 1) e h =
      (Iso.ofEq (Function.iterate_succ_apply rightDual k Y)).trans
        (rightDualIterateIso k (((leftDual^[k] X).leftRightIso (h k (Nat.lt_succ_self k))).trans
          ((Iso.ofEq (Function.iterate_succ_apply' leftDual k X).symm).trans e).rightDual)
            (fun i hi ↦ h i (Nat.lt_succ_of_lt hi))) := (rfl)

-- A reindexing along a definitional equality is the identity.
private theorem ofEq_self_trans {W Z : Arrow} (p : W = W) (f : W.Iso Z) :
    (Iso.ofEq p).trans f = f := by
  rw [Iso.ofEq_rfl, Iso.refl_trans]

/-- A single cancellation inverts the composite of mixed evaluation and dual transport. -/
@[simp↓]
theorem rightDualIterateIso_one {Y : Arrow} (e : (leftDual^[1] X).Iso Y)
    (h : ∀ i < 1, (leftDual^[i] X).FiniteLeft) :
    rightDualIterateIso (X := X) 1 e h =
      ((X.leftRightIso (h 0 Nat.one_pos)).trans e.rightDual).symm := by
  -- The iterates at 0 and 0 + 1 reduce to X and X.leftDual, so the reindexing is reflexive.
  rw [rightDualIterateIso_succ, rightDualIterateIso_zero]
  refine (ofEq_self_trans _ _).trans ?_
  refine congrArg (fun f : X.leftDual.Iso Y ↦
    ((X.leftRightIso (h 0 Nat.one_pos)).trans f.rightDual).symm) ?_
  exact ofEq_self_trans _ e

/-- Splitting off the first `k` left duals from `k` full periods leaves `(m - 1) * k` duals. -/
theorem leftDual_iterate_split (X : Arrow) (hm : 0 < m) (k : ℕ) :
    leftDual^[k] (leftDual^[(m - 1) * k] X) = leftDual^[m * k] X := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
  rw [← Function.iterate_add_apply]
  simp [Nat.succ_mul, Nat.add_comm]

/-- Right finiteness throughout a positive period gives left finiteness at every index. -/
theorem finiteLeft_leftDualIterate_of_period (hm : 0 < m) (e : (leftDual^[m] X).Iso X)
    (h : ∀ i < m, (leftDual^[i] X).FiniteRight) (i : ℕ) : (leftDual^[i] X).FiniteLeft :=
  (finiteLeft_leftDualIterate_iff e i).mpr (h _ (Nat.mod_lt _ hm))

/-- Left finiteness also holds when starting the iteration at any point of the orbit. -/
theorem finiteLeft_leftDualIterate_add_of_period (hm : 0 < m) (e : (leftDual^[m] X).Iso X)
    (h : ∀ i < m, (leftDual^[i] X).FiniteRight) (i j : ℕ) :
    (leftDual^[i] (leftDual^[j] X)).FiniteLeft := by
  rw [← Function.iterate_add_apply]
  exact finiteLeft_leftDualIterate_of_period hm e h _

/-- Under a positive left-dual period with right finiteness throughout that period,
the `k`th right dual is isomorphic to the `(m - 1) * k`th left dual. -/
noncomputable def rightDualIterateIsoOfLeftDualPeriod (hm : 0 < m)
    (e : (leftDual^[m] X).Iso X) (h : ∀ i < m, (leftDual^[i] X).FiniteRight) (k : ℕ) :
    (rightDual^[k] X).Iso (leftDual^[(m - 1) * k] X) :=
  rightDualIterateIso k
    ((Iso.ofEq (leftDual_iterate_split X hm k)).trans (leftDualIterateMulIso e k))
    (fun i _ ↦ finiteLeft_leftDualIterate_add_of_period hm e h i _)

/-- Construct the comparison by cancelling the first `k` duals of `k` periods. -/
theorem rightDualIterateIsoOfLeftDualPeriod_eq (hm : 0 < m) (e : (leftDual^[m] X).Iso X)
    (h : ∀ i < m, (leftDual^[i] X).FiniteRight) (k : ℕ) :
    rightDualIterateIsoOfLeftDualPeriod hm e h k =
      rightDualIterateIso k
        ((Iso.ofEq (leftDual_iterate_split X hm k)).trans (leftDualIterateMulIso e k))
        (fun i _ ↦ finiteLeft_leftDualIterate_add_of_period hm e h i _) := (rfl)

@[simp↓]
theorem rightDualIterateIsoOfLeftDualPeriod_zero (hm : 0 < m)
    (e : (leftDual^[m] X).Iso X) (h : ∀ i < m, (leftDual^[i] X).FiniteRight) :
    rightDualIterateIsoOfLeftDualPeriod hm e h 0 = Iso.refl X := by
  rw [rightDualIterateIsoOfLeftDualPeriod_eq, rightDualIterateIso_zero, leftDualIterateMulIso_zero]
  simp only [Nat.mul_zero, Function.iterate_zero_apply, Iso.ofEq_rfl, Iso.refl_trans, Iso.refl_symm]

section FirstDual

-- Keep the products by 1 to match the indices of the comparison and the period isomorphism.

/-- At the first step of cancellation the remaining block has one outer left dual. -/
theorem leftDual_iterate_split_one (X : Arrow) (hm : 0 < m) :
    (leftDual^[(m - 1) * 1] X).leftDual = leftDual^[m * 1] X := by
  simpa only [Function.iterate_one] using leftDual_iterate_split X hm 1

variable (hm : 0 < m) (e : (leftDual^[m] X).Iso X) (h : ∀ i < m, (leftDual^[i] X).FiniteRight)

/-- At the first right dual the comparison inverts evaluation followed by
transport along the period, reindexed at the last left dual. -/
theorem rightDualIterateIsoOfLeftDualPeriod_one :
    rightDualIterateIsoOfLeftDualPeriod hm e h 1 =
      let f := (Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1)
      (((leftDual^[(m - 1) * 1] X).leftRightIso
        (finiteLeft_leftDualIterate_of_period hm e h _)).trans f.rightDual).symm := by
  exact (rightDualIterateIsoOfLeftDualPeriod_eq hm e h 1).trans
    (rightDualIterateIso_one (X := leftDual^[(m - 1) * 1] X) _ _)

-- Evaluation fixes both endpoints, so only the transported dual contributes.
private theorem firstComparison_endpoints {A B : Arrow} (hA : A.FiniteLeft)
    (f : A.leftDual.Iso B) :
    let c := ((A.leftRightIso hA).trans f.rightDual).symm
    c.left = f.right.symm ∧ c.right = f.left.symm := by
  constructor <;> ext a <;> simp [RingEquiv.symm_trans_apply]

/-- The first comparison uses the inverse right endpoint map on the left. -/
@[simp↓]
theorem rightDualIterateIsoOfLeftDualPeriod_one_left :
    (rightDualIterateIsoOfLeftDualPeriod hm e h 1).left =
      let f := (Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1)
      f.right.symm := by
  rw [rightDualIterateIsoOfLeftDualPeriod_one]
  exact (firstComparison_endpoints (finiteLeft_leftDualIterate_of_period hm e h ((m - 1) * 1))
    ((Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1))).1

/-- The first comparison uses the inverse left endpoint map on the right. -/
@[simp↓]
theorem rightDualIterateIsoOfLeftDualPeriod_one_right :
    (rightDualIterateIsoOfLeftDualPeriod hm e h 1).right =
      let f := (Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1)
      f.left.symm := by
  rw [rightDualIterateIsoOfLeftDualPeriod_one]
  exact (firstComparison_endpoints (finiteLeft_leftDualIterate_of_period hm e h ((m - 1) * 1))
    ((Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1))).2

-- Evaluate the inverse composite before specializing to the period indices.
private theorem apply_firstComparison_map {A B : Arrow} (hA : A.FiniteLeft)
    (f : A.leftDual.Iso B) (ψ : B.rightDual.carrier) (φ : A.leftDual.carrier) :
    φ (((A.leftRightIso hA).trans f.rightDual).symm.map ψ) = f.right.symm (ψ (f.map φ)) := by
  -- Give simp the forms explicitly so it recognizes evaluation through the dual coercions.
  simp [AddEquiv.symm_trans_apply, apply_leftRightIso_map_symm hA _ φ,
    f.rightDual_map_symm_apply ψ φ]

/-- Pairing a left-linear form with the first comparison amounts to evaluating
the right-linear form on its transport through the period. -/
@[simp↓]
theorem apply_rightDualIterateIsoOfLeftDualPeriod_one_map (ψ : X.rightDual.carrier)
    (φ : (leftDual^[(m - 1) * 1] X).leftDual.carrier) :
    φ ((rightDualIterateIsoOfLeftDualPeriod hm e h 1).map ψ) =
      let f := (Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1)
      f.right.symm (ψ (f.map φ)) := by
  rw [rightDualIterateIsoOfLeftDualPeriod_one]
  exact apply_firstComparison_map (finiteLeft_leftDualIterate_of_period hm e h ((m - 1) * 1))
    ((Iso.ofEq (leftDual_iterate_split_one X hm)).trans (leftDualIterateMulIso e 1)) ψ φ

end FirstDual

/-- For a positive semilinear left-dual period, finite dualization is
equivalent to finite right dimension throughout one period. -/
theorem hasFiniteDualization_iff_of_leftDualPeriod (hm : 0 < m)
    (e : (leftDual^[m] X).Iso X) :
    X.HasFiniteDualization ↔ ∀ i < m, (leftDual^[i] X).FiniteRight := by
  constructor
  · intro h i _
    exact h.finiteRight_leftDualIterate i
  · intro h
    have both (i : ℕ) : (leftDual^[i] X).FiniteLeft ∧ (leftDual^[i] X).FiniteRight :=
      ⟨finiteLeft_leftDualIterate_of_period hm e h i,
        (leftDualIterateModIso e i).finiteRight_iff.mpr (h _ (Nat.mod_lt i hm))⟩
    refine HasFiniteDualization.intro both fun k ↦ ?_
    let f := rightDualIterateIsoOfLeftDualPeriod hm e h k
    exact ⟨f.finiteLeft_iff.mpr (both _).1, f.finiteRight_iff.mpr (both _).2⟩

open MulOpposite

variable (D : Type u) [DivisionRing D]

/-- The regular bimodule as an arrow between two copies of the same division ring. -/
abbrev regular : Arrow.{u} where
  left := D
  right := D
  carrier := D

/-- Evaluation at one identifies the left dual of the regular bimodule with itself. -/
def regularLeftDualIso : (regular D).leftDual.Iso (regular D) where
  left := .refl D
  right := .refl D
  map := (LinearMap.ringLmapEquivSelf D Dᵐᵒᵖ D).toAddEquiv
  map_left := fun (b : D) (φ : D →ₗ[D] D) ↦ by
    simp only [LinearEquiv.coe_toAddEquiv, LinearEquiv.coe_addEquiv_apply,
      LinearMap.ringLmapEquivSelf_apply, RingEquiv.refl_apply]
    rw [OppositeDual.homModule_smul_apply]
    simpa only [op_smul_eq_mul, one_mul, smul_eq_mul, mul_one] using φ.map_smul b 1
  map_right b := (LinearMap.ringLmapEquivSelf D Dᵐᵒᵖ D).map_smul (op b)

/-- The left endpoint map of the regular left-dual isomorphism is the identity. -/
@[simp]
theorem regularLeftDualIso_left : (regularLeftDualIso D).left = RingEquiv.refl D := (rfl)

/-- The right endpoint map of the regular left-dual isomorphism is the identity. -/
@[simp]
theorem regularLeftDualIso_right : (regularLeftDualIso D).right = RingEquiv.refl D := (rfl)

/-- The regular left-dual isomorphism sends a linear form to its value at one. -/
@[simp↓]
theorem regularLeftDualIso_map_apply (φ : D →ₗ[D] D) :
    (regularLeftDualIso D).map φ = φ 1 := by
  simp [regularLeftDualIso, LinearEquiv.coe_toAddEquiv]

/-- The regular arrow has finite dualization, witnessed by its period one. -/
theorem hasFiniteDualization_regular : (regular D).HasFiniteDualization := by
  apply (hasFiniteDualization_iff_of_leftDualPeriod (X := regular D) (m := 1)
    Nat.one_pos (regularLeftDualIso D)).mpr
  intro i hi
  obtain rfl := Nat.lt_one_iff.mp hi
  rw [Function.iterate_zero_apply]
  apply (regularLeftDualIso D).finiteRight_iff.mp
  apply ((regular D).finiteRight_leftDual_iff).mpr
  exact (finiteLeft_def (regular D)).mpr (inferInstanceAs (Module.Finite D D))

end TauCeti.Species.Arrow
