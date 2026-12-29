/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.LocallyConstant
import TauCeti.Topology.Algebra.Nonarchimedean.AdicTopology.LocallyConstant

/-!
# Continuous functions with values in an adic ring

Let `R` carry the `π`-adic topology and be `π`-adically complete and separated, and let `X` be any
topological space. Then a continuous function `X → R` is divisible by `π ^ n` in `C(X, R)` as soon
as all its values are divisible by `π ^ n`, and `C(X, R)` is `π`-adically complete and separated
too. Here `π` may be a zero divisor.

## Main results

* `ContinuousMap.C_pow_dvd_iff_of_isAdicComplete`: for `R` `π`-adically complete, divisibility by
  `π ^ n` in `C(X, R)` is pointwise.
* `ContinuousMap.isAdicComplete_span_C_of_isAdic`: for `R` `π`-adically complete, `C(X, R)` is
  `π`-adically complete.
-/

public section

open Ideal

namespace ContinuousMap

variable {X R : Type*} [TopologicalSpace X] [CommRing R] [TopologicalSpace R]
  [IsTopologicalRing R] {π : R}

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then a continuous
function is divisible by `π ^ n` exactly when all its values are. Here `π` may be a zero
divisor. -/
@[simp]
theorem C_pow_dvd_iff_of_isAdicComplete [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π}))
    {n : ℕ} {f : C(X, R)} : ContinuousMap.C π ^ n ∣ f ↔ ∀ x, π ^ n ∣ f x := by
  refine ⟨fun h x ↦ by simpa using map_dvd (ContinuousMap.evalAlgHom R R x) h, fun h ↦ ?_⟩
  -- Approximate `f` modulo `π ^ (n + k)` by a locally constant function `l k`.
  choose l hl using fun k ↦ hR.exists_locallyConstant_forall_sub_mem (n + k) f
  simp only [span_singleton_pow, mem_span_singleton] at hl
  -- A quotient by `π ^ (n + k)` chosen as a function of the value stays locally constant.
  let q (k : ℕ) : R → R := Function.invFun (π ^ (n + k) * ·)
  have hq (k : ℕ) {r : R} (hr : π ^ (n + k) ∣ r) : π ^ (n + k) * q k r = r :=
    Function.invFun_eq (f := (π ^ (n + k) * ·)) (hr.imp fun _ ↦ Eq.symm)
  -- The partial sums `d k` of the quotients of `l 0` and of the differences are quotients of `l k`.
  let d (k : ℕ) : C(X, R) := ((l 0).map (q 0)).toContinuousMap +
    ∑ i ∈ Finset.range k, ContinuousMap.C π ^ i * ((l (i + 1) - l i).map (q i)).toContinuousMap
  have hsucc (k : ℕ) (x : X) : d (k + 1) x = d k x + π ^ k * q k (l (k + 1) x - l k x) := by
    simp [d, Finset.sum_range_succ, add_assoc]
  have hd (k : ℕ) (x : X) : π ^ n * d k x = l k x := by
    induction k with
    | zero => simpa [d] using hq 0 ((dvd_sub_right (by simpa using h x)).1 (hl 0 x))
    | succ k ih =>
      have hdiff : π ^ (n + k) ∣ l (k + 1) x - l k x := by
        simpa only [sub_sub_sub_cancel_left] using
          dvd_sub (hl k x) ((pow_dvd_pow π (by lia)).trans (hl (k + 1) x))
      rw [hsucc, mul_add, ih, ← mul_assoc, ← pow_add, hq k hdiff, add_sub_cancel]
  obtain ⟨L, hL⟩ := hR.exists_continuousMap_forall_sub_mem d fun k x ↦ by
    rw [hsucc, add_sub_cancel_left, span_singleton_pow, mem_span_singleton]
    exact dvd_mul_right _ _
  refine ⟨L, ContinuousMap.ext fun x ↦ ?_⟩
  have hx : f x - π ^ n * L x = 0 :=
    IsHausdorff.haus (I := span {π}) inferInstance _ fun m ↦ SModEq.zero.2 <| by
      have hfd : f x - π ^ n * d m x ∈ span {π} ^ m := by
        rw [hd, span_singleton_pow, mem_span_singleton]
        exact (pow_dvd_pow π (Nat.le_add_left m n)).trans (hl m x)
      have hdL := Ideal.mul_mem_left _ (π ^ n) (hL m x)
      rw [mul_sub] at hdL
      simpa only [smul_eq_mul, mul_top, sub_add_sub_cancel] using add_mem hfd hdL
  simpa using sub_eq_zero.1 hx

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then a continuous
function is divisible by `π` exactly when all its values are. -/
@[simp]
theorem C_dvd_iff_of_isAdicComplete [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π}))
    {f : C(X, R)} : ContinuousMap.C π ∣ f ↔ ∀ x, π ∣ f x := by
  simpa only [pow_one] using C_pow_dvd_iff_of_isAdicComplete (n := 1) (f := f) hR

/-- If `R` has the `π`-adic topology and is `π`-adically complete and separated, then `C(X, R)` is
complete and separated for the constant function `π`. -/
theorem isAdicComplete_span_C_of_isAdic [IsAdicComplete (span {π}) R] (hR : IsAdic (span {π})) :
    IsAdicComplete (span {(ContinuousMap.C π : C(X, R))}) C(X, R) := by
  have hmem : ∀ (n : ℕ) (f : C(X, R)),
      f ∈ (span {(ContinuousMap.C π : C(X, R))} ^ n • ⊤ : Submodule C(X, R) C(X, R)) ↔
        ∀ x, f x ∈ (span {π} ^ n • ⊤ : Submodule R R) := fun n f ↦ by
    simp only [smul_eq_mul, mul_top, span_singleton_pow, mem_span_singleton,
      C_pow_dvd_iff_of_isAdicComplete hR]
  refine { haus' := fun f hf ↦ ?_, prec' := fun f hf ↦ ?_ }
  · ext x
    exact IsHausdorff.haus (I := span {π}) inferInstance (f x) fun n ↦
      SModEq.zero.2 <| (hmem n f).1 (SModEq.zero.1 (hf n)) x
  · obtain ⟨L, hL⟩ := hR.exists_continuousMap_forall_sub_mem f fun m x ↦ by
      simpa only [smul_eq_mul, mul_top, sub_apply] using
        (hmem _ _).1 (SModEq.sub_mem.1 (hf (Nat.le_succ m)).symm) x
    refine ⟨L, fun n ↦ SModEq.sub_mem.2 <| (hmem _ _).2 fun x ↦ ?_⟩
    simpa only [smul_eq_mul, mul_top, sub_apply] using hL n x

end ContinuousMap
