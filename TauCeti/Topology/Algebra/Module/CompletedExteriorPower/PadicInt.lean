/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Topology.Algebra.Module.CompletedExteriorPower.Profinite
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.Separation.Connected
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.RestrictScalars
import TauCeti.NumberTheory.Padics.Module
import TauCeti.NumberTheory.Padics.PadicInt.Basic
import TauCeti.Topology.Algebra.Module.Alternating.Determinant
import TauCeti.Topology.Algebra.Nonarchimedean.LinearTopology

/-!
# Completed exterior powers of `ℤ_p` and `ℤ_pⁿ` as abelian groups

This file computes the completed exterior powers over `ℤ` of the profinite abelian group `ℤ_p` in
degrees at least two, and that of `ℤ_pⁿ` in degree `n`:

* every completed exterior power of `ℤ_p` of degree at least two is zero, and
* for `n ≠ 0` the determinant is an isomorphism of the `n`-th completed exterior power of `ℤ_pⁿ`
  with `ℤ_p`. In particular the profinite exterior square of `ℤ_p²` is `ℤ_p`.

Both follow from the density of `ℤ` in `ℤ_p`. The algebraic exterior powers over `ℤ` are different.
The group `⋀[ℤ]^2 ℤ_p` is not zero, because `ℚ_p` has dimension greater than one over `ℚ`, so the
canonical map to the completed exterior square is not injective.

## Main definitions

* `TauCeti.PadicInt.detIntAlternating`: the determinant as a continuous `ℤ`-alternating map.
* `TauCeti.PadicInt.liftDet`: the continuous homomorphism on `ℤ_p` through which a continuous
  alternating map on `ℤ_pⁿ` factors.
* `TauCeti.PadicInt.completedExteriorPowerEquiv`: the isomorphism induced by the determinant.

## Main results

* `TauCeti.PadicInt.existsUnique_forall_apply_det`: for `n ≠ 0`, every continuous alternating
  map of `n` variables from `ℤ_pⁿ` to a Hausdorff abelian group factors uniquely through the
  determinant.
* `TauCeti.PadicInt.isProfiniteExteriorSquare_det`: the determinant is a profinite exterior square
  of `ℤ_p²`.
* `TauCeti.PadicInt.subsingleton_completedExteriorPower`: the completed exterior powers of `ℤ_p` of
  degree at least two vanish.
* `TauCeti.PadicInt.nontrivial_exteriorPower_two`: the algebraic exterior square `⋀[ℤ]^2 ℤ_p` does
  not.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. 306 (2024),
  art. 31, arXiv:2301.10342, §4.1.
-/

public section

open Matrix

namespace TauCeti

variable (p : ℕ) [Fact p.Prime]

namespace PadicInt

/-- The determinant of `n` vectors of `ℤ_pⁿ`, as a continuous alternating map over `ℤ`. -/
noncomputable def detIntAlternating (n : ℕ) : (Fin n → ℤ_[p]) [⋀^Fin n]→L[ℤ] ℤ_[p] :=
  detRowContinuousAlternating.restrictScalars ℤ

/-- The value of `detIntAlternating` is the determinant of the matrix with the given rows. -/
@[simp]
theorem detIntAlternating_apply {n : ℕ} (v : Fin n → Fin n → ℤ_[p]) :
    detIntAlternating p n v = Matrix.det v := by
  rw [detIntAlternating, ContinuousAlternatingMap.coe_restrictScalars,
    detRowContinuousAlternating_apply]

/-- For `n ≠ 0`, every continuous `ℤ`-alternating map of `n` variables from `ℤ_pⁿ` to a Hausdorff
abelian group factors through the determinant by a unique continuous homomorphism. -/
theorem existsUnique_forall_apply_det {n : ℕ} [NeZero n] {B : Type*} [AddCommGroup B]
    [TopologicalSpace B] [T2Space B] (c : (Fin n → ℤ_[p]) [⋀^Fin n]→L[ℤ] B) :
    ∃! φ : ℤ_[p] →L[ℤ] B, ∀ v, φ (detIntAlternating p n v) = c v := by
  let e (i : Fin n) : Fin n → ℤ_[p] := Pi.single i 1
  have he : detIntAlternating p n e = 1 := by
    have hbe : ⇑(Pi.basisFun ℤ_[p] (Fin n)) = e := funext (Pi.basisFun_apply _ _)
    have hdet : (Matrix.of e).det = 1 := by
      rw [← hbe, ← Pi.basisFun_det_apply, Module.Basis.det_self]
    -- `Matrix.of` is the identity on the underlying functions.
    exact (detIntAlternating_apply p e).trans hdet
  let φ : ℤ_[p] →L[ℤ] B := c.toContinuousLinearMap e 0 ∘L
    ContinuousLinearMap.single ℤ (fun _ : Fin n ↦ ℤ_[p]) 0
  have hφ : φ 1 = c e := by
    have hupd : Function.update e 0 (Pi.single 0 1) = e := Function.update_eq_self 0 e
    simp only [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousAlternatingMap.toContinuousLinearMap_apply, hupd]
  refine ⟨φ, fun v ↦ ?_, fun ψ hψ ↦
    ContinuousLinearMap.ext_on _root_.PadicInt.dense_span_int_one ?_⟩
  · -- Both sides are continuous in `v`, so it suffices to compare them on integer matrices.
    refine congrFun (DenseRange.equalizer
      (f := fun (M : Fin n → Fin n → ℤ) i j ↦ (M i j : ℤ_[p]))
      (.piMap fun _ ↦ .piMap fun _ ↦ _root_.PadicInt.denseRange_intCast)
      (φ.continuous.comp (detIntAlternating p n).coe_continuous) c.coe_continuous
      (funext fun M ↦ ?_)) v
    -- There the pullback of `c` to `ℤⁿ` is a multiple of the determinant.
    let f := c.toAlternatingMap.compLinearMap ((Algebra.linearMap ℤ ℤ_[p]).compLeft (Fin n))
    have hf (N : Fin n → Fin n → ℤ) : f N = c fun i j ↦ (N i j : ℤ_[p]) := by
      have hN : (fun i ↦ (Algebra.linearMap ℤ ℤ_[p]).compLeft (Fin n) (N i)) =
          fun i j ↦ (N i j : ℤ_[p]) := by
        ext i j
        simp
      simp [f, hN]
    have hfe : f (Pi.basisFun ℤ (Fin n)) = c e := by
      have hcast : (fun i j ↦ ((Pi.basisFun ℤ (Fin n) i j : ℤ) : ℤ_[p])) = e := by
        ext i j
        by_cases hij : j = i <;> simp [e, hij]
      rw [hf, hcast]
    have hdet : detIntAlternating p n (fun i j ↦ (M i j : ℤ_[p])) =
        ((Matrix.of M).det : ℤ_[p]) := by
      rw [detIntAlternating_apply, Int.cast_det]
      exact congrArg Matrix.det (Matrix.ext fun i j ↦ by simp)
    have h := DFunLike.congr_fun (f.eq_basis_det_smulRight (Pi.basisFun ℤ (Fin n))) M
    rw [AlternatingMap.smulRight_apply, hfe, Pi.basisFun_det_apply, hf] at h
    rw [Function.comp_apply, Function.comp_apply, Function.comp_apply, hdet, h, ← hφ, ← map_smul,
      zsmul_eq_mul, mul_one]
  · rintro _ rfl
    rw [hφ, ← hψ, he]

/-- For `n ≠ 0`, the continuous homomorphism `ℤ_p → B` through which a continuous alternating map
`c` of `n` variables from `ℤ_pⁿ` to a Hausdorff abelian group `B` factors. -/
noncomputable def liftDet {n : ℕ} [NeZero n] {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [T2Space B] (c : (Fin n → ℤ_[p]) [⋀^Fin n]→L[ℤ] B) : ℤ_[p] →L[ℤ] B :=
  (existsUnique_forall_apply_det p c).exists.choose

/-- The homomorphism `liftDet p c` takes the determinant of `v` to `c v`. -/
@[simp]
theorem liftDet_det {n : ℕ} [NeZero n] {B : Type*} [AddCommGroup B] [TopologicalSpace B]
    [T2Space B] (c : (Fin n → ℤ_[p]) [⋀^Fin n]→L[ℤ] B) (v : Fin n → Fin n → ℤ_[p]) :
    liftDet p c (Matrix.det v) = c v := by
  rw [← detIntAlternating_apply]
  exact (existsUnique_forall_apply_det p c).exists.choose_spec v

/-- For `n ≠ 0`, the determinant induces an isomorphism of the `n`-th completed exterior power of
the abelian group `ℤ_pⁿ` with `ℤ_p`. -/
noncomputable def completedExteriorPowerEquiv (n : ℕ) [NeZero n] :
    CompletedExteriorPower ℤ n (Fin n → ℤ_[p]) ≃L[ℤ] ℤ_[p] :=
  .ofContinuousLinearMap (CompletedExteriorPower.lift (detIntAlternating p n))
    (liftDet p (CompletedExteriorPower.ιMulti ℤ n _))
    ((existsUnique_forall_apply_det p (detIntAlternating p n)).unique
      (fun v ↦ by simp) fun v ↦ by simp)
    (CompletedExteriorPower.hom_ext <| ContinuousAlternatingMap.ext fun v ↦ by simp)

/-- The isomorphism sends a wedge to the determinant. -/
@[simp]
theorem completedExteriorPowerEquiv_ιMulti {n : ℕ} [NeZero n] (v : Fin n → Fin n → ℤ_[p]) :
    completedExteriorPowerEquiv p n (CompletedExteriorPower.ιMulti ℤ n _ v) = Matrix.det v := by
  rw [completedExteriorPowerEquiv, ContinuousLinearEquiv.coe_ofContinuousLinearMap,
    CompletedExteriorPower.lift_ιMulti, detIntAlternating_apply]

/-- The inverse isomorphism sends the determinant of `v` to the wedge of `v`. -/
@[simp]
theorem completedExteriorPowerEquiv_symm_det {n : ℕ} [NeZero n] (v : Fin n → Fin n → ℤ_[p]) :
    (completedExteriorPowerEquiv p n).symm (Matrix.det v) =
      CompletedExteriorPower.ιMulti ℤ n _ v :=
  (completedExteriorPowerEquiv p n).symm_apply_eq.2 (completedExteriorPowerEquiv_ιMulti p v).symm

/-- The determinant `ℤ_p² × ℤ_p² → ℤ_p` is a profinite exterior square of `ℤ_p²`. -/
theorem isProfiniteExteriorSquare_det : IsProfiniteExteriorSquare (detIntAlternating p 2) :=
  isProfiniteExteriorSquare_iff.2 fun _ ↦ existsUnique_forall_apply_det p

/-- The completed exterior powers of `ℤ_p` of degree at least two vanish. -/
theorem subsingleton_completedExteriorPower {n : ℕ} (hn : 2 ≤ n) :
    Subsingleton (CompletedExteriorPower ℤ n ℤ_[p]) :=
  CompletedExteriorPower.subsingleton_of_dense_span_of_card_lt (fun _ : Unit ↦ 1)
    (by simpa using _root_.PadicInt.dense_span_int_one) (by simpa using Nat.lt_of_succ_le hn)

/-- The algebraic exterior square of the abelian group `ℤ_p` is not zero. -/
theorem nontrivial_exteriorPower_two : Nontrivial (⋀[ℤ]^2 ℤ_[p]) := by
  -- Some `a` in `ℤ_p` is irrational, so `a` and `1` are linearly independent over `ℚ`.
  obtain ⟨a, ha⟩ := _root_.PadicInt.exists_coe_notMem_range_algebraMap p
  have hv : LinearIndependent ℚ ![(a : ℚ_[p]), 1] :=
    linearIndependent_fin2.2 ⟨by simp, fun q hq ↦ ha ⟨q, by simpa [Algebra.smul_def] using hq⟩⟩
  -- So the image of `a ∧ 1` in the exterior square of `ℚ_p` over `ℚ` is not zero.
  let f : ⋀[ℤ]^2 ℤ_[p] →ₗ[ℤ] ⋀[ℚ]^2 ℚ_[p] := exteriorPower.restrictScalars ℤ ℚ ℚ_[p] 2 ∘ₗ
    exteriorPower.map 2 ((Algebra.linearMap ℤ_[p] ℚ_[p]).restrictScalars ℤ)
  have hf : f (exteriorPower.ιMulti ℤ 2 ![a, 1]) = exteriorPower.ιMulti ℚ 2 ![(a : ℚ_[p]), 1] := by
    rw [LinearMap.comp_apply, exteriorPower.map_apply_ιMulti, exteriorPower.restrictScalars_ιMulti]
    congr 1
    ext i
    fin_cases i <;> simp
  refine nontrivial_of_ne (exteriorPower.ιMulti ℤ 2 ![a, 1]) 0 fun h ↦
    (exteriorPower.ιMulti_ne_zero_iff _).2 hv ?_
  rw [← hf, h, map_zero]

/-- The canonical map from the algebraic exterior square of `ℤ_p` to the completed one is not
injective. -/
theorem ofExteriorPower_not_injective :
    ¬ Function.Injective (CompletedExteriorPower.ofExteriorPower ℤ 2 ℤ_[p]) := fun h ↦
  have := subsingleton_completedExteriorPower p le_rfl
  not_subsingleton_iff_nontrivial.2 (nontrivial_exteriorPower_two p) h.subsingleton

end PadicInt

end TauCeti
