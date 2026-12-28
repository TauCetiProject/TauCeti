/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.Padics.ProperSpace
public import TauCeti.Topology.Algebra.Module.CompletedExteriorPower.Profinite
import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.Topology.Separation.Connected
import TauCeti.LinearAlgebra.Alternating.RestrictScalars
import TauCeti.LinearAlgebra.Determinant.Basic
import TauCeti.NumberTheory.Padics.Cardinality
import TauCeti.NumberTheory.Padics.Module
import TauCeti.Topology.Algebra.LinearTopology
import TauCeti.Topology.Algebra.Module.Alternating.Determinant

/-!
# Completed exterior powers of `ℤ_p` and `ℤ_pⁿ` as abelian groups

The completed exterior powers over `ℤ` of the profinite abelian groups `ℤ_p` and `ℤ_pⁿ` are the
exterior powers over `ℤ_p`:

* every completed exterior power of `ℤ_p` of degree at least two is zero, and
* for `n ≠ 0` the determinant is an isomorphism of the `n`-th completed exterior power of `ℤ_pⁿ`
  with `ℤ_p`. In particular the profinite exterior square of `ℤ_p²` is `ℤ_p`.

Both follow from the density of `ℤ` in `ℤ_p`. The algebraic exterior powers over `ℤ` are different.
The group `⋀[ℤ]^2 ℤ_p` is not zero, because `ℚ_p` has dimension greater than one over `ℚ`, so the
canonical map to the completed exterior square is not injective.

## Main definitions

* `TauCeti.PadicInt.detIntAlternating`: the determinant as a continuous `ℤ`-alternating map.
* `TauCeti.PadicInt.completedExteriorPowerEquiv`: the isomorphism induced by the determinant.

## Main results

* `TauCeti.PadicInt.existsUnique_forall_apply_det`: every continuous alternating map of `n`
  variables from `ℤ_pⁿ` to a Hausdorff abelian group factors uniquely through the determinant.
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
    detIntAlternating p n v = Matrix.det v :=
  detRowContinuousAlternating_apply v

/-- The matrix whose rows are the standard basis vectors has determinant `1`. -/
private theorem det_single_one {R : Type*} [CommRing R] (n : ℕ) :
    Matrix.det (fun i : Fin n ↦ (Pi.single i 1 : Fin n → R)) = 1 :=
  (congrArg Matrix.det (Matrix.ext fun _ _ ↦ Matrix.one_eq_pi_single.symm)).trans Matrix.det_one

/-- For `n ≠ 0`, every continuous `ℤ`-alternating map of `n` variables from `ℤ_pⁿ` to a Hausdorff
abelian group factors through the determinant by a unique continuous homomorphism. -/
theorem existsUnique_forall_apply_det {n : ℕ} [NeZero n] {B : Type*} [AddCommGroup B]
    [TopologicalSpace B] [T2Space B] (c : (Fin n → ℤ_[p]) [⋀^Fin n]→L[ℤ] B) :
    ∃! φ : ℤ_[p] →L[ℤ] B, ∀ v, φ (detIntAlternating p n v) = c v := by
  let e (i : Fin n) : Fin n → ℤ_[p] := Pi.single i 1
  have he : detIntAlternating p n e = 1 := by
    rw [detIntAlternating_apply, det_single_one]
  let φ : ℤ_[p] →L[ℤ] B := c.toContinuousLinearMap e 0 ∘L
    ContinuousLinearMap.single ℤ (fun _ : Fin n ↦ ℤ_[p]) 0
  have hφ : φ 1 = c e := by
    simp only [φ, ContinuousLinearMap.comp_apply, ContinuousLinearMap.single_apply,
      ContinuousAlternatingMap.toContinuousLinearMap_apply]
    exact congrArg c (Function.update_eq_self 0 e)
  refine ⟨φ, fun v ↦ ?_, fun ψ hψ ↦
    ContinuousLinearMap.ext_on _root_.PadicInt.dense_span_int_one ?_⟩
  · -- Both sides are continuous in `v`, so it suffices to compare them on integer matrices.
    refine congrFun (DenseRange.equalizer
      (f := fun (M : Fin n → Fin n → ℤ) i j ↦ (M i j : ℤ_[p]))
      (.piMap fun _ ↦ .piMap fun _ ↦ _root_.PadicInt.denseRange_intCast)
      (φ.continuous.comp (detIntAlternating p n).cont) c.cont (funext fun M ↦ ?_)) v
    -- There the pullback of `c` to `ℤⁿ` is a multiple of the determinant.
    let f := c.toAlternatingMap.compLinearMap ((Algebra.linearMap ℤ ℤ_[p]).compLeft (Fin n))
    have h := DFunLike.congr_fun (f.eq_basis_det_smulRight (Pi.basisFun ℤ (Fin n))) M
    have hfe : f (Pi.basisFun ℤ (Fin n)) = c e := by
      refine congrArg c (funext fun i ↦ funext fun j ↦ ?_)
      by_cases hij : j = i <;> simp [e, hij]
    have hdet : detIntAlternating p n (fun i j ↦ (M i j : ℤ_[p])) =
        ((Matrix.det (Matrix.of M) : ℤ) : ℤ_[p]) := by
      rw [detIntAlternating_apply]
      exact ((Int.castRingHom ℤ_[p]).map_det M).symm
    rw [AlternatingMap.smulRight_apply, hfe, Pi.basisFun_det_apply] at h
    refine ((congrArg φ hdet).trans ?_).trans h.symm
    rw [← hφ, ← map_smul, zsmul_eq_mul, mul_one]
  · rintro _ rfl
    rw [hφ, ← hψ, he]

/-- For `n ≠ 0`, the determinant induces an isomorphism of the `n`-th completed exterior power of
the abelian group `ℤ_pⁿ` with `ℤ_p`. -/
noncomputable def completedExteriorPowerEquiv (n : ℕ) [NeZero n] :
    CompletedExteriorPower ℤ n (Fin n → ℤ_[p]) ≃L[ℤ] ℤ_[p] :=
  .ofContinuousLinearMap (CompletedExteriorPower.lift (detIntAlternating p n))
    (existsUnique_forall_apply_det p (CompletedExteriorPower.ιMulti ℤ n _)).exists.choose
    ((existsUnique_forall_apply_det p (detIntAlternating p n)).unique
      (fun v ↦ by
        simp [-detIntAlternating_apply, (existsUnique_forall_apply_det p _).exists.choose_spec])
      fun v ↦ rfl)
    (CompletedExteriorPower.hom_ext <| ContinuousAlternatingMap.ext fun v ↦ by
      simp [-detIntAlternating_apply, (existsUnique_forall_apply_det p _).exists.choose_spec])

/-- The isomorphism sends a wedge to the determinant. -/
@[simp]
theorem completedExteriorPowerEquiv_ιMulti {n : ℕ} [NeZero n] (v : Fin n → Fin n → ℤ_[p]) :
    completedExteriorPowerEquiv p n (CompletedExteriorPower.ιMulti ℤ n _ v) = Matrix.det v :=
  (CompletedExteriorPower.lift_ιMulti (detIntAlternating p n) v).trans (detIntAlternating_apply p v)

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
  CompletedExteriorPower.subsingleton_of_dense_span_singleton hn _root_.PadicInt.dense_span_int_one

/-- The algebraic exterior square of the abelian group `ℤ_p` is not zero. -/
theorem nontrivial_exteriorPower_two : Nontrivial (⋀[ℤ]^2 ℤ_[p]) := by
  -- By cardinality some `x = a / b` in `ℚ_p` is irrational. So `a`, `b` are independent over `ℚ`.
  obtain ⟨x, hx⟩ : ∃ x : ℚ_[p], ∀ q : ℚ, (q : ℚ_[p]) ≠ x := by
    by_contra! h
    have := Cardinal.mk_le_aleph0_iff.2 (Function.Surjective.countable (f := ((↑) : ℚ → ℚ_[p])) h)
    rw [Padic.cardinalMk_eq_continuum] at this
    exact this.not_gt Cardinal.aleph0_lt_continuum
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := ℤ_[p]) x
  have hb0 : (algebraMap ℤ_[p] ℚ_[p] b) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb
  let v : Fin 2 → ℚ_[p] := ![algebraMap ℤ_[p] ℚ_[p] a, algebraMap ℤ_[p] ℚ_[p] b]
  have hv : LinearIndependent ℚ v := by
    refine linearIndependent_fin2.2 ⟨hb0, fun q hq ↦ hx q ?_⟩
    rw [eq_div_iff hb0]
    simpa [v, Rat.smul_def] using hq
  -- So some `ℚ`-linear map `ℚ_p → ℚ²` sends `a` and `b` to the standard basis.
  obtain ⟨F, hF⟩ := (Fintype.linearCombination ℚ v).exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (linearIndependent_iff_injective_fintypeLinearCombination.1 hv))
  have hFv (i : Fin 2) : F (v i) = Pi.single i 1 := by
    simpa using LinearMap.congr_fun hF (Pi.single i 1)
  -- The determinant of `F` is an alternating map on `ℤ_p` taking the value `1` at `(a, b)`.
  let g : ℤ_[p] [⋀^Fin 2]→ₗ[ℤ] ℚ := (detRowAlternating.restrictScalars ℤ).compLinearMap
    (F.restrictScalars ℤ ∘ₗ (Algebra.linearMap ℤ_[p] ℚ_[p]).restrictScalars ℤ)
  have hg : g ![a, b] = 1 := by
    have hrow : (fun i ↦ F (algebraMap ℤ_[p] ℚ_[p] (![a, b] i))) = fun i ↦ Pi.single i 1 :=
      funext fun i ↦ by rw [← hFv]; fin_cases i <;> rfl
    exact (AlternatingMap.restrictScalars_apply ℤ detRowAlternating _).trans
      ((congrArg Matrix.det hrow).trans (det_single_one 2))
  refine nontrivial_of_ne (exteriorPower.ιMulti ℤ 2 ![a, b]) 0 fun h ↦ one_ne_zero (α := ℚ) ?_
  rw [← hg, ← exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, h, map_zero]

/-- The canonical map from the algebraic exterior square of `ℤ_p` to the completed one is not
injective. -/
theorem not_injective_ofExteriorPower :
    ¬ Function.Injective (CompletedExteriorPower.ofExteriorPower ℤ 2 ℤ_[p]) := fun h ↦
  have := subsingleton_completedExteriorPower p le_rfl
  not_subsingleton_iff_nontrivial.2 (nontrivial_exteriorPower_two p) h.subsingleton

end PadicInt

end TauCeti
