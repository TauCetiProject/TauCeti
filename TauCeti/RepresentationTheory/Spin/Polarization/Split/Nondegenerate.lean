/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.QuadraticForm.HalfDiscriminant
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Even
public import TauCeti.RepresentationTheory.Spin.Polarization.Split.Odd
import TauCeti.LinearAlgebra.Matrix.Determinant.FromBlocks
import TauCeti.LinearAlgebra.QuadraticForm.Basic

/-!
# Nondegeneracy of the standard split forms

The standard split forms `TauCeti.splitEvenForm` and `TauCeti.splitOddForm` are nondegenerate in
the sense of `QuadraticForm.IsDiscrNondegenerate` over every commutative ring, with no
invertibility of `2`. In the basis of `M* × M` given by the dual coordinate functionals and the
coordinate vectors, the polar form of `(f, x) ↦ f x` has Gram matrix `fromBlocks 0 1 1 0`, of
determinant `±1`. The form `((f, x), z) ↦ f x + z²` is `xᵀ A x` for the block-diagonal matrix with
blocks `fromBlocks 0 1 0 0` and `1`, so its half-discriminant is `det (fromBlocks 0 1 1 0) * 1`.

Conversely, a quadratic form `q` on a free module of rank `2n` with `n` mutually orthogonal
hyperbolic pairs `(eᵢ, fᵢ)` is isometric to `TauCeti.splitEvenForm`: the map
`(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ` carries the split form to `q`, and it is bijective because the
split form has unit discriminant (`QuadraticForm.bijective_of_isUnit_polarDiscr_comp`). Again no
invertibility of `2` is needed.

## Main results

* `TauCeti.isDiscrNondegenerate_splitEvenForm`: the standard split even form is nondegenerate.
* `TauCeti.isDiscrNondegenerate_splitOddForm`: the standard split odd form is nondegenerate.
* `QuadraticMap.IsHyperbolicFamily.equivalent_splitEvenForm`: a full hyperbolic family splits a
  quadratic form.

## References

* B. Conrad, *Reductive group schemes*, Appendix C.1.
-/

public section

open Module Matrix QuadraticForm

namespace TauCeti

variable (K : Type*) [CommRing K] (n : ℕ)

/-- The standard split even form is nondegenerate over every commutative ring. -/
theorem isDiscrNondegenerate_splitEvenForm : IsDiscrNondegenerate (splitEvenForm K n) := by
  rw [isDiscrNondegenerate_iff_of_even (splitEvenDualBasis K n) (by simp), polarDiscr_def,
    toMatrix_polarBilin_splitEvenForm]
  simpa using isUnit_neg_one.pow n

/-- The standard split odd form is nondegenerate over every commutative ring. -/
theorem isDiscrNondegenerate_splitOddForm : IsDiscrNondegenerate (splitOddForm K n) := by
  let B : LinearMap.BilinForm K (SplitOddSpace K n) :=
    LinearMap.mk₂ K (fun u v => u.1.1 v.1.2 + u.2 * v.2) (by intros; simp; ring)
      (by intros; simp; ring) (by intros; simp; ring) (by intros; simp; ring)
  have hB : B.toQuadraticMap = splitOddForm K n := by ext; simp [B]
  let b := (splitEvenDualBasis K n).prod (Basis.singleton Unit K)
  rw [isDiscrNondegenerate_iff_of_odd b (by simp [Fintype.card_sum, ← two_mul]),
    halfDiscr_eq_halfDet b hB]
  have hM : LinearMap.BilinForm.toMatrix b B =
      fromBlocks (fromBlocks 0 1 0 0) 0 0 (of fun _ _ => 1) := by
    ext ((i | i) | i) ((j | j) | j) <;>
      simp [b, B, LinearMap.BilinForm.toMatrix_apply, Matrix.one_apply, Pi.single_apply]
  rw [hM, halfDet_fromBlocks_zero₁₂_zero₂₁ (by simp), halfDet_unique,
    fromBlocks_transpose, fromBlocks_add]
  simpa using isUnit_neg_one.pow n

variable {K n} in
open _root_.QuadraticMap in
/-- **A full hyperbolic family splits a quadratic form.** If a free module `W` of rank `2n` carries
`n` mutually orthogonal hyperbolic pairs `(e i, f i)` for `q`, then `q` is isometric to the
standard split even form `TauCeti.splitEvenForm K n`, through `(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ`.
No invertibility of `2` is needed. -/
theorem _root_.QuadraticMap.IsHyperbolicFamily.equivalent_splitEvenForm {W : Type*}
    [AddCommGroup W] [Module K W] [Module.Free K W] [Module.Finite K W] {q : QuadraticForm K W}
    {e f : Fin n → W} (h : IsHyperbolicFamily q e f) (hn : finrank K W = 2 * n) :
    q.Equivalent (splitEvenForm K n) := by
  -- The map `(φ, u) ↦ Σ φ(δᵢ) eᵢ + Σ uᵢ fᵢ` carries the split form to `q`.
  let Φ : SplitEvenSpace K n →ₗ[K] W :=
    LinearMap.coprod ((Fintype.linearCombination K e) ∘ₗ
      LinearMap.pi fun i ↦ LinearMap.applyₗ (Pi.single i 1)) (Fintype.linearCombination K f)
  have hΦ (x) : q (Φ x) = splitEvenForm K n x := by
    obtain ⟨φ, u⟩ := x
    have hsum : Φ (φ, u) = ∑ i, (φ (Pi.single i 1) • e i + u i • f i) := by
      simp [Φ, Fintype.linearCombination_apply, Finset.sum_add_distrib]
    -- The planes of the family are mutually orthogonal.
    have horth : Set.Pairwise ((Finset.univ : Finset (Fin n)) : Set (Fin n)) fun i j ↦
        q.IsOrtho (φ (Pi.single i 1) • e i + u i • f i) (φ (Pi.single j 1) • e j + u j • f j) :=
      fun i _ j _ hij ↦ by
        dsimp only
        rw [← isOrtho_polarBilin]
        change polar q _ _ = 0
        simp [polar_add_left, polar_add_right, polar_smul_left, polar_smul_right,
          h.polar_left_left hij, h.polar_left_right_of_ne hij, h.polar_right_left_of_ne hij,
          h.polar_right_right hij]
    rw [hsum, map_sum_of_pairwise_isOrtho q _ _ horth, splitEvenForm_apply]
    conv_rhs => rw [← Finset.univ_sum_single u, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [show Pi.single i (u i) = u i • (Pi.single i 1 : Fin n → K) by
      ext j; simp [Pi.single_apply], map_smul, smul_eq_mul]
    simp [QuadraticMap.map_add, QuadraticMap.map_smul, polar_smul_left, polar_smul_right,
      h.left_isotropic i, h.right_isotropic i, h.polar_left_right i, mul_comm]
  -- It is bijective because the split form has unit discriminant.
  rcases subsingleton_or_nontrivial K with hK | hK
  · have : Subsingleton W := Module.subsingleton K W
    have : Subsingleton (SplitEvenSpace K n) := Module.subsingleton K _
    exact ⟨{ toLinearEquiv := LinearEquiv.ofSubsingleton _ _
             map_app' := fun _ ↦ Subsingleton.elim _ _ }⟩
  have hunit : IsUnit (polarDiscr (q.comp Φ) (splitEvenDualBasis K n)) := by
    rw [show q.comp Φ = splitEvenForm K n from QuadraticMap.ext hΦ]
    exact (isDiscrNondegenerate_iff_of_even (splitEvenDualBasis K n) (by simp)).mp
      (isDiscrNondegenerate_splitEvenForm K n)
  have hbij := bijective_of_isUnit_polarDiscr_comp q (splitEvenDualBasis K n)
    ((finBasisOfFinrankEq K W (hn.trans (two_mul n))).reindex finSumFinEquiv.symm) Φ hunit
  exact ⟨({ toLinearEquiv := LinearEquiv.ofBijective Φ hbij, map_app' := hΦ } :
    (splitEvenForm K n).IsometryEquiv q).symm⟩

end TauCeti
