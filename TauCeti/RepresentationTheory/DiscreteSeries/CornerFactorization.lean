/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.LDU
public import TauCeti.RepresentationTheory.DiscreteSeries.HolomorphicWeight
public import TauCeti.RepresentationTheory.DiscreteSeries.LowerLiePart
public import TauCeti.RepresentationTheory.DiscreteSeries.Unitary.Exp
import Mathlib.Analysis.Analytic.Uniqueness
import TauCeti.Analysis.Matrix.PrincipalMinorProd
import TauCeti.LinearAlgebra.Matrix.Charpoly.Inverse

/-!
# Corner factorization near the identity and the model function

Let `ε : n → ℤˣ` be a sign vector and `U(ε) = TauCeti.Fock.unitaryGroup ε`. This file collects the
steps that reduce an identity between analytic functions on `U(ε)` to block diagonal matrices near
`1`, and the transformation law of the model function `TauCeti.DiscreteSeries.holMinors ε w` under
triangular factors.

## Main results

* `TauCeti.DiscreteSeries.eventually_exists_eq_corner_mul_mul_corner`: every matrix `g` near `1`
  is `x' * a * x` with `a` block diagonal for `ε` and in a prescribed neighbourhood of `1`, `x' - 1`
  in the lower left corner block (rows of sign `-1`, columns of sign `1`) and `x - 1` in the upper
  right one.
* `TauCeti.DiscreteSeries.holMinors_mul_mul_of_blockTriangular`: for an order `o` putting the
  signs `1` first and `w` `K`-dominant for `o`, `holMinors ε w (b' * y * b)` is
  `diagChar w b' * diagChar w b * holMinors ε w y` for `b'` lower and `b` upper triangular for `o`
  with nonzero diagonals.
* `TauCeti.DiscreteSeries.analyticAt_holMinors`: the model function is analytic, as a function of
  the entries, at every point of `U(ε)`.
* `TauCeti.DiscreteSeries.eq_of_analyticAt_of_eventually_eq`: two functions of the entries that
  are analytic at every point of `U(ε)` and agree near `1` in `U(ε)` agree on `U(ε)`.

## Implementation notes

The corner factorization is the local block triangular factorization
`TauCeti.DiscreteSeries.exists_eventually_eq_mul_blockTriangularGroup` for the constant signs `1`
and the two-level order `i ↦ -ε i`, followed by splitting off the block diagonal part of the
upper triangular factor. The identity theorem runs along the real-analytic path from `1` to `g`
given by `TauCeti.DiscreteSeries.exists_analytic_path`.

## Provenance

Adapted from `New.eventually_exists_eq_corner_mul_mul_corner`,
`New.holMinors_oppBorel_mul_mul_borel`, `New.analyticAt_holMinors` and
`New.USign.eq_of_analyticAt_of_eventually_eq` in
`src/Lib/DiscreteSeries/Holomorphic/ModelFunction.lean` of
https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean).
-/

public section
noncomputable section

open Matrix Filter Topology

namespace TauCeti.DiscreteSeries

variable {n : Type*} [Fintype n] [DecidableEq n] {ε : n → ℤˣ} {o : n → ℤ}

/-! ### Factorisation near the identity -/

private theorem mem_blockDiagonalSubalgebra_one (x : Matrix n n ℂ) :
    x ∈ Fock.blockDiagonalSubalgebra (1 : n → ℤˣ) :=
  Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun _ _ h ↦ absurd rfl h

omit [Fintype n] [DecidableEq n] in
private theorem neg_coe_lt_neg_coe_iff (s t : ℤˣ) : -(t : ℤ) < -(s : ℤ) ↔ s = -1 ∧ t = 1 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;>
    rcases Int.units_eq_one_or t with rfl | rfl <;> simp

omit [Fintype n] [DecidableEq n] in
/-- If `b` is upper triangular for the two-level order `i ↦ -ε i`, then `b` minus its block
diagonal part lies in the upper right corner block. -/
private theorem isInCornerBlock_sub_entryMask {b : Matrix n n ℂ}
    (hb : b.BlockTriangular fun i ↦ -(ε i : ℤ)) :
    Matrix.IsInCornerBlock (b - entryMask (R := ℂ) (fun i j ↦ ε i = ε j) b) ε 1 (-1) := by
  refine Matrix.isInCornerBlock_iff.2 fun i j hij ↦ ?_
  by_cases h_sign : ε i = ε j
  · simp only [Matrix.sub_apply, entryMask_apply, h_sign, ↓reduceIte, sub_self]
  · have h_signs : ε i = -1 ∧ ε j = 1 := by
      rcases Int.units_eq_one_or (ε i) with hi | hi <;>
        rcases Int.units_eq_one_or (ε j) with hj | hj
      · exact absurd (hi.trans hj.symm) h_sign
      · exact absurd ⟨hi, hj⟩ hij
      · exact ⟨hi, hj⟩
      · exact absurd (hi.trans hj.symm) h_sign
    simp [h_sign, hb ((neg_coe_lt_neg_coe_iff (ε i) (ε j)).2 h_signs)]

open scoped Matrix.Norms.L2Operator in
/-- Each matrix `g` near `1` is `x' * a * x` with `a` block diagonal and in a given neighbourhood
`P` of `1`, with `x - 1` in the upper right block (rows of sign `1`, columns of sign `-1`) and
`x' - 1` in the lower left block. -/
theorem eventually_exists_eq_corner_mul_mul_corner (ε : n → ℤˣ) {P : Set (Matrix n n ℂ)}
    (hP : P ∈ 𝓝 1) :
    ∀ᶠ g : Matrix n n ℂ in 𝓝 1, ∃ x' a x : Matrix n n ℂ,
      Matrix.IsInCornerBlock (x' - 1) ε (-1) 1 ∧ a ∈ Fock.blockDiagonalSubalgebra ε ∧ a ∈ P ∧
        Matrix.IsInCornerBlock (x - 1) ε 1 (-1) ∧ g = x' * a * x := by
  -- Factor `g = (1 + L Z) * b` with `L Z` strictly lower and `b` upper triangular for the
  -- two-level order `-ε`; then `a` is the block diagonal part of `b` and `x = a⁻¹ * b`.
  let o : n → ℤ := fun i ↦ -(ε i : ℤ)
  let L : Matrix n n ℂ →L[ℝ] Matrix n n ℂ := (lowerMask 1 o).restrictScalars ℝ
  let D : Matrix n n ℂ →L[ℂ] Matrix n n ℂ := entryMask fun i j ↦ ε i = ε j
  obtain ⟨ψ, ⟨hψ, hψ_one⟩, h_fac⟩ :=
    exists_eventually_eq_mul_blockTriangularGroup 1 o L (E := fun Z ↦ 1 + Z)
      (.const_add 1 (hasStrictFDerivAt_id 0)) (add_zero 1)
      (fun _ ↦ mem_blockDiagonalSubalgebra_one _) fun Z ↦ by
        ext i j
        by_cases h : o j < o i <;> simp [L, h]
  have h_cont : ContinuousAt (fun y ↦ D (1 + (1 - L) (ψ y))) 1 :=
    D.continuous.continuousAt.comp (continuousAt_const.add
      ((1 - L).continuous.continuousAt.comp hψ.continuousAt))
  have h_one : D (1 + (1 - L) (ψ 1)) = 1 := by
    rw [hψ_one, map_zero, add_zero]
    ext i j
    simp only [D, entryMask_apply]
    split_ifs with h
    · rfl
    · exact (Matrix.one_apply_ne fun hij ↦ h (congrArg ε hij)).symm
  have h_near : ∀ᶠ y : Matrix n n ℂ in 𝓝 1,
      D (1 + (1 - L) (ψ y)) ∈ P ∧ (D (1 + (1 - L) (ψ y))).det ≠ 0 := by
    rw [ContinuousAt, h_one] at h_cont
    exact h_cont.eventually (p := fun m ↦ m ∈ P ∧ m.det ≠ 0) (Filter.Eventually.and hP
      ((continuous_id.matrix_det).continuousAt.eventually_ne (by simp)))
  filter_upwards [h_fac, h_near] with y hy ⟨ha_near, ha_det⟩
  obtain ⟨b, hb, hb_tri, -, -, hy_eq⟩ := hy (mem_blockDiagonalSubalgebra_one y)
  rw [← hb] at ha_near ha_det
  have ha_mem : D b ∈ Fock.blockDiagonalSubalgebra ε :=
    Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.2 fun i j h ↦ by simp [D, h]
  have h_upper : Matrix.IsInCornerBlock ((b : Matrix n n ℂ) - D b) ε 1 (-1) :=
    isInCornerBlock_sub_entryMask (TauCeti.mem_blockTriangularGroup_iff.1 hb_tri)
  refine ⟨1 + L (ψ y), D b, (D b)⁻¹ * b,
    Matrix.isInCornerBlock_iff.2 fun i j hij ↦ ?_, ha_mem, ha_near, ?_, ?_⟩
  · rw [add_sub_cancel_left]
    have h_not : ¬(o j < o i) := fun h ↦
      hij (by simpa using (neg_coe_lt_neg_coe_iff (ε i) (ε j)).1 h)
    simp [L, h_not]
  · have h_sub :
        (D b)⁻¹ * (b : Matrix n n ℂ) - 1 = (D b)⁻¹ * ((b : Matrix n n ℂ) - D b) * 1 := by
      rw [mul_one, mul_sub, nonsing_inv_mul _ ha_det.isUnit]
    rw [h_sub]
    exact h_upper.mul_mul (Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
      (Matrix.nonsing_inv_mem ha_mem)) (Fock.mem_blockDiagonalSubalgebra_iff_apply_eq_zero.1
      (one_mem _))
  · exact hy_eq.trans (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ ha_det.isUnit])

/-! ### The model function -/

/-- Let the order `o` put the signs `1` first and let `w` decrease weakly along `o` within each
block. For `b'` lower and `b` upper triangular for `o`, with nonzero diagonals, the model function
`holMinors ε w` at `b' * y * b` is its value at `y` times `∏ i, b' i i ^ w i` and
`∏ i, b i i ^ w i`. -/
theorem holMinors_mul_mul_of_blockTriangular (ho : IsPosFirstOrder ε o) {w : n → ℤ}
    (hw : IsKDominant ε o w) {b' b : Matrix n n ℂ} (hb' : b'.BlockTriangular (-o))
    (hb'_diag : ∀ i, b' i i ≠ 0) (hb : b.BlockTriangular o) (hb_diag : ∀ i, b i i ≠ 0)
    (y : Matrix n n ℂ) :
    holMinors ε w (b' * y * b) = diagChar w b' * diagChar w b * holMinors ε w y := by
  obtain ⟨h_num, h_den⟩ := ho.isKDominant_shift hw
  have ho_inj := (isPosFirstOrder_iff.1 ho).1
  -- For a weight `v` decreasing along `o`, `m_v (b' * y * b) = χ_v(b') m_v(y) χ_v(b)`.
  have key {v : n → ℤ} (hv : IsKDominant (1 : n → ℤˣ) o v) :
      (b' * y * b).principalMinorProd v =
        diagChar v b' * y.principalMinorProd v * diagChar v b := by
    have hv' {i j : n} (hij : v i < v j) : o j < o i := by
      rcases lt_trichotomy (o i) (o j) with h | h | h
      · exact absurd ((isKDominant_iff.1 hv) i j rfl h) hij.not_ge
      · exact absurd (ho_inj h ▸ hij) (lt_irrefl _)
      · exact h
    have hb'_v : b'.BlockTriangular v := fun i j hij ↦ hb' (by simpa using hv' hij)
    have hb_v : b.BlockTriangular (OrderDual.toDual ∘ v) := fun i j hij ↦ hb (hv' hij)
    rw [hb_v.principalMinorProd_mul_right, mul_assoc, hb'_v.principalMinorProd_mul_left,
      ← mul_assoc, hb'.principalMinorProd_eq_diagChar (neg_injective.comp ho_inj) hb'_diag,
      hb.principalMinorProd_eq_diagChar ho_inj hb_diag]
  set c : n → ℤ := fun i ↦ if ε i = 1 then 2 * ∑ j : n, |w j| else 0
  have h_add {d : Matrix n n ℂ} (hd : ∀ i, d i i ≠ 0) :
      diagChar (fun i ↦ w i + c i) d = diagChar w d * diagChar c d :=
    diagChar_add (w := w) (w' := c) hd
  have h_ne {d : Matrix n n ℂ} (hd : ∀ i, d i i ≠ 0) : diagChar c d ≠ 0 := by
    rw [diagChar_def]
    exact Finset.prod_ne_zero_iff.2 fun i _ ↦ zpow_ne_zero _ (hd i)
  simp only [holMinors_def]
  rw [key h_num, key h_den, h_add hb'_diag, h_add hb_diag, mul_div_mul_comm,
    mul_div_mul_comm (diagChar w b' * diagChar c b'), mul_div_cancel_right₀ _ (h_ne hb'_diag),
    mul_div_cancel_right₀ _ (h_ne hb_diag)]
  ring

/-- The model function `holMinors ε w`, as a function of the entries, is analytic at each point of
`U(ε)`, for every weight `w`: its denominator is a power of the principal minor on the signs `1`,
nonzero on the group. -/
theorem analyticAt_holMinors (w : n → ℤ) (g : Fock.unitaryGroup ε) :
    AnalyticAt ℂ (fun M : n → n → ℂ ↦ holMinors ε w (Matrix.of M))
      (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) := by
  have hg := Matrix.GeneralLinearGroup.det_ne_zero (g : GL n ℂ)
  have h_entry (a c : n) : AnalyticAt ℂ (fun M : n → n → ℂ ↦ Matrix.of M a c)
      (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) :=
    ContinuousLinearMap.analyticAt ((ContinuousLinearMap.proj c).comp
      (ContinuousLinearMap.proj a : (n → n → ℂ) →L[ℂ] (n → ℂ))) _
  simp only [holMinors_def]
  exact (analyticAt_principalMinorProd h_entry hg _).div
    (analyticAt_principalMinorProd h_entry hg _)
    (principalMinorProd_ite_ne_zero ε g (by positivity))

/-- Let `f` and `f'` be functions of the entries of a matrix that are analytic at each point of
`U(ε)`. If they agree near `1` in the group, they agree on the whole group. -/
theorem eq_of_analyticAt_of_eventually_eq {f f' : (n → n → ℂ) → ℂ}
    (hf : ∀ g : Fock.unitaryGroup ε, AnalyticAt ℂ f fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (hf' : ∀ g : Fock.unitaryGroup ε, AnalyticAt ℂ f' fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (h_near : ∀ᶠ g : Fock.unitaryGroup ε in 𝓝 1,
      f (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) =
        f' fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j)
    (g : Fock.unitaryGroup ε) :
    f (fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) =
      f' fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j := by
  -- Restrict both functions to an analytic path from `1` to `g`.
  open scoped Matrix.Norms.L2Operator in
  obtain ⟨c, hc_zero, hc_one, hc, -⟩ :=
    exists_analytic_path (ε' := 1) g (mem_blockDiagonalSubalgebra_one _)
  have hc_entry (i j : n) (t : ℝ) :
      AnalyticAt ℝ (fun s : ℝ ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j) t := by
    open scoped Matrix.Norms.L2Operator in
    exact ((Matrix.entryLinearMap (R := ℝ) (α := ℂ) i j).toContinuousLinearMap.analyticAt _).comp
      (hc t)
  have hc_cont : Continuous c :=
    (Matrix.unitaryGroupOf.isClosedEmbedding_val Fock.isUnit_signMatrix).continuous_iff.mpr
      (continuous_matrix fun i j ↦ continuous_iff_continuousAt.2 fun t ↦
        (hc_entry i j t).continuousAt)
  have h_comp {q : (n → n → ℂ) → ℂ}
      (hq : ∀ g : Fock.unitaryGroup ε, AnalyticAt ℂ q fun i j ↦ ((g : GL n ℂ) : Matrix n n ℂ) i j) :
      AnalyticOnNhd ℝ (fun t : ℝ ↦ q fun i j ↦ ((c t : GL n ℂ) : Matrix n n ℂ) i j) Set.univ :=
    fun t _ ↦ (hq (c t)).restrictScalars.comp
      (f := fun s i j ↦ ((c s : GL n ℂ) : Matrix n n ℂ) i j)
      (AnalyticAt.pi fun i ↦ AnalyticAt.pi fun j ↦ hc_entry i j t)
  have h_path := AnalyticOnNhd.eq_of_eventuallyEq (h_comp hf) (h_comp hf') (z₀ := 0)
    ((hc_cont.tendsto' 0 1 hc_zero).eventually h_near)
  simpa [hc_one] using congrFun h_path 1

end TauCeti.DiscreteSeries
