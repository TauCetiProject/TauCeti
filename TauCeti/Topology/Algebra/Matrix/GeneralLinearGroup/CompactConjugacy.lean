/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.Topology.Instances.Matrix
public import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Analysis.Polynomial.CauchyBound
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Diagonal matrices conjugate into a compact set

Over a normed field `K`, the characteristic roots of the matrices in a compact set are bounded:
the coefficients of the characteristic polynomial are continuous, so they are bounded on the set,
and Cauchy's bound `Polynomial.cauchyBound` bounds the roots of a monic polynomial by its
coefficients.

Let `Ω` be a compact subset of `GL n K`. If `x⁻¹ * diagonal d * x ∈ Ω`, then each `d i` is a root
of the characteristic polynomial of a matrix of `Ω`, and each `(d i)⁻¹` is a root of the
characteristic polynomial of a matrix of `Ω⁻¹`. So the families of units `d` with a conjugate
of `diagonal d` in `Ω` are bounded above and below, and over a proper field they form a relatively
compact set. The same holds for the elements of a split torus `y * diagonal (n → Kˣ) * y⁻¹`
whose conjugacy class meets `Ω`.

## Main results

* `IsCompact.exists_forall_norm_le_of_isRoot_charpoly`: the characteristic roots of the matrices
  of a compact set are bounded.
* `Matrix.GeneralLinearGroup.isRoot_charpoly_inv_mul_diagonal_mul`: each `d i` is a root of the
  characteristic polynomial of `x⁻¹ * diagonal d * x`.
* `IsCompact.exists_forall_inv_le_norm_le_of_inv_mul_diagonal_mul_mem`: there is `C ≥ 1` with
  `C⁻¹ ≤ ‖d i‖ ≤ C` whenever a conjugate of `diagonal d` lies in `Ω`.
* `IsCompact.isCompact_closure_setOf_inv_mul_diagonal_mul_mem`: over a proper field, these
  families `d` form a relatively compact set.
* `IsCompact.isCompact_closure_setOf_conj_diagonal_and_inv_mul_mem`: the elements of a split
  torus whose conjugacy class meets `Ω` form a relatively compact set.

## References

* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum Math. Pi (2026),
  §2.3, p. 10, for the statement for elliptic maximal tori of `p`-adic groups.
-/

public section

open Matrix Polynomial Set NNReal

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Over a normed field, the roots of the characteristic polynomials of the matrices in a compact
set `Ω` are bounded: there is `C` with `‖a‖ ≤ C` for every root `a` of `A.charpoly`, `A ∈ Ω`. -/
theorem IsCompact.exists_forall_norm_le_of_isRoot_charpoly {K : Type*} [NormedField K]
    {Ω : Set (Matrix n n K)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, ∀ A ∈ Ω, ∀ a : K, A.charpoly.IsRoot a → ‖a‖ ≤ C := by
  obtain ⟨B, hB⟩ := hΩ.bddAbove_image (f := fun A : Matrix n n K ↦
    ∑ k ∈ Finset.range (Fintype.card n), ‖A.charpoly.coeff k‖₊)
    (continuous_finsetSum _ fun k _ ↦ (continuous_charpoly_coeff k).nnNorm).continuousOn
  refine ⟨B + 1, fun A hA a ha ↦ ?_⟩
  have hle : cauchyBound A.charpoly ≤ B + 1 := by
    refine (charpoly_monic A).cauchyBound_le fun i hi ↦ ?_
    rw [charpoly_natDegree_eq_dim] at hi
    exact (Finset.single_le_sum (f := fun k ↦ ‖A.charpoly.coeff k‖₊) (fun _ _ ↦ bot_le)
      (Finset.mem_range.2 hi)).trans (hB (mem_image_of_mem _ hA))
  have := (ha.norm_lt_cauchyBound (charpoly_monic A).ne_zero).le.trans hle
  exact_mod_cast this

/-- Each entry `d i` of a family of units is a root of the characteristic polynomial of the
conjugate `x⁻¹ * diagonal d * x` of the diagonal matrix. -/
theorem Matrix.GeneralLinearGroup.isRoot_charpoly_inv_mul_diagonal_mul {R : Type*} [CommRing R]
    (x : GL n R) (d : n → Rˣ) (i : n) :
    ((x⁻¹ * GeneralLinearGroup.diagonal d * x : GL n R) : Matrix n n R).charpoly.IsRoot (d i) := by
  rw [Units.val_mul, Units.val_mul, Matrix.coe_units_inv, charpoly_units_conj']
  simp only [GeneralLinearGroup.coe_diagonal_apply, charpoly_diagonal, IsRoot.def, eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Let `Ω` be a compact subset of `GL n K` over a normed field `K`. There is `C ≥ 1` such that
`C⁻¹ ≤ ‖d i‖ ≤ C` for every `i`, whenever `x⁻¹ * diagonal d * x ∈ Ω` for some `x`. -/
theorem IsCompact.exists_forall_inv_le_norm_le_of_inv_mul_diagonal_mul_mem {K : Type*}
    [NormedField K] {Ω : Set (GL n K)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : GL n K) (d : n → Kˣ),
      x⁻¹ * GeneralLinearGroup.diagonal d * x ∈ Ω → ∀ i, C⁻¹ ≤ ‖(d i : K)‖ ∧ ‖(d i : K)‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (hΩ.image Units.continuous_val).exists_forall_norm_le_of_isRoot_charpoly
  obtain ⟨C₂, hC₂⟩ := (hΩ.image (f := fun g : GL n K ↦ ((g⁻¹ : GL n K) : Matrix n n K))
    Units.continuous_coe_inv).exists_forall_norm_le_of_isRoot_charpoly
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun x d hx i ↦ ⟨?_, ?_⟩⟩
  · have hinv : (x⁻¹ * GeneralLinearGroup.diagonal d * x)⁻¹ =
        x⁻¹ * GeneralLinearGroup.diagonal d⁻¹ * x := by
      rw [map_inv, _root_.mul_inv_rev, _root_.mul_inv_rev, inv_inv, mul_assoc]
    have h := hC₂ _ (mem_image_of_mem _ hx) ((d⁻¹ i : Kˣ) : K) (by
      simp only [hinv]
      exact GeneralLinearGroup.isRoot_charpoly_inv_mul_diagonal_mul x d⁻¹ i)
    rw [Pi.inv_apply, Units.val_inv_eq_inv_val, norm_inv] at h
    have hpos : 0 < ‖(d i : K)‖ := norm_pos_iff.2 (d i).ne_zero
    rw [inv_le_comm₀ (by positivity) hpos]
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hC₁ _ (mem_image_of_mem _ hx) _ (GeneralLinearGroup.isRoot_charpoly_inv_mul_diagonal_mul
      x d i)).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Let `Ω` be a compact subset of `GL n K` over a proper normed field `K`. The families of units
`d` such that `x⁻¹ * diagonal d * x ∈ Ω` for some `x` form a set with compact closure. -/
theorem IsCompact.isCompact_closure_setOf_inv_mul_diagonal_mul_mem {K : Type*} [NormedField K]
    [ProperSpace K] {Ω : Set (GL n K)} (hΩ : IsCompact Ω) :
    IsCompact (closure
      {d : n → Kˣ | ∃ x : GL n K, x⁻¹ * GeneralLinearGroup.diagonal d * x ∈ Ω}) := by
  obtain ⟨C, hC1, hC⟩ := hΩ.exists_forall_inv_le_norm_le_of_inv_mul_diagonal_mul_mem
  refine (isCompact_univ_pi fun _ ↦ TauCeti.isCompact_setOf_le_norm_val_le (K := K)
    (inv_pos.2 (zero_lt_one.trans_le hC1)) C).closure_of_subset ?_
  rintro d ⟨x, hx⟩ i -
  exact hC x d hx i

/-- Let `Ω` be a compact subset of `GL n K` over a proper normed field `K`, and `y ∈ GL n K`.
The elements `g` of the split torus `y * diagonal (n → Kˣ) * y⁻¹` such that `x⁻¹ * g * x ∈ Ω`
for some `x` form a set with compact closure. -/
theorem IsCompact.isCompact_closure_setOf_conj_diagonal_and_inv_mul_mem {K : Type*}
    [NormedField K] [ProperSpace K] {Ω : Set (GL n K)} (hΩ : IsCompact Ω) (y : GL n K) :
    IsCompact (closure {g : GL n K | (∃ d, y⁻¹ * g * y = GeneralLinearGroup.diagonal d) ∧
      ∃ x : GL n K, x⁻¹ * g * x ∈ Ω}) := by
  refine (hΩ.isCompact_closure_setOf_inv_mul_diagonal_mul_mem.image
    (f := fun d ↦ y * GeneralLinearGroup.diagonal d * y⁻¹)
    ((continuous_const.mul TauCeti.continuous_diagGL).mul continuous_const)).closure_of_subset ?_
  rintro g ⟨⟨d, hd⟩, x, hx⟩
  refine ⟨d, subset_closure ⟨y⁻¹ * x, ?_⟩, ?_⟩
  · rw [← hd]
    simpa [mul_assoc] using hx
  · simp [← hd, mul_assoc]
