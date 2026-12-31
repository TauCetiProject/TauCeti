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
import TauCeti.Analysis.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Basic
import TauCeti.LinearAlgebra.Matrix.Charpoly.Diagonal
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Annulus

/-!
# Closed conjugacy classes, and diagonal matrices conjugate into a compact set

Over a Hausdorff topological field `K`, the conjugacy class in `GL n K` of an element with
squarefree characteristic polynomial is closed
(`Matrix.GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly`): it consists of all
elements with the same characteristic polynomial.

Let `Ω` be a compact subset of `GL n K` over a normed field `K`. The characteristic roots of the
matrices of `Ω` are bounded (`IsCompact.exists_forall_norm_le_of_isRoot_charpoly`), and so are
those of the matrices of `Ω⁻¹`, which are their inverses. So there is `C ≥ 1` with
`C⁻¹ ≤ ‖a‖ ≤ C` for every characteristic root `a` of an element of `Ω`.

If `x⁻¹ * diagonal d * x ∈ Ω`, then each `d i` is such a root
(`Matrix.mem_roots_charpoly_of_mul_eq_mul_diagonal`). So the families of units `d` with a
conjugate of `diagonal d` in `Ω` are bounded above and below, and over a proper field they form a
relatively compact set. The same holds for the elements of a split torus
`y * diagonal (n → Kˣ) * y⁻¹` whose conjugacy class meets `Ω`.

## Main results

* `Matrix.GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly`: an element of `GL n K`
  with squarefree characteristic polynomial has a closed conjugacy class.
* `IsCompact.exists_forall_inv_le_norm_le_of_isRoot_charpoly`: there is `C ≥ 1` with
  `C⁻¹ ≤ ‖a‖ ≤ C` for every characteristic root `a` of an element of `Ω`.
* `IsCompact.exists_forall_inv_le_norm_le_of_inv_mul_diagonal_mul_mem`: there is `C ≥ 1` with
  `C⁻¹ ≤ ‖d i‖ ≤ C` whenever a conjugate of `diagonal d` lies in `Ω`.
* `IsCompact.isCompact_closure_setOf_inv_mul_diagonal_mul_mem`: over a proper field, these
  families `d` form a relatively compact set.
* `IsCompact.isCompact_closure_setOf_conj_diagonal_and_inv_mul_mul_mem`: the elements of a split
  torus whose conjugacy class meets `Ω` form a relatively compact set.

## References

* D. Hansen, *Excursion operators and the stable Bernstein center*, Forum Math. Pi (2026),
  §2.3, p. 10, for the statement for elliptic maximal tori of `p`-adic groups.
-/

public section

open Matrix Polynomial Set

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Closed conjugacy classes of `GL n K`.** An element of `GL n K` whose characteristic polynomial
is squarefree has a closed conjugacy class, over any Hausdorff topological field `K`. -/
theorem Matrix.GeneralLinearGroup.isClosed_conjugatesOf_of_squarefree_charpoly {K : Type*} [Field K]
    [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {γ : GL n K}
    (hγ : Squarefree γ.val.charpoly) : IsClosed (conjugatesOf γ) := by
  have hss {g : GL n K} (hg : g.val.charpoly = γ.val.charpoly) :
      Module.End.IsSemisimple g.val.toLin' :=
    Module.End.isSemisimple_of_squarefree_aeval_eq_zero (hg ▸ hγ) (by
      simpa only [toLin'_apply', charpoly_mulVecLin] using
        LinearMap.aeval_self_charpoly g.val.toLin')
  have hset : conjugatesOf γ = Units.val ⁻¹' {A : Matrix n n K | A.charpoly = γ.val.charpoly} := by
    ext g
    exact ⟨fun h ↦ charpoly_eq_of_isConj (IsConj.units_val_iff.2 h),
      fun h ↦ (isConj_iff_charpoly_eq_of_isSemisimple _ (hss rfl) (hss h)).2 h.symm⟩
  rw [hset]
  exact (isClosed_setOf_charpoly_eq _).preimage Units.continuous_val

/-- Let `Ω` be a compact subset of `GL n K` over a normed field `K`. There is `C ≥ 1` such that
`C⁻¹ ≤ ‖a‖ ≤ C` for every root `a` of the characteristic polynomial of an element of `Ω`. -/
theorem IsCompact.exists_forall_inv_le_norm_le_of_isRoot_charpoly {K : Type*} [NormedField K]
    {Ω : Set (GL n K)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ g ∈ Ω, ∀ a : K, (g : Matrix n n K).charpoly.IsRoot a →
      C⁻¹ ≤ ‖a‖ ∧ ‖a‖ ≤ C := by
  obtain ⟨C₁, hC₁⟩ := (hΩ.image Units.continuous_val).exists_forall_norm_le_of_isRoot_charpoly
  obtain ⟨C₂, hC₂⟩ := (hΩ.image (f := fun g : GL n K ↦ ((g⁻¹ : GL n K) : Matrix n n K))
    Units.continuous_coe_inv).exists_forall_norm_le_of_isRoot_charpoly
  refine ⟨max 1 (max C₁ C₂), le_max_left _ _, fun g hg a ha ↦ ⟨?_, ?_⟩⟩
  · have ha0 : a ≠ 0 := by
      rintro rfl
      refine (isUnits_det_units g).ne_zero ?_
      rw [det_eq_sign_charpoly_coeff, coeff_zero_eq_eval_zero, ha.eq_zero, mul_zero]
    have hinv := GeneralLinearGroup.aroots_charpoly_inv (Ω := K) g
    simp only [aroots_def, Algebra.algebraMap_self, Polynomial.map_id] at hinv
    have h := hC₂ _ (mem_image_of_mem _ hg) a⁻¹ (isRoot_of_mem_roots (by
      rw [hinv]
      exact Multiset.mem_map_of_mem _ ((mem_roots (charpoly_monic _).ne_zero).2 ha)))
    rw [norm_inv] at h
    rw [inv_le_comm₀ (by positivity) (norm_pos_iff.2 ha0)]
    exact h.trans ((le_max_right _ _).trans (le_max_right _ _))
  · exact (hC₁ _ (mem_image_of_mem _ hg) a ha).trans ((le_max_left _ _).trans (le_max_right _ _))

/-- Let `Ω` be a compact subset of `GL n K` over a normed field `K`. There is `C ≥ 1` such that
`C⁻¹ ≤ ‖d i‖ ≤ C` for every `i`, whenever `x⁻¹ * diagonal d * x ∈ Ω` for some `x`. -/
theorem IsCompact.exists_forall_inv_le_norm_le_of_inv_mul_diagonal_mul_mem {K : Type*}
    [NormedField K] {Ω : Set (GL n K)} (hΩ : IsCompact Ω) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (x : GL n K) (d : n → Kˣ),
      x⁻¹ * GeneralLinearGroup.diagonal d * x ∈ Ω → ∀ i, C⁻¹ ≤ ‖(d i : K)‖ ∧ ‖(d i : K)‖ ≤ C := by
  obtain ⟨C, hC1, hC⟩ := hΩ.exists_forall_inv_le_norm_le_of_isRoot_charpoly
  refine ⟨C, hC1, fun x d hx i ↦ hC _ hx _ (isRoot_of_mem_roots
    (mem_roots_charpoly_of_mul_eq_mul_diagonal (P := x⁻¹) (d := fun i ↦ (d i : K)) ?_ i))⟩
  rw [← Units.val_mul, mul_inv_cancel_right, Units.val_mul]
  simp [GeneralLinearGroup.coe_diagonal_apply]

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
theorem IsCompact.isCompact_closure_setOf_conj_diagonal_and_inv_mul_mul_mem {K : Type*}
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
