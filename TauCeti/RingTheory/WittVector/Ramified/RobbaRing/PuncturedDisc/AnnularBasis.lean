/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Matrix.Ultra.Mul
public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Boundary
public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Basic

import TauCeti.Algebra.Ring.Action.ConjAct
import TauCeti.Analysis.Matrix.Normed
import TauCeti.Analysis.Matrix.Ultra.Factorization
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Basic
import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Integral
import TauCeti.Topology.Instances.Matrix
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Extending a Frobenius matrix to a punctured disc after a change of basis over an annulus

Let `B_[r,s]` be the ring of functions on the relative period annulus with exponents in `[r, s]`,
and `B_(0,r]` the one for the punctured disc. A module with Frobenius over the fundamental annulus
with exponents in `[r, q r]` has on a basis `e` a Frobenius matrix `G` over the ring `B_[r,r]` of
the boundary circle. A change of basis `U` replaces `G` by `ρ(U)⁻¹ G φ(U)`, where `ρ` and `φ` are
the restriction to the inner circle and the Frobenius from the outer to the inner circle
(`TauCeti.RamifiedWittVector.boundaryRestrict`, `TauCeti.RamifiedWittVector.boundaryFrobenius`).

Let the `q`-th power map of the coefficient algebra be surjective, and let `Δ` be the diagonal
matrix of the powers `π ^ d i`. This file proves that if `‖G Δ - 1‖ < 1`, then a change of basis
over the fundamental annulus makes the Frobenius matrix extend to an invertible matrix over the
punctured disc, of the form `(1 + π Y) Δ⁻¹`, where `Y` has integral entries. Only the matrix is
extended. That the new basis comes from a basis of a module over the punctured disc is a different
statement, which is not proved here. The result is a step in the construction of pure models of
Frobenius modules by Kedlaya and Liu.

## Main results

* `TauCeti.RamifiedWittVector.exists_mul_boundaryFrobenius_eq_boundaryRestrict_mul`: the
  change of basis and the extended matrix, if the `q`-th power map is surjective and
  `‖G Δ - 1‖ < 1`.

## Implementation notes

Write `F = G Δ` and `ψ(U) = Δ⁻¹ φ(U) Δ`. The equation is `F ψ(U) = ρ(U) (1 + π Y)`, and it is solved
by successive approximation (`Matrix.GeneralLinearGroup.exists_mul_map_eq_map_mul_one_add`). In each
step the entry with index `(i, j)` of the error is written as `π w + ρ(v) - πᵉ φ(v)` with
`e = d j - d i`, up to a remainder of at most half the bound for the error
(`TauCeti.RamifiedWittVector.exists_norm_sub_algebraMap_add_boundaryRestrict_sub_lt`).

Kedlaya and Liu assume in addition that `|d i - d j| ≤ h` for all `i` and `j` and that
`‖G Δ - 1‖ < c ^ h`. Then they can take `v` to be the part of the error with nonpositive powers of
`π`, because `πᵉ φ(v)` is small. This can fail for `e < 0` if the error is not small compared to
`c ^ (-e)`. Here the correction is chosen separately for each term of a finite sum of monomials
`πⁱ [a]` that approximates the error. The terms with `i > 0` give `π w`. A term with `i ≤ 0` is its
own correction if `πᵉ φ(πⁱ [a])` is small. Otherwise its correction is `-πⁱ⁻ᵉ [b]` with `b ^ q = a`:
the Frobenius part `-πᵉ φ(-πⁱ⁻ᵉ [b])` is equal to `πⁱ [a]`, and the restriction `ρ(-πⁱ⁻ᵉ [b])` is
small. The sum of these corrections is `v`, and both cases can occur in it. So the additional
assumption is not needed. The bounds by `c ^ h` in their statement follow from the bounds by
`‖G Δ - 1‖` here.

The matrix `Y` is first found over the boundary circle, and it extends to the punctured disc because
the outer circle controls integral functions
(`TauCeti.RamifiedWittVector.map_puncturedDiscToInterval_topologicalClosure_bot`).

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Lemma 7.1.2. Their radius `r` is the exponent `q r` here, for the `p ^ a`-power Frobenius with
  `q = p ^ a`.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Matrix Filter Topology
open scoped MatrixGroups Matrix.Norms.Elementwise

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (hr : 0 < r)

local notation "q" => Nat.card (ResidueField O)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The functions on the circle with exponent `r`. -/
local notation "B₀" => IntervalRing hpow hπ hc hr hr

/-- The functions on the fundamental annulus with exponents in `[r, q r]`. -/
local notation "B₁" => IntervalRing hpow hπ hc hr
  (mul_pos (Iff.mpr Nat.cast_pos Nat.card_pos) hr : 0 < (q : ℝ) * r)

/-- The ring of functions on the punctured disc with exponents in `(0, r]`. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc r

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The diagonal matrix of the powers `π ^ d i` over the ring of the boundary circle. -/
local notation "Δ₀" d:max => GeneralLinearGroup.diagonal fun i ↦
  intervalRingUniformizer hpow hπ hc hr hr ^ (d i : ℤ)

/-- The diagonal matrix of the powers `π ^ d i` over the ring of the punctured disc. -/
local notation "Δ" d:max => GeneralLinearGroup.diagonal fun i ↦
  puncturedDiscUniformizer hpow hπ hc r ^ (d i : ℤ)

/-- Restriction of functions on the punctured disc to the boundary circle with exponent `r`. -/
local notation "res" => (puncturedDiscToInterval hr le_rfl le_rfl : D →ₐ[Wᵇ] B₀)

/-- The elements of `B_[r,r]` that are `π` times an integral function. -/
private noncomputable def piIntegral : AddSubmonoid B₀ :=
  (⊥ : Subalgebra Wᵇ B₀).topologicalClosure.toSubsemiring.toAddSubmonoid.comap
    (AddMonoidHom.mulLeft (((intervalRingUniformizer hpow hπ hc hr hr)⁻¹ : B₀ˣ) : B₀))

variable {hpow hπ hc hr}

private theorem mem_piIntegral {x : B₀} : x ∈ piIntegral hpow hπ hc hr ↔
    ((intervalRingUniformizer hpow hπ hc hr hr)⁻¹ : B₀ˣ) * x ∈
      (⊥ : Subalgebra Wᵇ B₀).topologicalClosure := Iff.rfl

private theorem isClosed_piIntegral : IsClosed (piIntegral hpow hπ hc hr : Set B₀) :=
  (⊥ : Subalgebra Wᵇ B₀).isClosed_topologicalClosure.preimage (continuous_const_mul _)

private theorem algebraMap_self_mul_mem_piIntegral (w : Wᵇ) :
    algebraMap O B₀ π * algebraMap Wᵇ B₀ w ∈ piIntegral hpow hπ hc hr := by
  rw [mem_piIntegral, ← coe_intervalRingUniformizer, Units.inv_mul_cancel_left]
  exact Subalgebra.algebraMap_mem _ w

/-- An element of `piIntegral` is `π` times the restriction of an integral function on the
punctured disc. -/
private theorem exists_eq_of_mem_piIntegral {x : B₀} (hx : x ∈ piIntegral hpow hπ hc hr) :
    ∃ y ∈ (⊥ : Subalgebra Wᵇ D).topologicalClosure, algebraMap O B₀ π * res y = x := by
  obtain ⟨y, hy, hyx⟩ :=
    (map_puncturedDiscToInterval_topologicalClosure_bot hr).ge (mem_piIntegral.1 hx)
  refine ⟨y, hy, ?_⟩
  rw [RingHom.coe_coe] at hyx
  rw [hyx, ← coe_intervalRingUniformizer, Units.mul_inv_cancel_left]

/-- A matrix `1 + X` over the boundary circle, with `‖X‖ < 1` and with `X` divisible by `π` in the
integral functions, comes from an invertible matrix over the punctured disc. -/
private theorem exists_GL_map_eq_one_add {X : Matrix ι ι B₀}
    (hX : X ∈ (piIntegral hpow hπ hc hr).matrix) (hX1 : ‖X‖ < 1) :
    ∃ (M : GL ι D) (Y : Matrix ι ι D),
      Y ∈ (⊥ : Subalgebra Wᵇ D).topologicalClosure.toSubring.matrix ∧
      (M : Matrix ι ι D) = 1 + algebraMap O D π • Y ∧ (M : Matrix ι ι D).map res = 1 + X := by
  choose Y hY hYX using fun i j ↦ exists_eq_of_mem_piIntegral (hX i j)
  have hO : algebraMap O D π = algebraMap Wᵇ D (algebraMap O Wᵇ π) :=
    IsScalarTower.algebraMap_apply ..
  have hmem (i j) : algebraMap O D π * Y i j ∈ (⊥ : Subalgebra Wᵇ D).topologicalClosure :=
    mul_mem (hO ▸ Subalgebra.algebraMap_mem _ _) (hY i j)
  have hres (i j) : res (algebraMap O D π * Y i j) = X i j := by
    rw [map_mul, hO, AlgHom.commutes, ← IsScalarTower.algebraMap_apply, hYX]
  have hunit : IsUnit (1 + algebraMap O D π • of Y) := by
    rw [isUnit_iff_isUnit_det, isUnit_puncturedPeriodDiscRing_iff]
    intro s hs hsr
    rw [← RingHom.coe_coe, RingHom.map_det, ← isUnit_iff_isUnit_det]
    let _ : NormedRing (Matrix ι ι (IntervalRing hpow hπ hc hs (hs.trans_le hsr))) :=
      elementwiseNormedRing
    have : CompleteSpace (Matrix ι ι (IntervalRing hpow hπ hc hs (hs.trans_le hsr))) :=
      Matrix.elementwiseCompleteSpace
    set Z := (algebraMap O D π • of Y).map (puncturedDiscToInterval hs hsr le_rfl) with hZ
    have hZ1 : ‖-Z‖ < 1 := by
      rw [norm_neg, norm_lt_iff one_pos]
      intro i j
      have hXij := (norm_apply_le_norm X (i := i) (j := j)).trans_lt hX1
      refine (norm_puncturedDiscToInterval_le_max_of_mem_topologicalClosure hs hsr le_rfl
        (hmem i j)).trans_lt ?_
      rw [hres]
      exact max_lt (Real.rpow_lt_one (norm_nonneg _) hXij (div_pos hs hr)) hXij
    simpa [hZ, Matrix.map_add] using isUnit_one_sub_of_norm_lt_one hZ1
  refine ⟨hunit.unit, of Y, fun i j ↦ hY i j, rfl, ?_⟩
  rw [IsUnit.unit_spec, Matrix.map_add _ (map_add res),
    Matrix.map_one _ (map_zero res) (map_one res)]
  exact congrArg (1 + ·) (Matrix.ext hres)

/-- Restriction to the boundary circle preserves the diagonal matrix of the `π ^ (-d i)`. -/
private theorem map_diagonal_inv_puncturedDiscUniformizer (d : ι → ℤ) :
    (((Δ d)⁻¹ : GL ι D) : Matrix ι ι D).map res = ((Δ₀ d)⁻¹ : GL ι B₀) := by
  rw [← map_inv, ← map_inv, GeneralLinearGroup.coe_diagonal_apply,
    GeneralLinearGroup.coe_diagonal_apply, diagonal_map (map_zero _)]
  congr 1
  ext i
  exact puncturedDiscToInterval_puncturedDiscUniformizer_zpow_inv hr le_rfl le_rfl (d i)

variable (hpow hπ hc hr) in
/-- The ring homomorphism `V ↦ Δ⁻¹ φ(V) Δ`, for the diagonal matrix `Δ` of the `π ^ d i`. -/
private noncomputable def conjFrobenius (d : ι → ℤ) : Matrix ι ι B₁ →+* Matrix ι ι B₀ :=
  (Units.conjRingEquiv (Δ₀ d)⁻¹ : Matrix ι ι B₀ →+* Matrix ι ι B₀).comp
    (boundaryFrobenius hpow hπ hc hr : B₁ →+* B₀).mapMatrix

private theorem conjFrobenius_apply (d : ι → ℤ) (V : Matrix ι ι B₁) :
    conjFrobenius hpow hπ hc hr d V = ((Δ₀ d)⁻¹ : GL ι B₀) *
      V.map (boundaryFrobenius hpow hπ hc hr) * (Δ₀ d : GL ι B₀) := by
  simp only [conjFrobenius, RingHom.comp_apply, RingHom.coe_coe, Units.conjRingEquiv_apply, inv_inv,
    RingHom.mapMatrix_apply]

private theorem continuous_conjFrobenius (d : ι → ℤ) :
    Continuous (conjFrobenius hpow hπ hc hr d) := by
  rw [funext (conjFrobenius_apply d)]
  exact (continuous_const.matrix_mul (continuous_id.matrix_map
    continuous_boundaryFrobenius)).matrix_mul continuous_const

/-- The splitting of functions on the boundary circle, for matrices. The entry of `ψ(V)` with index
`(i, j)` is `π ^ (d j - d i) φ (V i j)`, so each entry is split with its own exponent. -/
private theorem exists_matrix_split (hA : Function.Surjective fun a : A ↦ a ^ q) (d : ι → ℤ)
    {ε : ℝ} (hε1 : ε < 1) (Y : Matrix ι ι B₀) (hY : ‖Y‖ ≤ ε) :
    ∃ X ∈ (piIntegral hpow hπ hc hr).matrix, ∃ V : Matrix ι ι B₁, ‖X‖ ≤ ε ∧ ‖V‖ ≤ ε ∧
      ‖(boundaryRestrict hpow hπ hc hr : B₁ →+* B₀).mapMatrix V‖ ≤ ε ∧
      ‖conjFrobenius hpow hπ hc hr d V‖ ≤ ε ∧
      ‖Y - (X + ((boundaryRestrict hpow hπ hc hr : B₁ →+* B₀).mapMatrix V -
        conjFrobenius hpow hπ hc hr d V))‖ ≤ 1 / 2 * ε := by
  rcases ((norm_nonneg Y).trans hY).eq_or_lt with rfl | hε
  · obtain rfl := norm_le_zero_iff.1 hY
    exact ⟨0, zero_mem _, 0, by simp⟩
  have hYij (i j) : ‖Y i j‖ ≤ ε := (norm_apply_le_norm Y).trans hY
  choose w v hw hρ hφ hφ' herr using fun i j ↦
    exists_norm_sub_algebraMap_add_boundaryRestrict_sub_lt (hr := hr) hA (d j - d i)
      ((hYij i j).trans_lt hε1) (mul_pos one_half_pos hε)
  have hψ (i j) : conjFrobenius hpow hπ hc hr d (of v) i j =
      ((intervalRingUniformizer hpow hπ hc hr hr ^ (d j - d i) : B₀ˣ) : B₀) *
        boundaryFrobenius hpow hπ hc hr (v i j) := by
    rw [conjFrobenius_apply, coe_diagGL_inv_mul_mul_apply, Matrix.map_apply, of_apply,
      _root_.zpow_sub, Units.val_mul]
    ring
  refine ⟨of fun i j ↦ algebraMap O B₀ π * algebraMap Wᵇ B₀ (w i j),
    fun i j ↦ algebraMap_self_mul_mem_piIntegral _, of v, ?_, ?_, ?_, ?_, ?_⟩
  · exact (norm_le_iff hε.le).2 fun i j ↦ (hw i j).trans (hYij i j)
  · refine (norm_le_iff hε.le).2 fun i j ↦ ?_
    rw [of_apply, norm_eq_max_norm_boundaryRestrict_norm_boundaryFrobenius]
    exact max_le ((hρ i j).trans (hYij i j)) ((hφ i j).trans (hYij i j))
  · exact (norm_le_iff hε.le).2 fun i j ↦ (hρ i j).trans (hYij i j)
  · exact (norm_le_iff hε.le).2 fun i j ↦ hψ i j ▸ (hφ' i j).trans (hYij i j)
  · refine (norm_le_iff (by positivity)).2 fun i j ↦ ?_
    rw [Matrix.sub_apply, Matrix.add_apply, Matrix.sub_apply, hψ]
    exact (herr i j).le

/-- **Annular basis approximation.** Suppose that the `q`-th power map of `A` is surjective, for
instance that `A` is perfect. Let `G` be the matrix over the ring `B_[r,r]` of the boundary circle
of the Frobenius on a basis `e` of a module over the fundamental annulus with exponents in
`[r, q r]`, let `Δ` be the diagonal matrix with entries `π ^ d i`, `d i ∈ ℤ`, and suppose that
`‖G Δ - 1‖ < 1`.

Then there is an invertible matrix `U` over the fundamental annulus such that the Frobenius has on
the basis `v j = ∑ i, U i j • e i` a matrix `G' = ρ(U)⁻¹ G φ(U)` that extends to the punctured disc
with exponents in `(0, r]`, where it is invertible and satisfies `G' Δ = 1 + π Y` for a matrix `Y`
of integral functions, that is, of elements of the closure of the bounded vectors. Moreover, `U`, in
the norm of the fundamental annulus, and `Δ⁻¹ φ(U) Δ` are at most as far from `1` as `G Δ`. Since
the Frobenius is isometric, the last bound is one for the restriction of `Δ⁻¹ U Δ` to the outer
circle, with exponent `q r`. -/
theorem exists_mul_boundaryFrobenius_eq_boundaryRestrict_mul
    (hA : Function.Surjective fun a : A ↦ a ^ q) {G : Matrix ι ι B₀} {d : ι → ℤ}
    (hG : ‖G * (Δ₀ d : GL ι B₀) - 1‖ < 1) :
    ∃ (U : GL ι B₁) (G' : GL ι D) (Y : Matrix ι ι D),
      Y ∈ (⊥ : Subalgebra Wᵇ D).topologicalClosure.toSubring.matrix ∧
      (G' * Δ d : Matrix ι ι D) = 1 + algebraMap O D π • Y ∧
      G * (U : Matrix ι ι B₁).map (boundaryFrobenius hpow hπ hc hr) =
        (U : Matrix ι ι B₁).map (boundaryRestrict hpow hπ hc hr) * (G' : Matrix ι ι D).map res ∧
      ‖(U : Matrix ι ι B₁) - 1‖ ≤ ‖G * (Δ₀ d : GL ι B₀) - 1‖ ∧
      ‖(((Δ₀ d)⁻¹ : GL ι B₀) * (U : Matrix ι ι B₁).map (boundaryFrobenius hpow hπ hc hr) *
        (Δ₀ d : GL ι B₀) : Matrix ι ι B₀) - 1‖ ≤ ‖G * (Δ₀ d : GL ι B₀) - 1‖ := by
  obtain ⟨U, X, hXJ, hUX, hU, -, hφU, hX⟩ := GeneralLinearGroup.exists_mul_map_eq_map_mul_one_add
    (f := (boundaryRestrict hpow hπ hc hr : B₁ →+* B₀).mapMatrix)
    (g := conjFrobenius hpow hπ hc hr d) (continuous_id.matrix_map continuous_boundaryRestrict)
    (continuous_conjFrobenius d) (J := (piIntegral hpow hπ hc hr).matrix)
    (by simpa only [AddSubmonoid.coe_matrix] using isClosed_piIntegral.matrix)
    (F := G * (Δ₀ d : GL ι B₀)) (C := 1) (M := 1) (by rwa [NNReal.coe_one, one_mul])
    (by rwa [NNReal.coe_one, one_mul]) one_half_lt_one fun ε _ hεG Y hY ↦ by
      simpa only [NNReal.coe_one, one_mul] using exists_matrix_split hA d (hεG.trans_lt hG) Y hY
  rw [NNReal.coe_one, one_mul] at hU hφU
  obtain ⟨M, Y, hY, hMY, hMX⟩ := exists_GL_map_eq_one_add hXJ (hX.trans_lt hG)
  rw [conjFrobenius_apply] at hUX hφU
  refine ⟨U, M * (Δ d)⁻¹, Y, hY, ?_, ?_, hU, hφU⟩
  · rw [Units.val_mul, Units.inv_mul_cancel_right, hMY]
  · have hG' : ((M * (Δ d)⁻¹ : GL ι D) : Matrix ι ι D).map res =
        (1 + X) * ((Δ₀ d)⁻¹ : GL ι B₀) := by
      rw [Units.val_mul, Matrix.map_mul, hMX, map_diagonal_inv_puncturedDiscUniformizer]
    rw [hG', ← Matrix.mul_assoc]
    refine (Units.eq_mul_inv_iff_mul_eq _).2 (Eq.trans ?_ hUX)
    simp only [Matrix.mul_assoc, Units.mul_inv_cancel_left]

end TauCeti.RamifiedWittVector
