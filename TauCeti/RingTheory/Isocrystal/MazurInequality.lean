/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Order.BigOperators.Dominance
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
import Mathlib.Data.Fin.Tuple.Sort
import TauCeti.Algebra.BigOperators.WithZero
import TauCeti.LinearAlgebra.Matrix.Determinant.Rectangular
import TauCeti.LinearAlgebra.Matrix.InvariantFactor
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Existence
import TauCeti.RingTheory.Valuation.ZPow

/-!
# Mazur's inequality for the Newton slopes of a semilinear map

Let `L` be a field with an endomorphism `σ` and a `σ`-invariant discrete valuation, let `π ∈ L` have
additive valuation `1`, and let `Φ` be a `σ`-semilinear endomorphism of an `n`-dimensional space
`N`. Suppose that in some basis the matrix of `Φ` is `x * diag(π ^ w₀, …, π ^ wₙ₋₁) * y`, where `x`
and `y` have integral entries and determinants of valuation `1`, and `w₀ ≥ ⋯ ≥ wₙ₋₁`. In terms of
the lattice `Λ` spanned by the basis, `w` is the relative position of `Λ` and `Φ(Λ)`. If `Φ` has
the Newton slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect to `π`, then `ν ≼ w` in the dominance order: the
leading partial sums of `ν` are at most those of `w`, and the totals agree.

The proof bounds the Newton number of a stable subspace `W` of dimension `r` from below by the sum
of the `r` smallest `wᵢ`. Let the columns of `M` be the coordinates of a basis of `W`, and let `B`
be the matrix of `Φ` on `W`, so that `x * diag(π ^ w) * (y * σ(M)) = M * B`. Among the maximal
minors of `M` choose one of greatest valuation, on the rows `f`. By the expansion of a minor of a
product, no maximal minor of `y * σ(M)` has greater valuation, and the minor of the left-hand side
on the rows `f` is a combination of these with coefficients of additive valuation at least the sum
of `r` distinct `wᵢ`. On the right-hand side it is the chosen minor times `det B`. The inequality
follows by taking for `W` the parts of small slopes.

Over the integers of `L` this is the linear algebra behind Mazur's theorem on the Frobenius of
crystalline cohomology. The analogous statement for linear endomorphisms, with the Newton polygon of
the characteristic polynomial, is
`Matrix.prefixSum_le_newtonPolygon_charpolyRev_of_mul_mul_eq_diagonal`.

## Main results

* `LinearMap.sum_sub_prefixSum_le_newtonNumber_restrict_of_toMatrix_eq`: the Newton number of a
  stable subspace of dimension `r` is at least the sum of the `r` smallest `wᵢ`.
* `LinearMap.HasNewtonSlopes.dominates_of_toMatrix_eq`: **Mazur's inequality** `ν ≼ w`.

## References

* B. Mazur, *Frobenius and the Hodge filtration (estimates)*, Ann. of Math. 98 (1973), 58–95.
* N. Katz, *Slope filtration of F-crystals*, Astérisque 63 (1979), 113–163, §1.4.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals with
  additional structure*, Compositio Math. 103 (1996), Theorem 4.2.
-/

public section

open Finset Module TauCeti
open scoped WithZero

namespace LinearMap

variable {L N : Type*} [Field L] [AddCommGroup N] [Module L N] {σ : L →+* L}
  {v : Valuation L ℤᵐ⁰} {π : L} {n : ℕ} {w : Fin n → ℤ} {Φ : N →ₛₗ[σ] N}
  {x y : Matrix (Fin n) (Fin n) L}

/-- If the maximal minors of an `n × r` matrix `A` have valuation at most `c`, then those of
`x * diag(π ^ w) * A`, for `x` with integral entries, have valuation at most `exp (-s) * c`, where
`s` is the sum of the last `r` entries of the decreasing vector `w`. -/
private theorem valuation_det_submatrix_mul_diagonal_mul_le (hvπ : v π = WithZero.exp (-1))
    (hw : Antitone w) (hx : ∀ i j, v (x i j) ≤ 1) {r : ℕ} {A : Matrix (Fin n) (Fin r) L} {c : ℤᵐ⁰}
    (hA : ∀ g : Fin r → Fin n, v (A.submatrix g _root_.id).det ≤ c) (f : Fin r → Fin n) :
    v ((x * Matrix.diagonal (fun i ↦ π ^ w i) * A).submatrix f _root_.id).det ≤
      WithZero.exp (-(∑ i, w i - prefixSum (n - r) w)) * c := by
  refine Matrix.valuation_det_submatrix_mul_le fun g hg ↦ mul_le_mul' ?_ (hA g)
  -- the entries of `w` outside the range of `g` add up to at most the prefix sum
  have hsum : ∑ i, w i - prefixSum (n - r) w ≤ ∑ i, w (g i) := by
    have h1 := hw.sum_le_prefixSum (univ.map ⟨g, hg⟩)ᶜ
    have h2 := sum_add_sum_compl (univ.map ⟨g, hg⟩) w
    rw [card_compl, card_map, Fintype.card_fin, card_univ, Fintype.card_fin] at h1
    rw [sum_map, Function.Embedding.coeFn_mk] at h2
    linarith
  calc ∏ i, v ((x * Matrix.diagonal fun i ↦ π ^ w i) (f i) (g i))
      ≤ ∏ i, WithZero.exp (-w (g i)) := prod_le_prod fun i _ ↦ by
        rw [Matrix.mul_diagonal, v.map_mul, v.map_zpow_of_eq_exp_neg_one hvπ]
        exact mul_le_of_le_one_left' (hx (f i) (g i))
    _ = WithZero.exp (-∑ i, w (g i)) := by rw [← sum_neg_distrib, WithZero.exp_sum]
    _ ≤ _ := WithZero.exp_le_exp.2 (neg_le_neg hsum)

/-- **The Newton numbers of stable subspaces.** Let `σ` preserve the valuation `v` and let `π` have
additive valuation `1`. Suppose that the matrix of `Φ` in a basis is invertible and equal to
`x * diag(π ^ w) * y`, where `x` and `y` have integral entries and `w` is decreasing. Then the
Newton number of a `Φ`-stable subspace of dimension `r` is at least the sum of the last `r`
entries of `w`. -/
theorem sum_sub_prefixSum_le_newtonNumber_restrict_of_toMatrix_eq [FiniteDimensional L N]
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hw : Antitone w)
    (e : Basis (Fin n) L N) (hx : ∀ i j, v (x i j) ≤ 1) (hy : ∀ i j, v (y i j) ≤ 1)
    (h : e.toMatrix (Φ ∘ e) = x * Matrix.diagonal (fun i ↦ π ^ w i) * y)
    (hdet : (e.toMatrix (Φ ∘ e)).det ≠ 0) {W : Submodule L N} (hW : ∀ u ∈ W, Φ u ∈ W) :
    ∑ i, w i - prefixSum (n - finrank L W) w ≤ (Φ.restrict hW).newtonNumber v := by
  let b := finBasis L W
  let M := toMatrix b e W.subtype
  let B := b.toMatrix (Φ.restrict hW ∘ b)
  have hMB : M * B = e.toMatrix (Φ ∘ e) * M.map σ :=
    (forall_map_apply_eq_iff_toMatrix_mul_eq W.subtype).1 fun u ↦ by
      rw [W.subtype_apply, W.subtype_apply, coe_restrict_apply]
  -- `M` has a left inverse `P`, so some maximal minor of `M` is nonzero, and `B` is invertible
  obtain ⟨q, hq⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hPM : toMatrix e b q * M = 1 := by rw [← toMatrix_comp, hq, toMatrix_id]
  have hB : B.det ≠ 0 := by
    have h1 : (toMatrix e b q).map σ * (e.toMatrix (Φ ∘ e))⁻¹ * M * B = 1 := by
      rw [Matrix.mul_assoc, hMB, Matrix.mul_assoc,
        Matrix.nonsing_inv_mul_cancel_left _ _ hdet.isUnit, ← Matrix.map_mul, hPM,
        Matrix.map_one _ σ.map_zero σ.map_one]
    exact right_ne_zero_of_mul (a := Matrix.det _) (by rw [← Matrix.det_mul, h1]; simp)
  obtain ⟨f₁, -, hf₁⟩ := Matrix.exists_det_submatrix_ne_zero_of_det_mul_ne_zero
    (A := toMatrix e b q) (B := M) (by simp [hPM])
  -- choose a maximal minor of `M` of greatest valuation
  obtain ⟨f, -, hf⟩ := exists_max_image univ (fun f ↦ v (M.submatrix f _root_.id).det)
    ⟨f₁, mem_univ _⟩
  have hpos : 0 < v (M.submatrix f _root_.id).det :=
    (pos_iff_ne_zero.2 (v.ne_zero_iff.2 hf₁)).trans_le (hf f₁ (mem_univ _))
  -- the maximal minors of `y * σ(M)` have no greater valuation
  have hyM (r : Fin (finrank L W) → Fin n) :
      v ((y * M.map σ).submatrix r _root_.id).det ≤ v (M.submatrix f _root_.id).det := by
    refine Matrix.valuation_det_submatrix_mul_le fun r' _ ↦ ?_
    rw [Matrix.submatrix_map, ← RingHom.mapMatrix_apply, ← RingHom.map_det, hv]
    exact mul_le_of_le_one_of_le (prod_le_one fun _ _ ↦ hy _ _) (hf r' (mem_univ _))
  have key : v ((M * B).submatrix f _root_.id).det ≤
      WithZero.exp (-(∑ i, w i - prefixSum (n - finrank L W) w)) *
        v (M.submatrix f _root_.id).det := by
    rw [hMB, h, Matrix.mul_assoc]
    exact valuation_det_submatrix_mul_diagonal_mul_le hvπ hw hx hyM f
  rw [Matrix.submatrix_mul _ _ _ _root_.id _ Function.bijective_id, Matrix.det_mul, v.map_mul,
    mul_comm, Matrix.submatrix_id_id] at key
  rw [newtonNumber_eq_neg_log hv _ b, le_neg, WithZero.log_le_iff_le_exp (v.ne_zero_iff.2 hB)]
  exact le_of_mul_le_mul_right key hpos

/-- **Mazur's inequality.** Let `σ` preserve the valuation `v` and let `π` have additive valuation
`1`. Suppose that the matrix of `Φ` in a basis is `x * diag(π ^ w) * y`, where `x` and `y` have
integral entries and determinants of valuation `1`, and `w` is decreasing. If `Φ` has the Newton
slopes `ν`, in any order, then `ν ≼ w`: the leading partial sums of `ν` are at most those of `w`,
and the totals agree. -/
theorem HasNewtonSlopes.dominates_of_toMatrix_eq {ν : Fin n → ℚ} (hs : Φ.HasNewtonSlopes π ν)
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hw : Antitone w)
    (e : Basis (Fin n) L N) (hx : ∀ i j, v (x i j) ≤ 1) (hy : ∀ i j, v (y i j) ≤ 1)
    (hdx : v x.det = 1) (hdy : v y.det = 1)
    (h : e.toMatrix (Φ ∘ e) = x * Matrix.diagonal (fun i ↦ π ^ w i) * y) :
    Dominates ν fun i ↦ (w i : ℚ) := by
  have := Module.Finite.of_basis e
  -- we may assume that `ν` is decreasing
  wlog hν : Antitone ν generalizing ν
  · exact .of_comp_perm (Tuple.antitone_sortDesc ν)
      (this (hs.comp_equiv _) (Tuple.antitone_sortDesc ν))
  have hdet : v (e.toMatrix (Φ ∘ e)).det = WithZero.exp (-∑ i, w i) := by
    rw [h, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, v.map_mul, v.map_mul, hdx, hdy,
      one_mul, mul_one, map_prod, ← sum_neg_distrib, WithZero.exp_sum]
    exact prod_congr rfl fun i _ ↦ v.map_zpow_of_eq_exp_neg_one hvπ _
  have hsum : ∑ i, (w i : ℚ) = ∑ i, ν i := by
    rw [← hs.newtonNumber_eq_sum hv hvπ, newtonNumber_eq_neg_log hv Φ e, hdet, WithZero.log_exp,
      neg_neg, Int.cast_sum]
  -- it suffices to compare the partial sums at the lengths `m` at which `ν` drops
  refine dominates_of_forall_prefixSum_le_of_lt hν (fun i j hij ↦ Int.cast_le.2 (hw hij)) hsum
    fun m hm ↦ ?_
  obtain ⟨W, hW, hdim, ht⟩ := hs.exists_submodule_newtonNumber_restrict_eq hv hvπ hm
  have hle := sum_sub_prefixSum_le_newtonNumber_restrict_of_toMatrix_eq hv hvπ hw e hx hy h
    (v.ne_zero_iff.1 (hdet ▸ WithZero.exp_ne_zero)) hW
  rw [hdim, Nat.sub_sub_eq_min, min_comm, prefixSum_min, ← Int.cast_le (R := ℚ), ht, Int.cast_sub,
    Int.cast_sum, Int.cast_prefixSum] at hle
  linarith

end LinearMap
