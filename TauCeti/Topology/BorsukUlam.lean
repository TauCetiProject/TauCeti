/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Group.BallSphere
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import TauCeti.Analysis.Convex.L1Ball
import TauCeti.Combinatorics.Tucker.Lattice
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.Normed.Module.Ball.Action
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The Borsuk–Ulam theorem

This file proves the Borsuk–Ulam theorem `TauCeti.borsuk_ulam`: if `E` and `F` are real normed
spaces, `F` is finite-dimensional, and `finrank ℝ F < finrank ℝ E` whenever `E` is
finite-dimensional, then every continuous map from a sphere `‖x‖ = r ≥ 0` of `E` to `F` takes
equal values at some pair of antipodal points `x`, `-x`. The norms are arbitrary, so the sphere
may be the round sphere of a Euclidean space or the boundary of a cube for the sup norm, and `E`
may be infinite-dimensional.

The proof is combinatorial: it uses no homology, only Tucker's lemma on the lattice
cross-polytope, `TauCeti.lattice_tucker`, together with compactness.

* `TauCeti.borsuk_ulam_crosspolytope` is the form on the `ℓ¹` unit ball (the cross-polytope)
  `∑ i, |x i| ≤ 1` of `ℝⁿ`: a map `ℝⁿ → ℝⁿ` continuous on it and odd on its boundary sphere has a
  zero there. If it had none, its sup norm would be at least some `ε > 0` on the ball, by
  compactness, and would vary by less than `ε` between points within `1 / m` of each other in
  every coordinate, by uniform continuity. Label each integer point `z` of the ball of radius `m`
  by `±(i + 1)`, where `i` is a coordinate of largest absolute value of the map at `z / m` and the
  sign is that of this coordinate. The labelling is antipodal on the boundary, so Tucker's lemma
  gives two close points with opposite labels; the map takes values of norm at least `ε` and of
  opposite signs in one coordinate at them, which uniform continuity forbids.
* `TauCeti.borsuk_ulam` follows. For `k = finrank ℝ F`, the space `E` contains `k + 1` linearly
  independent vectors `v 0, …, v k`, also when it is infinite-dimensional. The point `x` of the
  cross-polytope of `ℝᵏ` goes to the vector `∑ i, x i • v i + (1 - ∑ i, |x i|) • v k`, which is
  never zero, and then radially to the sphere of radius `r`; the resulting map `p` is odd on the
  boundary. Composing `x ↦ f (p x) - f (-p x)` with coordinates of `F` gives a map to `ℝᵏ` which
  is odd on the boundary, and a zero of it is an antipodal pair with equal values.

## Main results

* `TauCeti.borsuk_ulam_crosspolytope`: a map continuous on the cross-polytope of `ℝⁿ` and odd on
  its boundary has a zero in it.
* `TauCeti.borsuk_ulam`: the Borsuk–Ulam theorem for spheres of real normed spaces.
* `TauCeti.forall_continuous_exists_neg_eq_iff_lift_rank_lt`: the dimension condition is exact. For
  finite-dimensional `E` and `r > 0`, every continuous map from the sphere of radius `r` to `F`
  identifies an antipodal pair if and only if `rank F < rank E`, since an injective linear map
  separates every antipodal pair.

## References

* J. Matoušek, *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003, Chapter 2 (the
  Borsuk–Ulam theorem, its equivalent forms, and its derivation from Tucker's lemma).
* T. Prescott and F. E. Su, *A constructive proof of Ky Fan's generalization of Tucker's lemma*,
  J. Combin. Theory Ser. A 111 (2005), 257–265, arXiv:math/0310444, p. 1 (the Borsuk–Ulam theorem
  as a consequence of Tucker's lemma).
-/

public section

open Module

universe u v

namespace TauCeti

namespace BorsukUlam

/-! ### Labels by a coordinate of largest absolute value -/

variable {n : ℕ} [Nonempty (Fin n)]

/-- A coordinate at which `v` has its largest absolute value. It depends only on the absolute
values of the coordinates of `v`. -/
private noncomputable def maxIndex (v : Fin n → ℝ) : Fin n :=
  (Finite.exists_max fun i => |v i|).choose

private lemma norm_eq_abs_maxIndex (v : Fin n → ℝ) : ‖v‖ = |v (maxIndex v)| :=
  le_antisymm ((pi_norm_le_iff_of_nonneg (abs_nonneg _)).2 fun i =>
      (Real.norm_eq_abs _).trans_le ((Finite.exists_max fun i => |v i|).choose_spec i))
    ((Real.norm_eq_abs _).symm.trans_le (norm_le_pi_norm v _))

private lemma maxIndex_neg (v : Fin n → ℝ) : maxIndex (-v) = maxIndex v := by
  simp only [maxIndex, Pi.neg_apply, abs_neg]

/-- The label `±(i + 1)` of `v`, where `i = maxIndex v` and the sign is that of `v i`, taken
negative when `v i = 0`. -/
private noncomputable def maxLabel (v : Fin n → ℝ) : ℤ :=
  if 0 < v (maxIndex v) then ((maxIndex v : ℕ) : ℤ) + 1 else -(((maxIndex v : ℕ) : ℤ) + 1)

private lemma maxLabel_ne_zero_and_abs_le (v : Fin n → ℝ) :
    maxLabel v ≠ 0 ∧ |maxLabel v| ≤ n := by
  have := (maxIndex v).isLt
  unfold maxLabel
  split_ifs <;> exact ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩

private lemma maxLabel_neg {v : Fin n → ℝ} (hv : v ≠ 0) : maxLabel (-v) = -maxLabel v := by
  have h : v (maxIndex v) ≠ 0 := fun h => hv <| norm_eq_zero.1 <| by
    rw [norm_eq_abs_maxIndex, h, abs_zero]
  unfold maxLabel
  rw [maxIndex_neg, Pi.neg_apply]
  rcases h.lt_or_gt with h | h
  · simp [neg_pos.2 h, not_lt.2 h.le]
  · simp [h, not_lt.2 (neg_nonpos.2 h.le)]

/-- Two vectors with opposite labels are at distance at least the sum of their norms: they have
coordinates of opposite signs at a common coordinate of largest absolute value. -/
private lemma norm_add_norm_le_dist_of_maxLabel_eq_neg {v w : Fin n → ℝ}
    (h : maxLabel v = -maxLabel w) : ‖v‖ + ‖w‖ ≤ dist v w := by
  have hd := (Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist v w (maxIndex v))
  rw [norm_eq_abs_maxIndex v, norm_eq_abs_maxIndex w]
  unfold maxLabel at h
  have hvw : maxIndex v = maxIndex w := by
    split_ifs at h <;> exact Fin.ext (by omega)
  rw [← hvw] at h ⊢
  split_ifs at h <;>
    cases abs_cases (v (maxIndex v)) <;> cases abs_cases (w (maxIndex v)) <;>
    cases abs_cases (v (maxIndex v) - w (maxIndex v)) <;> linarith

end BorsukUlam

open BorsukUlam

/-- **The Borsuk–Ulam theorem on the cross-polytope.** A map `f : ℝⁿ → ℝⁿ`, continuous on the
`ℓ¹` unit ball `∑ i, |x i| ≤ 1` and odd on its boundary sphere `∑ i, |x i| = 1`, vanishes at some
point of the ball. -/
theorem borsuk_ulam_crosspolytope {n : ℕ} {f : (Fin n → ℝ) → Fin n → ℝ}
    (hf : ContinuousOn f {x | ∑ i, |x i| ≤ 1})
    (hodd : ∀ x, ∑ i, |x i| = 1 → f (-x) = -f x) :
    ∃ x, ∑ i, |x i| ≤ 1 ∧ f x = 0 := by
  rcases isEmpty_or_nonempty (Fin n) with hn | hn
  · exact ⟨0, by simp, Subsingleton.elim _ _⟩
  by_contra! hne
  -- the cross-polytope is compact, so `‖f‖ ≥ ε > 0` on it and `f` is uniformly continuous there
  have hB : IsCompact {x : Fin n → ℝ | ∑ i, |x i| ≤ 1} := by
    simpa only [← mem_l1Ball, Set.ofPred_mem_eq] using isCompact_l1Ball (Fin n)
  obtain ⟨x₀, hx₀, hmin⟩ := hB.exists_isMinOn ⟨0, by simp⟩ hf.norm
  have hε : 0 < ‖f x₀‖ := norm_pos_iff.2 (hne x₀ hx₀)
  obtain ⟨δ, hδ, hfδ⟩ :=
    Metric.uniformContinuousOn_iff.1 (hB.uniformContinuousOn_of_continuous hf) _ hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
  -- the integer points of the cross-polytope of radius `k + 1`, scaled into the unit one
  have hk0 : (0 : ℝ) < k + 1 := Nat.cast_add_one_pos k
  let φ : (Fin n → ℤ) → Fin n → ℝ := fun z i => (z i : ℝ) / (k + 1)
  have hφ (z : Fin n → ℤ) : ∑ i, |φ z i| = ((∑ i, |z i| : ℤ) : ℝ) / (k + 1) := by
    simp [φ, abs_div, Finset.sum_div, abs_of_pos hk0]
  have hφB {z : Fin n → ℤ} (hz : ∑ i, |z i| ≤ (k + 1 : ℕ)) : ∑ i, |φ z i| ≤ 1 := by
    rw [hφ, div_le_one hk0]
    exact_mod_cast hz
  -- Tucker's lemma for the labels of the values of `f` gives two close points of opposite labels
  obtain ⟨x, y, hx, hy, hxy, hlab⟩ := lattice_tucker (k + 1) (fun z => maxLabel (f (φ z)))
    (fun z _ => maxLabel_ne_zero_and_abs_le _) fun z hz => by
      have hneg : φ (-z) = -φ z := funext fun i => by simp [φ, neg_div]
      have hz' : ∑ i, |φ z i| = 1 := by
        rw [hφ, hz]
        push_cast
        exact div_self hk0.ne'
      simp only [hneg, hodd _ hz', maxLabel_neg (hne _ hz'.le)]
  -- the scaled points are within `1 / (k + 1) < δ`, yet the values of `f` are `2 ε` apart
  have hφxy : dist (φ x) (φ y) < δ := (dist_pi_lt_iff hδ).2 fun i => by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hk0]
    refine lt_of_le_of_lt ?_ hk
    gcongr
    exact_mod_cast hxy i
  have := hfδ _ (hφB hx) _ (hφB hy) hφxy
  have := norm_add_norm_le_dist_of_maxLabel_eq_neg hlab
  have := isMinOn_iff.1 hmin _ (hφB hx)
  have := isMinOn_iff.1 hmin _ (hφB hy)
  linarith

/-- From `k + 1` linearly independent vectors of `E`, a continuous map from `ℝᵏ` to the sphere of
radius `r ≥ 0` of `E` which is odd on the boundary `∑ i, |x i| = 1` of the cross-polytope. -/
private lemma exists_continuous_sphere_odd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ} {v : Fin (k + 1) → E} (hv : LinearIndependent ℝ v) {r : ℝ} (hr : 0 ≤ r) :
    ∃ p : (Fin k → ℝ) → Metric.sphere (0 : E) r,
      Continuous p ∧ ∀ x, ∑ i, |x i| = 1 → p (-x) = -p x := by
  -- `x` goes to the vector of `E` with coordinates `(x, 1 - ∑ i, |x i|)`, which is never zero
  let w : (Fin k → ℝ) → E := fun x =>
    ∑ i, x i • v i.castSucc + (1 - ∑ i, |x i|) • v (Fin.last k)
  have hw (x : Fin k → ℝ) : w x ≠ 0 := by
    intro h0
    have hc := Fintype.linearIndependent_iff.1 hv (Fin.snoc x (1 - ∑ i, |x i|))
      (by simpa [Fin.sum_univ_castSucc, w] using h0)
    have hx : x = 0 := funext fun i => by simpa using hc i.castSucc
    simpa [hx] using hc (Fin.last k)
  have hwc : Continuous w := by fun_prop
  -- and then radially to the sphere
  refine ⟨fun x => ⟨(r / ‖w x‖) • w x, ?_⟩, ?_, fun x hx => Subtype.ext ?_⟩
  · simp [norm_smul, abs_of_nonneg hr, (norm_pos_iff.2 (hw x)).ne']
  · exact Continuous.subtype_mk
      ((continuous_const.div hwc.norm fun x => norm_ne_zero_iff.2 (hw x)).smul hwc) _
  · have : w (-x) = -w x := by simp [w, hx, Finset.sum_neg_distrib]
    simp [this]

/-- **The Borsuk–Ulam theorem.** Let `E` and `F` be real normed spaces, with `F`
finite-dimensional and, if `E` is finite-dimensional, `finrank ℝ F < finrank ℝ E`. Every continuous
map from the sphere of radius `r ≥ 0` of `E` to `F` takes equal values at two antipodal points.

The norms are arbitrary: for `EuclideanSpace ℝ (Fin (n + 1))` the sphere is the round sphere
`Sⁿ`, and for `Fin (n + 1) → ℝ` with the sup norm it is the boundary of a cube. The dimension
condition is asked only for finite-dimensional `E`, since Mathlib's `finrank` of an
infinite-dimensional space is `0`; every infinite-dimensional `E` is allowed. -/
theorem borsuk_ulam {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    (hEF : FiniteDimensional ℝ E → finrank ℝ F < finrank ℝ E) {r : ℝ} (hr : 0 ≤ r)
    {f : Metric.sphere (0 : E) r → F} (hf : Continuous f) : ∃ x, f (-x) = f x := by
  -- `E` contains `finrank ℝ F + 1` linearly independent vectors
  have hrank : ((finrank ℝ F + 1 : ℕ) : Cardinal) ≤ Module.rank ℝ E := by
    by_cases hE : FiniteDimensional ℝ E
    · rw [← finrank_eq_rank]
      exact_mod_cast hEF hE
    · exact Cardinal.natCast_le_aleph0.trans (not_lt.1 (mt rank_lt_aleph0_iff.1 hE))
  obtain ⟨v, hv⟩ := exists_linearIndependent_of_le_rank hrank
  obtain ⟨p, hp, hpodd⟩ := exists_continuous_sphere_odd hv hr
  -- the map `x ↦ f (p x) - f (-p x)`, in coordinates of `F`, is odd on the boundary of the
  -- cross-polytope of `ℝ ^ finrank ℝ F`, so it has a zero
  let e := (finBasis ℝ F).equivFun
  obtain ⟨x, -, hx⟩ := borsuk_ulam_crosspolytope (f := fun x => e (f (p x) - f (-p x)))
    ((LinearMap.continuous_of_finiteDimensional e.toLinearMap).comp
      ((hf.comp hp).sub (hf.comp (continuous_neg.comp hp)))).continuousOn
    fun x hx => by simp [hpodd x hx]
  exact ⟨p x, (sub_eq_zero.1 (e.map_eq_zero_iff.1 hx)).symm⟩

/-- **The Borsuk–Ulam theorem characterizes the dimension.** Let `E` be a finite-dimensional real
normed space and `r > 0`. Every continuous map from the sphere of radius `r` of `E` to a real
normed space `F` takes equal values at some antipodal pair if and only if `F` has smaller dimension
than `E`. Here `F` may be infinite-dimensional, and the dimensions are cardinals. -/
theorem forall_continuous_exists_neg_eq_iff_lift_rank_lt {E : Type u} {F : Type v}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {r : ℝ} (hr : 0 < r) :
    (∀ f : Metric.sphere (0 : E) r → F, Continuous f → ∃ x, f (-x) = f x) ↔
      Cardinal.lift.{u} (Module.rank ℝ F) < Cardinal.lift.{v} (Module.rank ℝ E) := by
  refine ⟨fun h ↦ ?_, fun h f hf ↦ ?_⟩
  · by_contra! hle
    obtain ⟨L, hL⟩ := lift_rank_le_iff_exists_linearMap.mp hle
    obtain ⟨x, hx⟩ := h (fun x ↦ L x)
      ((LinearMap.continuous_of_finiteDimensional L).comp continuous_subtypeVal)
    exact ne_neg_of_mem_sphere ℝ hr.ne' x (Subtype.ext (hL hx)).symm
  · have : FiniteDimensional ℝ F := rank_lt_aleph0_iff.1 <| Cardinal.lift_lt_aleph0.1 <|
      h.trans (Cardinal.lift_lt_aleph0.2 (rank_lt_aleph0 ℝ E))
    refine borsuk_ulam (fun _ ↦ ?_) hr.le hf
    simpa [← finrank_eq_rank] using h

end TauCeti
