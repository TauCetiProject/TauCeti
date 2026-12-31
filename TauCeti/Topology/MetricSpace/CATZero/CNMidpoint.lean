/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero.Midpoint
import TauCeti.Analysis.Normed.Lp.ProdLp.Dist
import TauCeti.Topology.MetricSpace.CATZero.Barycenter

/-!
# Midpoint maps satisfying the CN inequality

A *CN midpoint map* on a pseudometric space `X` is a map `m : X → X → X` such that
`d(z, m a b)² ≤ (d(z, a)² + d(z, b)²) / 2 - d(a, b)² / 4` for all `a, b, z`. It is the structure
needed to average points of `X` two at a time. Neither completeness nor the existence of geodesics
is assumed: `ℚ` with `m a b = (a + b) / 2` has a CN midpoint map and is not a geodesic space. For
complete spaces, having a CN midpoint map is equivalent to being CAT(0).

## Main definitions

* `TauCeti.IsCNMidpoint m`: the map `m` satisfies the CN inequality.

## Main results

* `TauCeti.IsCATZeroSpace.exists_isCNMidpoint`: a CAT(0) space has a CN midpoint map.
* `TauCeti.IsCNMidpoint.isCATZeroSpace`: a complete space with a CN midpoint map is CAT(0).
* `TauCeti.IsCNMidpoint.of_isometry`: CN midpoint maps restrict along isometric embeddings, for
  instance to a subset closed under the midpoint map.
* `TauCeti.IsCNMidpoint.withLp_prod`: the coordinatewise midpoint map of an `L²` product.
* `TauCeti.IsCNMidpoint.sum_mul_dist_sq_le`, `TauCeti.IsCNMidpoint.mul_dist_sq_le`: the CN
  inequality and an approximate variance inequality for `z ↦ Σ_x π x d(z, f x)²`.
* `TauCeti.isCNMidpoint_midpoint`: the affine midpoint in a Euclidean space.

## References

* F. Bruhat and J. Tits, *Groupes réductifs sur un corps local*, Publ. Math. IHÉS 41 (1972),
  5--251, §3.2.
* M. Mendel and A. Naor, *Nonlinear spectral calculus and super-expanders*, Publ. Math. IHÉS 119
  (2014), 1--95.
-/

public section

namespace TauCeti

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y] {m : X → X → X}

/-- The map `m` is a **CN midpoint map** on the pseudometric space `X`: for all `a, b, z`,
`d(z, m a b)² ≤ (d(z, a)² + d(z, b)²) / 2 - d(a, b)² / 4`, the CN inequality of Bruhat and
Tits. -/
def IsCNMidpoint (m : X → X → X) : Prop :=
  ∀ a b z : X, dist z (m a b) ^ 2 ≤ (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4

/-- The defining inequality of a CN midpoint map. -/
theorem isCNMidpoint_iff : IsCNMidpoint m ↔
    ∀ a b z : X, dist z (m a b) ^ 2 ≤ (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4 :=
  Iff.rfl

namespace IsCNMidpoint

/-- The CN inequality at the value of a CN midpoint map. -/
theorem dist_sq_le (hm : IsCNMidpoint m) (a b z : X) :
    dist z (m a b) ^ 2 ≤ (dist z a ^ 2 + dist z b ^ 2) / 2 - dist a b ^ 2 / 4 :=
  hm a b z

/-- The value `m a b` of a CN midpoint map is at half the distance `d(a, b)` from `a`. -/
theorem dist_left_apply (hm : IsCNMidpoint m) (a b : X) : dist a (m a b) = dist a b / 2 :=
  (dist_eq_half_of_forall_dist_sq_le (hm a b)).1

/-- The value `m a b` of a CN midpoint map is at half the distance `d(a, b)` from `b`. -/
theorem dist_apply_right (hm : IsCNMidpoint m) (a b : X) : dist (m a b) b = dist a b / 2 :=
  (dist_eq_half_of_forall_dist_sq_le (hm a b)).2

/-- Every metric midpoint of `a` and `b` is at distance `0` from `m a b`. -/
theorem dist_apply_eq_zero (hm : IsCNMidpoint m) {a b m' : X} (ha : dist a m' = dist a b / 2)
    (hb : dist m' b = dist a b / 2) : dist m' (m a b) = 0 :=
  dist_eq_zero_of_forall_dist_sq_le (hm a b) ha hb

/-- A CN midpoint map is symmetric up to distance `0`. -/
theorem dist_apply_comm_eq_zero (hm : IsCNMidpoint m) (a b : X) : dist (m a b) (m b a) = 0 :=
  hm.dist_apply_eq_zero (by rw [dist_comm, hm.dist_apply_right, dist_comm])
    (by rw [dist_comm, hm.dist_left_apply, dist_comm])

/-- A CN midpoint map is idempotent up to distance `0`. -/
theorem dist_apply_self_eq_zero (hm : IsCNMidpoint m) (a : X) : dist (m a a) a = 0 := by
  rw [hm.dist_apply_right, dist_self, zero_div]

/-! ### Weighted sums of squared distances -/

section Sum

variable {V : Type*} [Fintype V] {π : V → ℝ}

/-- The CN inequality averaged over a finite family of points: the function
`G z = Σ_x π x d(z, f x)²` satisfies `G (m a b) ≤ (G a + G b) / 2 - d(a, b)² / 4`. -/
theorem sum_mul_dist_sq_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (f : V → X) (a b : X) :
    ∑ x, π x * dist (m a b) (f x) ^ 2 ≤
      (∑ x, π x * dist a (f x) ^ 2 + ∑ x, π x * dist b (f x) ^ 2) / 2 - dist a b ^ 2 / 4 := by
  have h := sum_mul_dist_sq_le_of_dist_sq_le (s := Finset.univ) (fun x _ => hπ x) f
    fun x _ => hm.dist_sq_le a b (f x)
  rw [hπ1] at h
  linarith

/-- The approximate variance inequality. If `v` is a lower bound of `G z = Σ_x π x d(z, f x)²`,
then `(1 - 2⁻ᵏ) d(z, y)² ≤ G y - G z + 2ᵏ (G z - v)` for every `k`: the estimate at `m z y`
improves the constant for `y`. -/
theorem mul_dist_sq_le (hm : IsCNMidpoint m) (hπ : ∀ x, 0 ≤ π x) (hπ1 : ∑ x, π x = 1)
    (f : V → X) {v : ℝ} (hv : ∀ z, v ≤ ∑ x, π x * dist z (f x) ^ 2) (z : X) (k : ℕ) (y : X) :
    (1 - (1 / 2) ^ k) * dist z y ^ 2 ≤ ∑ x, π x * dist y (f x) ^ 2 -
      ∑ x, π x * dist z (f x) ^ 2 + 2 ^ k * (∑ x, π x * dist z (f x) ^ 2 - v) := by
  induction k generalizing y with
  | zero => linarith [hv y]
  | succ k ih =>
    have h := ih (m z y)
    rw [hm.dist_left_apply z y] at h
    have h' := hm.sum_mul_dist_sq_le hπ hπ1 f z y
    rw [pow_succ (1 / 2 : ℝ), pow_succ (2 : ℝ)]
    linarith

end Sum

/-! ### CAT(0) spaces, subspaces and products -/

/-- A complete pseudometric space with a CN midpoint map is CAT(0). -/
theorem isCATZeroSpace [CompleteSpace X] (hm : IsCNMidpoint m) : IsCATZeroSpace X :=
  .of_exists_dist_sq_le fun a b => ⟨m a b, hm a b⟩

/-- **Restriction of CN midpoint maps.** If `φ : Y → X` is an isometric embedding that carries
`m' : Y → Y → Y` to a CN midpoint map of `X`, then `m'` is a CN midpoint map. In particular a
subset closed under a CN midpoint map inherits one. -/
theorem of_isometry (hm : IsCNMidpoint m) {φ : Y → X} (hφ : Isometry φ) {m' : Y → Y → Y}
    (h : ∀ a b, φ (m' a b) = m (φ a) (φ b)) : IsCNMidpoint m' := fun a b z => by
  simpa only [← h, hφ.dist_eq] using hm (φ a) (φ b) (φ z)

/-- The coordinatewise midpoint map of the `L²` product of two spaces with CN midpoint maps is a
CN midpoint map. -/
theorem withLp_prod (hm : IsCNMidpoint m) {m' : Y → Y → Y} (hm' : IsCNMidpoint m') :
    IsCNMidpoint fun a b : WithLp 2 (X × Y) => .toLp 2 (m a.fst b.fst, m' a.snd b.snd) :=
  fun a b z => by
    have h₁ := hm a.fst b.fst z.fst
    have h₂ := hm' a.snd b.snd z.snd
    simp only [WithLp.prod_dist_sq_eq_of_L2, WithLp.toLp_fst, WithLp.toLp_snd]
    linarith

end IsCNMidpoint

/-- A CAT(0) space has a CN midpoint map, which chooses a midpoint of every pair of points. -/
theorem IsCATZeroSpace.exists_isCNMidpoint [IsCATZeroSpace X] :
    ∃ m : X → X → X, IsCNMidpoint m := by
  choose m hm using IsCATZeroSpace.exists_dist_sq_le (X := X)
  exact ⟨m, hm⟩

/-- The affine midpoint is a CN midpoint map in a Euclidean affine space, by Apollonius's
theorem. -/
theorem isCNMidpoint_midpoint {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    [MetricSpace P] [NormedAddTorsor V P] : IsCNMidpoint (midpoint ℝ : P → P → P) := fun a b z => by
  have := EuclideanGeometry.dist_sq_add_dist_sq_eq_two_mul_dist_midpoint_sq_add_half_dist_sq z a b
  linarith

/-- The rational numbers have a CN midpoint map, although they are not a geodesic space. -/
example : IsCNMidpoint fun a b : ℚ => (a + b) / 2 :=
  (isCNMidpoint_midpoint (V := ℝ) (P := ℝ)).of_isometry
    (φ := ((↑) : ℚ → ℝ)) (Isometry.of_dist_eq Rat.dist_cast) fun a b => by
      rw [midpoint_eq_smul_add, smul_eq_mul, invOf_eq_inv]
      push_cast
      ring

end TauCeti
