/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.MetricSpace.CATZero

/-!
# The quadrilateral characterization of CAT(0) spaces

The quadrilateral inequality bounds the sum of the squared diagonals by the sum of
the squared sides. By the Berg–Nikolaev characterization, this condition on four
points is equivalent to the CN midpoint inequality in a geodesic pseudometric space.

The converse follows Sato's midpoint argument. Moving the test point halfway
toward one end of the midpoint's segment improves the quadratic error bound by
a factor of two. Iteration removes the error.

## References

* I. D. Berg and I. G. Nikolaev, *Quasilinearization and curvature of Aleksandrov
  spaces*, Geom. Dedicata 133 (2008), 195–218, Theorem 6.
* T. Sato, [An alternative proof of Berg and Nikolaev's characterization of CAT(0)-spaces
  via quadrilateral inequality](https://www.math.kyoto-u.ac.jp/preprint/2008/08sato.pdf),
  Arch. Math. 93 (2009), 487–490, Lemma 2.2 and Theorem 1.1.
-/

public section

open Filter Topology

namespace TauCeti

variable {X : Type*} [PseudoMetricSpace X]

/-- The sum of the squared diagonals of a quadrilateral in a CAT(0) space is at
most the sum of its squared sides. -/
theorem IsCATZeroSpace.quadrilateral [IsCATZeroSpace X] (w x y z : X) :
    dist w y ^ 2 + dist x z ^ 2 ≤ dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 := by
  calc
    _ ≤ dist x y ^ 2 + dist z w ^ 2 + 2 * dist w x * dist y z :=
      IsCATZeroSpace.dist_sq_add_dist_sq_le w x y z
    _ ≤ _ := by nlinarith only [sq_nonneg (dist w x - dist y z)]

private abbrev QuadrilateralInequality (X : Type*) [Dist X] : Prop :=
  ∀ w x y z : X,
    dist w y ^ 2 + dist x z ^ 2 ≤ dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2

/-- Four times the CN upper bound at the midpoint `m`, minus four times the
squared distance from `x` to `m`. -/
private def cnDefect {X : Type*} [Dist X] (m y z x : X) : ℝ :=
  2 * dist x y ^ 2 + 2 * dist x z ^ 2 - dist y z ^ 2 - 4 * dist x m ^ 2

/-- Applying the quadrilateral inequality on either side of the midpoint `v` of
`y, z` improves the coefficient of the squared side from `y` to `z` (Sato, Lemma 2.2(i)). -/
private theorem dist_sq_add_dist_sq_le_of_midpoint (h : QuadrilateralInequality X)
    {w x y z v : X} (hyv : dist y v = dist y z / 2) (hvz : dist v z = dist y z / 2) :
    dist w y ^ 2 + dist x z ^ 2 ≤
      2 * dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 / 2 + dist z w ^ 2 := by
  have h₁ := h w x y v
  have h₂ := h w x v z
  rw [hyv, dist_comm v w] at h₁
  rw [hvz] at h₂
  nlinarith only [h₁, h₂]

/-- Moving the test point from `x` to a midpoint `p` of `x, y` gives a CN defect at
least half that at `x` (Sato, Lemma 2.2(ii)). -/
private theorem two_mul_cnDefect_le (h : QuadrilateralInequality X) {x y z m p v : X}
    (hmz : dist m z = dist y z / 2)
    (hxp : dist x p = dist x y / 2) (hpy : dist p y = dist x y / 2)
    (hxv : dist x v = dist x z / 2) (hvz : dist v z = dist x z / 2) :
    2 * cnDefect m y z p ≤ cnDefect m y z x := by
  have hquad := dist_sq_add_dist_sq_le_of_midpoint h (w := m) (x := p) hxv hvz
  rw [dist_comm p x, hxp, dist_comm z m, hmz, dist_comm m x, dist_comm m p] at hquad
  unfold cnDefect
  rw [hpy]
  nlinarith only [hquad]

private theorem cnDefect_nonneg (h : QuadrilateralInequality X)
    (hex : ∀ a b : X, ∃ m : X, dist a m = dist a b / 2 ∧ dist m b = dist a b / 2)
    {y z m : X} (hym : dist y m = dist y z / 2) (hmz : dist m z = dist y z / 2)
    (x : X) : 0 ≤ cnDefect m y z x := by
  -- Subdividing the opposite side yields the initial quadratic error bound.
  have hbase (a : X) : -2 * dist a y ^ 2 ≤ cnDefect m y z a := by
    obtain ⟨v, hav, hvz⟩ := hex a z
    have hquad := dist_sq_add_dist_sq_le_of_midpoint h (w := m) (x := y) hav hvz
    rw [dist_comm m y, hym, dist_comm z m, hmz, dist_comm m a, dist_comm y a] at hquad
    unfold cnDefect
    nlinarith only [hquad]
  -- Moving halfway toward y shrinks the squared distance by a factor of four
  -- while the inequality for the defect loses only a factor of two.
  have hbound (n : ℕ) (a : X) : -2 * (2⁻¹ : ℝ) ^ n * dist a y ^ 2 ≤ cnDefect m y z a := by
    induction n generalizing a with
    | zero => simpa only [pow_zero, mul_one] using hbase a
    | succ n ih =>
      obtain ⟨p, hap, hpy⟩ := hex a y
      obtain ⟨v, hav, hvz⟩ := hex a z
      calc
        _ = 2 * (-2 * (2⁻¹ : ℝ) ^ n * dist p y ^ 2) := by
          rw [pow_succ, hpy]
          ring
        _ ≤ 2 * cnDefect m y z p := mul_le_mul_of_nonneg_left (ih p) zero_le_two
        _ ≤ _ := two_mul_cnDefect_le h hmz hap hpy hav hvz
  have hlim : Tendsto (fun n : ℕ ↦ -2 * (2⁻¹ : ℝ) ^ n * dist x y ^ 2) atTop (𝓝 0) := by
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : 0 ≤ (2⁻¹ : ℝ)) (by norm_num : (2⁻¹ : ℝ) < 1)
    simpa only [mul_zero, zero_mul] using (hpow.const_mul (-2)).mul_const (dist x y ^ 2)
  exact le_of_tendsto' hlim (fun n ↦ hbound n x)

/-- **Berg–Nikolaev characterization.** A geodesic pseudometric space is CAT(0)
if and only if the sum of the squared diagonals of every quadrilateral is at
most the sum of its squared sides. -/
theorem isCATZeroSpace_iff_quadrilateral [IsGeodesicSpace X] :
    IsCATZeroSpace X ↔ ∀ w x y z : X,
      dist w y ^ 2 + dist x z ^ 2 ≤ dist w x ^ 2 + dist x y ^ 2 + dist y z ^ 2 + dist z w ^ 2 := by
  refine ⟨fun h ↦ @IsCATZeroSpace.quadrilateral X _ h, fun h ↦ ⟨?_⟩⟩
  intro y z m hym hmz x
  have hex (a b : X) : ∃ p : X, dist a p = dist a b / 2 ∧ dist p b = dist a b / 2 := by
    obtain ⟨p, hap, hpb⟩ := IsGeodesicSpace.exists_dist_eq_dist_sub (by positivity)
      (half_le_self (dist_nonneg (x := a) (y := b)))
    exact ⟨p, hap, (sub_half (dist a b)) ▸ hpb⟩
  have hcn := cnDefect_nonneg h hex hym hmz x
  unfold cnDefect at hcn
  linarith

end TauCeti
