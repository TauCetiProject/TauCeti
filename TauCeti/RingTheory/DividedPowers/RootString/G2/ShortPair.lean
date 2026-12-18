/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude, The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.RootString.G2.Basic

/-!
# Normal ordering divided powers for the short pair in type `G₂`

Let `x`, `y`, `z`, `w`, and `s` belong to an associative algebra over `ℚ`, with

```text
x * y = y * x + 2 • z,   x * z = z * x + 3 • w,   z * y = y * z + 3 • s,
```

`w` and `s` commuting with `x`, and `s` commuting with `y`. The three correction terms then
commute pairwise.
This is the second configuration of positive roots in type `G₂`: if `x` and `y` are the root
vectors of `α` and `α + β`, respectively, then `z`, `w`, and `s` belong to the root spaces of
`2α + β`, `3α + β`, and `3α + 2β`. The last root has coordinates `(1, 2)` relative to the pair
`α`, `α + β`, and enters through the bracket of `z` with `y`.

For these canonically normalized Chevalley root vectors, the resulting straightening rule is

```text
x⁽ᵐ⁾ y⁽ⁿ⁾ = ∑ b + c + 2d ≤ n, b + 2c + d ≤ m,
              2ᵇ 3ᶜ⁺ᵈ • y⁽ⁿ⁻ᵇ⁻ᶜ⁻²ᵈ⁾ z⁽ᵇ⁾ w⁽ᶜ⁾ s⁽ᵈ⁾ x⁽ᵐ⁻ᵇ⁻²ᶜ⁻ᵈ⁾.
```

Its displayed coefficients are natural numbers. Together with
`TauCeti.Associative.dividedPower_mul_dividedPower_of_commutator_eq_three_nsmul`, this covers the
two nontrivial normal-ordering configurations needed for type `G₂`.

## Main results

* `TauCeti.Associative.commute_of_g2_short_pair`: pairwise commutation of the correction terms.
* `TauCeti.Associative.commute_of_g2_root_string`: the commutations forced by the full string.
* `TauCeti.Associative.dividedPower_mul_dividedPower_of_g2_short_pair_scaled`: the
  coefficient-one straightening rule for scaled short-pair root vectors.
* `TauCeti.Associative.dividedPower_mul_dividedPower_of_g2_short_pair`: the Chevalley-basis
  straightening rule for the pair `α`, `α + β` in type `G₂`.

## References

* R. W. Carter, *Simple Groups of Lie Type*, §4.2 and Theorem 5.2.2.
* J. E. Humphreys, *Introduction to Lie Algebras and Representation Theory*, §§25--26.
* J. C. Jantzen, *Representations of Algebraic Groups*, II.1.
-/

public section

namespace TauCeti.Associative

open Finset

section Commutators

-- The usual module tower for naturals assumes a unit. Right multiplication
-- preserves natural multiples already in a non-unital semiring.
local instance {B : Type*} [NonUnitalNonAssocSemiring B] : IsScalarTower ℕ B B :=
  ⟨fun a b c ↦ map_nsmul (AddMonoidHom.mulRight c) a b⟩

/-- In the G₂ short-pair relations the three correction terms commute pairwise.
The second input also commutes with the first cubic correction. Both normalizations
`(m, n, k) = (2, 3, 3)` and `(1, 2, 2)` work whenever the first two multipliers act injectively. -/
theorem commute_of_g2_short_pair {B : Type*} [NonUnitalRing B]
    {x y z w s : B} {m n k : ℕ}
    (hxy : x * y = y * x + m • z)
    (hxz : x * z = z * x + n • w) (hzy : z * y = y * z + k • s)
    (hxw : Commute x w) (hxs : Commute x s) (hys : Commute y s)
    (hm : IsSMulRegular B m) (hn : IsSMulRegular B n) :
    Commute y w ∧ Commute z w ∧ Commute z s ∧ Commute w s := by
  have hyw : Commute y w := by
    refine Commute.symm (.of_commutator_eq_smul_of_commute_lie ?_ ?_ hxz hn)
    · rw [lie_eq_iff_mul_eq_mul_add.mpr hzy]
      exact hxs.smul_right k
    · rw [lie_eq_iff_mul_eq_mul_add.mpr hxy]
      exact (Commute.refl z).smul_right m
  have hzs := hxs.of_commutator_eq_smul hys hxy hm
  exact ⟨hyw, hxw.of_commutator_eq_smul hyw hxy hm, hzs,
    hxs.of_commutator_eq_smul hzs hxz hn⟩

/-- The four G₂ root-string brackets and the two end commutations force the remaining
commutations when multiplication by two and three is injective. -/
theorem commute_of_g2_root_string {B : Type*} [NonUnitalRing B] {x y z w v s : B}
    (hxy : x * y = y * x + z) (hxz : x * z = z * x + 2 • w)
    (hxw : x * w = w * x + 3 • v) (hwz : w * z = z * w + 3 • s)
    (hxv : Commute x v) (hyz : Commute y z)
    (h2 : IsSMulRegular B (2 : ℕ)) (h3 : IsSMulRegular B (3 : ℕ)) :
    Commute x s ∧ Commute y w ∧ Commute y s ∧ Commute z v ∧ Commute z s ∧
      Commute w v ∧ Commute w s ∧ Commute v s := by
  have hyw := hyz.of_commutator_eq_of_commutator_eq_smul_left hxy hxz h2
  have hys := (hyw.symm.of_commutator_eq_smul hyz.symm hwz h3).symm
  have hxy' := lie_eq_iff_mul_eq_mul_add.mpr hxy
  have hxz' := lie_eq_iff_mul_eq_mul_add.mpr hxz
  have hxw' := lie_eq_iff_mul_eq_mul_add.mpr hxw
  have hwz' := lie_eq_iff_mul_eq_mul_add.mpr hwz
  have hyv : ⁅y, 3 • v⁆ = 3 • s := by
    have h : ⁅z, w⁆ = -⁅y, 3 • v⁆ := by
      simpa only [hxy', hxw', commute_iff_lie_eq.mp hyw,
        commute_iff_lie_eq.mp (Commute.zero_right x), zero_sub] using lie_lie_eq_sub x y w
    have hskew : -⁅z, w⁆ = ⁅w, z⁆ := by rw [Ring.lie_def, Ring.lie_def, neg_sub]
    simpa only [h, neg_neg, hwz'] using hskew
  -- Two applications of Jacobi identify opposite brackets with the same element.
  have hzv : ⁅z, 3 • v⁆ = ⁅x, 3 • s⁆ := by
    rw [← hxy', lie_lie_eq_sub, hyv, commute_iff_lie_eq.mp (hxv.smul_right (3 : ℕ))]
    rw [commute_iff_lie_eq.mp (Commute.zero_right y), sub_zero]
  have hvz : ⁅3 • v, z⁆ = ⁅x, 3 • s⁆ := by
    simpa only [hxw', hwz', hxz', commute_iff_lie_eq.mp ((Commute.refl w).smul_right (2 : ℕ)),
      sub_zero] using lie_lie_eq_sub x w z
  have hxs : Commute x s := by
    have h : Commute x (3 • s) := by
      rw [commute_iff_lie_eq]
      apply h2
      have hsum : ⁅z, 3 • v⁆ + ⁅3 • v, z⁆ = 0 := by
        simp only [Ring.lie_def, sub_add_sub_cancel, sub_self]
      simpa only [hzv, hvz, two_smul, smul_zero] using hsum
    exact (h.symm.of_smul_left h3).symm
  have hzs := hxs.of_commutator_eq hys hxy
  obtain ⟨hzv', hwv, hws, hvs⟩ := commute_of_g2_short_pair hxz hxw hwz hxv hxs hzs h2 h3
  exact ⟨hxs, hyw, hys, hzv', hzs, hwv, hws, hvs⟩

end Commutators

attribute [local instance] HasUniqueDiv.of_module_rat

variable {A : Type*} [Semiring A] [Algebra ℚ A] {x y z w s : A}

/-! ## Moving one element across a normal-ordered monomial -/

-- Moving `x` across `y⁽ᵃ⁾ z⁽ᵇ⁾ w⁽ᶜ⁾ s⁽ᵈ⁾` releases one term for each of the three positive
-- combinations of the roots represented by `x` and `y`.
private theorem mul_dividedPower_shortPairMonomial (hxy : x * y = y * x + z)
    (hxz : x * z = z * x + 2 • w) (hzy : z * y = y * z + 2 • s) (hxw : Commute x w)
    (hxs : Commute x s) (hys : Commute y s) (a b c d : ℕ) :
    x * (dividedPower a y * (dividedPower b z * (dividedPower c w * dividedPower d s))) =
      dividedPower a y * (dividedPower b z * (dividedPower c w * dividedPower d s)) * x +
        (if 0 < a then (b + 1) • (dividedPower (a - 1) y *
          (dividedPower (b + 1) z * (dividedPower c w * dividedPower d s))) else 0) +
        (if 0 < b then (2 * (c + 1)) • (dividedPower a y *
          (dividedPower (b - 1) z * (dividedPower (c + 1) w * dividedPower d s))) else 0) +
        (if 1 < a then (d + 1) • (dividedPower (a - 2) y *
          (dividedPower b z * (dividedPower c w * dividedPower (d + 1) s))) else 0) := by
  -- The rational action supplies subtraction for the Jacobi identity.
  let : Ring A := Algebra.semiringToRing ℚ
  have hxy' : x * y = y * x + 1 • z := by simpa only [one_smul] using hxy
  obtain ⟨_, hzw, hzs, hws⟩ := commute_of_g2_short_pair hxy' hxz hzy hxw hxs hys
    (IsSMulRegular.one _) (.nat_of_hasUniqueDiv two_ne_zero)
  rw [← mul_assoc, mul_dividedPower_of_commutator_eq_two_nsmul hxy hzy hys a]
  -- Move `x` across the tail `z⁽ᵇ⁾ w⁽ᶜ⁾ s⁽ᵈ⁾`, and absorb the new factor of each of the two terms
  -- released by `y⁽ᵃ⁾` into its own divided power.
  simp only [add_mul, mul_add, mul_assoc, mul_ite_zero, ite_zero_mul, mul_smul_comm,
    ← succ_nsmul_dividedPower_succ_mul, self_mul_dividedPower,
    (hzs.symm.dividedPower_right b).left_comm, (hws.symm.dividedPower_right c).left_comm,
    mul_dividedPower_mul_dividedPower_mul_of_commutator_eq_nsmul hxz hxw
      (hxs.dividedPower_right d) hzw]
  abel

/-! ## The divided-power series of the inner derivation -/

/-- The exponents in the `k`-th divided power of `ad x` applied to `y⁽ⁿ⁾`: triples `(b, c, d)`
with `b + c + 2d ≤ n` and `b + 2c + d = k`. -/
private def g2ShortPairSeriesIndex (n k : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {p ∈ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) |
    p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧ p.1 + 2 * p.2.1 + p.2.2 = k}

private theorem mem_g2ShortPairSeriesIndex {n k : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ g2ShortPairSeriesIndex n k ↔
      p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧ p.1 + 2 * p.2.1 + p.2.2 = k := by
  simp only [g2ShortPairSeriesIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- The normal-ordered monomial attached to a triple of short-pair root exponents. -/
private noncomputable def g2ShortPairMonomial (y z w s : A) (n : ℕ) (p : ℕ × ℕ × ℕ) : A :=
  dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) y *
    (dividedPower p.1 z * (dividedPower p.2.1 w * dividedPower p.2.2 s))

/-- The `k`-th divided power of `ad x` applied to `y⁽ⁿ⁾`, expressed in normal order. -/
private noncomputable def g2ShortPairSeries (y z w s : A) (n k : ℕ) : A :=
  ∑ p ∈ g2ShortPairSeriesIndex n k, g2ShortPairMonomial y z w s n p

private theorem g2ShortPairSeries_zero (n : ℕ) :
    g2ShortPairSeries y z w s n 0 = dividedPower n y := by
  have hindex : g2ShortPairSeriesIndex n 0 = {(0, 0, 0)} := by
    ext ⟨b, c, d⟩
    simp only [mem_g2ShortPairSeriesIndex, Finset.mem_singleton, Prod.mk.injEq]
    omega
  rw [g2ShortPairSeries, hindex]
  simp [g2ShortPairMonomial]

private theorem mem_filter_g2ShortPairSeriesIndex {n k : ℕ}
    {P : (ℕ × ℕ × ℕ) → Prop} [DecidablePred P] {p : ℕ × ℕ × ℕ} :
    p ∈ {p ∈ g2ShortPairSeriesIndex n k | P p} ↔
      (p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧ p.1 + 2 * p.2.1 + p.2.2 = k) ∧ P p := by
  rw [Finset.mem_filter, mem_g2ShortPairSeriesIndex]

private theorem sum_g2ShortPairMonomial_shift {n k : ℕ}
    {P Q : (ℕ × ℕ × ℕ) → Prop} [DecidablePred P] [DecidablePred Q]
    (f finv : (ℕ × ℕ × ℕ) → (ℕ × ℕ × ℕ)) (coeff : (ℕ × ℕ × ℕ) → ℕ)
    (hf : ∀ p, (p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧
        p.1 + 2 * p.2.1 + p.2.2 = k) ∧ P p →
      ((f p).1 + (f p).2.1 + 2 * (f p).2.2 ≤ n ∧
        (f p).1 + 2 * (f p).2.1 + (f p).2.2 = k + 1) ∧ Q (f p))
    (hfinv : ∀ q, (q.1 + q.2.1 + 2 * q.2.2 ≤ n ∧
        q.1 + 2 * q.2.1 + q.2.2 = k + 1) ∧ Q q →
      ((finv q).1 + (finv q).2.1 + 2 * (finv q).2.2 ≤ n ∧
        (finv q).1 + 2 * (finv q).2.1 + (finv q).2.2 = k) ∧ P (finv q))
    (hleft : ∀ p, (p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧
        p.1 + 2 * p.2.1 + p.2.2 = k) ∧ P p → finv (f p) = p)
    (hright : ∀ q, (q.1 + q.2.1 + 2 * q.2.2 ≤ n ∧
        q.1 + 2 * q.2.1 + q.2.2 = k + 1) ∧ Q q → f (finv q) = q) :
    ∑ p ∈ {p ∈ g2ShortPairSeriesIndex n k | P p},
        (coeff (f p)) • g2ShortPairMonomial y z w s n (f p) =
      ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | Q q},
        coeff q • g2ShortPairMonomial y z w s n q :=
  Finset.sum_nbij' f finv
    (fun _ hp =>
      mem_filter_g2ShortPairSeriesIndex.mpr
        (hf _ (mem_filter_g2ShortPairSeriesIndex.mp hp)))
    (fun _ hq =>
      mem_filter_g2ShortPairSeriesIndex.mpr
        (hfinv _ (mem_filter_g2ShortPairSeriesIndex.mp hq)))
    (fun _ hp => hleft _ (mem_filter_g2ShortPairSeriesIndex.mp hp))
    (fun _ hq => hright _ (mem_filter_g2ShortPairSeriesIndex.mp hq))
    (fun _ _ => rfl)

private theorem mul_g2ShortPairMonomial (hxy : x * y = y * x + z)
    (hxz : x * z = z * x + 2 • w) (hzy : z * y = y * z + 2 • s) (hxw : Commute x w)
    (hxs : Commute x s) (hys : Commute y s) (n : ℕ) (p : ℕ × ℕ × ℕ) :
    x * g2ShortPairMonomial y z w s n p = g2ShortPairMonomial y z w s n p * x +
      (if 0 < n - p.1 - p.2.1 - 2 * p.2.2 then
        (p.1 + 1) • g2ShortPairMonomial y z w s n (p.1 + 1, p.2.1, p.2.2) else 0) +
      (if 0 < p.1 then (2 * (p.2.1 + 1)) •
        g2ShortPairMonomial y z w s n (p.1 - 1, p.2.1 + 1, p.2.2) else 0) +
      (if 1 < n - p.1 - p.2.1 - 2 * p.2.2 then
        (p.2.2 + 1) • g2ShortPairMonomial y z w s n (p.1, p.2.1, p.2.2 + 1) else 0) := by
  obtain ⟨b, c, d⟩ := p
  have hA : n - (b + 1) - c - 2 * d = n - b - c - 2 * d - 1 := by omega
  have hB : 0 < b → n - (b - 1) - (c + 1) - 2 * d = n - b - c - 2 * d := by omega
  have hC : 1 < n - b - c - 2 * d →
      n - b - c - 2 * (d + 1) = n - b - c - 2 * d - 2 := by omega
  have eqB : (if 0 < b then (2 * (c + 1)) •
        (dividedPower (n - (b - 1) - (c + 1) - 2 * d) y *
          (dividedPower (b - 1) z * (dividedPower (c + 1) w * dividedPower d s))) else 0) =
      (if 0 < b then (2 * (c + 1)) • (dividedPower (n - b - c - 2 * d) y *
        (dividedPower (b - 1) z * (dividedPower (c + 1) w * dividedPower d s))) else 0) := by
    split_ifs with hb
    · rw [hB hb]
    · rfl
  have eqC : (if 1 < n - b - c - 2 * d then (d + 1) •
        (dividedPower (n - b - c - 2 * (d + 1)) y *
          (dividedPower b z * (dividedPower c w * dividedPower (d + 1) s))) else 0) =
      (if 1 < n - b - c - 2 * d then (d + 1) •
        (dividedPower (n - b - c - 2 * d - 2) y *
          (dividedPower b z * (dividedPower c w * dividedPower (d + 1) s))) else 0) := by
    split_ifs with hc
    · rw [hC hc]
    · rfl
  simp only [g2ShortPairMonomial]
  rw [mul_dividedPower_shortPairMonomial hxy hxz hzy hxw hxs hys
    (n - b - c - 2 * d) b c d, hA, eqB, eqC]

-- The reindexing architecture of the next four lemmas follows the proof of the other type-`G₂`
-- configuration in `TauCeti.RingTheory.DividedPowers.RootString.G2.Basic`.

/-- Reindexing the `x`-derivative term raising the exponent of `z` in the series. -/
private theorem sum_g2ShortPairMonomial_shift_fst {n k : ℕ} :
    ∑ p ∈ {p ∈ g2ShortPairSeriesIndex n k |
      0 < n - p.1 - p.2.1 - 2 * p.2.2},
      (p.1 + 1) • g2ShortPairMonomial y z w s n (p.1 + 1, p.2.1, p.2.2) =
    ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | 0 < q.1},
      q.1 • g2ShortPairMonomial y z w s n q := by
  refine sum_g2ShortPairMonomial_shift (fun p => (p.1 + 1, p.2.1, p.2.2))
    (fun q => (q.1 - 1, q.2.1, q.2.2)) (fun q => q.1) ?_ ?_ ?_ ?_
  · rintro ⟨b, c, d⟩ hp
    dsimp at *; omega
  · rintro ⟨b, c, d⟩ hq
    dsimp at *; omega
  · rintro ⟨b, c, d⟩ _
    simp
  · rintro ⟨b, c, d⟩ hq
    simp [Nat.sub_add_cancel hq.2]

/-- Reindexing the `x`-derivative term raising the exponent of `w` in the series. -/
private theorem sum_g2ShortPairMonomial_shift_snd_fst {n k : ℕ} :
    ∑ p ∈ {p ∈ g2ShortPairSeriesIndex n k | 0 < p.1},
      (2 * (p.2.1 + 1)) •
        g2ShortPairMonomial y z w s n (p.1 - 1, p.2.1 + 1, p.2.2) =
    ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | 0 < q.2.1},
      (2 * q.2.1) • g2ShortPairMonomial y z w s n q := by
  refine sum_g2ShortPairMonomial_shift (fun p => (p.1 - 1, p.2.1 + 1, p.2.2))
    (fun q => (q.1 + 1, q.2.1 - 1, q.2.2)) (fun q => 2 * q.2.1) ?_ ?_ ?_ ?_
  · rintro ⟨b, c, d⟩ hp
    dsimp at *; omega
  · rintro ⟨b, c, d⟩ hq
    dsimp at *; omega
  · rintro ⟨b, c, d⟩ hp
    simp [Nat.sub_add_cancel hp.2]
  · rintro ⟨b, c, d⟩ hq
    simp [Nat.sub_add_cancel hq.2]

/-- Reindexing the `x`-derivative term raising the exponent of `s` in the series. -/
private theorem sum_g2ShortPairMonomial_shift_snd_snd {n k : ℕ} :
    ∑ p ∈ {p ∈ g2ShortPairSeriesIndex n k |
      1 < n - p.1 - p.2.1 - 2 * p.2.2},
      (p.2.2 + 1) • g2ShortPairMonomial y z w s n (p.1, p.2.1, p.2.2 + 1) =
    ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | 0 < q.2.2},
      q.2.2 • g2ShortPairMonomial y z w s n q := by
  refine sum_g2ShortPairMonomial_shift (fun p => (p.1, p.2.1, p.2.2 + 1))
    (fun q => (q.1, q.2.1, q.2.2 - 1)) (fun q => q.2.2) ?_ ?_ ?_ ?_
  · rintro ⟨b, c, d⟩ hp
    dsimp at *; omega
  · rintro ⟨b, c, d⟩ hq
    dsimp at *; omega
  · rintro ⟨b, c, d⟩ _
    simp
  · rintro ⟨b, c, d⟩ hq
    simp [Nat.sub_add_cancel hq.2]

/-- The three reindexed derivative sums add up to `(k + 1)` times the next series term. -/
private theorem sum_g2ShortPairMonomial_combine {n k : ℕ} :
    ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | 0 < q.1},
      q.1 • g2ShortPairMonomial y z w s n q +
    ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | 0 < q.2.1},
      (2 * q.2.1) • g2ShortPairMonomial y z w s n q +
    ∑ q ∈ {q ∈ g2ShortPairSeriesIndex n (k + 1) | 0 < q.2.2},
      q.2.2 • g2ShortPairMonomial y z w s n q =
    (k + 1) • g2ShortPairSeries y z w s n (k + 1) := by
  rw [Finset.sum_filter_of_ne (fun q _ hq => Nat.pos_of_ne_zero fun h => hq (by simp [h])),
    Finset.sum_filter_of_ne (fun q _ hq => Nat.pos_of_ne_zero fun h => hq (by simp [h])),
    Finset.sum_filter_of_ne (fun q _ hq => Nat.pos_of_ne_zero fun h => hq (by simp [h])),
    g2ShortPairSeries, Finset.smul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q hq => ?_
  rw [← add_smul, ← add_smul]
  congr 1
  have := (mem_g2ShortPairSeriesIndex.mp hq).2
  omega

private theorem mul_g2ShortPairSeries (hxy : x * y = y * x + z)
    (hxz : x * z = z * x + 2 • w) (hzy : z * y = y * z + 2 • s) (hxw : Commute x w)
    (hxs : Commute x s) (hys : Commute y s) (n k : ℕ) :
    x * g2ShortPairSeries y z w s n k =
      g2ShortPairSeries y z w s n k * x + (k + 1) • g2ShortPairSeries y z w s n (k + 1) := by
  rw [g2ShortPairSeries, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_congr rfl fun p _ =>
      mul_g2ShortPairMonomial hxy hxz hzy hxw hxs hys n p]
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter]
  rw [sum_g2ShortPairMonomial_shift_fst, sum_g2ShortPairMonomial_shift_snd_fst,
    sum_g2ShortPairMonomial_shift_snd_snd, add_assoc, add_assoc, ← add_assoc,
    ← sum_g2ShortPairMonomial_combine]
  abel

/-! ## The straightening rule -/

/-- The triples of exponents in the short-pair straightening rule for type `G₂`, corresponding to
the roots `2α + β`, `3α + β`, and `3α + 2β`. -/
def g2ShortPairIndex (m n : ℕ) : Finset (ℕ × ℕ × ℕ) :=
  {p ∈ range (n + 1) ×ˢ range (n + 1) ×ˢ range (n + 1) |
    p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧ p.1 + 2 * p.2.1 + p.2.2 ≤ m}

/-- Membership in `g2ShortPairIndex` in terms of its two mathematical inequalities. -/
@[simp]
theorem mem_g2ShortPairIndex {m n : ℕ} {p : ℕ × ℕ × ℕ} :
    p ∈ g2ShortPairIndex m n ↔
      p.1 + p.2.1 + 2 * p.2.2 ≤ n ∧ p.1 + 2 * p.2.1 + p.2.2 ≤ m := by
  simp only [g2ShortPairIndex, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
  omega

/-- Each nonleading term of the `G₂` short-pair collection formula has strictly smaller total
degree. Adapted from Tau Ceti pull request
[#47453](https://github.com/TauCetiProject/TauCeti/pull/47453). -/
theorem g2ShortPairIndex_degree_lt {m n : ℕ} {p : ℕ × ℕ × ℕ}
    (hp : p ∈ (g2ShortPairIndex m n).erase 0) :
    (n - p.1 - p.2.1 - 2 * p.2.2) + p.1 + p.2.1 + p.2.2 +
      (m - p.1 - 2 * p.2.1 - p.2.2) < m + n := by
  obtain ⟨hne, hp⟩ := mem_erase.mp hp
  have := mem_g2ShortPairIndex.mp hp
  simp only [ne_eq, Prod.ext_iff, Prod.fst_zero, Prod.snd_zero] at hne
  omega

/-- **Coefficient-one normal ordering for scaled short-pair root vectors in type `G₂`.**
The bracket constants are `1, 2, 2`: `x * y = y * x + z`, `x * z = z * x + 2 • w`, and
`z * y = y * z + 2 • s`. Assume also that `w` and `s` commute with `x`, that `s` commutes
with `y`. Then every coefficient in the displayed divided-power expansion is `1`.

For Chevalley root vectors with bracket constants `2, 3, 3`, apply this identity to
`2 • z`, `3 • w`, and `3 • s`; see `dividedPower_mul_dividedPower_of_g2_short_pair`. -/
theorem dividedPower_mul_dividedPower_of_g2_short_pair_scaled
    (hxy : x * y = y * x + z)
    (hxz : x * z = z * x + 2 • w) (hzy : z * y = y * z + 2 • s) (hxw : Commute x w)
    (hxs : Commute x s) (hys : Commute y s) (m n : ℕ) :
    dividedPower m x * dividedPower n y =
      ∑ p ∈ g2ShortPairIndex m n,
        dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) y * dividedPower p.1 z *
          dividedPower p.2.1 w * dividedPower p.2.2 s *
          dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) x := by
  classical
  have hseries := dividedPower_mul_of_ad_dividedPower_series (x := x)
    (d := g2ShortPairSeries y z w s n)
    m (fun k _ ↦ mul_g2ShortPairSeries hxy hxz hzy hxw hxs hys n k)
  rw [g2ShortPairSeries_zero] at hseries
  rw [hseries]
  simp only [mul_assoc]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun p : ℕ × ℕ × ℕ => p.1 + 2 * p.2.1 + p.2.2) (t := range (m + 1))
    (fun p hp => Finset.mem_range.mpr (by have := mem_g2ShortPairIndex.mp hp; omega))
    (fun p => dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) y *
      (dividedPower p.1 z * (dividedPower p.2.1 w * (dividedPower p.2.2 s *
        dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) x))))]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  have hfib : {p ∈ g2ShortPairIndex m n | p.1 + 2 * p.2.1 + p.2.2 = k} =
      g2ShortPairSeriesIndex n k := by
    ext p
    simp only [Finset.mem_filter, mem_g2ShortPairIndex, mem_g2ShortPairSeriesIndex]
    omega
  rw [hfib, g2ShortPairSeries, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hp' := (mem_g2ShortPairSeriesIndex.mp hp).2
  have hq : m - p.1 - 2 * p.2.1 - p.2.2 = m - k := by omega
  rw [hq, g2ShortPairMonomial]
  simp only [mul_assoc]

/-- **Chevalley-basis normal ordering for the short pair in type `G₂`.** Suppose

```text
x * y = y * x + 2 • z,   x * z = z * x + 3 • w,   z * y = y * z + 3 • s,
```

that `w` and `s` commute with `x`, and that `s` commutes with `y`. Then

```text
x⁽ᵐ⁾ y⁽ⁿ⁾ = ∑ b + c + 2d ≤ n, b + 2c + d ≤ m,
              2ᵇ 3ᶜ⁺ᵈ • y⁽ⁿ⁻ᵇ⁻ᶜ⁻²ᵈ⁾ z⁽ᵇ⁾ w⁽ᶜ⁾ s⁽ᵈ⁾ x⁽ᵐ⁻ᵇ⁻²ᶜ⁻ᵈ⁾.
```

Here `x`, `y`, `z`, `w`, and `s` model Chevalley root vectors for `α`, `α + β`, `2α + β`,
`3α + β`, and `3α + 2β`, respectively. The powers of `2` and `3` are the structure constants
introduced by passing from the scaled vectors `2 • z`, `3 • w`, and `3 • s` back to the
Chevalley basis. In particular, every displayed coefficient is a natural number. -/
theorem dividedPower_mul_dividedPower_of_g2_short_pair (hxy : x * y = y * x + 2 • z)
    (hxz : x * z = z * x + 3 • w) (hzy : z * y = y * z + 3 • s) (hxw : Commute x w)
    (hxs : Commute x s) (hys : Commute y s) (m n : ℕ) :
    dividedPower m x * dividedPower n y =
      ∑ p ∈ g2ShortPairIndex m n,
        (2 ^ p.1 * 3 ^ (p.2.1 + p.2.2)) •
          (dividedPower (n - p.1 - p.2.1 - 2 * p.2.2) y * dividedPower p.1 z *
            dividedPower p.2.1 w * dividedPower p.2.2 s *
            dividedPower (m - p.1 - 2 * p.2.1 - p.2.2) x) := by
  classical
  have hxy' : x * y = y * x + (2 : ℚ) • z := by
    simpa only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat] using hxy
  have hxz' : x * ((2 : ℚ) • z) = (2 : ℚ) • z * x + 2 • ((3 : ℚ) • w) := by
    rw [mul_smul_comm, smul_mul_assoc, hxz, smul_add]
    simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat]
  have hzy' : (2 : ℚ) • z * y = y * ((2 : ℚ) • z) + 2 • ((3 : ℚ) • s) := by
    rw [smul_mul_assoc, mul_smul_comm, hzy, smul_add]
    simp only [← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_ofNat]
  have h := dividedPower_mul_dividedPower_of_g2_short_pair_scaled hxy' hxz' hzy'
    (hxw.smul_right (3 : ℚ)) (hxs.smul_right (3 : ℚ)) (hys.smul_right (3 : ℚ))
    m n
  rw [h]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [dividedPower_smul, mul_assoc, mul_smul_comm, smul_mul_assoc, smul_smul,
    ← Nat.cast_smul_eq_nsmul ℚ]
  congr 1
  norm_num
  ring

end TauCeti.Associative
