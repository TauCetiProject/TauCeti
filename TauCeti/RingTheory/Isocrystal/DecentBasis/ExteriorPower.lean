/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.Data.Rat.NumDenDvd

/-!
# Newton slopes and block slopes of exterior powers

For a semilinear endomorphism `Φ`, the exterior powers of a decent basis give the weights
used to compare Newton slopes.

* Over a field, `LinearMap.HasNewtonSlopes.exteriorPower` sends a tuple of Newton slopes of
  `Φ` with respect to a nonzero `π` to its subset sums, with multiplicities.
* `LinearMap.HasNewtonSlopes.exteriorPower_const` multiplies a constant Newton slope by the
  degree, even when `π = 0`.
* `LinearMap.HasNewtonSlopes.hasBlockSlopes_exteriorPower`: let `σ` fix `π ≠ 0` and have elements of
  every minimal period. If `Φ` has constant Newton slope `q` and rank `n` divisible by `q.den`, its
  `k`-th exterior power is a direct sum of `n.choose k / (k * q).den` blocks of slope `k * q`.

## References

* K. S. Kedlaya, *Slope filtrations revisited*, Proposition 4.6.3(c), for the
  exterior-power calculation on an eigenvector basis.
* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals
  with additional structure*, Lemma 2.2, for the comparison of Newton weights.
* `LinearMap.HasNewtonSlopes.tensorProduct` for the corresponding tensor product formula.
-/

public section

open Function

namespace LinearMap.HasNewtonSlopes

variable {L V ι : Type*} [Field L] [AddCommGroup V] [Module L V]
  {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}

/-- If products of powers combine for all exponents compatible with the Newton slopes of
`Φ`, their subset sums give the Newton slopes of its exterior power. -/
private theorem exteriorPower_of_prod_eq_zpow_sum {w : ι → ℚ} (hw : Φ.HasNewtonSlopes π w)
    (k : ℕ) (h : ∀ (r : ℕ) (a : ι → ℤ), (∀ i, (a i : ℚ) = r * w i) →
      ∀ s : Set.powersetCard ι k, ∏ i ∈ s.val, π ^ a i = π ^ ∑ i ∈ s.val, a i) :
    (exteriorPower.semilinearMap k Φ).HasNewtonSlopes π
      (fun s : Set.powersetCard ι k ↦ ∑ i ∈ s.val, w i) := by
  classical
  let _ : LinearOrder ι := linearOrderOfSTO WellOrderingRel
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.mp hw
  refine hasNewtonSlopes_iff.mpr ⟨e.exteriorPower k, r, fun s ↦ ∑ i ∈ s.val, a i, hr, ?_, ?_⟩
  · intro s
    simp only [Int.cast_sum, ha, Finset.mul_sum]
  · intro s
    rw [exteriorPower.basis_apply,
      exteriorPower.iterate_semilinearMap_ιMulti_family_eq_prod_smul he, h r a ha]

/-- For nonzero `π`, a tuple of Newton slopes of `Φ` gives the sums over all `k`-element
subsets as Newton slopes of its `k`-th exterior power. -/
theorem exteriorPower {w : ι → ℚ} (hw : Φ.HasNewtonSlopes π w) (hπ : π ≠ 0) (k : ℕ) :
    (exteriorPower.semilinearMap k Φ).HasNewtonSlopes π
      (fun s : Set.powersetCard ι k ↦ ∑ i ∈ s.val, w i) :=
  hw.exteriorPower_of_prod_eq_zpow_sum k fun _ a _ s ↦
    Finset.prod_zpow_eq_zpow_sum_of_isUnit s.val (isUnit_iff_ne_zero.mpr hπ) a

/-- If `Φ` has constant Newton slope `q` on an index set `ι`, its `k`-th exterior power has
constant slope `k * q` on the `k`-element subsets of `ι`. This holds even for `π = 0`. -/
theorem exteriorPower_const {q : ℚ} (hw : Φ.HasNewtonSlopes π (fun _ : ι ↦ q)) (k : ℕ) :
    (exteriorPower.semilinearMap k Φ).HasNewtonSlopes π
      (fun _ : Set.powersetCard ι k ↦ (k : ℚ) * q) := by
  suffices h : ∀ (r : ℕ) (a : ι → ℤ), (∀ i, (a i : ℚ) = r * q) →
      ∀ s : Set.powersetCard ι k, ∏ i ∈ s.val, π ^ a i = π ^ ∑ i ∈ s.val, a i by
    simpa only [Finset.sum_const, nsmul_eq_mul, Set.powersetCard.card_eq] using
      hw.exteriorPower_of_prod_eq_zpow_sum k h
  intro r a ha s
  have h : a = fun _ ↦ ((r : ℚ) * q).num := by
    funext i
    rw [← ha i]
    simp
  rw [h, Finset.prod_const, Finset.sum_const, nsmul_eq_mul]
  rw [mul_comm (s.val.card : ℤ), zpow_mul, zpow_natCast]

/-- **Exterior powers of a constant slope map split into equal blocks.** Let `σ` fix `π ≠ 0` and
have elements of every minimal period `m ≥ 1`. Suppose that `Φ` has constant Newton slope `q` on an
index set of `n` elements and that `q.den` divides `n`. Then the `k`-th exterior power of `Φ` is a
direct sum of `n.choose k / (k * q).den` blocks of slope `k * q`. -/
theorem hasBlockSlopes_exteriorPower [Fintype ι] {q : ℚ}
    (h : Φ.HasNewtonSlopes π (fun _ : ι ↦ q)) (hπ : π ≠ 0) (hσπ : σ π = π)
    (hσ : ∀ m ≠ 0, ∃ c, minimalPeriod σ c = m) (hq : q.den ∣ Fintype.card ι) (k : ℕ) :
    (exteriorPower.semilinearMap k Φ).HasBlockSlopes π
      (.replicate ((Fintype.card ι).choose k / (k * q).den) (k * q)) := by
  classical
  have hdvd : (k * q).den ∣ (Fintype.card ι).choose k := by
    -- `k * n.choose k = n * (n - 1).choose (k - 1)`, and `n * q` is an integer
    obtain _ | k := k
    · simp
    generalize Fintype.card ι = n at hq
    obtain _ | n := n
    · simp
    obtain ⟨z, hz⟩ := (Rat.den_dvd_iff_exists_mul_intCast_eq q _).1 (Int.natCast_dvd_natCast.2 hq)
    refine Int.natCast_dvd_natCast.1 ((Rat.den_dvd_iff_exists_mul_intCast_eq _ _).2
      ⟨z * n.choose k, ?_⟩)
    have hc : ((n + 1 : ℕ) : ℚ) * n.choose k = (n + 1).choose (k + 1) * (k + 1 : ℕ) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    push_cast at hz hc ⊢
    linear_combination (n.choose k : ℚ) * hz - q * hc
  refine (h.exteriorPower_const k).hasBlockSlopes hπ hσπ hσ fun x ↦ ?_
  obtain rfl | hx := eq_or_ne (k * q) x
  · rw [Multiset.count_replicate_self, Nat.mul_div_cancel' hdvd,
      Finset.filter_true_of_mem fun _ _ ↦ rfl, Finset.card_univ, ← Nat.card_eq_fintype_card,
      Set.powersetCard.card, Nat.card_eq_fintype_card]
  · simp [hx, Multiset.count_replicate]

end LinearMap.HasNewtonSlopes
