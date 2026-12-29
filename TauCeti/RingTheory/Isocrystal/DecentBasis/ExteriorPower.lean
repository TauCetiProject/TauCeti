/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.ExteriorPower.Semilinear
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import TauCeti.Algebra.BigOperators.ZPow
import TauCeti.LinearAlgebra.ExteriorPower.Basic

/-!
# Newton slopes of exterior powers

Let `Φ` be semilinear over a field endomorphism and let `π ≠ 0`. The exterior powers of a
decent basis give the weights used to compare Newton slopes.

* `exteriorPower.iterate_semilinearMap_basis_eq_zpow_smul` computes the action on the wedge
  basis when an iterate of `Φ` acts on the original basis by integral powers of `π`.
* `LinearMap.HasNewtonSlopes.exteriorPower` sends a tuple of Newton slopes of `Φ` to its
  subset sums, with multiplicities. For a constant tuple,
  `LinearMap.HasNewtonSlopes.exteriorPower_const` multiplies the slope by the degree.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals
  with additional structure*, Lemma 2.2, for the comparison of Newton weights.
* `LinearMap.HasNewtonSlopes.tensorProduct` for the corresponding tensor product formula.
* The review of Tau Ceti PR #66312 suggested using `exteriorPower.ιMulti_family_smul`
  for the exterior slope calculation.
-/

public section

open Function Module

variable {L V ι : Type*} [Field L] [AddCommGroup V] [Module L V] [LinearOrder ι]
  {σ : L →+* L} {Φ : V →ₛₗ[σ] V} {π : L}

namespace exteriorPower

/-- If the `r`-th iterate of `Φ` acts on a basis by powers of a nonzero `π`, the same iterate
on a basis wedge acts by the power whose exponent is the sum over its indices. -/
theorem iterate_semilinearMap_basis_eq_zpow_smul {r : ℕ} {a : ι → ℤ} {e : Basis ι L V}
    (he : ∀ i, Φ^[r] (e i) = π ^ a i • e i) (hπ : π ≠ 0) {k : ℕ}
    (s : Set.powersetCard ι k) :
    (semilinearMap k Φ)^[r] (e.exteriorPower k s) =
      π ^ (∑ i ∈ s.val, a i) • e.exteriorPower k s := by
  have hw (m : ℕ) : (semilinearMap k Φ)^[m] (ιMulti_family L k e s) =
      ιMulti_family L k (Φ^[m] ∘ e) s := by
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [iterate_succ_apply', ih, iterate_succ']
      simp only [ιMulti_family, semilinearMap_ιMulti, comp_assoc]
  have h : Φ^[r] ∘ e = fun i ↦ π ^ a i • e i := funext he
  rw [basis_apply, hw, h, ιMulti_family_smul,
    Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (isUnit_iff_ne_zero.mpr hπ)]

end exteriorPower

namespace LinearMap.HasNewtonSlopes

/-- For nonzero `π`, a tuple of Newton slopes of `Φ` gives the sums over all `k`-element
subsets as Newton slopes of its `k`-th exterior power. -/
theorem exteriorPower {w : ι → ℚ} (hw : Φ.HasNewtonSlopes π w) (hπ : π ≠ 0) (k : ℕ) :
    (exteriorPower.semilinearMap k Φ).HasNewtonSlopes π
      (fun s : Set.powersetCard ι k ↦ ∑ i ∈ s.val, w i) := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.mp hw
  refine hasNewtonSlopes_iff.mpr ⟨e.exteriorPower k, r, fun s ↦ ∑ i ∈ s.val, a i, hr, ?_,
    exteriorPower.iterate_semilinearMap_basis_eq_zpow_smul he hπ⟩
  intro s
  simp only [Int.cast_sum, ha, Finset.mul_sum]

/-- If `π ≠ 0` and `Φ` has constant Newton slope `q` on an index set `ι`, its `k`-th exterior
power has constant slope `k * q` on the `k`-element subsets of `ι`. -/
theorem exteriorPower_const {q : ℚ} (hw : Φ.HasNewtonSlopes π (fun _ : ι ↦ q))
    (hπ : π ≠ 0) (k : ℕ) :
    (exteriorPower.semilinearMap k Φ).HasNewtonSlopes π
      (fun _ : Set.powersetCard ι k ↦ (k : ℚ) * q) := by
  simpa only [Finset.sum_const, nsmul_eq_mul, Set.powersetCard.card_eq] using
    hw.exteriorPower hπ k

end LinearMap.HasNewtonSlopes
