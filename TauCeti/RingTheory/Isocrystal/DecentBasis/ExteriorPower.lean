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

For a semilinear endomorphism `Φ`, the exterior powers of a decent basis give the weights
used to compare Newton slopes.

* `exteriorPower.iterate_semilinearMap_basis_eq_prod_smul` computes the action on the wedge
  basis when an iterate acts diagonally on a basis over a commutative ring.
* Over a field, `LinearMap.HasNewtonSlopes.exteriorPower` sends a tuple of Newton slopes of
  `Φ` with respect to a nonzero `π` to its subset sums, with multiplicities.
* `LinearMap.HasNewtonSlopes.exteriorPower_const` multiplies a constant Newton slope by the
  degree, even when `π = 0`.

## References

* M. Rapoport and M. Richartz, *On the classification and specialization of F-isocrystals
  with additional structure*, Lemma 2.2, for the comparison of Newton weights.
* `LinearMap.HasNewtonSlopes.tensorProduct` for the corresponding tensor product formula.
-/

public section

open Function Module

namespace exteriorPower

/-- If the `r`-th iterate of `Φ` scales each basis vector by `d i`, the same iterate of the
induced map scales each basis wedge by the product of the selected scalars. -/
theorem iterate_semilinearMap_basis_eq_prod_smul {R M ι : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] [LinearOrder ι] {σ : R →+* R} {Φ : M →ₛₗ[σ] M} {r : ℕ} {d : ι → R}
    {e : Basis ι R M} (he : ∀ i, Φ^[r] (e i) = d i • e i) {k : ℕ}
    (s : Set.powersetCard ι k) :
    (semilinearMap k Φ)^[r] (e.exteriorPower k s) =
      (∏ i ∈ s.val, d i) • e.exteriorPower k s := by
  have hw : Semiconj (fun v : ι → M ↦ ιMulti_family R k v s)
      (Pi.map fun _ ↦ ⇑Φ) (semilinearMap k Φ) := by
    intro v
    simp only [ιMulti_family, semilinearMap_ιMulti, comp_def, Pi.map_apply]
  have hv : Pi.map (fun _ : ι ↦ (⇑Φ)^[r]) e = fun i ↦ d i • e i := by
    funext i
    rw [Pi.map_apply, he]
  rw [basis_apply, ← (hw.iterate_right r).eq, Pi.map_iterate, hv, ιMulti_family_smul]

end exteriorPower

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
    rw [exteriorPower.iterate_semilinearMap_basis_eq_prod_smul he, h r a ha]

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

end LinearMap.HasNewtonSlopes
