/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.RingTheory.RootsOfUnity.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Polynomial.Roots

/-!
# The fibres of `u ↦ u ^ m` are the orbits of the `m`-th roots of unity

In a commutative group with zero `M` (for instance a field), the group `rootsOfUnity m M` acts on
`M` by multiplication. For `m ≠ 0`, two elements have the same `m`-th power exactly when they lie
in the same orbit: if `u ^ m = v ^ m` with `u ≠ 0` then `v / u` is an `m`-th root of unity, and if
`u = 0` then `v = 0` as well. So the map `u ↦ u ^ m` identifies the orbit set of this action with
the set of `m`-th powers.

The action is free away from `0`, whose stabilizer is the whole roots-of-unity group. This is the
algebraic half of the local model `u ↦ u ^ m` for the quotient of a disc by a finite rotation
group: the orbit map of the rotation action is the power map.

In a domain `R` an element has at most `m` many `m`-th roots, so for `m ≠ 0` raising the second
coordinate of a family in `Q × Rˣ` to the `m`-th power divides its number of values by at
most `m`.

## Main declarations

* `rootsOfUnity.smul_eq_mul`: an `m`-th root of unity acts by multiplication.
* `rootsOfUnity.smul_pow`: multiplication by an `m`-th root of unity preserves `m`-th powers.
* `TauCeti.pow_eq_pow_iff_exists_rootsOfUnity_smul`: `u ^ m = v ^ m` iff `v = ζ • u` for some
  `ζ` in `rootsOfUnity m M`.
* `TauCeti.orbitRel_rootsOfUnity_apply`: the orbit relation of the action is the kernel of
  `u ↦ u ^ m`.
* `TauCeti.preimage_image_pow_eq`: an invariant set is saturated for `u ↦ u ^ m`.
* `TauCeti.stabilizer_rootsOfUnity_of_ne_zero`, `TauCeti.stabilizer_rootsOfUnity_zero`: the
  stabilizer is trivial away from `0` and everything at `0`.
* `Set.ncard_image_le_mul_ncard_image_pow`: raising the unit coordinate to the `m`-th power
  divides the number of values of a family by at most `m`.
-/

public section

open MulAction

variable {M : Type*} {m : ℕ}

/-- An `m`-th root of unity acts on `M` by multiplication with its underlying element. -/
theorem rootsOfUnity.smul_eq_mul [CommMonoid M]
    (ζ : rootsOfUnity m M) (u : M) : ζ • u = ((ζ : Mˣ) : M) * u := by
  rw [Subgroup.smul_def, Units.smul_def, _root_.smul_eq_mul]

/-- Multiplication by an `m`-th root of unity does not change the `m`-th power. -/
@[simp]
theorem rootsOfUnity.smul_pow [CommMonoid M]
    (ζ : rootsOfUnity m M) (u : M) : (ζ • u) ^ m = u ^ m := by
  rw [rootsOfUnity.smul_eq_mul, mul_pow, (mem_rootsOfUnity' m _).mp ζ.property, one_mul]

namespace TauCeti

/-- For `m ≠ 0`, two elements have the same `m`-th power exactly when one is obtained from the
other by multiplication with an `m`-th root of unity. -/
theorem pow_eq_pow_iff_exists_rootsOfUnity_smul [CommGroupWithZero M]
    (hm : m ≠ 0) {u v : M} :
    u ^ m = v ^ m ↔ ∃ ζ : rootsOfUnity m M, ζ • u = v := by
  refine ⟨fun h ↦ ?_, fun ⟨ζ, hζ⟩ ↦ hζ ▸ (rootsOfUnity.smul_pow ζ u).symm⟩
  rcases eq_or_ne u 0 with rfl | hu
  · exact ⟨1, by simpa [hm, eq_comm] using h⟩
  have hv : v ≠ 0 := ne_zero_pow hm (h ▸ pow_ne_zero m hu)
  refine ⟨⟨Units.mk0 (v / u) (div_ne_zero hv hu), ?_⟩, ?_⟩
  · rw [mem_rootsOfUnity', Units.val_mk0, div_pow, h, div_self (pow_ne_zero m hv)]
  · rw [rootsOfUnity.smul_eq_mul, Units.val_mk0, div_mul_cancel₀ v hu]

/-- For `m ≠ 0`, the orbit relation of the `m`-th roots of unity acting by multiplication is the
relation of having the same `m`-th power. -/
@[simp]
theorem orbitRel_rootsOfUnity_apply [CommGroupWithZero M] (hm : m ≠ 0) {u v : M} :
    orbitRel (rootsOfUnity m M) M u v ↔ u ^ m = v ^ m := by
  rw [orbitRel_apply, mem_orbit_iff, eq_comm (a := u ^ m),
    pow_eq_pow_iff_exists_rootsOfUnity_smul hm]

/-- For `m ≠ 0`, a set invariant under the `m`-th roots of unity is the full preimage of its
image under `u ↦ u ^ m`. -/
theorem preimage_image_pow_eq [CommGroupWithZero M]
    (hm : m ≠ 0) (s : SubMulAction (rootsOfUnity m M) M) :
    (· ^ m) ⁻¹' ((· ^ m) '' (s : Set M)) = s := by
  refine Set.Subset.antisymm (fun v ⟨u, hu, huv⟩ ↦ ?_) (Set.subset_preimage_image _ _)
  obtain ⟨ζ, rfl⟩ := (pow_eq_pow_iff_exists_rootsOfUnity_smul hm).mp huv
  exact s.smul_mem ζ hu

/-- Multiplication by the `m`-th roots of unity is free away from `0`. -/
@[simp]
theorem stabilizer_rootsOfUnity_of_ne_zero [CommMonoidWithZero M] [IsRightCancelMulZero M]
    {u : M} (hu : u ≠ 0) :
    stabilizer (rootsOfUnity m M) u = ⊥ := by
  refine (Subgroup.eq_bot_iff_forall _).mpr fun ζ hζ ↦ ?_
  rw [mem_stabilizer_iff, rootsOfUnity.smul_eq_mul] at hζ
  simpa using mul_right_cancel₀ hu (hζ.trans (one_mul u).symm)

/-- Every `m`-th root of unity fixes `0`. -/
@[simp]
theorem stabilizer_rootsOfUnity_zero [CommMonoidWithZero M] :
    stabilizer (rootsOfUnity m M) (0 : M) = ⊤ :=
  Subgroup.eq_top_iff' _ |>.mpr fun ζ ↦ mem_stabilizer_iff.mpr (by
    rw [rootsOfUnity.smul_eq_mul, mul_zero])

end TauCeti

namespace Set

open scoped Finset in
/-- In a domain `R`, for `m ≠ 0`, raising the unit coordinate of the family `s ↦ (f s, g s)` on
`A` to the `m`-th power divides its number of values by at most `m`: an element of `Rˣ` has at most
`m` preimages under `u ↦ u ^ m`. The left side is `0` when the family takes infinitely many
values. -/
theorem ncard_image_le_mul_ncard_image_pow {ι Q R : Type*} [CommRing R] [IsDomain R]
    (A : Set ι) (f : ι → Q) (g : ι → Rˣ) (hm : m ≠ 0) :
    ((fun s ↦ (f s, g s)) '' A).ncard ≤ m * ((fun s ↦ (f s, g s ^ m)) '' A).ncard := by
  classical
  have himage : (fun s ↦ (f s, g s ^ m)) '' A =
      (fun x : Q × Rˣ ↦ (x.1, x.2 ^ m)) '' ((fun s ↦ (f s, g s)) '' A) := by
    rw [Set.image_image]
  rw [himage]
  generalize (fun s ↦ (f s, g s)) '' A = B
  obtain hB | hB := B.finite_or_infinite
  swap
  · rw [hB.ncard]
    exact Nat.zero_le _
  rw [Set.ncard_eq_toFinset_card _ hB, Set.ncard_eq_toFinset_card _ (hB.image _),
    Set.Finite.toFinset_image]
  refine Finset.card_le_mul_card_image _ m fun c _ ↦ ?_
  -- The fibre over `c` embeds into the `m`-th roots of `c.2` in `R`.
  calc #{x ∈ hB.toFinset | (x.1, x.2 ^ m) = c}
      ≤ #(Polynomial.nthRootsFinset m (c.2 : R)) := by
        refine Finset.card_le_card_of_injOn (fun x ↦ (x.2 : R)) (fun x hx ↦ ?_) ?_
        · obtain ⟨-, hx⟩ := Finset.mem_filter.mp hx
          rw [Finset.mem_coe, Polynomial.mem_nthRootsFinset (Nat.pos_of_ne_zero hm), ← hx]
          simp
        · intro x hx y hy hxy
          obtain ⟨-, hx⟩ := Finset.mem_filter.mp hx
          obtain ⟨-, hy⟩ := Finset.mem_filter.mp hy
          exact Prod.ext (Prod.ext_iff.mp (hx.trans hy.symm)).1 (Units.ext hxy)
    _ ≤ m := by
        rw [Polynomial.nthRootsFinset]
        exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots m _)

end Set
