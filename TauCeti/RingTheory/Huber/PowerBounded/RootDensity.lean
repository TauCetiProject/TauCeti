/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Huber.OpenIdeal

/-!
# Power-bounded roots of elements in the image of a Tate ring

For an inducing homomorphism from a Tate ring, a power-bounded element whose
`p^n`-th power lies in the image has a power-bounded preimage of that power.

## Main results

* `RingHom.setOf_pow_mem_image_powerBoundedSubring` identifies the roots
  of images of power-bounded elements.
* `RingHom.closure_setOf_pow_mem_image_powerBoundedSubring` computes their
  closure when the roots of the full image are dense.
-/

public section

open Topology TauCeti.Huber

namespace RingHom

variable {S R : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [IsTateRing S]
  [CommRing R] [TopologicalSpace R]

/-- The `p`-power roots of images of power-bounded elements are exactly the
power-bounded `p`-power roots of elements in the image. -/
theorem setOf_pow_mem_image_powerBoundedSubring [NonarchimedeanRing R]
    (f : S →+* R) (hf : IsInducing f)
    {p : ℕ} (hp : p ≠ 0) :
    {x : R | ∃ n : ℕ, x ^ (p ^ n) ∈ f '' (powerBoundedSubring S : Set S)} =
      (powerBoundedSubring R : Set R) ∩ {x : R | ∃ n : ℕ, x ^ (p ^ n) ∈ f '' Set.univ} := by
  ext x
  constructor
  · rintro ⟨n, y, hy, he⟩
    have hfy := (mem_powerBoundedSubring.mp hy).map_of_isTateRing hf.continuous.continuousAt
    rw [he] at hfy
    exact ⟨mem_powerBoundedSubring.mpr ((isPowerBounded_pow_iff (pow_ne_zero n hp)).mp hfy),
      n, y, Set.mem_univ _, he⟩
  · rintro ⟨hx, n, y, _, he⟩
    have hfy := (isPowerBounded_pow_iff (pow_ne_zero n hp)).mpr (mem_powerBoundedSubring.mp hx)
    rw [← he] at hfy
    exact ⟨n, y, mem_powerBoundedSubring.mpr (.of_map_of_isInducing hf hfy), he⟩

/-- If the `p`-power roots of the image are dense, the closure of the roots of
images of power-bounded elements is the target's power-bounded subring. -/
theorem closure_setOf_pow_mem_image_powerBoundedSubring [IsTopologicalRing R] [IsHuberRing R]
    (f : S →+* R) (hf : IsInducing f)
    {p : ℕ} (hp : p ≠ 0)
    (hd : Dense {x : R | ∃ n : ℕ, x ^ (p ^ n) ∈ f '' Set.univ}) :
    closure {x : R | ∃ n : ℕ, x ^ (p ^ n) ∈ f '' (powerBoundedSubring S : Set S)} =
      (powerBoundedSubring R : Set R) := by
  rw [f.setOf_pow_mem_image_powerBoundedSubring hf hp]
  exact Set.Subset.antisymm
    (closure_minimal Set.inter_subset_left
      ((powerBoundedSubring R).toAddSubgroup.isClosed_of_isOpen (isOpen_powerBoundedSubring R)))
    (hd.open_subset_closure_inter (isOpen_powerBoundedSubring R))

end RingHom
