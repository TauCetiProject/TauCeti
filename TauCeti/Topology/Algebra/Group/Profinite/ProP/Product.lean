/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.PGroup.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup.Pi

/-!
# Products of pro-p groups

The class of pro-`p` groups is stable under products: if each factor is pro-`p`, then so is
their product with the product topology. Together with stability under continuous surjective
images from `ProP.Basic`, this is part of the basic closure API for `IsProP`, and lets new pro-`p`
groups be assembled from known factors without re-examining their open normal subgroups. The
result is stated both for binary products `G × H` and for indexed products `∀ i, G i`, the two
product forms used in practice.

The index type of `IsProP.pi` is arbitrary, so the closure covers infinite products as well as
finite ones. That generality is what makes it applicable to inverse limits, which are carved out
of a product over an index category that need not be finite.

## Main results

* `IsProP.prod`: a product of two pro-`p` groups is pro-`p`.
* `IsProP.pi`: a product of pro-`p` groups is pro-`p`.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.2.
-/

public section

namespace TauCeti

universe u v

namespace IsProP

variable {p : ℕ}
variable {G : Type u} [Group G] [TopologicalSpace G]
variable {H : Type v} [Group H] [TopologicalSpace H]

/-- A product of two pro-`p` groups, with the product topology, is pro-`p`. -/
theorem prod (hG : IsProP p G) (hH : IsProP p H) : IsProP p (G × H) := by
  rw [isProP_iff]
  intro U
  obtain ⟨V, W, φ, hφ⟩ := U.exists_surjective_prod_quotient
  exact ((isProP_iff.mp hG V).prod (isProP_iff.mp hH W)).of_surjective φ hφ

/-- A product of pro-`p` groups, with the product topology, is pro-`p`. Specialising to a finite
index type gives stability under finite products. -/
theorem pi {ι : Type*} {G : ι → Type*} [∀ i, Group (G i)]
    [∀ i, TopologicalSpace (G i)] (hG : ∀ i, IsProP p (G i)) : IsProP p (∀ i, G i) := by
  rw [isProP_iff]
  intro U
  obtain ⟨I, V, φ, hφ⟩ := U.exists_finset_surjective_pi_quotient
  exact (IsPGroup.pi fun i : I ↦ isProP_iff.mp (hG i) (V i)).of_surjective φ hφ

end IsProP

end TauCeti
