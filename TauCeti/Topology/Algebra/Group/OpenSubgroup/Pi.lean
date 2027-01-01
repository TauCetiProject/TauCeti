/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.OpenSubgroup
import Mathlib.Topology.Constructions

/-!
# Open subgroups of products of groups

An open subgroup contains a basic neighbourhood of the identity, so membership depends
on only finitely many coordinates. Extending by one on the remaining coordinates gives
the corresponding open subgroup of the finite product.
-/

public section

namespace OpenSubgroup

/-- Membership in an open subgroup of a product is determined by an open subgroup
on finitely many coordinates. -/
@[to_additive /-- Membership in an open additive subgroup of a product is determined by
an open additive subgroup on finitely many coordinates. -/]
theorem exists_finset_mem_iff_pi {ι : Type*} {G : ι → Type*}
    [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] (H : OpenSubgroup (∀ i, G i)) :
    ∃ (s : Finset ι) (U : OpenSubgroup (∀ i : s, G i)),
      ∀ x : ∀ i, G i, x ∈ H ↔ (fun i : s ↦ x i) ∈ U := by
  classical
  obtain ⟨s, V, hV, hsub⟩ := isOpen_pi_iff.mp H.isOpen 1 H.one_mem
  let e : (∀ i : s, G i) →* ∀ i, G i :=
    MonoidHom.pi fun i ↦ if hi : i ∈ s then Pi.evalMonoidHom (fun j : s ↦ G j) ⟨i, hi⟩ else 1
  have he : Continuous e := by
    apply continuous_pi
    intro i
    by_cases hi : i ∈ s
    · simpa [e, hi] using (continuous_apply (A := fun j : s ↦ G j) (⟨i, hi⟩ : s))
    · simp [e, hi, continuous_const]
  refine ⟨s, H.comap e he, fun x ↦ ?_⟩
  let y := e fun i : s ↦ x i
  have h : y⁻¹ * x ∈ H := by
    apply hsub
    intro i hi
    simpa [y, e, Finset.mem_coe.mp hi] using (hV i (Finset.mem_coe.mp hi)).2
  simpa only [mul_inv_cancel_left, mem_toSubgroup, mem_comap] using
    H.toSubgroup.mul_mem_cancel_right (y := y) h

end OpenSubgroup
