/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The disjoint union of subspaces of the summands

For subsets `t i` of spaces `X i`, the subset `univ.sigma t` of the disjoint union `Σ i, X i`,
which consists of the points `⟨i, x⟩` with `x ∈ t i`, is homeomorphic to the disjoint union
`Σ i, t i` of the subspaces (`Homeomorph.Set.univSigma`). This is the homeomorphism counterpart of
Mathlib's `Equiv.Set.sigma` for the full index set. It identifies a disjoint union of subspaces,
for instance of the bases of a family of relative CW complexes, with the coproduct of the subspaces.

## Main definitions

* `Homeomorph.Set.univSigma`: the homeomorphism `univ.sigma t ≃ₜ Σ i, t i`.
-/

public section

open Set Topology

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- For subsets `t i` of the spaces `X i`, the subspace `univ.sigma t` of `Σ i, X i` is
homeomorphic to the disjoint union `Σ i, t i` of the subspaces `t i`. -/
noncomputable def Homeomorph.Set.univSigma (t : ∀ i, Set (X i)) :
    (_root_.Set.univ.sigma t) ≃ₜ Σ i, t i :=
  ((isEmbedding_sigmaMap (f₁ := id) (f₂ := fun i (x : t i) ↦ (x : X i)) Function.injective_id).2
      fun _ ↦ IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr <| by
      ext ⟨i, x⟩
      refine ⟨?_, fun hx ↦ ⟨⟨i, x, hx.2⟩, rfl⟩⟩
      rintro ⟨⟨j, y⟩, ⟨⟩⟩
      exact ⟨mem_univ _, y.property⟩)
    |>.symm

/-- The inverse of `Homeomorph.Set.univSigma` sends the point `x` of the subspace `t i` to the
point `⟨i, x⟩` of `Σ i, X i`. -/
@[simp]
theorem Homeomorph.Set.coe_univSigma_symm_apply (t : ∀ i, Set (X i)) (x : Σ i, t i) :
    ((Homeomorph.Set.univSigma t).symm x : Σ i, X i) = ⟨x.1, x.2⟩ :=
  (rfl)

/-- `Homeomorph.Set.univSigma` sends the point `⟨i, x⟩` of `univ.sigma t` to the point `x` of the
subspace `t i`. -/
@[simp]
theorem Homeomorph.Set.univSigma_apply (t : ∀ i, Set (X i)) {i : ι} {x : X i}
    (hx : (⟨i, x⟩ : Σ i, X i) ∈ _root_.Set.univ.sigma t) :
    Homeomorph.Set.univSigma t ⟨⟨i, x⟩, hx⟩ = ⟨i, x, (mem_sigma_iff.1 hx).2⟩ :=
  (Homeomorph.Set.univSigma t).symm.injective (Subtype.ext (by simp))
