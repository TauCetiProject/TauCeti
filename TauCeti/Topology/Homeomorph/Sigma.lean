/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Homeomorphisms of dependent sums

For subsets `t i` of spaces `X i`, the subset `univ.sigma t` of the disjoint union `Σ i, X i`,
which consists of the points `⟨i, x⟩` with `x ∈ t i`, is homeomorphic to the disjoint union
`Σ i, t i` of the subspaces (`Homeomorph.Set.univSigma`). This is the homeomorphism counterpart of
Mathlib's `Equiv.Set.sigma` for the full index set. It identifies a disjoint union of subspaces,
for instance of the bases of a family of relative CW complexes, with the coproduct of the subspaces.

A function on a product `(Σ i, X i) × B` is continuous as soon as it is continuous on each
`X i × B` (`continuous_sigma_prod`), and likewise for `B × (Σ i, X i)` (`continuous_prod_sigma`):
Mathlib's `Homeomorph.sigmaProdDistrib` identifies the product with the disjoint union of the
products `X i × B`.

## Main definitions

* `Homeomorph.sigmaAssoc`: the associator for the coproduct topology on dependent sums.
* `Homeomorph.Set.univSigma`: the homeomorphism `univ.sigma t ≃ₜ Σ i, t i`.
-/

public section

open Set Topology

/-- The associator for the coproduct topology on dependent sums, with underlying
equivalence `Equiv.sigmaAssoc`. -/
def Homeomorph.sigmaAssoc {α : Type*} {β : α → Type*} (X : ∀ a, β a → Type*)
    [∀ a b, TopologicalSpace (X a b)] :
    (Σ ab : Σ a, β a, X ab.1 ab.2) ≃ₜ Σ a, Σ b, X a b where
  toEquiv := Equiv.sigmaAssoc X
  continuous_toFun := continuous_sigma_iff.mpr fun ⟨a, b⟩ ↦
    (continuous_sigmaMk (σ := fun a ↦ Σ b, X a b) (i := a)).comp
      (continuous_sigmaMk (σ := X a) (i := b))
  continuous_invFun := continuous_sigma_iff.mpr fun a ↦
    continuous_sigma_iff.mpr fun b ↦
      continuous_sigmaMk (σ := fun ab : Σ a, β a ↦ X ab.1 ab.2) (i := ⟨a, b⟩)

@[simp]
theorem Homeomorph.sigmaAssoc_apply {α : Type*} {β : α → Type*} (X : ∀ a, β a → Type*)
    [∀ a b, TopologicalSpace (X a b)] (q : Σ ab : Σ a, β a, X ab.1 ab.2) :
    Homeomorph.sigmaAssoc X q = ⟨q.1.1, q.1.2, q.2⟩ :=
  (rfl)

@[simp]
theorem Homeomorph.sigmaAssoc_symm_apply {α : Type*} {β : α → Type*} (X : ∀ a, β a → Type*)
    [∀ a b, TopologicalSpace (X a b)] (q : Σ a, Σ b, X a b) :
    (Homeomorph.sigmaAssoc X).symm q = ⟨⟨q.1, q.2.1⟩, q.2.2⟩ :=
  (rfl)

variable {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]

/-- For subsets `t i` of the spaces `X i`, the subspace `univ.sigma t` of `Σ i, X i` is
homeomorphic to the disjoint union `Σ i, t i` of the subspaces `t i`. -/
noncomputable def Homeomorph.Set.univSigma (t : ∀ i, Set (X i)) :
    (_root_.Set.univ.sigma t) ≃ₜ Σ i, t i :=
  ((isEmbedding_sigmaMap (f₁ := id) (f₂ := fun i (x : t i) ↦ (x : X i)) Function.injective_id).2
      fun _ ↦ IsEmbedding.subtypeVal).toHomeomorph.trans
    (Homeomorph.setCongr <| (sigma_univ_range_eq (f := fun i (x : t i) ↦ (x : X i))).symm.trans <|
      by simp only [Subtype.range_coe])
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

/-- A function on `(Σ i, X i) × B` is continuous when it is continuous on each `X i × B`. -/
theorem continuous_sigma_prod {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {F : (Σ i, X i) × B → Z} (h : ∀ i, Continuous fun q : X i × B ↦ F (⟨i, q.1⟩, q.2)) :
    Continuous F :=
  ((continuous_sigma (f := fun p : Σ i, X i × B ↦ F (⟨p.1, p.2.1⟩, p.2.2)) h).comp
    Homeomorph.sigmaProdDistrib.continuous).congr fun ⟨⟨_, _⟩, _⟩ ↦ rfl

/-- A function on `B × (Σ i, X i)` is continuous when it is continuous on each `B × X i`. -/
theorem continuous_prod_sigma {B Z : Type*} [TopologicalSpace B] [TopologicalSpace Z]
    {F : B × (Σ i, X i) → Z} (h : ∀ i, Continuous fun q : B × X i ↦ F (q.1, ⟨i, q.2⟩)) :
    Continuous F :=
  ((continuous_sigma_prod (F := F ∘ Prod.swap) fun i ↦ (h i).comp continuous_swap).comp
    continuous_swap).congr fun _ ↦ rfl
