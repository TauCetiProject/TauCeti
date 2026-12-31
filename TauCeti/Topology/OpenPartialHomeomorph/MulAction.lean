/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.ConstMulAction
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.OpenPartialHomeomorph.Continuity
public import Mathlib.Topology.OpenPartialHomeomorph.IsImage
import TauCeti.Logic.Equiv.PartialEquiv

/-!
# Conjugating a monoid action by an open partial homeomorphism

Let a monoid `G` act on a space `X` and let `χ : X → E` be an open partial homeomorphism, for
instance a chart. In the coordinates of `χ`, an element `g` acts by the conjugated map
`χ ∘ (g • ·) ∘ χ.symm`. This file records that, near a point, conjugation is compatible with
the monoid structure: the identity acts as the identity
(`OpenPartialHomeomorph.conj_one_smul_eventuallyEq`), and a product acts as the composite of the
conjugates (`OpenPartialHomeomorph.conj_mul_smul_eventuallyEq`). These are the local identities
behind the chain-rule computation of the derivative representation at a fixed point.

`OpenPartialHomeomorph.restrInvariant` restricts a chart to the largest invariant open subset
of its source for a finite monoid action. An equivariant chart with invariant source also has
invariant target and equivariant inverse (`OpenPartialHomeomorph.symm_map_smul_of_map_smul`, a
special case of `PartialEquiv.symm_map_of_intertwines`), and
invariant restriction preserves equivariance (`OpenPartialHomeomorph.restrInvariant_map_smul`).
For a jointly continuous action, the pairs `(w, g)` for which `χ (g • χ.symm w)` is defined form
an open set (`OpenPartialHomeomorph.isOpen_setOf_mem_target_smul_symm_mem_source`). If every
invariant open set contains full preimages under maps `p₁` and `p₂` intertwined by an equivariant
`e`, so do the source and the target of `e`, over a common open set
(`OpenPartialHomeomorph.exists_isOpen_preimage_subset_source_target`).
-/

public section

open Filter Set
open scoped Topology

namespace OpenPartialHomeomorph

variable {G X E : Type*} [Monoid G] [TopologicalSpace X] [TopologicalSpace E] [MulAction G X]
  (χ : OpenPartialHomeomorph X E)

/-- Near a point of the target of `χ`, the conjugate by `χ` of the action of the identity is the
identity. -/
theorem conj_one_smul_eventuallyEq {z : E} (hz : z ∈ χ.target) :
    χ ∘ ((1 : G) • ·) ∘ χ.symm =ᶠ[𝓝 z] id := by
  filter_upwards [χ.eventually_right_inverse hz] with w hw
  simp [hw]

/-- Let `x` be a point of the source of `χ` such that `h • x` also lies in the source. Near `χ x`,
the conjugate by `χ` of the action of `g * h` is the composite of the conjugates of the actions
of `g` and of `h`. -/
theorem conj_mul_smul_eventuallyEq [ContinuousConstSMul G X] {x : X} (hx : x ∈ χ.source) {h : G}
    (hhx : h • x ∈ χ.source) (g : G) :
    χ ∘ ((g * h) • ·) ∘ χ.symm =ᶠ[𝓝 (χ x)] (χ ∘ (g • ·) ∘ χ.symm) ∘ (χ ∘ (h • ·) ∘ χ.symm) := by
  have hmem : ∀ᶠ w in 𝓝 (χ x), h • χ.symm w ∈ χ.source :=
    ((χ.continuousAt_symm (χ.map_source hx)).fun_const_smul h).eventually_mem
      (χ.open_source.mem_nhds (by rwa [χ.left_inv hx]))
  filter_upwards [hmem] with w hw
  simp [χ.left_inv hw, mul_smul]

/-- An equivariant open partial homeomorphism with invariant source has invariant target and
an equivariant inverse. No continuity or monoid laws for the scalar actions are needed. -/
theorem symm_map_smul_of_map_smul {M : Type*} [SMul M X] [SMul M E]
    (e : OpenPartialHomeomorph X E)
    (hequiv : ∀ (g : M) (x : X), x ∈ e.source →
      g • x ∈ e.source ∧ e (g • x) = g • e x)
    (g : M) (z : E) (hz : z ∈ e.target) :
    g • z ∈ e.target ∧ e.symm (g • z) = g • e.symm z :=
  e.toPartialEquiv.symm_map_of_intertwines (f := (g • ·)) (A := (g • ·)) (hequiv g) hz

/-- Under a jointly continuous action, the pairs `(w, g)` for which the action of `g` is defined
in the coordinates of a partial homeomorphism `e`, that is `w ∈ e.target` and
`g • e.symm w ∈ e.source`, form an open set. -/
theorem isOpen_setOf_mem_target_smul_symm_mem_source {M Y : Type*} [SMul M X]
    [TopologicalSpace M] [TopologicalSpace Y] [ContinuousSMul M X]
    (e : OpenPartialHomeomorph X Y) :
    IsOpen {p : Y × M | p.1 ∈ e.target ∧ p.2 • e.symm p.1 ∈ e.source} := by
  -- By definition, the set is `Prod.fst ⁻¹' e.target ∩ (fun p ↦ p.2 • e.symm p.1) ⁻¹' e.source`.
  have hc : ContinuousOn (fun p : Y × M ↦ p.2 • e.symm p.1) (Prod.fst ⁻¹' e.target) :=
    continuous_snd.continuousOn.fun_smul (e.continuousOn_symm.comp continuous_fst.continuousOn
      (mapsTo_preimage _ _))
  exact hc.isOpen_inter_preimage (e.open_target.preimage continuous_fst) e.open_source

/-- **An equivariant open partial homeomorphism contains full preimages.** Let `e : X → Y` be
equivariant with invariant source, and let `p₁ : X → Z` and `p₂ : Y → Z` satisfy `p₂ ∘ e = p₁` on
the source. Suppose that every invariant open subset of `X`, and of `Y`, contains around each of its
points the preimage under `p₁`, respectively `p₂`, of an open neighbourhood of the image of the
point. Then every `x` in the source has an open neighbourhood `W` of `p₁ x` whose preimages under
`p₁` and `p₂` lie in the source and in the target of `e`. -/
theorem exists_isOpen_preimage_subset_source_target {M Y Z : Type*} [SMul M X] [SMul M Y]
    [TopologicalSpace Y] [TopologicalSpace Z] (e : OpenPartialHomeomorph X Y)
    (hequiv : ∀ (g : M) (x : X), x ∈ e.source → g • x ∈ e.source ∧ e (g • x) = g • e x)
    {p₁ : X → Z} {p₂ : Y → Z} (hp : ∀ x ∈ e.source, p₂ (e x) = p₁ x)
    (h₁ : ∀ {U : Set X}, IsOpen U → (∀ (g : M), ∀ x ∈ U, g • x ∈ U) → ∀ {x}, x ∈ U →
      ∃ W : Set Z, IsOpen W ∧ p₁ x ∈ W ∧ p₁ ⁻¹' W ⊆ U)
    (h₂ : ∀ {U : Set Y}, IsOpen U → (∀ (g : M), ∀ y ∈ U, g • y ∈ U) → ∀ {y}, y ∈ U →
      ∃ W : Set Z, IsOpen W ∧ p₂ y ∈ W ∧ p₂ ⁻¹' W ⊆ U)
    {x : X} (hx : x ∈ e.source) :
    ∃ W : Set Z, IsOpen W ∧ p₁ x ∈ W ∧ p₁ ⁻¹' W ⊆ e.source ∧ p₂ ⁻¹' W ⊆ e.target := by
  obtain ⟨W₁, hW₁, hxW₁, hW₁s⟩ := h₁ e.open_source (fun g x hx ↦ (hequiv g x hx).1) hx
  obtain ⟨W₂, hW₂, hxW₂, hW₂t⟩ := h₂ e.open_target
    (fun g y hy ↦ (e.symm_map_smul_of_map_smul hequiv g y hy).1) (e.map_source hx)
  rw [hp x hx] at hxW₂
  exact ⟨W₁ ∩ W₂, hW₁.inter hW₂, ⟨hxW₁, hxW₂⟩, fun y hy ↦ hW₁s hy.1, fun y hy ↦ hW₂t hy.2⟩

section InvariantRestriction

variable {Y : Type*} [TopologicalSpace Y]

/-- Restrict a chart to the largest `G`-invariant open subset of its source. -/
noncomputable def restrInvariant (e : OpenPartialHomeomorph X Y) (G : Type*) [Monoid G] [Finite G]
    [MulAction G X] [ContinuousConstSMul G X] : OpenPartialHomeomorph X Y :=
  e.restrOpen (⋂ g : G, (g • ·) ⁻¹' e.source)
    (isOpen_iInter_of_finite fun g => e.open_source.preimage (continuous_const_smul g))

variable [Finite G] [ContinuousConstSMul G X] (e : OpenPartialHomeomorph X Y)

/-- The invariant restriction is the open restriction to the intersection of all translates. -/
theorem restrInvariant_def :
    e.restrInvariant G = e.restrOpen (⋂ g : G, (g • ·) ⁻¹' e.source)
      (isOpen_iInter_of_finite fun g => e.open_source.preimage (continuous_const_smul g)) := (rfl)

/-- Invariant restriction does not change the forward map. -/
@[simp]
theorem coe_restrInvariant : ⇑(e.restrInvariant G) = e := (rfl)

/-- Invariant restriction does not change the inverse map. -/
@[simp]
theorem coe_restrInvariant_symm : ⇑(e.restrInvariant G).symm = e.symm := (rfl)

/-- The source of the invariant restriction is the source intersected with all its translates. -/
-- Membership simplifies via mem_restrInvariant_source_iff, without the redundant source conjunct.
theorem restrInvariant_source :
    (e.restrInvariant G).source = e.source ∩ ⋂ g : G, (g • ·) ⁻¹' e.source := (rfl)

/-- The invariant restriction has source contained in the original source. -/
theorem restrInvariant_source_subset : (e.restrInvariant G).source ⊆ e.source :=
  (restrInvariant_source e).trans_subset inter_subset_left

/-- The target of the invariant restriction consists of points whose inverse image has its
whole orbit in the original source. -/
@[simp]
theorem restrInvariant_target :
    (e.restrInvariant G).target = e.target ∩ e.symm ⁻¹' ⋂ g : G, (g • ·) ⁻¹' e.source := (rfl)

/-- The invariant restriction has target contained in the original target. -/
theorem restrInvariant_target_subset : (e.restrInvariant G).target ⊆ e.target :=
  (restrInvariant_target e).trans_subset inter_subset_left

/-- A point belongs to the invariant restriction exactly when its whole orbit is in the source. -/
@[simp]
theorem mem_restrInvariant_source_iff {x : X} :
    x ∈ (e.restrInvariant G).source ↔ ∀ g : G, g • x ∈ e.source := by
  simp only [restrInvariant_source, mem_inter_iff, mem_iInter, mem_preimage]
  exact ⟨And.right, fun h => ⟨by simpa using h 1, h⟩⟩

/-- A common fixed point in the original source belongs to the invariant restriction. -/
theorem mem_restrInvariant_source_of_forall_smul_eq {x : X} (hx : ∀ g : G, g • x = x)
    (hxe : x ∈ e.source) : x ∈ (e.restrInvariant G).source := by
  simp [hx, hxe]

/-- The source of an invariant restriction is invariant. -/
theorem smul_mem_restrInvariant_source {x : X} (hx : x ∈ (e.restrInvariant G).source) (g : G) :
    g • x ∈ (e.restrInvariant G).source := by
  rw [mem_restrInvariant_source_iff] at hx ⊢
  exact fun h => by simpa [mul_smul] using hx (h * g)

variable {e} in
/-- A chart that is equivariant on its source stays equivariant after invariant restriction, whose
source is invariant. -/
theorem restrInvariant_map_smul [SMul G Y]
    (hf : ∀ (g : G) (x : X), x ∈ e.source → e (g • x) = g • e x) {x : X}
    (hx : x ∈ (e.restrInvariant G).source) (g : G) :
    g • x ∈ (e.restrInvariant G).source ∧ e.restrInvariant G (g • x) = g • e.restrInvariant G x :=
  ⟨smul_mem_restrInvariant_source e hx g, hf g x (restrInvariant_source_subset e hx)⟩

end InvariantRestriction

end OpenPartialHomeomorph
