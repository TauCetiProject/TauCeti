/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Covering.Quotient
public import Mathlib.Topology.Homotopy.Lifting
public import TauCeti.Topology.IsLocalHomeomorph.Basic

/-!
# Deck transformations between local sections of a quotient covering

The local sections through two points of the total space differ on their common domain by a
locally constant deck transformation. These transformations compose on triple overlaps. The deck
transformation from a fixed local section to a moving point of the total space is equivariant and
locally constant in that point.
-/

public section

open Bundle Filter Set Topology

namespace IsQuotientCoveringMap

variable {E X G : Type*} [TopologicalSpace E] [TopologicalSpace X] [Group G] [MulAction G E]
  {p : E → X} (hp : IsQuotientCoveringMap p G)

section DeckChange

variable {e e' e'' : E} {x : X}

open scoped Classical in
/-- The deck transformation carrying the local section of `p` through `e` to the local section
through `e'` over the point `x`. It is `1` when `x` lies outside the domain of either section. -/
noncomputable def deckChange (e e' : E) (x : X) : G :=
  if h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source then
    hp.fiberEquivGroup ⟨_, hp.isLocalHomeomorph.apply_localInverseAt_of_mem h.1⟩
      ⟨_, hp.isLocalHomeomorph.apply_localInverseAt_of_mem h.2⟩
  else 1

/-- Outside the overlap of the two sections the deck change is the identity. -/
theorem deckChange_eq_one_of_notMem
    (h : x ∉ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source) : hp.deckChange e e' x = 1 :=
  dite_eq_right h

/-- Over a common point of their domains, `deckChange e e' x` is the unique group element
carrying the local section through `e` to the local section through `e'`. -/
theorem deckChange_eq_iff (h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source) {g : G} :
    hp.deckChange e e' x = g ↔
      g • hp.isLocalHomeomorph.localInverseAt e x = hp.isLocalHomeomorph.localInverseAt e' x := by
  simp only [deckChange, h, ↓reduceDIte, fiberEquivGroup_eq_iff]
  exact eq_comm

/-- The deck transformation `deckChange e e' x` carries the local section through `e` to the
local section through `e'` over `x`. -/
theorem deckChange_smul_localInverseAt (h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source) :
    hp.deckChange e e' x • hp.isLocalHomeomorph.localInverseAt e x =
      hp.isLocalHomeomorph.localInverseAt e' x :=
  (hp.deckChange_eq_iff h).1 rfl

/-- A local section differs from itself by the identity. -/
@[simp]
theorem deckChange_self (e : E) (x : X) : hp.deckChange e e x = 1 := by
  by_cases h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source
  · exact (hp.deckChange_eq_iff ⟨h, h⟩).2 (one_smul _ _)
  · exact hp.deckChange_eq_one_of_notMem fun hx ↦ h hx.1

/-- The deck transformations between local sections form a cocycle. -/
theorem deckChange_mul_deckChange (h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source ∩
      (hp.isLocalHomeomorph.localInverseAt e'').source) :
    hp.deckChange e' e'' x * hp.deckChange e e' x = hp.deckChange e e'' x :=
  ((hp.deckChange_eq_iff ⟨h.1.1, h.2⟩).2 <| by
    rw [mul_smul, hp.deckChange_smul_localInverseAt h.1,
      hp.deckChange_smul_localInverseAt ⟨h.1.2, h.2⟩]).symm

/-- The local section through `y` passes through `g • y` after the deck transformation `g`. -/
@[simp]
theorem deckChange_self_smul (y : E) (g : G) : hp.deckChange y (g • y) (p y) = g := by
  have h := hp.isLocalHomeomorph.localInverseAt_apply_self (x := g • y)
  have hmem := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • y)
  rw [hp.map_smul] at h hmem
  refine (hp.deckChange_eq_iff
    ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y), hmem⟩).2 ?_
  rw [h, hp.isLocalHomeomorph.localInverseAt_apply_self]

/-- Over a point `x` of its domain, the local section through `e` and the local section through
its own value at `x` differ by the identity. -/
@[simp]
theorem deckChange_localInverseAt (h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source) :
    hp.deckChange e (hp.isLocalHomeomorph.localInverseAt e x) x = 1 := by
  set z := hp.isLocalHomeomorph.localInverseAt e x
  have hz : p z = x := hp.isLocalHomeomorph.apply_localInverseAt_of_mem h
  have hself := hp.isLocalHomeomorph.localInverseAt_apply_self (x := z)
  have hmem := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := z)
  rw [hz] at hself hmem
  exact (hp.deckChange_eq_iff ⟨h, hmem⟩).2 (by rw [one_smul, hself])

/-- The deck transformation between two local sections is locally constant on the intersection of
their domains. -/
theorem eventually_deckChange_eq (h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source) :
    ∀ᶠ x' in 𝓝 x, hp.deckChange e e' x' = hp.deckChange e e' x := by
  have := hp.toContinuousConstSMul
  set s := hp.isLocalHomeomorph.localInverseAt e
  set s' := hp.isLocalHomeomorph.localInverseAt e'
  set g := hp.deckChange e e' x
  have hcont : ContinuousAt (fun x' ↦ g • s x') x :=
    (continuous_const_smul g).continuousAt.comp (s.continuousAt h.1)
  have htarget : s'.target ∈ 𝓝 (g • s x) := by
    rw [hp.deckChange_smul_localInverseAt h]
    exact s'.open_target.mem_nhds (s'.map_source h.2)
  filter_upwards [s.open_source.mem_nhds h.1, s'.open_source.mem_nhds h.2, hcont htarget]
    with x' h₁ h₂ h₃
  -- Both `g • s x'` and `s' x'` lie over `x'` in the target of `s'`, where `p` is injective.
  refine (hp.deckChange_eq_iff ⟨h₁, h₂⟩).2
    (hp.isLocalHomeomorph.injOn_localInverseAt_target (x := e') h₃ (s'.map_source h₂) ?_)
  rw [hp.map_smul, hp.isLocalHomeomorph.apply_localInverseAt_of_mem h₁,
    hp.isLocalHomeomorph.apply_localInverseAt_of_mem h₂]

/-- Any function of the deck transformation between two local sections is continuous on the
intersection of their domains, where that deck transformation is locally constant. -/
theorem continuousOn_comp_deckChange {Y : Type*} [TopologicalSpace Y] (f : G → Y) (e e' : E) :
    ContinuousOn (fun x ↦ f (hp.deckChange e e' x))
      ((hp.isLocalHomeomorph.localInverseAt e).source ∩
        (hp.isLocalHomeomorph.localInverseAt e').source) :=
  fun _ hx ↦ (continuousAt_const.congr ((hp.eventually_deckChange_eq hx).mono
    fun _ h ↦ by rw [h])).continuousWithinAt

/-- Reversing the source and target lifts inverts the deck transformation. -/
theorem deckChange_symm (e e' : E) (x : X) :
    hp.deckChange e' e x = (hp.deckChange e e' x)⁻¹ := by
  by_cases h : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source ∩
      (hp.isLocalHomeomorph.localInverseAt e').source
  · have hm := hp.deckChange_mul_deckChange ⟨⟨h.1, h.2⟩, h.1⟩
    rw [hp.deckChange_self] at hm
    exact eq_inv_of_mul_eq_one_left hm
  · have h' : x ∉ (hp.isLocalHomeomorph.localInverseAt e').source ∩
        (hp.isLocalHomeomorph.localInverseAt e).source := fun hx ↦ h ⟨hx.2, hx.1⟩
    rw [hp.deckChange_eq_one_of_notMem h', hp.deckChange_eq_one_of_notMem h, inv_one]

/-- The local section through `g • y` passes through `y` after the deck transformation `g⁻¹`. -/
@[simp]
theorem deckChange_smul_self (y : E) (g : G) : hp.deckChange (g • y) y (p y) = g⁻¹ := by
  rw [hp.deckChange_symm, hp.deckChange_self_smul]

/-- A point `y` in the image of the local section through `e` defines the same local section as
`e` over `p y`. -/
theorem deckChange_eq_one_of_mem_target {y : E}
    (h : y ∈ (hp.isLocalHomeomorph.localInverseAt e).target) :
    hp.deckChange y e (p y) = 1 := by
  set s := hp.isLocalHomeomorph.localInverseAt e
  refine (hp.deckChange_eq_iff ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source,
    hp.isLocalHomeomorph.apply_mem_localInverseAt_source_of_mem_target h⟩).2 ?_
  rw [one_smul, IsLocalHomeomorph.localInverseAt_apply_self]
  simpa only [s, IsLocalHomeomorph.localInverseAt_symm] using (s.right_inv h).symm

/-- The deck change to the chosen lift carries a point to that lift. -/
theorem deckChange_surjInv_right_smul_self (y : E) :
    hp.deckChange y (Function.surjInv hp.surjective (p y)) (p y) • y =
      Function.surjInv hp.surjective (p y) := by
  have h := hp.deckChange_smul_localInverseAt
    ⟨hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y),
      hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p y)⟩
  rwa [IsLocalHomeomorph.localInverseAt_apply_self,
    hp.isLocalHomeomorph.localInverseAt_surjInv_apply_self hp.surjective] at h

/-- The deck change from the chosen lift carries that lift to the given point. -/
theorem deckChange_surjInv_left_smul_surjInv (y : E) :
    hp.deckChange (Function.surjInv hp.surjective (p y)) y (p y) •
        Function.surjInv hp.surjective (p y) = y := by
  have h := hp.deckChange_smul_localInverseAt
    ⟨hp.isLocalHomeomorph.mem_localInverseAt_surjInv_source hp.surjective (p y),
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)⟩
  rwa [IsLocalHomeomorph.localInverseAt_apply_self,
    hp.isLocalHomeomorph.localInverseAt_surjInv_apply_self hp.surjective] at h

/-- The deck change to a section equals the deck change to the point of that section over `x`. -/
theorem deckChange_localInverseAt_right
    (he' : x ∈ (hp.isLocalHomeomorph.localInverseAt e').source) :
    hp.deckChange e (hp.isLocalHomeomorph.localInverseAt e' x) x = hp.deckChange e e' x := by
  by_cases he : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source
  · have hz := hp.isLocalHomeomorph.mem_localInverseAt_localInverseAt_source he'
    rw [← hp.deckChange_mul_deckChange ⟨⟨he, he'⟩, hz⟩,
      hp.deckChange_localInverseAt he', one_mul]
  · rw [hp.deckChange_eq_one_of_notMem fun h ↦ he h.1,
      hp.deckChange_eq_one_of_notMem fun h ↦ he h.1]

/-- The deck change from a section equals the deck change from its value over `x`. -/
theorem deckChange_localInverseAt_left
    (he : x ∈ (hp.isLocalHomeomorph.localInverseAt e).source) :
    hp.deckChange (hp.isLocalHomeomorph.localInverseAt e x) e' x = hp.deckChange e e' x := by
  rw [hp.deckChange_symm, hp.deckChange_localInverseAt_right he, ← hp.deckChange_symm]

/-- The deck transformation from a fixed local section to a moving point is equivariant in that
point. -/
theorem deckChange_smul_right {y : E}
    (h : p y ∈ (hp.isLocalHomeomorph.localInverseAt e).source) (g : G) :
    hp.deckChange e (g • y) (p y) = g * hp.deckChange e y (p y) := by
  have h' : p y ∈ (hp.isLocalHomeomorph.localInverseAt (g • y)).source := by
    simpa only [hp.map_smul] using
      hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := g • y)
  rw [← hp.deckChange_mul_deckChange
    ⟨⟨h, hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)⟩, h'⟩,
    hp.deckChange_self_smul]

/-- The deck transformation from a fixed local section to a moving point is locally constant in
that point. -/
theorem eventually_deckChange_apply_eq {y : E}
    (h : p y ∈ (hp.isLocalHomeomorph.localInverseAt e).source) :
    ∀ᶠ y' in 𝓝 y, hp.deckChange e y' (p y') = hp.deckChange e y (p y) := by
  have hy := hp.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := y)
  -- Near `y`, the point `y'` is the value at `p y'` of the local inverse through `y`.
  filter_upwards [hp.isLocalHomeomorph.localInverseAt_comp_eventuallyEq (e := y) continuousAt_id
      hp.isLocalHomeomorph.self_mem_localInverseAt_target (Eventually.of_forall fun _ ↦ rfl),
    hp.continuous.continuousAt.eventually (hp.eventually_deckChange_eq ⟨h, hy⟩),
    hp.continuous.continuousAt.preimage_mem_nhds
      ((hp.isLocalHomeomorph.localInverseAt y).open_source.mem_nhds hy)] with y' h₁ h₂ h₃
  simp only [Function.comp_apply, id_eq] at h₁
  have h := hp.deckChange_localInverseAt_right (e := e) h₃
  rw [h₁] at h
  exact h.trans h₂

end DeckChange

/-- In a path-connected total space, every deck change is the inverse of the deck element
detected by some loop based at `x` with initial lift `τ`. -/
theorem exists_deckChange_eq_inv_unop_fundamentalGroupToMulOpposite [PathConnectedSpace E]
    (e e' : E) (x : X) (τ : p ⁻¹' {x}) :
    ∃ γ : FundamentalGroup X x,
      hp.deckChange e e' x = (hp.fundamentalGroupToMulOpposite τ γ).unop⁻¹ := by
  obtain ⟨γ, hγ⟩ := hp.fundamentalGroupToMulOpposite_surjective
    τ (MulOpposite.op (hp.deckChange e e' x)⁻¹)
  exact ⟨γ, by rw [hγ, MulOpposite.unop_op, inv_inv]⟩

end IsQuotientCoveringMap
