/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Group.Subgroup

/-!
# Real-indexed filtrations of topological groups

A group filtration is a decreasing family of closed normal subgroups indexed by the real
numbers. This is the structure carried by the upper ramification groups of an absolute Galois
group and their images in its solvable quotients.

The left limit is the intersection of the earlier steps. The right limit is the closure of the
union of the later steps, which is a subgroup because the later steps form a directed family.
An index is a jump when at least one of these limits differs from the step at that index.

## References

* S.-H. Hyeon, *The m-step solvable anabelian geometry of mixed-characteristic local fields*,
  J. London Math. Soc. (2) **112** (2025), e70402, §2.
-/

public section

namespace TauCeti

/-- A decreasing real-indexed family of closed normal subgroups. -/
structure GroupFiltration (G : Type*) [Group G] [TopologicalSpace G] where
  /-- The subgroup at a given index. -/
  toFun : ℝ → Subgroup G
  /-- Later steps are contained in earlier steps. -/
  antitone' : Antitone toFun
  /-- Each step is closed in the ambient topology. -/
  isClosed' (u : ℝ) : IsClosed (toFun u : Set G)
  /-- Each step is normal in the ambient group. -/
  normal' (u : ℝ) : (toFun u).Normal

namespace GroupFiltration

variable {G : Type*} [Group G] [TopologicalSpace G]

instance : FunLike (GroupFiltration G) ℝ (Subgroup G) where
  coe := GroupFiltration.toFun
  coe_injective := by
    rintro ⟨_, _, _, _⟩ ⟨_, _, _, _⟩ h
    cases h
    rfl

/-- Evaluating a filtration built from a family recovers that family. -/
@[simp]
theorem coe_mk (steps : ℝ → Subgroup G) (hanti hclosed hnormal) :
    ⇑(GroupFiltration.mk steps hanti hclosed hnormal) = steps :=
  (rfl)

/-- Filtrations with equal steps are equal. -/
@[ext]
theorem ext {F F' : GroupFiltration G} (h : ∀ u, F u = F' u) : F = F' :=
  DFunLike.ext _ _ h

/-- The subgroup family underlying a filtration agrees with its function coercion. -/
@[simp]
theorem toFun_eq_coe (F : GroupFiltration G) : F.toFun = ⇑F :=
  (rfl)

/-- Later steps of a filtration are contained in earlier steps. -/
theorem antitone (F : GroupFiltration G) : Antitone F :=
  F.antitone'

/-- Each step of a filtration is closed. -/
theorem isClosed (F : GroupFiltration G) (u : ℝ) : IsClosed (F u : Set G) :=
  F.isClosed' u

instance (F : GroupFiltration G) (u : ℝ) : (F u).Normal :=
  F.normal' u

variable (F : GroupFiltration G)

/-- The left limit of a filtration at `u` is the intersection of its steps at indices below
`u`. -/
def lowerLimit (u : ℝ) : Subgroup G :=
  ⨅ v : Set.Iio u, F v

/-- Membership in the left limit means membership in every earlier step. -/
@[simp]
theorem mem_lowerLimit {u : ℝ} {x : G} : x ∈ F.lowerLimit u ↔ ∀ v < u, x ∈ F v := by
  simp [lowerLimit, Subtype.forall]

/-- The left limit is closed. -/
theorem isClosed_lowerLimit (u : ℝ) : IsClosed (F.lowerLimit u : Set G) := by
  rw [lowerLimit, Subgroup.coe_iInf]
  exact isClosed_iInter fun v ↦ F.isClosed v

instance (u : ℝ) : (F.lowerLimit u).Normal := by
  rw [lowerLimit]
  exact Subgroup.normal_iInf_normal fun v ↦ inferInstance

/-- The step at `u` is contained in its left limit. -/
theorem le_lowerLimit (u : ℝ) : F u ≤ F.lowerLimit u :=
  fun _ hx ↦ (F.mem_lowerLimit).mpr fun _ hv ↦ F.antitone hv.le hx

variable {F}

/-- If `G(u)·H` is the whole group, so is every earlier `G(v)·H`. -/
theorem sup_eq_top_of_le {H : Subgroup G} {u v : ℝ} (h : F u ⊔ H = ⊤) (hvu : v ≤ u) :
    F v ⊔ H = ⊤ :=
  top_unique (h ▸ sup_le_sup_right (F.antitone hvu) H)

/-- A depth at which `G(b)·H` is proper bounds the depths at which `G(u)·H` is the whole group. -/
theorem bddAbove_setOf_sup_eq_top {H : Subgroup G} {b : ℝ} (hb : F b ⊔ H ≠ ⊤) :
    BddAbove {u | F u ⊔ H = ⊤} :=
  ⟨b, fun _ hu ↦ le_of_not_gt fun hbu ↦ hb (sup_eq_top_of_le hu hbu.le)⟩

variable (F)

section TopologicalGroup

variable [IsTopologicalGroup G]

/-- The right limit of a filtration at `u` is the closure of the union of its steps at indices
above `u`. -/
def upperLimit (u : ℝ) : Subgroup G :=
  (⨆ v : Set.Ioi u, F v).topologicalClosure

/-- The carrier of the right limit is the closure of the union of the later steps. -/
theorem coe_upperLimit (u : ℝ) : (F.upperLimit u : Set G) = closure (⋃ v > u, (F v : Set G)) := by
  have : Nonempty (Set.Ioi u) := by
    obtain ⟨v, hv⟩ := exists_gt u
    exact ⟨⟨v, hv⟩⟩
  have h : Antitone (fun v : Set.Ioi u ↦ F v) := fun _ _ hle ↦ F.antitone hle
  rw [upperLimit, Subgroup.topologicalClosure_coe, Subgroup.coe_iSup_of_directed h.directed_le,
    Set.iUnion_subtype]
  simp only [Set.mem_Ioi]

/-- The right limit is closed. -/
theorem isClosed_upperLimit (u : ℝ) : IsClosed (F.upperLimit u : Set G) :=
  Subgroup.isClosed_topologicalClosure _

instance (u : ℝ) : (F.upperLimit u).Normal :=
  Subgroup.is_normal_topologicalClosure _

/-- Every later step is contained in the right limit at `u`. -/
theorem le_upperLimit {u v : ℝ} (h : u < v) : F v ≤ F.upperLimit u :=
  (le_iSup (fun w : Set.Ioi u ↦ F w) ⟨v, h⟩).trans (Subgroup.le_topologicalClosure _)

/-- The right limit at `u` is contained in the step at `u`. -/
theorem upperLimit_le (u : ℝ) : F.upperLimit u ≤ F u :=
  Subgroup.topologicalClosure_minimal _ (iSup_le fun v ↦ F.antitone v.property.le) (F.isClosed u)

/-- A jump is an index at which the step differs from the left or the right limit. -/
def IsJump (u : ℝ) : Prop :=
  F.upperLimit u ≠ F u ∨ F.lowerLimit u ≠ F u

/-- A jump occurs exactly when at least one of the limit inclusions is strict. -/
theorem isJump_iff {u : ℝ} : F.IsJump u ↔ F.upperLimit u < F u ∨ F u < F.lowerLimit u := by
  rw [IsJump, lt_iff_le_and_ne, lt_iff_le_and_ne, and_iff_right (F.upperLimit_le u),
    and_iff_right (F.le_lowerLimit u), ne_comm (a := F u)]

end TopologicalGroup

end GroupFiltration

end TauCeti
