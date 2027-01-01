/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
module

public import Mathlib.Topology.Constructions
import Mathlib.Topology.ContinuousMap.Basic
import Mathlib.Topology.Maps.OpenQuotient

/-! # Gluing open embeddings on a union of ranges -/

open Function Set Topology

namespace Topology.IsOpenEmbedding

/-- If two open embeddings into the target identify exactly the same pairs as two open
embeddings into the domain, they define an open embedding on the union of the domain ranges.
The two equations prescribe its value on each piece. -/
public theorem exists_on_union_ranges {A B Q R : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace Q] [TopologicalSpace R] {i : A → Q} {j : B → Q} {f : A → R} {g : B → R}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hident : ∀ x y, f x = g y ↔ i x = j y) :
    ∃ G : (range i ∪ range j : Set Q) → R, IsOpenEmbedding G ∧
      (∀ x, G ⟨i x, Or.inl (mem_range_self x)⟩ = f x) ∧
      ∀ y, G ⟨j y, Or.inr (mem_range_self y)⟩ = g y := by
  let O : Set Q := range i ∪ range j
  let I : A → O := fun x ↦ ⟨i x, Or.inl (mem_range_self x)⟩
  let J : B → O := fun y ↦ ⟨j y, Or.inr (mem_range_self y)⟩
  have hO : IsOpen O := hi.isOpen_range.union hj.isOpen_range
  have hI : IsOpenEmbedding I := hO.isOpenEmbedding_subtypeVal.of_comp I hi
  have hJ : IsOpenEmbedding J := hO.isOpenEmbedding_subtypeVal.of_comp J hj
  let q : C(A ⊕ B, O) := ⟨Sum.elim I J, hI.continuous.sumElim hJ.continuous⟩
  have hq : IsOpenQuotientMap q := by
    refine ⟨?_, q.continuous, hI.isOpenMap.sumElim hJ.isOpenMap⟩
    intro z
    rcases z.property with ⟨x, hx⟩ | ⟨y, hy⟩
    · exact ⟨Sum.inl x, Subtype.ext hx⟩
    · exact ⟨Sum.inr y, Subtype.ext hy⟩
  let d : C(A ⊕ B, R) := ⟨Sum.elim f g, hf.continuous.sumElim hg.continuous⟩
  have hker : ∀ x y, d x = d y ↔ q x = q y := by
    intro x y
    cases x <;> cases y
    · exact ⟨fun h ↦ congrArg I (hf.injective h), fun h ↦ congrArg f (hI.injective h)⟩
    · exact ⟨fun h ↦ Subtype.ext ((hident _ _).mp h),
        fun h ↦ (hident _ _).mpr (congrArg Subtype.val h)⟩
    · exact ⟨fun h ↦ Subtype.ext ((hident _ _).mp h.symm).symm,
        fun h ↦ ((hident _ _).mpr (congrArg Subtype.val h.symm)).symm⟩
    · exact ⟨fun h ↦ congrArg J (hg.injective h), fun h ↦ congrArg g (hJ.injective h)⟩
  have hd : FactorsThrough d q := fun {_ _} h ↦ (hker _ _).mpr h
  let G := hq.isQuotientMap.lift d hd
  have hG : (G : O → R) ∘ q = d :=
    congrArg (fun m : C(A ⊕ B, R) ↦ (m : A ⊕ B → R)) (hq.isQuotientMap.lift_comp d hd)
  have hGo : IsOpenMap G := by
    rw [hq.isOpenMap_iff, hG]
    exact hf.isOpenMap.sumElim hg.isOpenMap
  refine ⟨G, IsOpenEmbedding.of_continuous_injective_isOpenMap G.continuous ?_ hGo,
    fun x ↦ congrFun hG (Sum.inl x), fun y ↦ congrFun hG (Sum.inr y)⟩
  rintro z w hzw
  obtain ⟨x, rfl⟩ := hq.surjective z
  obtain ⟨y, rfl⟩ := hq.surjective w
  exact (hker x y).mp ((congrFun hG x).symm.trans (hzw.trans (congrFun hG y)))

/-- A total map gluing two compatible open embeddings is itself an open embedding on the union
of the two domain ranges. Outside the union, it can be given any fallback values. -/
public theorem exists_extension_on_union_ranges {A B Q M : Type*} [TopologicalSpace A]
    [TopologicalSpace B] [TopologicalSpace Q] [TopologicalSpace M]
    {i : A → Q} {j : B → Q} {f : A → M} {g : B → M}
    (hi : IsOpenEmbedding i) (hj : IsOpenEmbedding j)
    (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    (hfg : ∀ x y, f x = g y ↔ i x = j y) (fallback : Q → M) :
    ∃ G : Q → M, IsOpenEmbedding (fun z : (range i ∪ range j : Set Q) ↦ G z) ∧
      G ∘ i = f ∧ G ∘ j = g := by
  let D : Set Q := range i ∪ range j
  obtain ⟨R, hR, hRi, hRj⟩ := exists_on_union_ranges hi hj hf hg hfg
  let G : Q → M := Function.extend Subtype.val R fallback
  have hG (z : D) : G z = R z := Subtype.val_injective.extend_apply R fallback z
  refine ⟨G, ?_, funext fun x ↦ ?_, funext fun y ↦ ?_⟩
  · -- Restrict to the union subtype where the total extension agrees with the glued embedding.
    change IsOpenEmbedding (fun z : D ↦ G z)
    rw [show (fun z : D ↦ G z) = R from funext hG]
    exact hR
  · exact (hG ⟨i x, Or.inl (mem_range_self x)⟩).trans (hRi x)
  · exact (hG ⟨j y, Or.inr (mem_range_self y)⟩).trans (hRj y)

end Topology.IsOpenEmbedding
