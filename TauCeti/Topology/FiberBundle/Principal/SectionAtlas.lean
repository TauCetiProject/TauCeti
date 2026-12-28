/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Principal.Basic

/-!
# Atlases of principal bundles given by local sections

A continuous local section of a principal `G`-bundle `P → B` over an open set determines an
equivariant trivialization there (`TauCeti.PrincipalBundle.trivializationOfSection`). So a family of
continuous local sections `σ x`, one near each point `x` of `B`
(`TauCeti.PrincipalBundle.SectionAtlas`), makes `P` a principal bundle with the trivializations of
the `σ x` as its atlas (`TauCeti.PrincipalBundle.SectionAtlas.fiberBundle`,
`TauCeti.PrincipalBundle.SectionAtlas.principalBundle`). The fibres, the topologies and the right
action are those of `P`; only the atlas changes. The transition functions of the new atlas are the
quotients of the sections (`TauCeti.PrincipalBundle.SectionAtlas.coordChange_trivAt`), so the new
atlas is as regular as the sections are, whereas nothing is known of an atlas that was merely
chosen.

## Main definitions

* `TauCeti.PrincipalBundle.SectionAtlas G P`: a continuous local section of `P` near each point.
* `TauCeti.PrincipalBundle.SectionAtlas.trivAt`: the trivialization of the section chosen at a
  point.
* `TauCeti.PrincipalBundle.SectionAtlas.fiberBundle`: the fibre bundle structure on `P` whose atlas
  consists of these trivializations.

## Main results

* `TauCeti.PrincipalBundle.SectionAtlas.principalBundle`: with this atlas `P` is a principal bundle.
* `TauCeti.PrincipalBundle.SectionAtlas.coordChange_trivAt`: the transition functions are the
  quotients of the sections.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (principal bundles, their local sections and transition functions).
-/

public section

noncomputable section

open Bundle Set

namespace TauCeti.PrincipalBundle

variable {B : Type*} [TopologicalSpace B] (G : Type*) (P : B → Type*)
  [TopologicalSpace (TotalSpace G P)]

/-- A continuous local section of the bundle `P` near each point of its base. -/
structure SectionAtlas where
  /-- The open set over which the section chosen at a point is continuous. -/
  baseSet : B → Set B
  isOpen_baseSet : ∀ x, IsOpen (baseSet x)
  mem_baseSet : ∀ x, x ∈ baseSet x
  /-- The section chosen at a point. Its values outside `baseSet` are irrelevant. -/
  sectionAt : B → ∀ b, P b
  continuousOn_sectionAt : ∀ x,
    ContinuousOn (fun b ↦ TotalSpace.mk' G b (sectionAt x b)) (baseSet x)

namespace SectionAtlas

variable {G P} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (A : SectionAtlas G P)

/-- The equivariant trivialization of `P` determined by the section chosen at `x`. -/
def trivAt (x : B) : Trivialization G (π G P) :=
  trivializationOfSection (A.sectionAt x) (A.isOpen_baseSet x) (A.continuousOn_sectionAt x)

@[simp]
theorem baseSet_trivAt (x : B) : (A.trivAt x).baseSet = A.baseSet x :=
  baseSet_trivializationOfSection _ _ _

/-- In the trivialization determined by the section chosen at `x`, the fibre coordinate of a point
is its quotient by the section. -/
@[simp]
theorem trivAt_apply (x : B) (p : TotalSpace G P) :
    A.trivAt x p = (p.proj, division G (A.sectionAt x p.proj) p.snd) :=
  trivializationOfSection_apply _ _ _ p

/-- The fibre bundle structure on `P` whose atlas consists of the trivializations determined by the
sections of `A`. The topologies of the fibres and of the total space are the given ones. -/
@[expose, instance_reducible]
def fiberBundle : FiberBundle G P where
  totalSpaceMk_isInducing' := FiberBundle.totalSpaceMk_isInducing G P
  trivializationAtlas' := range A.trivAt
  trivializationAt' := A.trivAt
  mem_baseSet_trivializationAt' x := (A.baseSet_trivAt x).ge (A.mem_baseSet x)
  trivialization_mem_atlas' := mem_range_self

/-- With the atlas determined by the sections of `A`, `P` is a principal bundle. -/
theorem principalBundle :
    letI := A.fiberBundle
    PrincipalBundle G P := by
  -- Equivariance is a statement about the given bundle, so it is proved before the new
  -- `FiberBundle` instance shadows the given one.
  have key (x : B) : (A.trivAt x).IsEquivariant := isEquivariant_trivializationOfSection _ _ _
  let := A.fiberBundle
  refine ⟨fun e he ↦ ?_⟩
  obtain ⟨x, rfl⟩ := he.out
  exact key x

/-- The transition function between the trivializations determined by two sections of `A` is the
quotient of the sections: at `b` it is the element of `G` carrying the section at `x'` to the
section at `x`. -/
@[simp]
theorem coordChange_trivAt (x x' b : B) :
    (A.trivAt x).coordChange (A.trivAt x') b 1 =
      division G (A.sectionAt x' b) (A.sectionAt x b) := by
  simp [Trivialization.coordChange, trivAt]

end SectionAtlas

end TauCeti.PrincipalBundle
