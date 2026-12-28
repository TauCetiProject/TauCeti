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
* `TauCeti.PrincipalBundle.SectionAtlas.extendSection`: these sections, extended to the whole base.
* `TauCeti.PrincipalBundle.SectionAtlas.trivAt`: the trivialization of the section chosen at a
  point.
* `TauCeti.PrincipalBundle.SectionAtlas.fiberBundle`: the fibre bundle structure on `P` whose atlas
  consists of these trivializations.

## Main results

* `TauCeti.PrincipalBundle.SectionAtlas.principalBundle`: with this atlas `P` is a principal bundle.
* `TauCeti.PrincipalBundle.SectionAtlas.trivializationAt_fiberBundle`,
  `TauCeti.PrincipalBundle.SectionAtlas.memTrivializationAtlas_fiberBundle_iff`: the preferred
  trivializations and the atlas of this bundle.
* `TauCeti.PrincipalBundle.SectionAtlas.coordChange_trivAt`: the transition functions are the
  quotients of the sections.

## References

* S. Kobayashi, K. Nomizu, *Foundations of Differential Geometry*, Vol. I, Interscience, 1963,
  Chapter I, §5 (principal bundles, their local sections and transition functions).
-/

public section

noncomputable section

open Bundle MulOpposite Set

namespace TauCeti.PrincipalBundle

variable {B : Type*} [TopologicalSpace B] (G : Type*) (P : B → Type*)
  [TopologicalSpace (TotalSpace G P)]

/-- A continuous local section of the bundle `P` near each point of its base. -/
structure SectionAtlas where
  /-- The open set over which the section chosen at a point is defined. -/
  baseSet : B → Set B
  isOpen_baseSet : ∀ x, IsOpen (baseSet x)
  mem_baseSet : ∀ x, x ∈ baseSet x
  /-- The section chosen at a point, over its base set. -/
  sectionAt : ∀ x, ∀ b ∈ baseSet x, P b
  continuous_sectionAt : ∀ x,
    Continuous fun b : baseSet x ↦ TotalSpace.mk' G (b : B) (sectionAt x b b.property)

namespace SectionAtlas

variable {G P}

/-- Two families of local sections agree when their base sets and the sections over them do. -/
@[ext (iff := false)]
theorem ext {A A' : SectionAtlas G P} (h : ∀ x, A.baseSet x = A'.baseSet x)
    (h' : ∀ x b (hb : b ∈ A.baseSet x) (hb' : b ∈ A'.baseSet x),
      A.sectionAt x b hb = A'.sectionAt x b hb') : A = A' := by
  obtain ⟨U, _, _, σ, _⟩ := A
  obtain ⟨U', _, _, σ', _⟩ := A'
  obtain rfl : U = U' := funext h
  obtain rfl : σ = σ' := funext fun x ↦ funext fun b ↦ funext fun hb ↦ h' x b hb hb
  rfl

section Extend

variable (A : SectionAtlas G P)

open scoped Classical in
/-- The section chosen at `x`, extended to the whole base by the values at `b` of the sections
chosen at the points `b` outside `A.baseSet x`. -/
def extendSection (x b : B) : P b :=
  if h : b ∈ A.baseSet x then A.sectionAt x b h else A.sectionAt b b (A.mem_baseSet b)

/-- Over its base set, the extended section is the section chosen at `x`. -/
@[simp]
theorem extendSection_of_mem {x b : B} (h : b ∈ A.baseSet x) :
    A.extendSection x b = A.sectionAt x b h :=
  dite_eq_left h

/-- Outside its base set, the extended section takes at `b` the value of the section chosen at `b`
itself. -/
@[simp]
theorem extendSection_of_notMem {x b : B} (h : b ∉ A.baseSet x) :
    A.extendSection x b = A.sectionAt b b (A.mem_baseSet b) :=
  dite_eq_right h

theorem continuousOn_extendSection (x : B) :
    ContinuousOn (fun b ↦ TotalSpace.mk' G b (A.extendSection x b)) (A.baseSet x) :=
  continuousOn_iff_continuous_domRestrict.2 <| (A.continuous_sectionAt x).congr fun b ↦ by
    rw [domRestrict_apply, A.extendSection_of_mem b.property]

end Extend

variable [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [∀ b, TopologicalSpace (P b)]
  [FiberBundle G P] [∀ b, MulAction Gᵐᵒᵖ (P b)] [PrincipalBundle G P] (A : SectionAtlas G P)

/-- The equivariant trivialization of `P` determined by the section chosen at `x`. -/
def trivAt (x : B) : Trivialization G (π G P) :=
  trivializationOfSection (A.extendSection x) (A.isOpen_baseSet x) (A.continuousOn_extendSection x)

/-- The trivialization determined by the section chosen at `x` is equivariant. -/
instance isEquivariant_trivAt (x : B) : (A.trivAt x).IsEquivariant :=
  isEquivariant_trivializationOfSection _ _ _

@[simp]
theorem baseSet_trivAt (x : B) : (A.trivAt x).baseSet = A.baseSet x :=
  baseSet_trivializationOfSection _ _ _

/-- In the trivialization determined by the section chosen at `x`, the fibre coordinate of a point
over its base set is the quotient of the point by the section. -/
@[simp]
theorem trivAt_apply {x : B} {p : TotalSpace G P} (hp : p.proj ∈ A.baseSet x) :
    A.trivAt x p = (p.proj, division G (A.sectionAt x p.proj hp) p.snd) := by
  rw [trivAt, trivializationOfSection_apply, A.extendSection_of_mem hp]

/-- The inverse of the trivialization determined by the section chosen at `x` acts on the
section. -/
@[simp]
theorem trivAt_symm_apply {x b : B} (hb : b ∈ A.baseSet x) (g : G) :
    (A.trivAt x).toOpenPartialHomeomorph.symm (b, g) = ⟨b, op g • A.sectionAt x b hb⟩ := by
  rw [trivAt, trivializationOfSection_symm_apply, A.extendSection_of_mem hb]

/-- The transition function between the trivializations determined by two sections of `A` is the
quotient of the sections: at `b` it is the element of `G` carrying the section at `x'` to the
section at `x`. -/
theorem coordChange_trivAt {x x' b : B} (hb : b ∈ A.baseSet x) (hb' : b ∈ A.baseSet x') :
    (A.trivAt x).coordChange (A.trivAt x') b 1 =
      division G (A.sectionAt x' b hb') (A.sectionAt x b hb) := by
  rw [Trivialization.coordChange, A.trivAt_symm_apply hb, op_one, one_smul, A.trivAt_apply hb']

/-- The fibre bundle structure on `P` whose atlas consists of the trivializations determined by the
sections of `A`. The topologies of the fibres and of the total space are the given ones. -/
@[expose, instance_reducible]
def fiberBundle : FiberBundle G P where
  totalSpaceMk_isInducing' := FiberBundle.totalSpaceMk_isInducing G P
  trivializationAtlas' := range A.trivAt
  trivializationAt' := A.trivAt
  mem_baseSet_trivializationAt' x := (A.baseSet_trivAt x).ge (A.mem_baseSet x)
  trivialization_mem_atlas' := mem_range_self

/-- The preferred trivialization at `x` of the bundle `A.fiberBundle` is that of the section chosen
at `x`. -/
theorem trivializationAt_fiberBundle (x : B) :
    (letI := A.fiberBundle; trivializationAt G P x) = A.trivAt x :=
  rfl

/-- The trivializations in the atlas of `A.fiberBundle` are those of the sections of `A`. -/
theorem memTrivializationAtlas_fiberBundle_iff {e : Trivialization G (π G P)} :
    (letI := A.fiberBundle; MemTrivializationAtlas e) ↔ ∃ x, A.trivAt x = e :=
  ⟨fun h ↦ h.out, fun h ↦ letI := A.fiberBundle; ⟨h⟩⟩

/-- With the atlas determined by the sections of `A`, `P` is a principal bundle. -/
theorem principalBundle :
    letI := A.fiberBundle
    PrincipalBundle G P := by
  -- Equivariance is a statement about the given bundle, so it is proved before the new
  -- `FiberBundle` instance shadows the given one.
  have key := A.isEquivariant_trivAt
  have hA (e : Trivialization G (π G P)) := A.memTrivializationAtlas_fiberBundle_iff (e := e)
  let := A.fiberBundle
  refine ⟨fun e he ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (hA e).1 he
  exact key x

end SectionAtlas

end TauCeti.PrincipalBundle
