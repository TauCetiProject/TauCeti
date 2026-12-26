/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.GroupAction.Cocompact
public import TauCeti.Topology.Algebra.GroupAction.Parabolic

/-!
# Bounded parabolic points

Following Blayac and Viaggi, *Divisible convex sets with properly embedded cones*,
Definition 6.7, boundedness requires compactness of the orbit space of the punctured space
under the point stabilizer. Translation carries this quotient onto the corresponding quotient
at the translated point, even without local compactness.
-/

public section

namespace TauCeti

open _root_.MulAction

variable {G Y : Type*} [Group G] [MulAction G Y] [TopologicalSpace Y]

/-- A parabolic point is bounded if its stabilizer acts on its complement with compact quotient. -/
def IsBoundedParabolicPoint (G : Type*) [Group G] [MulAction G Y] (p : Y) : Prop :=
  IsParabolicPoint G p ∧
    CompactSpace (orbitRel.Quotient (stabilizer G p) (SubMulAction.ofStabilizer G p))

/-- A compact set meeting every stabilizer orbit in the complement suffices for boundedness. -/
theorem IsParabolicPoint.isBoundedParabolicPoint {p : Y} (hp : IsParabolicPoint G p)
    (h : IsCocompactAction (stabilizer G p) (SubMulAction.ofStabilizer G p)) :
    IsBoundedParabolicPoint G p :=
  ⟨hp, h.compactSpace_orbitRelQuotient⟩

/-- Translation in an action by homeomorphisms preserves bounded parabolic points. -/
theorem IsBoundedParabolicPoint.smul [ContinuousConstSMul G Y] {p : Y}
    (hp : IsBoundedParabolicPoint G p) (g : G) : IsBoundedParabolicPoint G (g • p) := by
  refine ⟨(isParabolicPoint_smul_iff g p).mpr hp.1, ?_⟩
  have := hp.2
  let f := SubMulAction.ofStabilizer.conjMap (g := g) (a := p) rfl
  have hf : Continuous f := continuous_induced_rng.2 <|
    (continuous_const_smul g |>.comp continuous_subtypeVal).congr fun x ↦
      (SubMulAction.ofStabilizer.conjMap_apply (g := g) (a := p) rfl x).symm
  refine Function.Surjective.compactSpace (f.continuous_orbitRelQuotientMap hf) ?_
  intro q
  obtain ⟨y, rfl⟩ := Quotient.exists_rep q
  have hs : Function.Surjective f :=
    (SubMulAction.ofStabilizer.conjMap_bijective (g := g) (a := p) rfl).surjective
  obtain ⟨x, rfl⟩ := hs y
  exact ⟨Quotient.mk _ x, f.orbitRelQuotientMap_mk x⟩

/-- Bounded parabolic points form an invariant set for an action by homeomorphisms. -/
@[simp]
theorem isBoundedParabolicPoint_smul_iff [ContinuousConstSMul G Y] (g : G) (p : Y) :
    IsBoundedParabolicPoint G (g • p) ↔ IsBoundedParabolicPoint G p :=
  ⟨fun h ↦ inv_smul_smul g p ▸ h.smul g⁻¹, fun h ↦ h.smul g⟩

end TauCeti
