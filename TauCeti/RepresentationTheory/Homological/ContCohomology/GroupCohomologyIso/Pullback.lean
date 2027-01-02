/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.LowDegree
public import Mathlib.RepresentationTheory.Homological.GroupCohomology.LowDegree

/-!
# Pulling continuous cohomology back to an abstract group

A homomorphism from an abstract group into a topological monoid and an equivariant
additive coefficient map suffice. In particular, the source can be the free abelian
group mapping to a commuting family in a profinite group. Degree two only uses the
forward implication from continuous to abstract coboundaries.
-/

public noncomputable section

universe u v w

namespace TauCeti.ContCohomology

open _root_.groupCohomology

variable {G : Type u} [Monoid G] [TopologicalSpace G]
  {M : Type v} [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
  [DistribMulAction G M] {k H : Type w} [CommRing k] [Group H] {B : Rep k H}
  (f : H →* G) (p : M →+ B) (hp : ∀ h m, p (f h • m) = B.ρ h (p m))

/-- Pull a continuous crossed homomorphism back to an abstract crossed homomorphism. -/
def pullbackZ1 : Z1 G M →+ cocycles₁ B where
  toFun z := ⟨fun g ↦ p (z.val (f g)), by
    refine (mem_cocycles₁_iff _).2 fun g h ↦ ?_
    rw [map_mul, (mem_Z1_iff.mp z.property).2, map_add, hp]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero p)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add p _ _)

/-- Pull back a continuous two-cocycle along an abstract group homomorphism. -/
def pullbackZ2 : Z2 G M →+ cocycles₂ B where
  toFun z := ⟨fun q ↦ p (z.val (f q.1, f q.2)), by
    refine (mem_cocycles₂_iff _).2 fun g h j ↦ ?_
    simp only [map_mul, ← map_add, (mem_Z2_iff.mp z.property).2 (f g) (f h) (f j)]
    rw [map_add, hp]⟩
  map_zero' := Subtype.ext (funext fun _ ↦ map_zero p)
  map_add' _ _ := Subtype.ext (funext fun _ ↦ map_add p _ _)

@[simp]
theorem pullbackZ1_apply (z : Z1 G M) (h : H) :
    pullbackZ1 f p hp z h = p (z.val (f h)) := (rfl)

@[simp]
theorem pullbackZ2_apply (z : Z2 G M) (q : H × H) :
    pullbackZ2 f p hp z q = p (z.val (f q.1, f q.2)) := (rfl)

variable [ContinuousSMul G M]

/-- Pullback from continuous to ordinary group cohomology in degree one. -/
def pullbackH1 : H1 G M →+ groupCohomology B 1 :=
  QuotientAddGroup.lift _ ((H1π B).hom.toAddMonoidHom.comp (pullbackZ1 f p hp)) (by
    intro z hz
    apply (H1π_eq_zero_iff (pullbackZ1 f p hp z)).2
    obtain ⟨m, hm⟩ := mem_B1_iff.mp (AddSubgroup.mem_addSubgroupOf.mp hz)
    refine ⟨p m, funext fun h ↦ ?_⟩
    rw [d₀₁_hom_apply]
    change B.ρ h (p m) - p m = p (z.val (f h))
    rw [← hm, map_sub, hp])

@[simp]
theorem pullbackH1_mk (z : Z1 G M) :
    pullbackH1 f p hp (z : H1 G M) = H1π B (pullbackZ1 f p hp z) := (rfl)

variable [ContinuousMul G]

/-- Pullback from continuous to ordinary group cohomology in degree two. -/
def pullbackH2 : H2 G M →+ groupCohomology B 2 :=
  QuotientAddGroup.lift _ ((H2π B).hom.toAddMonoidHom.comp (pullbackZ2 f p hp)) (by
    intro z hz
    apply (H2π_eq_zero_iff (pullbackZ2 f p hp z)).2
    obtain ⟨c, -, hc⟩ := mem_B2_iff'.mp (AddSubgroup.mem_addSubgroupOf.mp hz)
    refine ⟨fun h ↦ p (c (f h)), funext fun ⟨g, h⟩ ↦ ?_⟩
    rw [d₁₂_hom_apply]
    change B.ρ g (p (c (f h))) - p (c (f (g * h))) + p (c (f g)) =
      p (z.val (f g, f h))
    rw [← hc, map_mul, map_add, map_sub, hp])

@[simp]
theorem pullbackH2_mk (z : Z2 G M) :
    pullbackH2 f p hp (z : H2 G M) = H2π B (pullbackZ2 f p hp z) := (rfl)

end TauCeti.ContCohomology
