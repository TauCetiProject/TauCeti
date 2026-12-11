/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import TauCeti.RingTheory.Huber.PowerBounded
import TauCeti.RingTheory.Henselian.CommonIdeal
import TauCeti.RingTheory.Henselian.Ideal

/-!
# Henselian nonarchimedean rings

A nonarchimedean commutative topological ring `A`, for instance a Huber ring, is *henselian* if
its power-bounded subring `A°` is henselian along the ideal `A°°` of topologically nilpotent
elements. This is Huber's notion of a henselian `f`-adic ring. Completeness is not assumed, and
the topology enters only through `A°` and `A°°`.

Whether a single henselian datum `(B, I)`, with `B ⊆ A°` an open subring and `I` an open ideal of
`B` made of topologically nilpotent elements, is a henselian pair does not depend on the datum
(`TauCeti.Huber.henselianRing_iff_isHenselian`), so the class could be defined through any of
them. Complete Hausdorff Huber rings are henselian
(`TauCeti.Huber.isHenselian_of_completeSpace`), and for a henselian Huber ring the elements of
`1 + A°°` are units and the unit group is open (`TauCeti.Huber.isOpen_setOf_isUnit`), which gives
Wedhorn's unit criterion on the adic spectrum without completeness.

This file contains the class and the two permanence properties that need nothing about henselian
data: a discrete ring is henselian, since its topologically nilpotent elements are nilpotent, and
henselianity transports along isomorphisms of topological rings.

## Main definitions

* `TauCeti.Huber.IsHenselian`: `(A°, A°°)` is a henselian pair.

## Main results

* `TauCeti.Huber.isHenselian_of_discreteTopology`: a discrete ring is henselian.
* `TauCeti.Huber.IsHenselian.of_ringEquiv`: henselianity transports along an isomorphism of
  topological rings.

## References

* R. Huber, *Étale cohomology of rigid analytic varieties and adic spaces*, §3.1, opening, p. 163.
* B. Bhatt, *Lecture notes for a class on perfectoid spaces*, Definition 7.2.2(2).
* K. Kedlaya, R. Liu, *Relative p-adic Hodge theory: Foundations*, §2.2, before Lemma 2.2.3.
* [Stacks Project, Lemma 15.11.4](https://stacks.math.columbia.edu/tag/0ALI), nil ideals.
-/

public section

namespace TauCeti.Huber

section Class

variable (A : Type*) [CommRing A] [TopologicalSpace A] [NonarchimedeanAddGroup A] [ContinuousMul A]

/-- A nonarchimedean ring `A` is *henselian* if the power-bounded subring `A°` is henselian along
the ideal `A°°` of topologically nilpotent elements. Completeness is not assumed. -/
class IsHenselian : Prop where
  /-- The pair `(A°, A°°)` is henselian. -/
  henselianRing : HenselianRing (powerBoundedSubring A) (topologicallyNilpotentIdeal A)

attribute [instance] IsHenselian.henselianRing

/-- A nonarchimedean ring is henselian exactly when `(A°, A°°)` is a henselian pair. -/
theorem isHenselian_iff :
    IsHenselian A ↔ HenselianRing (powerBoundedSubring A) (topologicallyNilpotentIdeal A) :=
  ⟨fun h ↦ h.henselianRing, fun h ↦ ⟨h⟩⟩

/-- **Discrete rings are henselian.** In a discrete ring a topologically nilpotent element is
nilpotent, so `A°°` is a nil ideal, and nil ideals are henselian. -/
instance isHenselian_of_discreteTopology [DiscreteTopology A] : IsHenselian A :=
  ⟨Ideal.henselianRing_of_le_nilradical fun x hx ↦ by
    obtain ⟨n, hn⟩ := (mem_topologicallyNilpotentIdeal.mp hx).exists_pow_mem_of_mem_nhds
      (isOpen_discrete ({0} : Set A) |>.mem_nhds rfl)
    exact ⟨n, Subtype.ext (by simpa using hn)⟩⟩

end Class

section Transport

variable {A B : Type*} [CommRing A] [CommRing B] [TopologicalSpace A] [TopologicalSpace B]
  [NonarchimedeanAddGroup A] [NonarchimedeanAddGroup B] [ContinuousMul A] [ContinuousMul B]

/-- **Henselianity transports along an isomorphism of topological rings**: such an isomorphism
restricts to an isomorphism `A° ≃+* B°` carrying `A°°` onto `B°°`. -/
theorem IsHenselian.of_ringEquiv [IsHenselian A] (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : IsHenselian B := by
  set e₀ := powerBoundedSubringEquiv e he he'
  refine ⟨(e₀ : powerBoundedSubring A →+* powerBoundedSubring B).henselianRing_of_surjOn
    (I := topologicallyNilpotentIdeal A) fun y hy ↦ ⟨e₀.symm y, ?_, e₀.apply_symm_apply y⟩⟩
  rw [SetLike.mem_coe, ← mem_topologicallyNilpotentIdeal_powerBoundedSubringEquiv_iff e he he',
    RingEquiv.apply_symm_apply]
  exact hy

/-- Isomorphic topological rings are henselian together. -/
theorem isHenselian_iff_of_ringEquiv (e : A ≃+* B) (he : Continuous e)
    (he' : Continuous e.symm) : IsHenselian A ↔ IsHenselian B :=
  ⟨fun _ ↦ .of_ringEquiv e he he', fun _ ↦ .of_ringEquiv e.symm he' (by simpa using he)⟩

end Transport

end TauCeti.Huber
