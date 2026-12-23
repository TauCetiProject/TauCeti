/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj
public import TauCeti.Topology.Algebra.Group.Conjugacy

import TauCeti.Topology.Algebra.GroupAction.Quotient

/-!
# The quotient topology on conjugacy classes

The quotient topology makes continuous functions on `ConjClasses G` correspond to continuous
class functions on `G`. For groups the quotient map is open, and the conjugacy classes of a
compact Hausdorff group form a compact Hausdorff space. This lets one use continuous test
functions on the class space itself when studying equidistribution.
-/

public section

open Topology

/-- Conjugacy classes carry the quotient topology. -/
instance instTopologicalSpaceConjClasses {M : Type*} [Monoid M] [TopologicalSpace M] :
    TopologicalSpace (ConjClasses M) :=
  inferInstanceAs (TopologicalSpace (Quotient (IsConj.setoid M)))

namespace ConjClasses

section Monoid

variable {M N : Type*} [Monoid M] [TopologicalSpace M] [Monoid N] [TopologicalSpace N]

/-- The canonical projection onto conjugacy classes is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (ConjClasses.mk : M → ConjClasses M) := by
  rw [← funext (quot_mk_eq_mk (α := M))]
  exact isQuotientMap_quot_mk

@[fun_prop]
theorem continuous_mk : Continuous (ConjClasses.mk : M → ConjClasses M) :=
  isQuotientMap_mk.continuous

instance [CompactSpace M] : CompactSpace (ConjClasses M) :=
  inferInstanceAs (CompactSpace (Quotient (IsConj.setoid M)))

/-- A continuous homomorphism induces a continuous map of conjugacy classes. -/
@[fun_prop]
theorem continuous_map {f : M →* N} (hf : Continuous f) : Continuous (map f) := by
  apply isQuotientMap_mk.continuous_iff.mpr
  simpa only [Function.comp_def, map_mk] using continuous_mk.comp hf

end Monoid

variable {G : Type*} [Group G] [TopologicalSpace G]

variable (G) in
/-- Conjugacy classes identify with the orbit space of the conjugation action on `G`. -/
noncomputable def orbitRelQuotientHomeomorph :
    ConjClasses G ≃ₜ MulAction.orbitRel.Quotient (ConjAct G) G :=
  (isQuotientMap_mk.orbitRelQuotientHomeomorph (G := ConjAct G) fun _ _ ↦
    mk_eq_mk_iff_isConj.trans ConjAct.mem_orbit_conjAct.symm).symm

@[simp]
theorem orbitRelQuotientHomeomorph_mk (g : G) :
    orbitRelQuotientHomeomorph G (ConjClasses.mk g) = Quotient.mk _ g := by
  rw [orbitRelQuotientHomeomorph, IsQuotientMap.orbitRelQuotientHomeomorph_symm_apply]

@[simp]
theorem orbitRelQuotientHomeomorph_symm_mk (g : G) :
    (orbitRelQuotientHomeomorph G).symm (Quotient.mk _ g) = ConjClasses.mk g := by
  rw [orbitRelQuotientHomeomorph, Homeomorph.symm_symm, IsQuotientMap.orbitRelQuotientHomeomorph_mk]

/-- The projection onto conjugacy classes is open: it is the quotient by conjugation. -/
theorem isOpenQuotientMap_mk [SeparatelyContinuousMul G] :
    IsOpenQuotientMap (ConjClasses.mk : G → ConjClasses G) := by
  rw [← (orbitRelQuotientHomeomorph G).comp_isOpenQuotientMap_iff, Function.comp_def]
  simp only [orbitRelQuotientHomeomorph_mk]
  exact MulAction.isOpenQuotientMap_quotientMk

instance [SeparatelyContinuousMul G] [SecondCountableTopology G] :
    SecondCountableTopology (ConjClasses G) :=
  isOpenQuotientMap_mk.secondCountableTopology

instance [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : T2Space (ConjClasses G) :=
  (orbitRelQuotientHomeomorph G).isEmbedding.t2Space

end ConjClasses
