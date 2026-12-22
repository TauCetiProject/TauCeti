/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Conj
public import TauCeti.Topology.Algebra.Group.Conjugacy

/-!
# The quotient topology on conjugacy classes

The quotient topology makes continuous functions on `ConjClasses G` correspond to continuous
class functions on `G`. For groups the quotient map is open, and the conjugacy classes of a
compact Hausdorff group form a compact Hausdorff space. This lets one use continuous test
functions on the class space itself when studying equidistribution.
-/

public section

open Topology

namespace ConjClasses

section Monoid

variable {M N : Type*} [Monoid M] [TopologicalSpace M] [Monoid N] [TopologicalSpace N]

/-- Conjugacy classes carry the quotient topology. -/
instance instTopologicalSpace : TopologicalSpace (ConjClasses M) :=
  inferInstanceAs (TopologicalSpace (Quotient (IsConj.setoid M)))

/-- The canonical projection onto conjugacy classes is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (ConjClasses.mk : M → ConjClasses M) :=
  isQuotientMap_quotient_mk' (s := IsConj.setoid M)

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

/-- The projection onto conjugacy classes is open: it is the quotient by conjugation. -/
theorem isOpenQuotientMap_mk [SeparatelyContinuousMul G] :
    IsOpenQuotientMap (ConjClasses.mk : G → ConjClasses G) := by
  have h : MulAction.orbitRel (ConjAct G) G = IsConj.setoid G :=
    Setoid.ext fun x y ↦ by rw [ConjAct.orbitRel_conjAct]; rfl
  have ho := MulAction.isOpenQuotientMap_quotientMk (Γ := ConjAct G) (T := G)
  rw [h] at ho
  exact ho

instance [SeparatelyContinuousMul G] [SecondCountableTopology G] :
    SecondCountableTopology (ConjClasses G) :=
  isOpenQuotientMap_mk.secondCountableTopology

instance [IsTopologicalGroup G] [CompactSpace G] [T2Space G] : T2Space (ConjClasses G) := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]
  simpa only [mk_eq_mk_iff_isConj] using TauCeti.isClosed_isConj_prod (G := G)

end ConjClasses
