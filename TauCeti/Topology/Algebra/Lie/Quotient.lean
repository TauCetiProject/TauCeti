/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Lie.Quotient
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# The quotient topology on quotients of Lie modules

Mathlib defines the quotient `M ⧸ N` of a Lie module by a Lie submodule as the quotient
`M ⧸ N.toSubmodule` of the underlying module, and transfers the additive group and module
structures to it explicitly. This file transfers the quotient topology in the same way, exposes its
universal property and continuity of the quotient map (`LieSubmodule.Quotient.isQuotientMap_mk`,
`LieSubmodule.Quotient.continuous_mk`), shows that the quotient map is open under separately
continuous addition (`LieSubmodule.Quotient.isOpenQuotientMap_mk`), and transfers
`IsTopologicalAddGroup`, together with the corresponding `LieIdeal.mkQ` lemmas for quotients of
Lie algebras by Lie ideals.

## Main definitions

* `LieSubmodule.Quotient.topologicalSpace`: the quotient topology on `M ⧸ N`.

## Main results

* `LieSubmodule.Quotient.isQuotientMap_mk`: the quotient map of a Lie module is a quotient map.
* `LieSubmodule.Quotient.continuous_mk`: the quotient map of a Lie module is continuous.
* `LieSubmodule.Quotient.isOpenQuotientMap_mk`: when addition on `M` is separately continuous, the
  quotient map of a Lie module is an open quotient map.
* `LieSubmodule.Quotient.isTopologicalAddGroup`: the quotient of a Lie module whose underlying
  additive group is a topological additive group is a topological additive group.
* `LieIdeal.isQuotientMap_mkQ`: the quotient homomorphism of a Lie algebra by a Lie ideal is a
  quotient map.
* `LieIdeal.continuous_mkQ`: the quotient homomorphism of a Lie algebra by a Lie ideal is
  continuous.
* `LieIdeal.isOpenQuotientMap_mkQ`: when addition on `L` is separately continuous, the quotient
  homomorphism of a Lie algebra by a Lie ideal is an open quotient map.
-/

public section

open Topology

namespace LieSubmodule.Quotient

variable {R L M : Type*} [CommRing R] [LieRing L] [AddCommGroup M] [Module R M]
  [LieRingModule L M] [TopologicalSpace M] {N : LieSubmodule R L M}

/-- The quotient topology on the quotient of a Lie module by a Lie submodule: the quotient
topology of the underlying additive-group quotient `M ⧸ N.toSubmodule.toAddSubgroup`. -/
instance topologicalSpace : TopologicalSpace (M ⧸ N) :=
  QuotientAddGroup.instTopologicalSpace N.toSubmodule.toAddSubgroup

/-- The quotient map of a Lie module is a quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk : M → M ⧸ N) :=
  QuotientAddGroup.isQuotientMap_mk N.toSubmodule.toAddSubgroup

/-- The quotient map of a Lie module is continuous. -/
@[continuity, fun_prop]
theorem continuous_mk : Continuous (mk : M → M ⧸ N) :=
  isQuotientMap_mk.continuous

/-- When addition on `M` is separately continuous, the quotient map of a Lie module is an open
quotient map. -/
theorem isOpenQuotientMap_mk [SeparatelyContinuousAdd M] : IsOpenQuotientMap (mk : M → M ⧸ N) :=
  QuotientAddGroup.isOpenQuotientMap_mk (N := N.toSubmodule.toAddSubgroup)

/-- If `M` is a topological additive group, then so is its Lie-module quotient `M ⧸ N`. -/
instance isTopologicalAddGroup [IsTopologicalAddGroup M] : IsTopologicalAddGroup (M ⧸ N) :=
  QuotientAddGroup.instIsTopologicalAddGroup N.toSubmodule.toAddSubgroup

end LieSubmodule.Quotient

namespace LieIdeal

variable {R L : Type*} [CommRing R] [LieRing L] [LieAlgebra R L] [TopologicalSpace L]

/-- The quotient homomorphism of a Lie algebra by a Lie ideal is a quotient map. -/
theorem isQuotientMap_mkQ (I : LieIdeal R L) : IsQuotientMap I.mkQ :=
  LieSubmodule.Quotient.isQuotientMap_mk

/-- The quotient homomorphism of a Lie algebra by a Lie ideal is continuous. -/
@[continuity, fun_prop]
theorem continuous_mkQ (I : LieIdeal R L) : Continuous I.mkQ :=
  I.isQuotientMap_mkQ.continuous

/-- When addition on `L` is separately continuous, the quotient homomorphism of a Lie algebra by a
Lie ideal is an open quotient map. -/
theorem isOpenQuotientMap_mkQ [SeparatelyContinuousAdd L] (I : LieIdeal R L) :
    IsOpenQuotientMap I.mkQ :=
  LieSubmodule.Quotient.isOpenQuotientMap_mk

end LieIdeal
