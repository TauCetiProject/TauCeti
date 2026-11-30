/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Basic
public import Mathlib.RepresentationTheory.Invariants

/-!
# The subalgebra of a group algebra preserving invariants of a subgroup

For a representation `ρ : Representation k G M` of a group `G` over a commutative ring `k` and a
subgroup `K : Subgroup G`, the elements of the group algebra `MonoidAlgebra k G` that preserve the
`K`-fixed submodule `Representation.invariants (ρ.comp K.subtype)` form a `k`-subalgebra
`Representation.levelAlgebra ρ K`, acting on `Representation.invariants (ρ.comp K.subtype)` via
the algebra homomorphism `Representation.levelAlgebraAction ρ K`.

Intersecting `ρ.levelAlgebra K` over all representations `ρ` of `G` on `k`-modules in a fixed
universe `u` yields the universal level subalgebra `Representation.universalLevelAlgebra.{u} k K`,
which acts on the `K`-fixed vectors of every such representation. This is the algebraic foundation
for Hecke-algebra actions on level spaces in trace-formula and multiplicity comparisons.

## Main definitions

* `Representation.levelAlgebra`: the subalgebra of `MonoidAlgebra k G` preserving the `K`-fixed
  vectors `Representation.invariants (ρ.comp K.subtype)`.
* `Representation.levelAlgebraAction`: the algebra homomorphism from `ρ.levelAlgebra K` into
  `Module.End k (Representation.invariants (ρ.comp K.subtype))`.
* `Representation.universalLevelAlgebra`: the intersection of `ρ.levelAlgebra K` over all
  representations of `G` on `k`-modules in universe `u`.

## Main results

* `Representation.asAlgebraHom_mapDomain`: pushing an element of `MonoidAlgebra k H` forward along
  `f : H →* G` and acting via `ρ` equals acting via `ρ.comp f`.
* `Representation.mem_levelAlgebra`, `Representation.coe_levelAlgebraAction_apply`: membership
  and evaluation lemmas for `levelAlgebra` and `levelAlgebraAction`.
* `Representation.mem_universalLevelAlgebra`, `Representation.universalLevelAlgebra_le`: membership
  and inclusion lemmas for `universalLevelAlgebra`.

## Provenance

Adapted from `New.asAlgebraHom_mapDomain`, `New.levelAlgebra`, `New.levelAction`, and
`New.universalLevelAlgebra` in `src/Lib/Adelic/TraceFormula/LevelAlgebra.lean` of `grh-lean`
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC), generalized from
complex representations to any commutative ring `k` (and monoids over any commutative semiring for
`asAlgebraHom_mapDomain`), expressed over Mathlib's `Representation.invariants`, and made
universe-polymorphic.
-/

public section

noncomputable section

open MonoidAlgebra

namespace Representation

section MapDomain

variable {k H G M : Type*} [CommSemiring k] [Monoid H] [Monoid G] [AddCommMonoid M] [Module k M]

/-- Pushing an element of `MonoidAlgebra k H` forward along `f : H →* G` and acting by `ρ` equals
acting by the pulled-back representation `ρ.comp f`. -/
theorem asAlgebraHom_mapDomain (ρ : Representation k G M) (f : H →* G) (a : MonoidAlgebra k H) :
    ρ.asAlgebraHom (mapDomain f a) = Representation.asAlgebraHom (ρ.comp f) a := by
  induction a using induction_linear with
  | zero => simp
  | add a b ha hb => simp [mapDomain_add, ha, hb]
  | single h c => simp

end MapDomain

section LevelAlgebra

variable {k G M : Type*} [CommRing k] [Group G] [AddCommGroup M] [Module k M]
  (ρ : Representation k G M) (K : Subgroup G)

/-- The subalgebra of `MonoidAlgebra k G` consisting of elements whose action via `ρ` preserves
the `K`-fixed submodule `Representation.invariants (ρ.comp K.subtype)`. -/
def levelAlgebra : Subalgebra k (MonoidAlgebra k G) where
  carrier :=
    {a : MonoidAlgebra k G |
      ∀ y ∈ Representation.invariants (ρ.comp K.subtype),
        ρ.asAlgebraHom a y ∈ Representation.invariants (ρ.comp K.subtype)}
  mul_mem' {a b} ha hb y hy := by
    simpa using ha _ (hb y hy)
  add_mem' {a b} ha hb y hy := by
    simpa using add_mem (ha y hy) (hb y hy)
  algebraMap_mem' c y hy := by
    simpa using Submodule.smul_mem (Representation.invariants (ρ.comp K.subtype)) c hy

variable {ρ K} in
/-- An element `a : MonoidAlgebra k G` lies in `ρ.levelAlgebra K` if and only if `ρ.asAlgebraHom a`
maps `Representation.invariants (ρ.comp K.subtype)` into itself. -/
theorem mem_levelAlgebra {a : MonoidAlgebra k G} :
    a ∈ ρ.levelAlgebra K ↔
      ∀ y ∈ Representation.invariants (ρ.comp K.subtype),
        ρ.asAlgebraHom a y ∈ Representation.invariants (ρ.comp K.subtype) :=
  Iff.rfl

/-- The action of `ρ.levelAlgebra K` on the `K`-fixed submodule
`Representation.invariants (ρ.comp K.subtype)`. -/
def levelAlgebraAction :
    ρ.levelAlgebra K →ₐ[k] Module.End k (Representation.invariants (ρ.comp K.subtype)) where
  toFun a := (ρ.asAlgebraHom a).restrict a.property
  map_one' := by
    ext y
    simp
  map_mul' a b := by
    ext y
    exact LinearMap.congr_fun (map_mul ρ.asAlgebraHom a.val b.val) y.val
  map_zero' := by
    ext y
    simp
  map_add' a b := by
    ext y
    exact LinearMap.congr_fun (map_add ρ.asAlgebraHom a.val b.val) y.val
  commutes' c := by
    ext y
    simp

variable {ρ K} in
/-- The operator `ρ.levelAlgebraAction K a` acts on a `K`-fixed vector `y` as
`ρ.asAlgebraHom a y`. -/
@[simp]
theorem coe_levelAlgebraAction_apply (a : ρ.levelAlgebra K)
    (y : Representation.invariants (ρ.comp K.subtype)) :
    (ρ.levelAlgebraAction K a y : M) = ρ.asAlgebraHom a y :=
  (rfl)

end LevelAlgebra

section Universal

universe u

variable (k : Type*) [CommRing k] {G : Type*} [Group G] (K : Subgroup G)

/-- The subalgebra of `MonoidAlgebra k G` preserving the `K`-fixed vectors in every representation
of `G` on a `k`-module in universe `u`. -/
def universalLevelAlgebra : Subalgebra k (MonoidAlgebra k G) :=
  ⨅ (M : Type u) (_ : AddCommGroup M) (_ : Module k M) (ρ : Representation k G M),
    ρ.levelAlgebra K

variable {k K} in
/-- An element of `MonoidAlgebra k G` lies in `universalLevelAlgebra.{u} k K` if and only if it
lies in `ρ.levelAlgebra K` for every representation `ρ` of `G` on a `k`-module in universe `u`. -/
theorem mem_universalLevelAlgebra {a : MonoidAlgebra k G} :
    a ∈ universalLevelAlgebra.{u} k K ↔
      ∀ (M : Type u) [AddCommGroup M] [Module k M] (ρ : Representation k G M),
        a ∈ ρ.levelAlgebra K := by
  simp only [universalLevelAlgebra, Algebra.mem_iInf]

variable {k K} in
/-- For every representation `ρ` of `G` on a `k`-module in universe `u`,
`universalLevelAlgebra.{u} k K ≤ ρ.levelAlgebra K`. -/
theorem universalLevelAlgebra_le {M : Type u} [AddCommGroup M] [Module k M]
    (ρ : Representation k G M) :
    universalLevelAlgebra.{u} k K ≤ ρ.levelAlgebra K :=
  fun _ ha ↦ mem_universalLevelAlgebra.mp ha M ρ

end Universal

end Representation
