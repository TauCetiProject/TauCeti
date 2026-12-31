/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Invariant.Basic
public import TauCeti.RingTheory.Invariant.Orbit.Finite

import TauCeti.Algebra.Polynomial.Roots
import TauCeti.GroupTheory.GroupAction.Orbit.Finset
import TauCeti.RingTheory.IntegralClosure.Action.Basic

/-!
# Minimal polynomials over a ring of invariants

Let a group `G` act on a domain `L` by ring automorphisms. Let `K` be a commutative ring with
an algebra map into `L`. The polynomial results use two inclusions. `Algebra.IsInvariant K L G`
puts the fixed elements in the image of `K`, so finite orbit products lift to `K[X]`.
`SMulCommClass G K L` makes that image fixed, so the orbit of a root consists of roots.
Together these hypotheses identify integrality with finiteness of the orbit
(`TauCeti.RingTheory.Invariant.Orbit.Finite`). For an element with finite orbit, its minimal
polynomial maps to the product over its orbit. If `K` is a field, this implies separability.

For a finite group and an element with distinct translates, the orbit map is injective.
Reindexing the orbit product by the group gives the characteristic polynomial of the action.
Its derivative at the element is the product of the nonidentity displacements. The element need
not generate the algebra. The base ring need not be a domain, and the algebra map need not be
injective. The generator case connects the different of a monogenic extension with its ramification
filtration.

The orbit polynomial and its derivative are those of `MulSemiringAction.charpoly` and
`TauCeti.MulSemiringAction.eval_derivative_charpoly`.

## Main results

* `TauCeti.Algebra.IsInvariant.map_minpoly_eq_prod_orbit`: for an element with finite orbit,
  the minimal polynomial maps to the product of `X - y` over the orbit.
* `TauCeti.Algebra.IsInvariant.orbit_eq_rootSet_minpoly`: the orbit of an integral element is
  the root set of its minimal polynomial.
* `TauCeti.Algebra.IsInvariant.natDegree_minpoly_eq_index_stabilizer`: the degree of the minimal
  polynomial is the index of the stabilizer, with both sides zero for an infinite orbit.
* `TauCeti.Algebra.IsInvariant.isSeparable_of_isIntegral`: if `K` is a field, integral elements
  are separable over `K`.
* `TauCeti.MulSemiringAction.map_minpoly_eq_charpoly_of_smul_left_injective`: for an injective
  orbit map, the minimal polynomial maps to the characteristic polynomial of the action.
* `TauCeti.MulSemiringAction.aeval_derivative_minpoly_eq_prod_of_smul_left_injective`: in this
  case the derivative evaluates to the product of the nonidentity displacements.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials.
-/

public section

open Polynomial

open MulAction

namespace TauCeti.Algebra.IsInvariant

section Domain

variable (K : Type*) {L : Type*} (G : Type*) [CommRing K] [CommRing L] [IsDomain L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L] [Algebra.IsInvariant K L G]

variable {G} in
/-- **Artin's minimal polynomial for a finite orbit**: over the ring of invariants of a group, the
minimal polynomial of an element with finite orbit is, read in `L[X]`, the product of `X - y` over
that orbit. -/
theorem map_minpoly_eq_prod_orbit {x : L} (hx : (orbit G x).Finite) :
    (minpoly K x).map (algebraMap K L) = ∏ y ∈ hx.toFinset, (X - C y) := by
  classical
  obtain ⟨q, hq, hqm, hroot⟩ :=
    exists_monic_map_eq_prod_of_forall_smul_eq K hx.toFinset hx.smul_orbit_toFinset
  have hqx := hroot x (hx.mem_toFinset.mpr (mem_orbit_self x))
  have hint : IsIntegral K x := ⟨q, hqm, hqx⟩
  have hm := minpoly.monic hint
  refine eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C id hx.toFinset) (hm.map _) ?_ ?_
  · refine Finset.prod_X_sub_C_dvd_iff.mpr fun y hy ↦ ?_
    rw [IsRoot.def, eval_map_algebraMap]
    exact aeval_eq_zero_of_mem_rootSet ((minpoly K x).orbit_subset_rootSet (G := G)
      (hm.mem_rootSet.mpr (minpoly.aeval K x)) (hx.mem_toFinset.mp hy))
  · rw [hm.natDegree_map, ← hq, hqm.natDegree_map]
    exact natDegree_le_natDegree (minpoly.min K x hqm hqx)

/-- **The orbit of an integral element is the root set of its minimal polynomial** over the ring of
invariants. -/
theorem orbit_eq_rootSet_minpoly {x : L} (hx : IsIntegral K x) :
    orbit G x = (minpoly K x).rootSet L := by
  classical
  rw [rootSet_def, aroots_def, map_minpoly_eq_prod_orbit K (hx.finite_orbit G),
    roots_prod_X_sub_C]
  simp

/-- **The degree over the ring of invariants is the index of the stabilizer.** When the orbit is
infinite both sides are `0`: the element is then not integral over the invariants. -/
theorem natDegree_minpoly_eq_index_stabilizer (x : L) :
    (minpoly K x).natDegree = (stabilizer G x).index := by
  rw [index_stabilizer]
  by_cases hx : (orbit G x).Finite
  · rw [← (minpoly.monic (isIntegral_of_finite_orbit K hx)).natDegree_map (algebraMap K L),
      map_minpoly_eq_prod_orbit K hx, Set.ncard_eq_toFinset_card _ hx]
    exact natDegree_finsetProd_X_sub_C_eq_card hx.toFinset id
  · rw [minpoly.eq_zero (mt (IsIntegral.finite_orbit G) hx), natDegree_zero, Set.Infinite.ncard hx]

end Domain

section Separable

variable (K : Type*) {L : Type*} (G : Type*) [Field K] [CommRing L] [IsDomain L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [SMulCommClass G K L] [Algebra.IsInvariant K L G]

include G in
/-- **Elements integral over the field of invariants are separable over it**, whatever the
characteristic: the minimal polynomial is a product of distinct linear factors. -/
theorem isSeparable_of_isIntegral {x : L} (hx : IsIntegral K x) : IsSeparable K x := by
  rw [IsSeparable, ← separable_map ((algebraMap L (FractionRing L)).comp (algebraMap K L)),
    ← Polynomial.map_map, map_minpoly_eq_prod_orbit K (hx.finite_orbit G), Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  exact separable_prod_X_sub_C_iff'.mpr (IsFractionRing.injective L (FractionRing L)).injOn

end Separable

end TauCeti.Algebra.IsInvariant

namespace TauCeti.MulSemiringAction

variable {R S G : Type*} [CommRing R] [CommRing S] [IsDomain S] [Algebra R S]
  [Group G] [Fintype G] [MulSemiringAction G S] [SMulCommClass G R S]
  [Algebra.IsInvariant R S G]

/-- If the orbit map at `x` is injective, the minimal polynomial of `x` over the invariants
maps to the characteristic polynomial of the finite group action. -/
theorem map_minpoly_eq_charpoly_of_smul_left_injective {x : S}
    (hinj : Function.Injective fun g : G ↦ g • x) :
    (minpoly R x).map (algebraMap R S) = MulSemiringAction.charpoly G x := by
  classical
  have h : (orbit G x).Finite := Set.finite_range (fun g : G ↦ g • x)
  have heq : h.toFinset = Finset.univ.image (fun g : G ↦ g • x) :=
    Set.Finite.toFinset_range (fun g : G ↦ g • x) h
  rw [Algebra.IsInvariant.map_minpoly_eq_prod_orbit R h, MulSemiringAction.charpoly_eq, heq,
    Finset.prod_image hinj.injOn]

/-- If the orbit map at `x` is injective, the derivative of the minimal polynomial at `x`
is the product of its displacements by the nonidentity group elements. -/
theorem aeval_derivative_minpoly_eq_prod_of_smul_left_injective [DecidableEq G] {x : S}
    (hinj : Function.Injective fun g : G ↦ g • x) :
    aeval x (derivative (minpoly R x)) =
      ∏ g ∈ (Finset.univ : Finset G).erase 1, (x - g • x) := by
  rw [← eval_map_algebraMap, ← derivative_map,
    map_minpoly_eq_charpoly_of_smul_left_injective (R := R) hinj,
    TauCeti.MulSemiringAction.eval_derivative_charpoly]

end TauCeti.MulSemiringAction
