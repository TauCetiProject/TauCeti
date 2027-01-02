/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import TauCeti.Algebra.Ring.Action.End
public import TauCeti.RingTheory.Invariant.Basic

import TauCeti.GroupTheory.GroupAction.Orbit.Finset

/-!
# Orbit polynomials and minimal polynomials

Let a group act by ring automorphisms on a commutative algebra `L` over a field `K`, such that
the image of `K` contains every fixed element. The product of `X - y` over a finite orbit then
lifts to `K[X]`, so the mapped minimal polynomial of a point of the orbit divides it. If `L` is a
domain, the point is therefore separable over `K`. Neither result asks that the action fix the
image of `K`, so `K` may be strictly larger than the field of invariants.

For a faithful action of a finite group on a domain with integrally closed ring of invariants `R`,
the orbit polynomial of a generator of the `R`-algebra is its minimal polynomial, mapped to the
algebra. Its derivative is therefore
the product of the nonidentity displacements. This connects the different of a monogenic
extension with its ramification filtration.

The orbit polynomial and its derivative are those of `MulSemiringAction.charpoly` and
`TauCeti.MulSemiringAction.eval_derivative_charpoly`.

## Main results

* `TauCeti.Algebra.IsInvariant.map_minpoly_dvd_prod_orbit`: if the image of the field `K` contains
  the fixed elements, the minimal polynomial of an element with finite orbit divides the orbit
  product in `L[X]`.
* `TauCeti.Algebra.IsInvariant.isSeparable_of_finite_orbit`: if moreover `L` is a domain, the
  element is separable over `K`.
* `TauCeti.MulSemiringAction.map_minpoly_eq_charpoly_of_adjoin_eq_top`: for a generator of the
  algebra and a faithful action of a finite group on a domain with integrally closed ring of
  invariants, the minimal polynomial maps to the characteristic polynomial of the action.
* `TauCeti.MulSemiringAction.aeval_derivative_minpoly_eq_prod_of_adjoin_eq_top`: under the
  hypotheses of `map_minpoly_eq_charpoly_of_adjoin_eq_top`, the derivative of the minimal
  polynomial at the generator is the product of the nonidentity displacements.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof bounds degrees by orbit polynomials.
-/

public section

open Polynomial

namespace TauCeti.Algebra.IsInvariant

open MulAction

variable (K : Type*) {L : Type*} {G : Type*} [Field K] [CommRing L] [Algebra K L]
  [Group G] [MulSemiringAction G L] [Algebra.IsInvariant K L G]

/-- Over a field whose image contains the fixed elements, the minimal polynomial of an element with
finite orbit divides, in `L[X]`, the product of `X - y` over that orbit. The action need not fix
the image of `K`, and `L` need not be a domain. -/
theorem map_minpoly_dvd_prod_orbit {x : L} (hx : (orbit G x).Finite) :
    (minpoly K x).map (algebraMap K L) ∣ ∏ y ∈ hx.toFinset, (X - C y) := by
  classical
  obtain ⟨q, hq, -, hroot⟩ :=
    exists_monic_map_eq_prod_of_forall_smul_eq K hx.toFinset hx.smul_orbit_toFinset
  rw [← hq]
  exact Polynomial.map_dvd _
    (minpoly.dvd K x (hroot x (hx.mem_toFinset.mpr (mem_orbit_self x))))

/-- **An element of a domain with finite orbit is separable** over every field whose image contains
the fixed elements, whatever the characteristic: its minimal polynomial divides a product of
distinct linear factors. The action need not fix the image of `K`. -/
theorem isSeparable_of_finite_orbit [IsDomain L] {x : L} (hx : (orbit G x).Finite) :
    IsSeparable K x := by
  rw [IsSeparable, ← separable_map ((algebraMap L (FractionRing L)).comp (algebraMap K L)),
    ← Polynomial.map_map]
  refine Separable.of_dvd ?_ (Polynomial.map_dvd _ (map_minpoly_dvd_prod_orbit K hx))
  rw [Polynomial.map_prod]
  simp only [Polynomial.map_sub, map_X, map_C]
  exact separable_prod_X_sub_C_iff'.mpr (IsFractionRing.injective L (FractionRing L)).injOn

end TauCeti.Algebra.IsInvariant

namespace TauCeti.MulSemiringAction

variable {R S G : Type*} [CommRing R] [IsDomain R] [IsIntegrallyClosed R]
  [CommRing S] [IsDomain S] [Algebra R S] [FaithfulSMul R S]
  [Group G] [Fintype G] [MulSemiringAction G S] [SMulCommClass G R S]
  [Algebra.IsInvariant R S G] [FaithfulSMul G S]

/-- Let a finite group act faithfully on a domain with integrally closed ring of invariants `R`.
The minimal polynomial over `R` of an algebra generator maps to its orbit polynomial. -/
theorem map_minpoly_eq_charpoly_of_adjoin_eq_top {x : S}
    (hx : Algebra.adjoin R {x} = ⊤) :
    (minpoly R x).map (algebraMap R S) = MulSemiringAction.charpoly G x := by
  have hint : IsIntegral R x := (Algebra.IsInvariant.isIntegral R S G).isIntegral x
  obtain ⟨p, hp⟩ := Algebra.IsInvariant.charpoly_mem_lifts R S G x
  simp only [coe_mapRingHom] at hp
  symm
  apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le ((minpoly.monic hint).map _)
    (MulSemiringAction.monic_charpoly G x)
  · have hroot : aeval x p = 0 := by
      rw [← eval_map_algebraMap, hp, MulSemiringAction.eval_charpoly]
    rw [← hp]
    exact Polynomial.map_dvd _ (minpoly.isIntegrallyClosed_dvd hint hroot)
  · exact Polynomial.natDegree_le_of_dvd
      (TauCeti.MulSemiringAction.charpoly_dvd
        (smul_left_injective_of_adjoin_singleton_eq_top hx)
        (fun g ↦ by simp only [eval_map_algebraMap, aeval_smul, minpoly.aeval, smul_zero]))
      ((minpoly.monic hint).map _).ne_zero

/-- Let a finite group act faithfully on a domain with integrally closed ring of invariants `R`.
At an algebra generator, the derivative of the minimal polynomial over `R` is the product of the
nonidentity displacements under the group action. -/
theorem aeval_derivative_minpoly_eq_prod_of_adjoin_eq_top [DecidableEq G] {x : S}
    (hx : Algebra.adjoin R {x} = ⊤) :
    aeval x (derivative (minpoly R x)) =
      ∏ g ∈ (Finset.univ : Finset G).erase 1, (x - g • x) := by
  rw [← eval_map_algebraMap, ← derivative_map,
    map_minpoly_eq_charpoly_of_adjoin_eq_top (G := G) hx,
    TauCeti.MulSemiringAction.eval_derivative_charpoly]

end TauCeti.MulSemiringAction
