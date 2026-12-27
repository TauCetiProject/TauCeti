/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Mathlib.RingTheory.Invariant.Defs

import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# Integrality over the invariants and finite orbits

Let a group `G`, of any cardinality, act on a commutative ring `B` with ring of invariants `A`
(`Algebra.IsInvariant A B G`). The product of `X - y` over a finite orbit has coefficients in `A`,
so every element with a finite orbit is integral over `A`. If `B` is a domain, the converse holds:
the orbit of a root of a monic polynomial consists of roots.

For a finite group, integrality is Mathlib's `Algebra.IsInvariant.isIntegral`. The consequences for
minimal polynomials over a field of invariants are in `TauCeti.FieldTheory.Galois.FiniteOrbit`.

## Main results

* `Polynomial.Monic.orbit_subset_rootSet`: the orbit of a root of a monic polynomial consists of
  roots.
* `IsIntegral.finite_orbit`: an element integral over a base fixed by `G` has a finite orbit.
* `Algebra.IsInvariant.exists_monic_map_eq_prod_orbit`: the product of `X - y` over a finite orbit
  lifts to a monic polynomial over the invariants.
* `Algebra.IsInvariant.isIntegral_iff_finite_orbit`: an element of a domain is integral over the
  invariants exactly when its orbit is finite.

## References

* [S. Lang, *Algebra*][serge_lang_algebra], Chapter VI, §1, Theorem 1.8 (Artin's theorem), whose
  proof uses orbit polynomials.
-/

public section

open Polynomial MulAction

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- The orbit of a root of a monic polynomial, under a monoid acting by algebra endomorphisms,
consists of roots. -/
theorem Polynomial.Monic.orbit_subset_rootSet [IsDomain B] {G : Type*} [Monoid G]
    [MulSemiringAction G B] [SMulCommClass G A B] {p : A[X]} (hp : p.Monic) {x : B}
    (hx : aeval x p = 0) : orbit G x ⊆ p.rootSet B := by
  rintro _ ⟨g, rfl⟩
  refine mem_rootSet'.mpr ⟨(hp.map _).ne_zero, ?_⟩
  simpa [hx] using aeval_algHom_apply (MulSemiringAction.toAlgHom A B g) x p

/-- **An integral element has a finite orbit** under every monoid acting by endomorphisms of the
algebra: its orbit consists of roots of one monic polynomial. -/
theorem IsIntegral.finite_orbit [IsDomain B] (G : Type*) [Monoid G] [MulSemiringAction G B]
    [SMulCommClass G A B] {x : B} (hx : IsIntegral A x) : (orbit G x).Finite := by
  obtain ⟨p, hp, hpx⟩ := hx
  exact (p.rootSet B).toFinite.subset (hp.orbit_subset_rootSet hpx)

namespace Algebra.IsInvariant

variable (A) {G : Type*} [Group G] [MulSemiringAction G B] [Algebra.IsInvariant A B G] {x : B}

/-- The product of `X - y` over a finite orbit has invariant coefficients, so it lifts to a monic
polynomial over the invariants. -/
theorem exists_monic_map_eq_prod_orbit (hx : (orbit G x).Finite) :
    ∃ q : A[X], q.map (algebraMap A B) = ∏ y ∈ hx.toFinset, (X - C y) ∧ q.Monic := by
  classical
  set s := hx.toFinset
  have hs : ∀ y, y ∈ s ↔ y ∈ orbit G x := fun y ↦ Set.Finite.mem_toFinset hx
  have hinv (g : G) : (∏ y ∈ s, (X - C y)).map (MulSemiringAction.toRingHom G B g) =
      ∏ y ∈ s, (X - C y) := by
    rw [Polynomial.map_prod]
    simp_rw [Polynomial.map_sub, map_X, map_C, MulSemiringAction.toRingHom_apply]
    refine Finset.prod_nbij' (g • ·) (g⁻¹ • ·) (fun y hy ↦ ?_) (fun y hy ↦ ?_)
      (fun y _ ↦ inv_smul_smul g y) (fun y _ ↦ smul_inv_smul g y) fun y _ ↦ rfl
    · exact (hs _).mpr (mem_orbit_of_mem_orbit g ((hs y).mp hy))
    · exact (hs _).mpr (mem_orbit_of_mem_orbit g⁻¹ ((hs y).mp hy))
  have hlifts : ∏ y ∈ s, (X - C y) ∈ lifts (algebraMap A B) :=
    (lifts_iff_coeff_lifts _).mpr fun n ↦ isInvariant (G := G) _ fun g ↦ by
      simpa [coeff_map] using congrArg (fun p : B[X] ↦ p.coeff n) (hinv g)
  obtain ⟨q, hq, -, hmonic⟩ := lifts_and_natDegree_eq_and_monic hlifts
    (monic_prod_of_monic _ _ fun y _ ↦ monic_X_sub_C y)
  exact ⟨q, hq, hmonic⟩

/-- **An element with a finite orbit is integral over the invariants**: it is a root of the product
of `X - y` over its orbit, whose coefficients are invariant. -/
theorem isIntegral_of_finite_orbit (hx : (orbit G x).Finite) : IsIntegral A x := by
  obtain ⟨q, hq, hmonic⟩ := exists_monic_map_eq_prod_orbit A hx
  refine ⟨q, hmonic, ?_⟩
  rw [← eval_map, hq, eval_prod]
  exact Finset.prod_eq_zero (hx.mem_toFinset.mpr (mem_orbit_self x)) (by simp)

variable (G) in
/-- **An element of a domain is integral over the invariants exactly when its orbit is finite.** -/
theorem isIntegral_iff_finite_orbit [IsDomain B] [SMulCommClass G A B] :
    IsIntegral A x ↔ (orbit G x).Finite :=
  ⟨fun hx ↦ hx.finite_orbit G, isIntegral_of_finite_orbit A⟩

end Algebra.IsInvariant
