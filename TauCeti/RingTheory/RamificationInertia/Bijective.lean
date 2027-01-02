/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.RamificationInertia.Ramification
import TauCeti.Algebra.Algebra.Tower

/-!
# Residue degree and ramification index under a change of rings

Let `R → S → T` be a tower of algebras. An ideal of `T` has the same residue degree over `R` as
over `S` when `algebraMap R S` is bijective, and the same ramification index when that map is
surjective. In particular, statements about two presentations of the same base ring, such as
`ℤ` and the ring of integers of `ℚ`, can be transported into each other. Dually, the
ramification index and the residue degree of an ideal over `R` are unchanged by an `R`-algebra
isomorphism of the ring containing it, so they do not depend on the chosen model of, say, an
integral closure. Along a flat integral extension `S → T`, each maximal ideal of `S` lies under
a maximal ideal of `T` whose ramification index it divides.

## Main results

* `Ideal.inertiaDeg_eq_of_bijective`: `r.inertiaDeg S = r.inertiaDeg R`.
* `Ideal.ramificationIdx_eq_of_surjective`: `r.ramificationIdx S = r.ramificationIdx R`.
* `Ideal.inertiaDeg_eq_one_of_surjectiveOnStalks`, `Ideal.inertiaDeg_eq_one_of_surjective`: a prime
  ideal of `T` has residue degree `1` over `S` when `algebraMap S T` is surjective on stalks, in
  particular when it is surjective.
* `Ideal.ramificationIdx_under_of_isLocalization`, `Ideal.inertiaDeg_under_of_isLocalization`: when
  `T` is a localization of `S`, an ideal of `T` has the same ramification index and the same
  residue degree over `R` as its contraction to `S`. An ideal of `T` with prime contraction is prime
  by `IsLocalization.isPrime_of_isPrime_under`.
* `Ideal.inertiaDeg_ker_eq_one_of_surjective_comp`: the kernel of a ring map `S → T` to a
  domain has residue degree one over `R` when the composite `R → S → T` is surjective.
* `Ideal.ramificationIdx_map_algEquiv`: `(P.map e).ramificationIdx R = P.ramificationIdx R` for
  an `R`-algebra isomorphism `e`.
* `Ideal.inertiaDeg_map_algEquiv`: `(P.map e).inertiaDeg R = P.inertiaDeg R` for an `R`-algebra
  isomorphism `e`.
* `Ideal.exists_isMaximal_liesOver_ramificationIdx_dvd`: a maximal ideal `Q` of `S` lies under a
  maximal ideal `P` of `T` with `Q.ramificationIdx R ∣ P.ramificationIdx R`.
-/

public section

namespace Ideal

section ChangeOfBase

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T] [Algebra R S] [Algebra S T]
  [Algebra R T] [IsScalarTower R S T]

/-- An ideal has the same residue degree over `S` as over `R` when `algebraMap R S` is
bijective. -/
theorem inertiaDeg_eq_of_bijective (h : Function.Bijective (algebraMap R S)) (r : Ideal T) :
    r.inertiaDeg S = r.inertiaDeg R := by
  let e := RingEquiv.ofBijective (algebraMap R S) h
  let : Algebra S R := e.symm.toRingHom.toAlgebra
  have : IsScalarTower S R T := .of_algebraMap_rightInverse e.apply_symm_apply
  exact Nat.dvd_antisymm (inertiaDeg_above_dvd (r.under S) r) (inertiaDeg_above_dvd (r.under R) r)

/-- An ideal has the same ramification index over `S` as over `R` when `algebraMap R S` is
surjective. -/
theorem ramificationIdx_eq_of_surjective
    (h : Function.Surjective (algebraMap R S)) (r : Ideal T) :
    r.ramificationIdx S = r.ramificationIdx R := by
  have hm : (r.under R).map (algebraMap R S) = r.under S := by
    rw [← under_under (A := R) (B := S) r]
    exact map_comap_of_surjective _ h _
  by_cases hr : r.IsPrime
  · rw [ramificationIdx_def, ramificationIdx_def,
      IsScalarTower.algebraMap_eq R S (Localization.AtPrime r), ← map_map, hm]
  · rw [ramificationIdx_of_not_isPrime r S hr, ramificationIdx_of_not_isPrime r R hr]

end ChangeOfBase

/-- If the algebra map `S → T` is surjective on stalks, for instance a localization or a surjection,
a prime ideal of `T` has inertia degree `1` over `S`. -/
theorem inertiaDeg_eq_one_of_surjectiveOnStalks {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : (algebraMap S T).SurjectiveOnStalks) (q : Ideal T) [q.IsPrime] :
    q.inertiaDeg S = 1 := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under S) q
  rw [inertiaDeg_def, Algebra.finrank_eq_one_iff_bijective_algebraMap]
  -- The residue-field algebra map induced by `algebraOfLiesOver` is, by definition,
  -- `ResidueField.map` of `algebraMap S T`.
  exact h.residueFieldMap_bijective _ q rfl

/-- If the algebra map `S → T` is surjective, a prime ideal of `T` has inertia degree `1` over
`S`. -/
theorem inertiaDeg_eq_one_of_surjective {S T : Type*} [CommRing S] [CommRing T]
    [Algebra S T] (h : Function.Surjective (algebraMap S T)) (q : Ideal T) [q.IsPrime] :
    q.inertiaDeg S = 1 :=
  inertiaDeg_eq_one_of_surjectiveOnStalks (RingHom.surjectiveOnStalks_of_surjective h) q

section Localization

variable {S T : Type*} (R : Type*) [CommRing R] [CommRing S] [CommRing T] [Algebra R S]
  [Algebra S T] [Algebra R T] [IsScalarTower R S T] (M : Submonoid S) [IsLocalization M T]
  (r : Ideal T)

include M

/-- An ideal of a localization is prime if its contraction is. For maximal ideals this is
`IsLocalization.isMaximal_of_isMaximal_under`. -/
theorem _root_.IsLocalization.isPrime_of_isPrime_under (h : (r.under S).IsPrime) :
    r.IsPrime :=
  (IsLocalization.isPrime_iff_isPrime_disjoint M T r).2
    ⟨h, (IsLocalization.disjoint_under_iff M T r).2 fun hr ↦ h.ne_top (by rw [hr, under_top])⟩

/-- **The ramification index is unchanged by localization**: an ideal of a localization `T` of `S`
has the same ramification index over `R` as its contraction to `S`. -/
theorem ramificationIdx_under_of_isLocalization :
    (r.under S).ramificationIdx R = r.ramificationIdx R := by
  by_cases hr : r.IsPrime
  swap
  · rw [ramificationIdx_of_not_isPrime _ _ hr,
      ramificationIdx_of_not_isPrime _ _ (mt (IsLocalization.isPrime_of_isPrime_under M r) hr)]
  have : Module.Flat S T := IsLocalization.flat T M
  have : Algebra.FormallyUnramified S T := .of_isLocalization M
  have : Algebra.EssFiniteType S T := .of_isLocalization _ M
  rw [ramificationIdx_tower (r.under S) r, r.ramificationIdx_eq_one S, mul_one]

/-- **The residue degree is unchanged by localization**: an ideal of a localization `T` of `S`
has the same residue degree over `R` as its contraction to `S`. -/
theorem inertiaDeg_under_of_isLocalization : (r.under S).inertiaDeg R = r.inertiaDeg R := by
  by_cases hr : r.IsPrime
  swap
  · rw [inertiaDeg_of_not_isPrime _ _ hr,
      inertiaDeg_of_not_isPrime _ _ (mt (IsLocalization.isPrime_of_isPrime_under M r) hr)]
  rw [inertiaDeg_tower (r.under S) r,
    inertiaDeg_eq_one_of_surjectiveOnStalks (RingHom.surjectiveOnStalks_of_isLocalization M T),
    mul_one]

end Localization

/-- The kernel of a ring map to a domain has residue degree one over `R` if the map
is surjective on the image of `R`. -/
theorem inertiaDeg_ker_eq_one_of_surjective_comp {R S T : Type*} [CommRing R] [CommRing S]
    [CommRing T] [IsDomain T] [Algebra R S] {φ : S →+* T}
    (h : Function.Surjective (φ.comp (algebraMap R S))) :
    (RingHom.ker φ).inertiaDeg R = 1 := by
  let : Algebra S T := φ.toAlgebra
  let : Algebra R T := Algebra.restrictScalars R S T
  have : IsScalarTower R S T := IsScalarTower.restrictScalars R S T
  -- The kernel is the contraction of the zero ideal, so its degree divides that of zero.
  apply Nat.eq_one_of_dvd_one
  calc
    _ ∣ (⊥ : Ideal T).inertiaDeg R := by
      simpa only [under_def, RingHom.algebraMap_toAlgebra, ← RingHom.ker_eq_comap_bot] using
        inertiaDeg_below_dvd (R := R) ((⊥ : Ideal T).under S) ⊥
    _ = 1 := by
      apply inertiaDeg_eq_one_of_surjective
      rwa [IsScalarTower.algebraMap_eq R S T, RingHom.algebraMap_toAlgebra]

/-- The ramification index over `R` is invariant under `R`-algebra isomorphisms: the image of an
ideal `P` under `e : S ≃ₐ[R] T` has the same ramification index over `R` as `P`. -/
theorem ramificationIdx_map_algEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) (P : Ideal S) :
    (P.map (e : S →+* T)).ramificationIdx R = P.ramificationIdx R := by
  by_cases hP : P.IsPrime
  swap
  · rw [ramificationIdx_of_not_isPrime _ _ hP, ramificationIdx_of_not_isPrime]
    intro h
    have := comap_isPrime (e : S →+* T) (K := P.map (e : S →+* T))
    exact hP (by rwa [comap_map_of_bijective _ e.bijective] at this)
  -- View `e` as a flat, bijective `S`-algebra structure on `T`, and apply the tower formula.
  let : Algebra S T := e.toRingHom.toAlgebra
  have : IsScalarTower R S T := .of_algebraMap_eq fun r ↦ (e.commutes r).symm
  have hbij : Function.Bijective (algebraMap S T) := e.bijective
  have : Module.Flat S T :=
    .of_linearEquiv (LinearEquiv.ofBijective (Algebra.linearMap S T) hbij).symm
  have : (P.map (e : S →+* T)).LiesOver P := ⟨(comap_map_of_bijective _ hbij).symm⟩
  have : (P.map (e : S →+* T)).IsPrime := map_isPrime_of_equiv e.toRingEquiv
  rw [ramificationIdx_tower (q := P), ← ramificationIdx_eq_of_surjective hbij.2,
    ramificationIdx_eq_one (P.map (e : S →+* T)) T, mul_one]

/-- The residue degree over `R` is invariant under `R`-algebra isomorphisms: the image of an ideal
`P` under `e : S ≃ₐ[R] T` has the same residue degree over `R` as `P`, the residue fields being
isomorphic over the residue field of `P.under R` (`Ideal.residueFieldAlgEquiv'`). -/
theorem inertiaDeg_map_algEquiv {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] (e : S ≃ₐ[R] T) (P : Ideal S) :
    (P.map (e : S →+* T)).inertiaDeg R = P.inertiaDeg R := by
  have hP' : P = (P.map (e : S →+* T)).comap (e : S →+* T) :=
    (comap_map_of_bijective _ e.bijective).symm
  by_cases hP : P.IsPrime
  swap
  · rw [inertiaDeg_of_not_isPrime _ _ hP, inertiaDeg_of_not_isPrime]
    intro h
    exact hP (hP' ▸ comap_isPrime (e : S →+* T) (K := P.map (e : S →+* T)))
  have : (P.map (e : S →+* T)).IsPrime := map_isPrime_of_equiv e.toRingEquiv
  let p := P.under R
  let := Localization.AtPrime.algebraOfLiesOver p P
  let := Localization.AtPrime.algebraOfLiesOver p (P.map (e : S →+* T))
  rw [inertiaDeg_eq p P, inertiaDeg_eq p (P.map (e : S →+* T))]
  exact (residueFieldAlgEquiv' p P (P.map (e : S →+* T)) e hP').toLinearEquiv.finrank_eq.symm

/-- Going up along a flat integral extension `S → T` keeps track of ramification: every maximal
ideal `Q` of `S` lies under a maximal ideal `P` of `T` whose ramification index over `R` is
divisible by that of `Q`. -/
theorem exists_isMaximal_liesOver_ramificationIdx_dvd (R : Type*) {S T : Type*} [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra S T] [Algebra R T] [IsScalarTower R S T]
    [Algebra.IsIntegral S T] [FaithfulSMul S T] [Module.Flat S T] (Q : Ideal S) [Q.IsMaximal] :
    ∃ P : Ideal T, P.IsMaximal ∧ P.LiesOver Q ∧ Q.ramificationIdx R ∣ P.ramificationIdx R := by
  obtain ⟨P, _, _⟩ := exists_maximal_ideal_liesOver_of_isIntegral (S := T) Q
  exact ⟨P, ‹_›, ‹_›, ramificationIdx_below_dvd Q P⟩

end Ideal
