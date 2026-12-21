/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Submonoid.Iterate
public import TauCeti.RingTheory.DeltaRing.Localization
public import TauCeti.RingTheory.Localization.Jacobson
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Localizing a δ-ring along the characteristic-p locus

Inverting a submonoid `S` in a δ-ring need not preserve its δ-structure. If we also localize
along `V(I)` for an ideal `I` containing `p`, the result always has a unique compatible
δ-structure. The ring is modeled by any localization at `S.addIdeal I`, equivalently by
inverting the elements of `S⁻¹A` that are units modulo `I`
(`IsLocalization.isLocalization_unitsMod_of_addIdeal`).

* `IsFrobeniusLift.addIdeal_iterateClosure_eq` shows that first adjoining all Frobenius
  iterates to the denominators gives exactly the same submonoid after adding `I`.
* `isUnit_algebraMap_frobenius_of_mem_jacobson` supplies the input to
  `TauCeti.DeltaRing.localization` for any localization with `p` in its Jacobson radical.
* `existsUnique_isDeltaMap_lift_addIdeal` gives initiality among δ-algebras inverting `S`
  and sending `I` into the Jacobson radical.

## References

* Bhatt and Scholze, *Prisms and prismatic cohomology*, Lemma 2.15 and Remark 2.16.
-/

public section

namespace TauCeti.DeltaRing

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B]
  {I : Ideal A} {S : Submonoid A}

namespace IsFrobeniusLift

variable {φ : A →+* A}

/-- In a target with `p` in the Jacobson radical, the image of `φ x` is a unit exactly
when the image of `x` is. No Frobenius lift on the target is needed. -/
theorem isUnit_map_iff (hφ : IsFrobeniusLift p φ) (f : A →+* B)
    (hJ : (p : B) ∈ Ring.jacobson B) (x : A) : IsUnit (f (φ x)) ↔ IsUnit (f x) := by
  by_cases hp : p = 0
  · have h : (1 : A) = 0 := by simpa [hp] using hφ.dvd_sub_pow 0
    have := subsingleton_of_zero_eq_one h.symm
    rw [Subsingleton.elim (φ x) x]
  obtain ⟨y, hy⟩ := (isFrobeniusLift_iff_exists φ).mp hφ x
  rw [hy, map_add, map_pow, map_mul, map_natCast,
    Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right _ _ hJ), isUnit_pow_iff hp]

/-- Frobenius saturation does not affect the denominators after localization along
`V(I)` for any ideal containing `p`. This holds for an ordinary Frobenius lift. -/
theorem addIdeal_iterateClosure_eq (hφ : IsFrobeniusLift p φ) (S : Submonoid A)
    (hp : (p : A) ∈ I) : (S.iterateClosure φ).addIdeal I = S.addIdeal I := by
  have h : S.iterateClosure φ ≤ S.addIdeal I := by
    refine (S.iterateClosure_le_iff φ).mpr fun n x hx ↦
      Submonoid.mem_addIdeal.mpr ⟨x ^ p ^ n, S.pow_mem hx _, ?_⟩
    exact I.mem_of_dvd (dvd_pow_apply_sub_pow_pow hφ.dvd_sub_pow n x) hp
  exact le_antisymm ((Submonoid.addIdeal_mono h).trans (S.addIdeal_addIdeal I).le)
    (Submonoid.addIdeal_mono (S.le_iterateClosure φ))

end IsFrobeniusLift

variable [Fact p.Prime] [DeltaRing p A] [Algebra A B]

/-- When `p` lies in the radical of a localization, the images of the Frobenius transforms
of all denominators are units. Pass this proof to `localization` to extend δ. -/
theorem isUnit_algebraMap_frobenius_of_mem_jacobson [IsLocalization S B]
    (hJ : (p : B) ∈ Ring.jacobson B) (s : S) :
    IsUnit (algebraMap A B (frobenius p A s)) :=
  ((isFrobeniusLift_frobenius p A).isUnit_map_iff (algebraMap A B) hJ s).mpr
    (IsLocalization.map_units B s)

/-- The unique δ-structure extending that on `A` after inverting `S` and localizing
along `V(I)`, for `p ∈ I`. -/
theorem existsUnique_isDeltaMap_algebraMap_addIdeal (S : Submonoid A) (B : Type*)
    [CommRing B] [Algebra A B] [IsLocalization (S.addIdeal I) B] (hI : (p : A) ∈ I) :
    ∃! _ : DeltaRing p B, IsDeltaMap p (algebraMap A B) :=
  (existsUnique_isDeltaMap_algebraMap_iff (S.addIdeal I) B).mpr
    (isUnit_algebraMap_frobenius_of_mem_jacobson
      (IsLocalization.natCast_mem_jacobson_of_addIdeal S B hI))

variable [DeltaRing p B] {C : Type*} [CommRing C] [DeltaRing p C]

/-- The universal property among δ-rings. Once the localization has a compatible
δ-structure, the factorization only requires the target to invert `S` and send `I` into
its Jacobson radical. The underlying map is the ordinary localization lift. -/
theorem existsUnique_isDeltaMap_lift_addIdeal (S : Submonoid A)
    [IsLocalization (S.addIdeal I) B] (hi : IsDeltaMap p (algebraMap A B))
    {f : A →+* C} (hf : IsDeltaMap p f) (hS : ∀ s : S, IsUnit (f s))
    (hI : I.map f ≤ Ring.jacobson C) :
    ∃! g : B →+* C, IsDeltaMap p g ∧ g.comp (algebraMap A B) = f := by
  have hu := f.isUnit_of_mem_addIdeal hI hS
  refine ⟨IsLocalization.lift hu, ⟨isDeltaMap_lift hi hf hu, IsLocalization.lift_comp hu⟩, ?_⟩
  intro g hg
  exact IsLocalization.ringHom_ext (S.addIdeal I) (hg.2.trans (IsLocalization.lift_comp hu).symm)

end TauCeti.DeltaRing
