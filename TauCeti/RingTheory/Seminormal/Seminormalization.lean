/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import TauCeti.RingTheory.Seminormal.Closure

/-!
# The seminormalization of a commutative ring

The seminormalization of a commutative ring `A` is the seminormal closure of the image of `A` in the
product of the residue fields at all prime ideals of `A`. It is a seminormal ring, and each ring
homomorphism from `A` to a seminormal ring factors uniquely through it.

## Main definitions

* `TauCeti.Seminormalization`: the seminormalization of a commutative ring.
* `TauCeti.Seminormalization.of`: the canonical map from a ring to its seminormalization.
* `TauCeti.Seminormalization.lift`: the universal property, as an equivalence between ring
  homomorphisms `A →+* B` and `Seminormalization A →+* B` for seminormal `B`.
* `TauCeti.Seminormalization.map`: the map that a ring homomorphism induces.

## Main results

* The seminormalization of a commutative ring is seminormal.
* `TauCeti.Seminormalization.ker_of`: the kernel of the canonical map is the nilradical.
* `TauCeti.Seminormalization.hom_ext`: two ring homomorphisms from the seminormalization of `A` to a
  reduced ring are equal when they agree on `A`.
* `TauCeti.Seminormalization.existsUnique_comp_of_eq`: each ring homomorphism from `A` to a
  seminormal ring factors uniquely through the seminormalization of `A`.
* `TauCeti.Seminormalization.of_bijective_iff`: the canonical map is bijective exactly when the ring
  is seminormal.

## References

* [Stacks, Tag 0EUR](https://stacks.math.columbia.edu/tag/0EUR).
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory, II: Imperfect period rings*,
  Definition 1.4.1.
-/

public section

namespace TauCeti

universe u

/-- The seminormalization of a commutative ring `A`: the seminormal closure of the image of `A` in
the product of its residue fields. -/
def Seminormalization (A : Type u) [CommRing A] : Type u :=
  Subring.seminormalClosure (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)).range

namespace Seminormalization

variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

noncomputable instance : CommRing (Seminormalization A) :=
  inferInstanceAs (CommRing (Subring.seminormalClosure
    (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)).range))

instance : IsSeminormalRing (Seminormalization A) :=
  Subring.isSeminormalRing_seminormalClosure
    (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)).range

variable (A) in
/-- The canonical map from a commutative ring to its seminormalization. -/
noncomputable def of : A →+* Seminormalization A :=
  (Subring.inclusion (Subring.seminormalClosure.le_closure _)).comp
    (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)).rangeRestrict

/-- Two ring homomorphisms from the seminormalization of `A` to a reduced ring are equal when they
agree on `A`. -/
@[ext]
theorem hom_ext {R : Type*} [Ring R] [IsReduced R] {f g : Seminormalization A →+* R}
    (h : f.comp (of A) = g.comp (of A)) : f = g :=
  Subring.seminormalClosure_hom_ext <|
    (RingHom.cancel_right (algebraMap A
      (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)).rangeRestrict_surjective).1 h

private theorem ker_algebraMap :
    RingHom.ker (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)) = nilradical A := by
  ext x
  rw [RingHom.mem_ker, mem_nilradical, nilpotent_iff_mem_prime]
  exact ⟨fun hx J _ ↦ Ideal.algebraMap_residueField_eq_zero.1 (congrFun hx ⟨J, ‹_›⟩),
    fun hx ↦ funext fun p ↦ Ideal.algebraMap_residueField_eq_zero.2 (hx _ p.isPrime)⟩

private theorem algebraMap_injective [IsReduced A] :
    Function.Injective (algebraMap A (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField)) :=
  (RingHom.injective_iff_ker_eq_bot _).2 (ker_algebraMap.trans (nilradical_eq_zero A))

variable (A) in
/-- The canonical map from a commutative ring to its seminormalization has the nilradical as its
kernel. -/
theorem ker_of : RingHom.ker (of A) = nilradical A :=
  (RingHom.ker_comp_of_injective _ (Subring.inclusion_injective _)).trans <|
    (RingHom.ker_rangeRestrict _).trans ker_algebraMap

/-- The map that `f : A →+* B` induces between the products of the residue fields. -/
private noncomputable def piMap (f : A →+* B) :
    (∀ p : PrimeSpectrum A, p.asIdeal.ResidueField) →+*
      ∀ q : PrimeSpectrum B, q.asIdeal.ResidueField :=
  RingHom.pi fun q ↦
    (Ideal.ResidueField.map (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl).comp
      (Pi.evalRingHom _ (PrimeSpectrum.comap f q))

private theorem piMap_algebraMap (f : A →+* B) (a : A) :
    piMap f (algebraMap A _ a) = algebraMap B _ (f a) :=
  funext fun q ↦
    Ideal.ResidueField.map_algebraMap (PrimeSpectrum.comap f q).asIdeal q.asIdeal f rfl a

private theorem seminormalClosure_le_comap_piMap [IsSeminormalRing B] (f : A →+* B) :
    Subring.seminormalClosure (algebraMap A _).range ≤
      (algebraMap B _).range.comap (piMap f) := by
  refine ClosureOperator.closure_min ?_ (Subring.isClosed_seminormalClosure_comap
    (RingHom.isClosed_seminormalClosure_range algebraMap_injective) _)
  rintro _ ⟨a, rfl⟩
  exact ⟨f a, (piMap_algebraMap f a).symm⟩

/-- A reduced commutative ring is isomorphic to its image in the product of its residue fields. -/
private noncomputable def rangeEquiv (B : Type*) [CommRing B] [IsReduced B] :
    B ≃+* (algebraMap B (∀ q : PrimeSpectrum B, q.asIdeal.ResidueField)).range :=
  RingEquiv.ofLeftInverse (Function.leftInverse_invFun algebraMap_injective)

/-- The extension of `f : A →+* B` to the seminormalization of `A`. -/
private noncomputable def liftHom [IsSeminormalRing B] (f : A →+* B) :
    Seminormalization A →+* B :=
  (rangeEquiv B).symm.toRingHom.comp ((piMap f).restrict _ _ (seminormalClosure_le_comap_piMap f))

private theorem liftHom_comp_of [IsSeminormalRing B] (f : A →+* B) :
    (liftHom f).comp (of A) = f := by
  ext a
  have h : (piMap f).restrict _ _ (seminormalClosure_le_comap_piMap f) (of A a) =
      rangeEquiv B (f a) :=
    Subtype.ext (piMap_algebraMap f a)
  exact (rangeEquiv B).symm_apply_eq.2 h

/-- The universal property of the seminormalization: each ring homomorphism from `A` to a seminormal
ring `B` extends uniquely to the seminormalization of `A`. -/
noncomputable def lift [IsSeminormalRing B] : (A →+* B) ≃ (Seminormalization A →+* B) where
  toFun := liftHom
  invFun g := g.comp (of A)
  left_inv := liftHom_comp_of
  right_inv _ := hom_ext (liftHom_comp_of _)

@[simp]
theorem lift_symm_apply [IsSeminormalRing B] (g : Seminormalization A →+* B) :
    lift.symm g = g.comp (of A) :=
  (rfl)

@[simp]
theorem lift_comp_of [IsSeminormalRing B] (f : A →+* B) : (lift f).comp (of A) = f :=
  lift.symm_apply_apply f

@[simp]
theorem lift_of [IsSeminormalRing B] (f : A →+* B) (a : A) : lift f (of A a) = f a :=
  RingHom.congr_fun (lift_comp_of f) a

/-- Each ring homomorphism from `A` to a seminormal ring factors uniquely through the
seminormalization of `A`. -/
theorem existsUnique_comp_of_eq [IsSeminormalRing B] (f : A →+* B) :
    ∃! g : Seminormalization A →+* B, g.comp (of A) = f :=
  lift.symm.bijective.existsUnique f

/-- The canonical map from a commutative ring to its seminormalization is bijective exactly when the
ring is seminormal. -/
theorem of_bijective_iff : Function.Bijective (of A) ↔ IsSeminormalRing A := by
  refine ⟨fun h ↦ .of_equiv (RingEquiv.ofBijective (of A) h).symm.toMulEquiv, fun _ ↦ ?_⟩
  have h : (of A).comp (lift (.id A)) = .id _ := hom_ext (by ext; simp)
  exact Function.bijective_iff_has_inverse.2
    ⟨lift (.id A), fun a ↦ by simp, fun x ↦ RingHom.congr_fun h x⟩

/-- The ring homomorphism between seminormalizations that `f : A →+* B` induces. -/
noncomputable def map (f : A →+* B) : Seminormalization A →+* Seminormalization B :=
  lift ((of B).comp f)

@[simp]
theorem map_comp_of (f : A →+* B) : (map f).comp (of A) = (of B).comp f :=
  lift_comp_of _

@[simp]
theorem map_of (f : A →+* B) (a : A) : map f (of A a) = of B (f a) :=
  lift_of _ a

@[simp]
theorem map_id : map (.id A) = .id (Seminormalization A) :=
  hom_ext (by ext; simp)

theorem map_comp (g : B →+* C) (f : A →+* B) : map (g.comp f) = (map g).comp (map f) :=
  hom_ext (by ext; simp)

@[simp]
theorem lift_comp_map [IsSeminormalRing C] (g : B →+* C) (f : A →+* B) :
    (lift g).comp (map f) = lift (g.comp f) :=
  hom_ext (by ext; simp)

end Seminormalization

end TauCeti
