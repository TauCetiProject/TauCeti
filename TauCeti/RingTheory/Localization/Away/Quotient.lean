/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Richard Eager
-/
module

public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.Ideal
import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Operations
import TauCeti.RingTheory.Localization.Tower
import TauCeti.RingTheory.Localization.Away.Basic

/-!
# Away localizations of quotients

Let `B → A` be a surjective algebra map from a commutative ring `B`, and let `T` be a localization
of `A` away from the image of `b ∈ B`. Then `T` is already a localization of `B` away from `b` if
and only if every element of `ker (B → A)` is annihilated by some power of `b`.

In the other direction, localization away from an element commutes with quotients: if `S` is a
localization of `R` away from `f`, then `S ⧸ I S` is a localization of `R ⧸ I` away from the
image of `f`.

If `L` is a localization of `A ⧸ I` away from the image of `f`, algebra maps out of `L` are the
algebra maps out of `A` that kill `I` and send `f` to a unit. For `A` a polynomial ring this
describes the points of the locus where the equations in `I` hold and `f` is invertible.

Combining a surjective comparison modulo an ideal with localization lifts primes: if `φ : R →+* R'`
and `π : R' →+* Q` have `π ∘ φ` surjective with kernel contained in the radical of `(f)`, then a
prime of `R` containing `f` lifts through `Q` to `R'`, and a prime avoiding `f` comes from `R_f`,
a localization of `R` away from `f`.

## Main results

* `IsLocalization.Away.iff_exists_pow_mul_eq_zero_of_surjective`: a localization of `A` away from
  the image of `b` is a localization of `B` away from `b` if and only if every element of
  `ker (B → A)` is killed by a power of `b`.
* `IsLocalization.Away.quotient`: `S ⧸ I S` is a localization of `R ⧸ I` away from the image of
  `f` whenever `S` is a localization of `R` away from `f`.
* `Ideal.algebraMap_quotient_away_mk_eq_zero_iff`: the class of `r` vanishes after inverting
  the class of `f` if and only if some power of `f` takes `r` into the ideal.
* `IsLocalization.Away.quotientAlgHomEquiv`: algebra maps out of a localization of `A ⧸ I` away from
  the image of `f` are the algebra maps out of `A` that kill `I` and invert `f`.
* `TauCeti.exists_isPrime_comap_eq_of_surjective_comp`: if `π ∘ φ : R →+* Q` is surjective with
  kernel contained in the radical of `(f)`, then every prime of `R` comes from a prime of `R'` or
  of `R_f`.

## References

* [The Stacks Project, Section 15.93](https://stacks.math.columbia.edu/tag/0BNI), Lemma 15.93.3.
-/

public section

/-- Let `B → A` be a surjective algebra map from a commutative ring `B`, and let `T` be a
localization of `A` away from the image of `b ∈ B`. Then `T` is a localization of `B` away from `b`
if and only if every element of `ker (B → A)` is annihilated by some power of `b`. -/
theorem IsLocalization.Away.iff_exists_pow_mul_eq_zero_of_surjective {B A T : Type*}
    [CommRing B] [CommSemiring A] [CommSemiring T] [Algebra B A] [Algebra A T] [Algebra B T]
    [IsScalarTower B A T] (hBA : Function.Surjective (algebraMap B A)) {b : B}
    [IsLocalization.Away (algebraMap B A b) T] :
    IsLocalization.Away b T ↔ ∀ x ∈ RingHom.ker (algebraMap B A), ∃ n : ℕ, b ^ n * x = 0 :=
  (IsLocalization.iff_exists_mul_eq_zero_of_surjective (Submonoid.powers b) hBA).trans <| by
    simp [Submonoid.mem_powers_iff]

/-- Localization away from an element commutes with quotients: if `S` is a localization of `R`
away from `f`, then `S ⧸ I S` is a localization of `R ⧸ I` away from the image of `f`. -/
instance IsLocalization.Away.quotient {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : R) [IsLocalization.Away f S] (I : Ideal R) :
    IsLocalization.Away (Ideal.Quotient.mk I f) (S ⧸ I.map (algebraMap R S)) := by
  have := (inferInstance : IsLocalization
    (Algebra.algebraMapSubmonoid (R ⧸ I) (Submonoid.powers f)) (S ⧸ I.map (algebraMap R S)))
  rwa [Algebra.algebraMapSubmonoid, Submonoid.map_powers] at this

/-- A class vanishes on a principal open exactly when some power of the defining
element takes its representative into the ideal. -/
theorem Ideal.algebraMap_quotient_away_mk_eq_zero_iff {R : Type*} [CommRing R]
    (I : Ideal R) (x r : R)
    {S : Type*} [CommSemiring S] [Algebra (R ⧸ I) S] [IsLocalization.Away (Quotient.mk I x) S] :
    algebraMap (R ⧸ I) S (Quotient.mk I r) = 0 ↔
      ∃ n : ℕ, x ^ n * r ∈ I := by
  rw [IsLocalization.map_eq_zero_iff (.powers (Quotient.mk I x))]
  simp only [Subtype.exists, Submonoid.mem_powers_iff, exists_prop, exists_exists_eq_and,
    ← map_pow, ← map_mul, Quotient.eq_zero_iff_mem]

section Points

variable {k A L S : Type*} [CommSemiring k] [CommRing A] [Algebra k A] (I : Ideal A) (f : A)
  [CommRing L] [Algebra k L] [Algebra (A ⧸ I) L] [IsScalarTower k (A ⧸ I) L]
  [IsLocalization.Away (Ideal.Quotient.mk I f) L] [Semiring S] [Algebra k S]

/-- **Points of a basic open of a closed subscheme.** If `L` is a localization of `A ⧸ I` away from
the image of `f`, then the algebra maps out of `L` are the algebra maps `φ` out of `A` that kill `I`
and send `f` to a unit. The target need not be commutative. -/
noncomputable def IsLocalization.Away.quotientAlgHomEquiv :
    (L →ₐ[k] S) ≃ {φ : A →ₐ[k] S // I ≤ RingHom.ker (φ : A →+* S) ∧ IsUnit (φ f)} :=
  (algHomEquiv (Ideal.Quotient.mk I f)).trans <|
    ((Ideal.Quotient.liftₐEquiv k I).symm.subtypeEquiv fun φ ↦ by
      simp [Ideal.Quotient.liftₐEquiv_symm_apply]).trans <|
    Equiv.subtypeSubtypeEquivSubtypeInter _ fun φ : A →ₐ[k] S ↦ IsUnit (φ f)

variable {I f}

/-- `IsLocalization.Away.quotientAlgHomEquiv` restricts an algebra map to `A`. -/
@[simp]
theorem IsLocalization.Away.coe_quotientAlgHomEquiv_apply (g : L →ₐ[k] S) (x : A) :
    (quotientAlgHomEquiv I f g).val x = g (algebraMap (A ⧸ I) L (Ideal.Quotient.mk I x)) := by
  simp [quotientAlgHomEquiv]

/-- The algebra map out of `L` attached to `φ` restricts to `φ` on `A`. -/
@[simp]
theorem IsLocalization.Away.quotientAlgHomEquiv_symm_apply_algebraMap_mk
    (φ : {φ : A →ₐ[k] S // I ≤ RingHom.ker (φ : A →+* S) ∧ IsUnit (φ f)}) (x : A) :
    (quotientAlgHomEquiv (L := L) I f).symm φ (algebraMap (A ⧸ I) L (Ideal.Quotient.mk I x)) =
      φ.val x := by
  rw [← coe_quotientAlgHomEquiv_apply (f := f), Equiv.apply_symm_apply]

end Points

namespace TauCeti

/-- Let `φ : R →+* R'` and `π : R' →+* Q` be ring homomorphisms such that `π ∘ φ` is surjective
with kernel contained in the radical of `(f)`. Then each prime `p` of `R` is the contraction of
a prime ideal of `R'` or of a localization `R₂` of `R` away from `f`. If `f ∈ p`, then `p` contains
`ker (π ∘ φ)` and lifts through `Q` to `R'`. Otherwise, `p` lifts to `R₂`.

For commutative rings, this gives the joint surjectivity of `Spec R' → Spec R` and
`Spec R_f → Spec R` in the setting of Stacks, Lemma 15.93.3. -/
theorem exists_isPrime_comap_eq_of_surjective_comp {R R' Q R₂ : Type*} [CommRing R]
    [Semiring R'] [Semiring Q] [CommSemiring R₂] [Algebra R R₂]
    {φ : R →+* R'} {π : R' →+* Q} (f : R) [IsLocalization.Away f R₂]
    (hsurj : Function.Surjective (π.comp φ))
    (hker : RingHom.ker (π.comp φ) ≤ (Ideal.span {f}).radical)
    (p : Ideal R) [p.IsPrime] :
    (∃ P : Ideal R', P.IsPrime ∧ P.comap φ = p) ∨
      ∃ P : Ideal R₂, P.IsPrime ∧ P.comap (algebraMap R R₂) = p := by
  by_cases hf : f ∈ p
  · left
    have hkerp : RingHom.ker (π.comp φ) ≤ p := hker.trans <|
      (Ideal.radical_mono ((Ideal.span_singleton_le_iff_mem p).mpr hf)).trans
        ‹p.IsPrime›.radical.le
    have hprime : (p.map (π.comp φ)).IsPrime :=
      Ideal.isPrime_map_of_surjective hsurj hkerp
    refine ⟨(p.map (π.comp φ)).comap π, hprime.comap π, ?_⟩
    rw [Ideal.comap_comap, Ideal.comap_map_eq_sup_ker_of_surjective hsurj, sup_eq_left.mpr hkerp]
  · right
    have hd : Disjoint (Submonoid.powers f : Set R) p :=
      (Ideal.disjoint_powers_iff_notMem_of_isPrime f).mpr hf
    exact ⟨_, IsLocalization.isPrime_of_isPrime_disjoint _ R₂ p ‹_› hd,
      IsLocalization.under_map_of_isPrime_disjoint _ R₂ ‹_› hd⟩

end TauCeti
