/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.FieldTheory.Perfect
public import Mathlib.RingTheory.Etale.Weakly
import Mathlib.Algebra.Algebra.Epi
import Mathlib.RingTheory.Flat.EquationalCriterion
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.RingHom.Flat

/-!
# The relative Frobenius of a weakly étale algebra

For a weakly étale algebra `B` over a ring `A` of prime characteristic `p`, the square formed
by the Frobenius maps of `A` and `B` is a pushout, that is, the relative Frobenius
`B ⊗[A, Frob] A → B` is an isomorphism. In particular a weakly étale algebra over a perfect ring
is perfect.

The argument: a weakly étale ring map of characteristic `p` which has nil kernel, and such that
every element of the target has a `p`-power in the image, is bijective.

## Main results

* `Algebra.WeaklyEtale.of_restrictScalars_weaklyEtale`: an algebra map between weakly étale
  algebras is weakly étale.
* `Algebra.WeaklyEtale.bijective_algebraMap_of_pow_mem_range`: the criterion for bijectivity.
* `Algebra.WeaklyEtale.isPushout_frobenius`: the relative Frobenius is an isomorphism.
* `Algebra.WeaklyEtale.perfectRing`: weakly étale algebras over perfect rings are perfect.

## References

* [Stacks Project, Tags 092L and 0F6W](https://stacks.math.columbia.edu/tag/0F6W)
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u

namespace Algebra.WeaklyEtale

/-- A flat surjective ring map is weakly étale. -/
theorem of_surjective_weaklyEtale (R S : Type*) [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S]
    (h : Function.Surjective (algebraMap R S)) : WeaklyEtale R S := by
  have : Algebra.IsEpi R S := Algebra.isEpi_of_surjective_algebraMap R S h
  refine ⟨‹_›, RingHom.Flat.of_bijective ⟨Algebra.IsEpi.injective_lift_mul, fun s ↦ ?_⟩⟩
  exact ⟨s ⊗ₜ 1, by simp⟩

/-- An algebra map between weakly étale `R`-algebras is weakly étale. -/
@[stacks 092L]
theorem of_restrictScalars_weaklyEtale (R S T : Type u) [CommRing R] [CommRing S] [CommRing T]
    [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
    [WeaklyEtale R S] [WeaklyEtale R T] :
    WeaklyEtale S T := by
  -- Factor `S → T` as the base change `S → S ⊗[R] T` followed by the multiplication map.
  let m : S ⊗[R] T →ₐ[S] T := (Algebra.TensorProduct.lid S T).toAlgHom.comp
    (Algebra.TensorProduct.mapOfCompatibleSMul S R S S T)
  let := m.toRingHom.toAlgebra
  have : IsScalarTower S (S ⊗[R] T) T := .of_algHom m
  have hm : m.toRingHom.Flat :=
    .comp (RingHom.Flat.mapOfCompatibleSMul S T (WeaklyEtale.flat_lmul' R S))
      (.of_bijective (Algebra.TensorProduct.lid S T).bijective)
  have : Module.Flat (S ⊗[R] T) T := hm
  have : WeaklyEtale (S ⊗[R] T) T := of_surjective_weaklyEtale _ _ fun t ↦
    ⟨1 ⊗ₜ t, by simp [RingHom.algebraMap_toAlgebra, m]⟩
  exact .trans S (S ⊗[R] T) T

/-- A flat surjective ring map with nil kernel is injective. -/
private theorem injective_of_flat_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [Module.Flat R S] (h : Function.Surjective (algebraMap R S))
    (hker : ∀ x, algebraMap R S x = 0 → IsNilpotent x) :
    Function.Injective (algebraMap R S) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨k, a, y, h1, h2⟩ := Module.Flat.isTrivialRelation_of_sum_smul_eq_zero (R := R)
    (M := S) (f := fun _ : Unit ↦ x) (x := fun _ ↦ 1) (by simp [Algebra.smul_def, hx])
  choose c hc using fun j ↦ h (y j)
  have hu : algebraMap R S (∑ j, a () j * c j) = 1 := by
    simp [h1 (), Algebra.smul_def, hc]
  have hunit : IsUnit (∑ j, a () j * c j) := by
    simpa using (hker (1 - ∑ j, a () j * c j) (by simp [hu])).isUnit_one_sub
  refine hunit.mul_left_eq_zero.1 ?_
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have := h2 j
  simp only [Finset.univ_unique, PUnit.default_eq_unit, Finset.sum_singleton] at this
  rw [← mul_assoc, this, zero_mul]

/-- A weakly étale ring map of prime characteristic `p` with nil kernel, such that every element
of the target has a `p`-power in the image, is bijective. -/
theorem bijective_algebraMap_of_pow_mem_range {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [WeaklyEtale R S] (p : ℕ) [Fact p.Prime] [CharP R p]
    (hker : ∀ x, algebraMap R S x = 0 → IsNilpotent x)
    (hpow : ∀ s : S, ∃ n, s ^ p ^ n ∈ (algebraMap R S).range) :
    Function.Bijective (algebraMap R S) := by
  have hp : p.Prime := Fact.out
  have h0 : (p : S ⊗[R] S) = 0 := by
    rw [← map_natCast (algebraMap R (S ⊗[R] S)), CharP.cast_eq_zero, map_zero]
  -- The kernel of the multiplication map is nil.
  have hmul : KaehlerDifferential.ideal R S ≤ nilradical (S ⊗[R] S) := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨n, r, hr⟩ := hpow s
    have hs : ((1 : S) ⊗ₜ[R] s) ^ p ^ n = (s ⊗ₜ[R] (1 : S)) ^ p ^ n := by
      simp only [Algebra.TensorProduct.tmul_pow, one_pow, ← hr, Algebra.algebraMap_eq_smul_one,
        TensorProduct.smul_tmul]
    obtain ⟨z, hz⟩ := (Commute.all ((1 : S) ⊗ₜ[R] s - s ⊗ₜ[R] 1)
      (s ⊗ₜ[R] (1 : S))).exists_add_pow_prime_pow_eq hp n
    rw [sub_add_cancel, hs, h0] at hz
    exact ⟨p ^ n, by simpa using hz⟩
  -- Hence the multiplication map is injective, so `S` is an epimorphic `R`-algebra.
  have : Algebra.IsEpi R S := by
    let := (Algebra.TensorProduct.lmul' R (S := S)).toRingHom.toAlgebra
    have : Module.Flat (S ⊗[R] S) S := WeaklyEtale.flat_lmul' R S
    exact ⟨injective_of_flat_of_surjective (R := S ⊗[R] S) (S := S)
      (fun s ↦ ⟨s ⊗ₜ 1, by simp [RingHom.algebraMap_toAlgebra]⟩) fun x hx ↦ hmul hx⟩
  -- The map is surjective on spectra, hence faithfully flat.
  have : Algebra.IsIntegral R S := ⟨fun s ↦ by
    obtain ⟨n, r, hr⟩ := hpow s
    exact .of_pow (pow_pos hp.pos n) (hr ▸ isIntegral_algebraMap)⟩
  have : Module.FaithfullyFlat R S := .of_comap_surjective fun q ↦ by
    obtain ⟨Q, -, hQ, hQq⟩ := Ideal.exists_ideal_over_prime_of_isIntegral q.asIdeal
      (⊥ : Ideal S) fun x hx ↦
        nilradical_le_prime q.asIdeal (hker x (by simpa using hx))
    exact ⟨⟨Q, hQ⟩, PrimeSpectrum.ext hQq⟩
  -- A faithfully flat epimorphism is an isomorphism.
  refine (Module.FaithfullyFlat.lTensor_bijective_iff_bijective R S (Algebra.linearMap R S)).1 ?_
  have hm : Function.Bijective (Algebra.TensorProduct.lmul' R (S := S)) :=
    ⟨Algebra.IsEpi.injective_lift_mul, fun s ↦ ⟨s ⊗ₜ 1, by simp⟩⟩
  refine (Function.Bijective.of_comp_iff' hm _).1 ?_
  convert (_root_.TensorProduct.rid R S).bijective using 1
  refine funext fun x ↦ ?_
  induction x with
  | tmul s r => simp [Algebra.smul_def, mul_comm]
  | add x y hx hy => simp_all

/-- Weakly étale ring maps are stable under cobase change. -/
private theorem of_isPushout {R S T P : Type u} [CommRing R] [CommRing S] [CommRing T]
    [CommRing P] [Algebra R S] [Algebra R T] [Algebra T P] [WeaklyEtale R S]
    {g : S →+* P}
    (h : CategoryTheory.IsPushout (CommRingCat.ofHom (algebraMap R T))
      (CommRingCat.ofHom (algebraMap R S))
      (CommRingCat.ofHom (algebraMap T P)) (CommRingCat.ofHom g)) : WeaklyEtale T P := by
  have h' := CommRingCat.isPushout_tensorProduct R T S
  let e := (h'.isoIsPushout _ _ h).commRingCatIsoToRingEquiv
  let := e.toRingHom.toAlgebra
  have : IsScalarTower T (T ⊗[R] S) P := .of_algebraMap_eq fun t ↦
    (ConcreteCategory.congr_hom (h'.inl_isoIsPushout_hom _ _ h) t).symm
  have : Module.Flat (T ⊗[R] S) P := RingHom.Flat.of_bijective e.bijective
  have : WeaklyEtale (T ⊗[R] S) P := of_surjective_weaklyEtale _ _ e.surjective
  exact .trans T (T ⊗[R] S) P

variable (A B : Type u) [CommRing A] [CommRing B] [Algebra A B] [WeaklyEtale A B]
  (p : ℕ) [Fact p.Prime]

/-- **The relative Frobenius of a weakly étale algebra is an isomorphism**: the square formed by
the Frobenius maps of `A` and `B` is a pushout. -/
@[stacks 0F6W]
theorem isPushout_frobenius [CharP A p] [CharP B p] :
    CategoryTheory.IsPushout (CommRingCat.ofHom (frobenius A p))
      (CommRingCat.ofHom (algebraMap A B))
      (CommRingCat.ofHom (algebraMap A B)) (CommRingCat.ofHom (frobenius B p)) := by
  have w : CommRingCat.ofHom (frobenius A p) ≫ CommRingCat.ofHom (algebraMap A B) =
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (frobenius B p) :=
    CommRingCat.hom_ext (RingHom.ext (RingHom.map_frobenius _ p))
  have h := CategoryTheory.IsPushout.of_hasPushout (CommRingCat.ofHom (frobenius A p))
    (CommRingCat.ofHom (algebraMap A B))
  set P := pushout (CommRingCat.ofHom (frobenius A p)) (CommRingCat.ofHom (algebraMap A B))
  let d : P ⟶ .of B := h.desc _ _ w
  let := (pushout.inl _ _ : CommRingCat.of A ⟶ P).hom.toAlgebra
  have : WeaklyEtale A P := by
    let := (frobenius A p).toAlgebra
    exact of_isPushout (R := A) (S := B) (T := A) h
  let := d.hom.toAlgebra
  have : IsScalarTower A P B := .of_algebraMap_eq fun a ↦
    (ConcreteCategory.congr_hom (h.inl_desc _ _ w) a).symm
  have : WeaklyEtale P B := of_restrictScalars_weaklyEtale A P B
  have hd : Function.Bijective d.hom := by
    rcases subsingleton_or_nontrivial P with _ | _
    · have : Subsingleton B := subsingleton_of_zero_eq_one <| by
        rw [← map_zero d.hom, ← map_one d.hom, Subsingleton.elim (0 : P) 1]
      exact ⟨Function.injective_of_subsingleton _, fun b ↦ ⟨0, Subsingleton.elim _ _⟩⟩
    have : CharP P p := (CharP.charP_iff_prime_eq_zero Fact.out).2 <| by
      rw [← map_natCast (algebraMap A P), CharP.cast_eq_zero, map_zero]
    have hinl : pushout.inl _ _ ≫ d = CommRingCat.ofHom (algebraMap A B) := h.inl_desc _ _ w
    have hinr : pushout.inr _ _ ≫ d = CommRingCat.ofHom (frobenius B p) := h.inr_desc _ _ w
    -- The relative Frobenius followed by the second coprojection is the Frobenius of `P`.
    have hP : d ≫ pushout.inr _ _ = CommRingCat.ofHom (frobenius P p) := by
      refine h.hom_ext ?_ ?_
      · rw [reassoc_of% hinl, ← h.w]
        exact CommRingCat.hom_ext (RingHom.ext (RingHom.map_frobenius _ p))
      · rw [reassoc_of% hinr]
        exact CommRingCat.hom_ext (RingHom.ext (RingHom.map_frobenius _ p))
    refine bijective_algebraMap_of_pow_mem_range (R := P) (S := B) p (fun x hx ↦ ⟨p, ?_⟩)
      fun s ↦ ⟨1, (pushout.inr _ _ : CommRingCat.of B ⟶ P).hom s, ?_⟩
    · have := ConcreteCategory.congr_hom hP x
      simp only [CommRingCat.comp_apply] at this
      rw [show d x = 0 from hx, map_zero] at this
      exact this.symm
    · rw [pow_one]
      exact ConcreteCategory.congr_hom hinr s
  have : IsIso d := (ConcreteCategory.isIso_iff_bijective d).2 hd
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso d) (by simp) (by simp)
    (by simp [d]) (by simp [d])

/-- A weakly étale algebra over a perfect ring is perfect. -/
theorem perfectRing [CharP A p] [CharP B p] [PerfectRing A p] : PerfectRing B p := by
  have : IsIso (CommRingCat.ofHom (frobenius A p)) :=
    (frobeniusEquiv A p).toCommRingCatIso.isIso_hom
  have := (isPushout_frobenius A B p).isIso_inr_of_isIso
  exact ⟨ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (frobenius B p))⟩

end Algebra.WeaklyEtale
