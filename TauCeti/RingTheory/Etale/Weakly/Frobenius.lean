/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import TauCeti.RingTheory.Etale.Weakly.Basic
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.TensorProduct.IncludeLeftSubRight
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.Ideal.Pure
import TauCeti.RingTheory.Perfect.Basic
import TauCeti.RingTheory.RootsOfUnity.Closeness
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# The relative Frobenius of a weakly étale algebra

For a weakly étale algebra `B` over a ring `A` of prime characteristic `p`, the square formed
by the Frobenius maps of `A` and `B` is a pushout, that is, the relative Frobenius
`B ⊗[A, Frob] A → B` is an isomorphism. In particular a weakly étale algebra over a perfect ring
is perfect.

The argument: a weakly étale ring map of characteristic `p` which has nil kernel, and such that
every element of the target has a `p`-power in the image, is bijective.

## Main results

* `Algebra.WeaklyEtale.bijective_algebraMap_of_pow_mem_range`: the criterion for bijectivity.
* `Algebra.WeaklyEtale.isPushout_frobenius`: the relative Frobenius is an isomorphism.
* `Algebra.WeaklyEtale.perfectRing`: weakly étale algebras over a perfect ring in which `p = 0`
  are perfect.

## References

* [Stacks Project, Tags 092L and 0F6W](https://stacks.math.columbia.edu/tag/0F6W)
-/

public section

open CategoryTheory CategoryTheory.Limits TensorProduct

universe u v

namespace Algebra.WeaklyEtale

/-- A weakly étale ring map of prime characteristic `p` with nil kernel, such that every element
of the target has a `p`-power in the image, is bijective. -/
theorem bijective_algebraMap_of_pow_mem_range {R S : Type*} [CommRing R] [CommRing S]
    [Algebra R S] [WeaklyEtale R S] (p : ℕ) [Fact p.Prime] (hp0 : (p : R) = 0)
    (hker : ∀ x, algebraMap R S x = 0 → IsNilpotent x)
    (hpow : ∀ s : S, ∃ n, s ^ p ^ n ∈ (algebraMap R S).range) :
    Function.Bijective (algebraMap R S) := by
  have hp : p.Prime := Fact.out
  have h0 : (p : S ⊗[R] S) = 0 := TauCeti.natCast_eq_zero_of_algebra hp0 _
  -- The kernel of the multiplication map is nil.
  have hmul : KaehlerDifferential.ideal R S ≤ nilradical (S ⊗[R] S) := by
    rw [← KaehlerDifferential.span_range_eq_ideal, Ideal.span_le]
    rintro _ ⟨s, rfl⟩
    obtain ⟨n, r, hr⟩ := hpow s
    have hs : ((1 : S) ⊗ₜ[R] s) ^ p ^ n = (s ⊗ₜ[R] (1 : S)) ^ p ^ n := by
      simp only [Algebra.TensorProduct.tmul_pow, one_pow, ← hr,
        Algebra.TensorProduct.tmul_one_eq_one_tmul]
    exact ⟨p ^ n, by
      simpa only [h0, Ideal.span_singleton_zero, Ideal.zero_eq_bot, Ideal.mem_bot] using
      TauCeti.sub_pow_prime_pow_mem_span hp hs⟩
  -- Hence the multiplication map is injective, so `S` is an epimorphic `R`-algebra.
  have : Algebra.IsEpi R S := by
    suffices h : Function.Injective (Algebra.TensorProduct.lmul' R (S := S)).toRingHom from ⟨h⟩
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hne
    exact RingHom.not_flat_of_surjective_of_ker_le_jacobson
      (Algebra.TensorProduct.lmul' R (S := S)).toRingHom
      (Algebra.TensorProduct.lmul'_surjective R S)
      (hmul.trans (nilradical_le_jacobson _)) hne (WeaklyEtale.flat_lmul' R S)
  -- The map is a homeomorphism on spectra, hence faithfully flat.
  have : Module.FaithfullyFlat R S := .of_comap_surjective
    (PrimeSpectrum.isHomeomorph_comap (algebraMap R S)
      (fun s ↦ let ⟨n, h⟩ := hpow s; ⟨p ^ n, pow_pos hp.pos n, h⟩)
      fun x hx ↦ hker x hx).surjective
  -- A faithfully flat epimorphism is an isomorphism.
  exact ⟨FaithfulSMul.algebraMap_injective R S, fun s ↦
    (Algebra.IsEffective.of_faithfullyFlat R S s).1
      (by simp [(Algebra.isEpi_iff_forall_one_tmul_eq R S).1 inferInstance s])⟩

section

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
    exact of_commRingCat_isPushout (R := A) (S := B) (T := A) h
  let := d.hom.toAlgebra
  have : IsScalarTower A P B := .of_algebraMap_eq fun a ↦
    (ConcreteCategory.congr_hom (h.inl_desc _ _ w) a).symm
  have : WeaklyEtale P B := of_restrictScalars A P B (WeaklyEtale.flat_lmul' A P)
  have hd' : algebraMap P B = d.hom := RingHom.algebraMap_toAlgebra _
  have hp0 : (p : P) = 0 := TauCeti.natCast_eq_zero_of_algebra (CharP.cast_eq_zero A p) P
  have hd : Function.Bijective d.hom := by
    have hinl : pushout.inl _ _ ≫ d = CommRingCat.ofHom (algebraMap A B) := h.inl_desc _ _ w
    have hinr : pushout.inr _ _ ≫ d = CommRingCat.ofHom (frobenius B p) := h.inr_desc _ _ w
    rw [← hd']
    refine bijective_algebraMap_of_pow_mem_range (R := P) (S := B) p hp0 (fun x hx ↦ ?_)
      fun s ↦ ⟨1, (pushout.inr _ _ : CommRingCat.of B ⟶ P).hom s, ?_⟩
    · rcases TauCeti.subsingleton_or_charP_of_natCast_eq_zero (Fact.out : p.Prime) hp0 with _ | _
      · exact ⟨1, Subsingleton.elim _ _⟩
      -- The relative Frobenius followed by the second coprojection is the Frobenius of `P`.
      have hP : d ≫ pushout.inr _ _ = CommRingCat.ofHom (frobenius P p) := by
        refine h.hom_ext ?_ ?_
        · rw [reassoc_of% hinl, ← h.w]
          exact CommRingCat.hom_ext (RingHom.ext (RingHom.map_frobenius _ p))
        · rw [reassoc_of% hinr]
          exact CommRingCat.hom_ext (RingHom.ext (RingHom.map_frobenius _ p))
      refine ⟨p, ?_⟩
      have := ConcreteCategory.congr_hom hP x
      simp only [CommRingCat.comp_apply] at this
      rw [hd'] at hx
      rw [hx, map_zero] at this
      exact this.symm
    · rw [pow_one, hd', ← frobenius_def]
      exact ConcreteCategory.congr_hom hinr s
  have : IsIso d := (ConcreteCategory.isIso_iff_bijective d).2 hd
  exact h.of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _) (asIso d) (by simp) (by simp)
    (by simp [d]) (by simp [d])

/-- The common-universe case of `Algebra.WeaklyEtale.perfectRing`. -/
private theorem perfectRing_aux [CharP A p] [PerfectRing A p] : PerfectRing B p := by
  rcases subsingleton_or_nontrivial B with _ | _
  · exact PerfectRing.of_subsingleton B p
  have : CharP B p := TauCeti.charP_of_ringHom_of_prime (algebraMap A B) p
  have : IsIso (CommRingCat.ofHom (frobenius A p)) :=
    (frobeniusEquiv A p).toCommRingCatIso.isIso_hom
  have := (isPushout_frobenius A B p).isIso_inr_of_isIso
  exact ⟨ConcreteCategory.bijective_of_isIso (CommRingCat.ofHom (frobenius B p))⟩

end

attribute [local instance] ULift.algebra' in
/-- **A weakly étale algebra over a perfect ring in which `p = 0` is perfect.** This applies in
particular to étale algebras. -/
theorem perfectRing (A : Type u) (B : Type v) [CommRing A] [CommRing B] [Algebra A B]
    [WeaklyEtale A B] (p : ℕ) [Fact p.Prime] (hA : (p : A) = 0) [PerfectRing A p] :
    PerfectRing B p := by
  rcases TauCeti.subsingleton_or_charP_of_natCast_eq_zero (Fact.out : p.Prime) hA with _ | _
  · have : Subsingleton B := Module.subsingleton A B
    exact PerfectRing.of_subsingleton B p
  -- Lift both rings to a common universe, where the pushout square is available.
  have : WeaklyEtale (ULift.{v} A) (ULift.{u} B) := ulift_iff.2 inferInstance
  have := (ULift.ringEquiv : ULift.{v} A ≃+* A).symm.toMulEquiv.perfectRing p
  have := perfectRing_aux (ULift.{v} A) (ULift.{u} B) p
  exact (ULift.ringEquiv : ULift.{u} B ≃+* B).toMulEquiv.perfectRing p

end Algebra.WeaklyEtale
