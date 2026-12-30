/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import TauCeti.RingTheory.Ideal.IsAugmentation
import TauCeti.RingTheory.Etale.Lifting

/-!
# Jets of augmented algebras along formally étale maps

A formally étale morphism of augmented algebras identifies the quotients by corresponding
powers of the augmentation ideals. Modulo the augmentation ideals themselves both algebras are
the base ring, and a formally étale map which is bijective modulo two ideals is bijective modulo
their powers (`TauCeti.Algebra.FormallyEtale.quotientMap_pow_bijective`). This compares the
infinitesimal neighbourhoods of the chosen sections over the entire base ring.
-/

public section

namespace AlgHom

open Algebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- A formally étale map is bijective on the jets at a target augmentation and its pullback. -/
theorem quotientKerPowMap_bijective (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra) :
    Function.Bijective (f.quotientKerPowMap ε n) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : FormallyEtale A B := hf
  -- The structure map of the `A`-algebra `B` is `f`, by the definition of that algebra.
  have hI : RingHom.ker (ε.comp f : A →+* R) ≤ (RingHom.ker (ε : B →+* R)).comap (algebraMap A B) :=
    fun a ha ↦ ha
  have hF : ⇑(f.quotientKerPowMap ε n) = Ideal.quotientMap (RingHom.ker (ε : B →+* R) ^ (n + 1))
      (algebraMap A B) ((Ideal.pow_right_mono hI _).trans (Ideal.le_comap_pow _ _)) :=
    funext fun x ↦ by
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact f.quotientKerPowMap_mk ε n a
  -- Modulo the augmentation ideals themselves, both quotients are `R`.
  have h : Function.Bijective (Ideal.quotientMap _ (algebraMap A B) hI) := by
    refine ⟨Ideal.quotientMap_injective' fun a ha ↦ ha, fun y ↦ ?_⟩
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    refine ⟨Ideal.Quotient.mk _ (algebraMap R A (ε b)), ?_⟩
    rw [Ideal.quotientMap_mk, Ideal.Quotient.eq, RingHom.mem_ker, map_sub, sub_eq_zero]
    exact (congrArg ε (f.commutes _)).trans (ε.commutes _)
  exact hF ▸ TauCeti.Algebra.FormallyEtale.quotientMap_pow_bijective hI h (n + 1)

/-- The jet isomorphism at compatible augmentations along a formally étale morphism. -/
noncomputable def quotientKerPowEquiv (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra) :
    (A ⧸ (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1))) ≃ₐ[R]
      (B ⧸ (RingHom.ker (ε : B →+* R) ^ (n + 1))) :=
  AlgEquiv.ofBijective _ (f.quotientKerPowMap_bijective ε n hf)

/-- The jet equivalence has the canonical quotient map as its forward map. -/
@[simp]
theorem quotientKerPowEquiv_apply (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra)
    (x : A ⧸ (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1))) :
    f.quotientKerPowEquiv ε n hf x = f.quotientKerPowMap ε n x :=
  AlgEquiv.ofBijective_apply _ _ _

/-- The inverse jet equivalence cancels the canonical quotient map. -/
@[simp]
theorem quotientKerPowEquiv_symm_apply_quotientKerPowMap
    (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra)
    (x : A ⧸ (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1))) :
    (f.quotientKerPowEquiv ε n hf).symm (f.quotientKerPowMap ε n x) = x := by
  rw [← quotientKerPowEquiv_apply f ε n hf, AlgEquiv.symm_apply_apply]

/-- The canonical quotient map cancels the inverse jet equivalence. -/
@[simp]
theorem quotientKerPowMap_quotientKerPowEquiv_symm_apply
    (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra)
    (x : B ⧸ (RingHom.ker (ε : B →+* R) ^ (n + 1))) :
    f.quotientKerPowMap ε n ((f.quotientKerPowEquiv ε n hf).symm x) = x :=
  (f.quotientKerPowEquiv_apply ε n hf _).symm.trans
    ((f.quotientKerPowEquiv ε n hf).apply_symm_apply x)

end AlgHom
