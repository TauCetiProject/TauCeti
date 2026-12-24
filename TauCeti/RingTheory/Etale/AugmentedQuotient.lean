/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RingHom.Etale

/-!
# Jets of augmented algebras along formally étale maps

A formally étale morphism of augmented algebras identifies the quotients by corresponding
powers of the augmentation ideals. The inverse lifts the target augmentation to the source
jet by formal smoothness. Formal unramifiedness makes the lift unique and gives the other
inverse equation. This compares the infinitesimal neighbourhoods of the chosen sections
over the entire base ring.
-/

public section

namespace AlgHom

open Algebra

variable {R A B : Type*} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- The map on jets at compatible augmentations, induced by an algebra homomorphism. -/
def quotientKerPowMap (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ) :
    A ⧸ (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1)) →ₐ[R]
      B ⧸ (RingHom.ker (ε : B →+* R) ^ (n + 1)) :=
  Ideal.quotientMapₐ _ f (by
    exact Ideal.le_comap_pow f.toRingHom (K := RingHom.ker ε.toRingHom) (n + 1))

/-- The jet map sends the class of an element to the class of its image. -/
@[simp]
theorem quotientKerPowMap_mk (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ) (x : A) :
    f.quotientKerPowMap ε n (Ideal.Quotient.mk (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1)) x) =
      Ideal.Quotient.mk (RingHom.ker (ε : B →+* R) ^ (n + 1)) (f x) :=
  (rfl)

private theorem ker_liftₐ_pow_eq_bot {S C D : Type*} [CommRing S] [CommRing C] [CommRing D]
    [Algebra S C] [Algebra S D] (ε : C →ₐ[S] D) (n : ℕ)
    (h : RingHom.ker ε.toRingHom ^ (n + 1) ≤ RingHom.ker ε.toRingHom) :
    RingHom.ker (Ideal.Quotient.liftₐ _ ε h).toRingHom ^ (n + 1) = ⊥ := by
  rw [show (Ideal.Quotient.liftₐ _ ε h).toRingHom =
    Ideal.Quotient.lift _ ε.toRingHom h from rfl, Ideal.ker_quotient_lift, ← Ideal.map_pow]
  exact Ideal.map_mk_eq_bot_of_le le_rfl

/-- A formally étale map is bijective on the jets at a target augmentation and its pullback. -/
theorem quotientKerPowMap_bijective (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra) :
    Function.Bijective (f.quotientKerPowMap ε n) := by
  let : Algebra A B := f.toRingHom.toAlgebra
  let : FormallyEtale A B := hf
  let : Algebra A R := (ε.comp f).toRingHom.toAlgebra
  let εB : B →ₐ[A] R := { ε.toRingHom with commutes' := fun _ ↦ rfl }
  let εA : A →ₐ[A] R := Algebra.ofId A R
  let I : Ideal A := RingHom.ker (ε.comp f : A →+* R) ^ (n + 1)
  let J : Ideal B := RingHom.ker ε.toRingHom ^ (n + 1)
  have hI : I ≤ RingHom.ker εA.toRingHom := Ideal.pow_le_self n.succ_ne_zero
  have hJ : J ≤ RingHom.ker εB.toRingHom := Ideal.pow_le_self n.succ_ne_zero
  let p : A ⧸ I →ₐ[A] R := Ideal.Quotient.liftₐ I εA hI
  let q : B ⧸ J →ₐ[A] R := Ideal.Quotient.liftₐ J εB hJ
  have hpow : RingHom.ker p.toRingHom ^ (n + 1) = ⊥ := ker_liftₐ_pow_eq_bot εA n hI
  have hp : IsNilpotent (RingHom.ker p.toRingHom) := ⟨n + 1, hpow⟩
  have hq : IsNilpotent (RingHom.ker q.toRingHom) := ⟨n + 1, ker_liftₐ_pow_eq_bot εB n hJ⟩
  have hps : Function.Surjective p := by
    intro r
    exact ⟨Ideal.Quotient.mk I (algebraMap R A r), (ε.comp f).commutes r⟩
  -- Lift the target augmentation to the source jet, then descend through the target jet.
  let g := FormallySmooth.liftOfSurjective εB p hps hp
  have hpg : p.comp g = εB := FormallySmooth.comp_liftOfSurjective εB p hps hp
  have hg : J ≤ RingHom.ker g.toRingHom := by
    have hkg : (RingHom.ker p.toRingHom).comap g.toRingHom = RingHom.ker εB.toRingHom :=
      (RingHom.comap_ker p.toRingHom g.toRingHom).trans (congrArg (fun h : B →ₐ[A] R ↦
        RingHom.ker h.toRingHom) hpg)
    calc
      J = ((RingHom.ker p.toRingHom).comap g.toRingHom) ^ (n + 1) :=
        congrArg (· ^ (n + 1)) hkg.symm
      _ ≤ ((RingHom.ker p.toRingHom) ^ (n + 1)).comap g.toRingHom := Ideal.le_comap_pow _ _
      _ = RingHom.ker g.toRingHom := by rw [hpow, RingHom.ker_eq_comap_bot]
  let g' : B ⧸ J →ₐ[A] A ⧸ I := Ideal.Quotient.liftₐ J g hg
  let F : A ⧸ I →ₐ[A] B ⧸ J :=
    Ideal.quotientMapₐ J (Algebra.ofId A B) (by
      exact Ideal.le_comap_pow f.toRingHom (K := RingHom.ker ε.toRingHom) (n + 1))
  have h₁ (x : A ⧸ I) : g' (F x) = x := by
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
    exact (g'.comp F).commutes a
  -- Both maps to the target jet reduce to the same augmentation.
  have h₂ : F.comp g = Ideal.Quotient.mkₐ A J := by
    apply FormallyUnramified.lift_unique' q hq
    have hqp : q.comp F = p := by
      ext x
      obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact (q.comp F).commutes a |>.trans (p.commutes a).symm
    rw [← AlgHom.comp_assoc, hqp, hpg]
    exact (Ideal.Quotient.liftₐ_comp J εB hJ).symm
  exact ⟨Function.LeftInverse.injective h₁, fun y ↦ by
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨g b, AlgHom.congr_fun h₂ b⟩⟩

/-- The jet isomorphism at compatible augmentations along a formally étale morphism. -/
noncomputable def quotientKerPowEquiv (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra) :
    (A ⧸ (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1))) ≃ₐ[R]
      (B ⧸ (RingHom.ker (ε : B →+* R) ^ (n + 1))) :=
  AlgEquiv.ofBijective _ (f.quotientKerPowMap_bijective ε n hf)

/-- The jet isomorphism sends the class of an element to the class of its image. -/
@[simp]
theorem quotientKerPowEquiv_mk (f : A →ₐ[R] B) (ε : B →ₐ[R] R) (n : ℕ)
    (hf : @FormallyEtale A B _ _ f.toRingHom.toAlgebra) (x : A) :
    f.quotientKerPowEquiv ε n hf
        (Ideal.Quotient.mk (RingHom.ker (ε.comp f : A →+* R) ^ (n + 1)) x) =
      Ideal.Quotient.mk (RingHom.ker (ε : B →+* R) ^ (n + 1)) (f x) :=
  (rfl)

end AlgHom
