/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Polynomial relations under a pushout

An arbitrary polynomial presentation remains a presentation after changing
coefficients. Surjectivity of the original evaluation suffices to extend its
kernel, even if the coefficient map is neither flat nor injective.
-/

public section

open CategoryTheory

namespace MvPolynomial

universe u

variable {A B R S σ : Type u} [CommRing A] [CommRing B] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra B S] {s : σ → R} {f : A →+* B} {k : R →+* S}

/-- The relations of the images of a generating family are the extensions
of the old relations. -/
theorem ker_aeval_of_isPushout
    (hp : IsPushout (CommRingCat.ofHom (algebraMap A R)) (CommRingCat.ofHom f)
      (CommRingCat.ofHom k) (CommRingCat.ofHom (algebraMap B S)))
    (hs : Function.Surjective (aeval (R := A) s)) :
    RingHom.ker (aeval (R := B) (k ∘ s)).toRingHom =
      (RingHom.ker (aeval (R := A) s).toRingHom).map (map f) := by
  let v := (aeval (R := A) s).toRingHom
  let w := (aeval (R := B) (k ∘ s)).toRingHom
  let J := (RingHom.ker v).map (map f)
  let q := Ideal.Quotient.mk J
  have hvw : w.comp (map f) = k.comp v := by
    apply ringHom_ext
    · intro a
      have ha : k (algebraMap A R a) = algebraMap B S (f a) :=
        DFunLike.congr_fun (congrArg CommRingCat.Hom.hom hp.w) a
      simp [v, w, ha]
    · intro i
      simp [v, w]
  apply le_antisymm
  · have hj : RingHom.ker v ≤ RingHom.ker (q.comp (map f)) := by
      intro x hx
      exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hx)
    let l := v.liftOfSurjective hs ⟨_, hj⟩
    let r := q.comp C
    have hl (x : MvPolynomial σ A) : l (v x) = q (map f x) :=
      RingHom.liftOfSurjective_comp_apply _ _ _ _
    have he : CommRingCat.ofHom (algebraMap A R) ≫ CommRingCat.ofHom l =
        CommRingCat.ofHom f ≫ CommRingCat.ofHom r := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro a
      change l (algebraMap A R a) = q (C (f a))
      simpa [v] using hl (C a)
    let d := hp.desc _ _ he
    have hd : d.hom.comp w = q := by
      apply ringHom_ext
      · intro b
        have h : d.hom (algebraMap B S b) = r b :=
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hp.inr_desc _ _ he)) b
        simpa [w, r] using h
      · intro i
        have h : d.hom (k (s i)) = l (s i) :=
          DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (hp.inl_desc _ _ he)) (s i)
        simpa [v, w] using h.trans (show l (s i) = q (X i) by simpa [v] using hl (X i))
    intro x hx
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change q x = 0
    rw [← hd, RingHom.comp_apply, show w x = 0 from hx, map_zero]
  · rw [Ideal.map_le_iff_le_comap]
    intro x hx
    change w (map f x) = 0
    rw [← RingHom.comp_apply, hvw, RingHom.comp_apply, show v x = 0 from hx, map_zero]

end MvPolynomial
