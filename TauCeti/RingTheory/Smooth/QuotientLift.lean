/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic

/-!
# Formal smoothness of a quotient in terms of maps that kill the ideal

Let `Z` be an ideal of an `R`-algebra `A`. The algebra maps out of `A ⧸ Z` are the algebra maps out
of `A` that are zero on `Z`. This file states the lifting property of a formally smooth quotient
`A ⧸ Z` for these maps. For the functor of points of a closed subscheme `V(Z)` of `Spec A`, it says
that the points of `V(Z)` lift along nilpotent ideals. For the converse, ideals of square zero are
enough.

Lifting the quotient map `A → A ⧸ I` to `A ⧸ I ^ 2` in this way splits the conormal sequence of `I`.
This gives the relation `I ⊓ J ^ 2 = J * I` for the ideals `J` that contain `I`.

## Main declarations

* `Algebra.FormallySmooth.exists_le_ker_comp_eq`: lifting for a formally smooth quotient.
* `Algebra.FormallySmooth.quotient_of_forall_exists_le_ker_comp_eq`: the quotient is formally smooth
  if these maps lift.
* `Algebra.FormallySmooth.inf_sq_eq_mul`: for a formally smooth quotient `A ⧸ I` and an ideal `J`
  that contains `I`, `I ⊓ J ^ 2 = J * I`.
-/

public section

namespace Algebra.FormallySmooth

universe u v w

variable {R : Type u} {A : Type v} [CommRing R] [CommRing A] [Algebra R A] {Z : Ideal A}

/-- If `A ⧸ Z` is formally smooth, then an algebra map `A → B ⧸ I` that is zero on `Z` lifts to an
algebra map `A → B` that is zero on `Z`, for each nilpotent ideal `I`. -/
theorem exists_le_ker_comp_eq [Algebra.FormallySmooth R (A ⧸ Z)] {B : Type w} [CommRing B]
    [Algebra R B] {I : Ideal B} (hI : IsNilpotent I) (f : A →ₐ[R] B ⧸ I)
    (hf : Z ≤ RingHom.ker (f : A →+* B ⧸ I)) :
    ∃ g : A →ₐ[R] B, Z ≤ RingHom.ker (g : A →+* B) ∧ (Ideal.Quotient.mkₐ R I).comp g = f := by
  have hf' : ∀ a ∈ Z, f a = 0 := fun a ha ↦ RingHom.mem_ker.mp (hf ha)
  obtain ⟨g, hg⟩ := exists_lift (R := R) I hI (Ideal.Quotient.liftₐ Z f hf')
  refine ⟨g.comp (Ideal.Quotient.mkₐ R Z), fun a ha ↦ ?_, ?_⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  · rw [← AlgHom.comp_assoc, hg]
    exact Ideal.Quotient.liftₐ_comp Z f hf'

/-- If the algebra maps `A → B ⧸ I` that are zero on `Z` lift to algebra maps `A → B` that are zero
on `Z`, for all ideals `I` of square zero, then `A ⧸ Z` is formally smooth. -/
theorem quotient_of_forall_exists_le_ker_comp_eq
    (H : ∀ ⦃B : Type max u v⦄ [CommRing B] [Algebra R B] (I : Ideal B) (_ : I ^ 2 = ⊥)
      (f : A →ₐ[R] B ⧸ I), Z ≤ RingHom.ker (f : A →+* B ⧸ I) →
        ∃ g : A →ₐ[R] B, Z ≤ RingHom.ker (g : A →+* B) ∧ (Ideal.Quotient.mkₐ R I).comp g = f) :
    Algebra.FormallySmooth R (A ⧸ Z) := by
  refine .of_comp_surjective fun B _ _ I hI q ↦ ?_
  obtain ⟨g, hg, hgq⟩ := H I hI (q.comp (Ideal.Quotient.mkₐ R Z)) fun a ha ↦ by
    simp [Ideal.Quotient.eq_zero_iff_mem.mpr ha]
  have hg' : ∀ a ∈ Z, g a = 0 := fun a ha ↦ RingHom.mem_ker.mp (hg ha)
  refine ⟨Ideal.Quotient.liftₐ Z g hg', Ideal.Quotient.algHom_ext _ ?_⟩
  rw [AlgHom.comp_assoc, Ideal.Quotient.liftₐ_comp, hgq]

variable (R) in
/-- **The conormal sequence of a formally smooth quotient, at an ideal.** Let `I ≤ J` be ideals of
`A` with `A ⧸ I` formally smooth over `R`. Then `I ⊓ J ^ 2 = J * I`. In other words, the fibre
`I ⧸ J * I` of the conormal module of `I` along `J` embeds into `J ⧸ J ^ 2`. If `J` is maximal, this
is the injection of the conormal space of a smooth closed subscheme at a point into the cotangent
space of the ambient scheme. -/
theorem inf_sq_eq_mul {I J : Ideal A} [Algebra.FormallySmooth R (A ⧸ I)] (hIJ : I ≤ J) :
    I ⊓ J ^ 2 = J * I := by
  refine le_antisymm (fun x hx ↦ ?_)
    (le_inf Ideal.mul_le_right (by rw [sq]; exact Ideal.mul_mono_right hIJ))
  -- A lift `s` of `A → A ⧸ I` to `A ⧸ I ^ 2` that kills `I` gives the derivation `D = mk - s` into
  -- the square-zero ideal `K = I ⧸ I ^ 2`. It is the quotient map on `I`, and it takes `J ^ 2` into
  -- `J * K`.
  let K : Ideal (A ⧸ I ^ 2) := I.map (Ideal.Quotient.mk (I ^ 2))
  have hK : K ^ 2 = ⊥ := by rw [← Ideal.map_pow, Ideal.map_quotient_self]
  obtain ⟨s, hsI, hs⟩ := exists_le_ker_comp_eq (Z := I) (I := K) ⟨2, hK⟩
    ((Ideal.Quotient.mkₐ R K).comp (Ideal.Quotient.mkₐ R (I ^ 2))) fun a ha ↦
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let D : A →ₗ[R] A ⧸ I ^ 2 := (Ideal.Quotient.mkₐ R (I ^ 2)).toLinearMap - s.toLinearMap
  have hD (a : A) : D a ∈ K := by
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    simpa [D, sub_eq_zero] using (DFunLike.congr_fun hs a).symm
  have hmul (u v : A) : D (u * v) =
      Ideal.Quotient.mk (I ^ 2) u * D v + Ideal.Quotient.mk (I ^ 2) v * D u := by
    have h : D u * D v = 0 := by
      simpa [← sq, hK] using Ideal.mul_mem_mul (hD u) (hD v)
    simp only [D, LinearMap.sub_apply, AlgHom.toLinearMap_apply, Ideal.Quotient.mkₐ_eq_mk,
      map_mul] at h ⊢
    linear_combination -h
  have hJ : ∀ y ∈ J ^ 2, D y ∈ (J * I).map (Ideal.Quotient.mk (I ^ 2)) := fun y hy ↦ by
    rw [sq] at hy
    refine Submodule.mul_induction_on hy (fun u hu v hv ↦ ?_) fun u v hu hv ↦ ?_
    · rw [hmul, Ideal.map_mul]
      exact add_mem (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hu) (hD v))
        (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hv) (hD u))
    · rw [map_add]
      exact add_mem hu hv
  have hDx : D x = Ideal.Quotient.mk (I ^ 2) x := by
    simpa [D] using RingHom.mem_ker.mp (hsI hx.1)
  rw [← Ideal.comap_map_mk (I := I ^ 2) (J := J * I) (by rw [sq]; exact Ideal.mul_mono_left hIJ),
    Ideal.mem_comap, ← hDx]
  exact hJ x hx.2

end Algebra.FormallySmooth
