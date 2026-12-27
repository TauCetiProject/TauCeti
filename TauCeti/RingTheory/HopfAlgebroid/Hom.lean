/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.HopfAlgebroid.Basic

/-!
# Morphisms of commutative Hopf algebroids

A morphism `(B, L) → (B', L')` of commutative Hopf algebroids over `k` is a pair of homomorphisms of
`k`-algebras `B → B'` and `L → L'` that commute with source, target, counit and comultiplication. On
spectra it is a morphism of groupoid schemes in the opposite direction. It then commutes with the
antipode, because inverses in a groupoid are unique.

## Main definitions

* `TauCeti.CommHopfAlgebroid.Hom`: a morphism of commutative Hopf algebroids.

## Main results

* `TauCeti.CommHopfAlgebroid.Hom.arr_comp_antipode`: a morphism commutes with the antipode.

## References

* D. C. Ravenel, *Complex Cobordism and Stable Homotopy Groups of Spheres*, Appendix A1.1.
-/

public section

namespace TauCeti

open AlgHom (Pushout)

namespace CommHopfAlgebroid

variable {k B L B' L' : Type*} [CommRing k] [CommRing B] [CommRing L] [CommRing B'] [CommRing L']
  [Algebra k B] [Algebra k L] [Algebra k B'] [Algebra k L']

/-- A **morphism of commutative Hopf algebroids** `(B, L) → (B', L')` over `k`. The map `obj` acts
on the functions on the objects, and the map `arr` on the functions on the arrows. -/
structure Hom (H : CommHopfAlgebroid k B L) (H' : CommHopfAlgebroid k B' L') where
  /-- The map of the rings of functions on the objects. -/
  obj : B →ₐ[k] B'
  /-- The map of the rings of functions on the arrows. -/
  arr : L →ₐ[k] L'
  arr_comp_source : arr.comp H.source = H'.source.comp obj
  arr_comp_target : arr.comp H.target = H'.target.comp obj
  counit_comp_arr : H'.counit.comp arr = obj.comp H.counit
  comul_comp_arr : H'.comul.comp arr =
    (Pushout.lift ((Pushout.inl H'.target H'.source).comp arr)
      ((Pushout.inr H'.target H'.source).comp arr) (by
        rw [AlgHom.comp_assoc, arr_comp_target, AlgHom.comp_assoc, arr_comp_source,
          ← AlgHom.comp_assoc, ← AlgHom.comp_assoc, Pushout.inl_comp])).comp H.comul

namespace Hom

attribute [simp] arr_comp_source arr_comp_target counit_comp_arr

variable {H : CommHopfAlgebroid k B L} {H' : CommHopfAlgebroid k B' L'} (f : Hom H H')

/-- A morphism of commutative Hopf algebroids commutes with the antipode. -/
theorem arr_comp_antipode : f.arr.comp H.antipode = H'.antipode.comp f.arr := by
  -- Both sides are inverses of the point `f.arr` of the groupoid of `H`.
  have hr : f.arr.comp H.target = (f.arr.comp H.antipode).comp H.source := by
    rw [AlgHom.comp_assoc, H.antipode_comp_source]
  have hl : (H'.antipode.comp f.arr).comp H.target = f.arr.comp H.source := by
    rw [AlgHom.comp_assoc, f.arr_comp_target, ← AlgHom.comp_assoc, H'.antipode_comp_target,
      f.arr_comp_source]
  have right : H.mul f.arr (f.arr.comp H.antipode) hr = f.arr.comp (H.source.comp H.counit) := by
    rw [← H.lift_id_antipode_comp_comul, ← AlgHom.comp_assoc, Pushout.comp_lift, H.mul_def]
    simp only [AlgHom.comp_id]
  have left : H.mul (H'.antipode.comp f.arr) f.arr hl = f.arr.comp (H.target.comp H.counit) := by
    have h : H.mul (H'.antipode.comp f.arr) f.arr hl =
        ((Pushout.lift H'.antipode (.id k L') (by
          rw [H'.antipode_comp_target, AlgHom.id_comp])).comp H'.comul).comp f.arr := by
      rw [AlgHom.comp_assoc, f.comul_comp_arr, ← AlgHom.comp_assoc, Pushout.comp_lift, H.mul_def]
      simp only [← AlgHom.comp_assoc, Pushout.lift_comp_inl, Pushout.lift_comp_inr,
        AlgHom.id_comp]
    rw [h, H'.lift_antipode_id_comp_comul, AlgHom.comp_assoc, f.counit_comp_arr,
      ← AlgHom.comp_assoc, ← f.arr_comp_target, AlgHom.comp_assoc]
  have assoc := H.mul_assoc (H'.antipode.comp f.arr) f.arr (f.arr.comp H.antipode) hl hr
  have h₁ : H.mul (H'.antipode.comp f.arr) (f.arr.comp (H.source.comp H.counit))
      (by rw [hl]; simp only [AlgHom.comp_assoc, H.counit_comp_source, AlgHom.comp_id]) =
        H'.antipode.comp f.arr := by
    refine Eq.trans ?_ (H.mul_counit _)
    congr 1
    rw [hl, AlgHom.comp_assoc]
  have h₂ : H.mul (f.arr.comp (H.target.comp H.counit)) (f.arr.comp H.antipode)
      (by simp only [AlgHom.comp_assoc, H.counit_comp_target, AlgHom.comp_id,
        H.antipode_comp_source]) = f.arr.comp H.antipode := by
    refine Eq.trans ?_ (H.counit_mul _)
    congr 1
    rw [AlgHom.comp_assoc f.arr H.antipode, H.antipode_comp_source, AlgHom.comp_assoc]
  simp only [right, left] at assoc
  exact h₂.symm.trans (assoc.trans h₁)

end Hom

end CommHopfAlgebroid

end TauCeti
