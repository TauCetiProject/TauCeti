/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BaseChange
public import TauCeti.RepresentationTheory.KLR.Restrict.Basic

/-!
# Colour restriction and change of coefficients for quiver Hecke algebras

The two operations commute: changing coefficients fixes each generator, and colour
restriction sends a sequence idempotent either to its relabelled idempotent or to zero.
-/

public section

namespace TauCeti.KLR.Parameters

variable {I J k k' : Type*} [CommRing k] [CommRing k']
  {A : SymmetrizableDatum I} {B : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A k'} {Q : Parameters B k} {Q' : Parameters B k'}

/-- Equality of parameter polynomials along a colour map persists under coefficient change. -/
theorem map_Q_comp_eq (g : k →+* k') (hP : P.map g = P') (hQ : Q.map g = Q')
    (f : J → I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j) (i j : J) :
    P'.Q (f i) (f j) = Q'.Q i j := by
  rw [← hP, ← hQ, Q_map, Q_map, h]

end TauCeti.KLR.Parameters

namespace TauCeti.KLR.QuiverHeckeAlgebra

variable {I J k k' : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
  [CommRing k] [CommRing k'] {A : SymmetrizableDatum I} {B : SymmetrizableDatum J}
  {P : Parameters A k} {P' : Parameters A k'} {Q : Parameters B k} {Q' : Parameters B k'}
  {n : ℕ}

/-- Colour restriction commutes with coefficient change. -/
theorem restrictColors_map (g : k →+* k') (hP : P.map g = P') (hQ : Q.map g = Q')
    (f : J ↪ I) (h : ∀ i j, P.Q (f i) (f j) = Q.Q i j)
    (x : QuiverHeckeAlgebra P n) :
    restrictColors f (Parameters.map_Q_comp_eq g hP hQ f h) (map g hP x) =
      map g hQ (restrictColors f h x) := by
  refine RingHom.congr_fun
    (f := (restrictColors f (Parameters.map_Q_comp_eq g hP hQ f h)).toRingHom.comp (map g hP))
    (g := (map g hQ).comp (restrictColors f h).toRingHom) ?_ x
  refine ringHom_ext (by simp) (fun i => ?_) (by simp) (by simp)
  simp only [RingHom.comp_apply, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, map_e]
  rw [restrictColors_e, restrictColors_e, Function.apply_extend (map (n := n) g hQ)]
  simp [Function.comp_def, Pi.zero_def]

end TauCeti.KLR.QuiverHeckeAlgebra
