/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.Algebra.Category.CommAlgCat.BaseChange.Frobenius
public import TauCeti.RingTheory.DeRham.Pullback
import TauCeti.RingTheory.Derivation.Basic

/-!
# Frobenius linearity of the de Rham differential

`TauCeti.DeRham.d_pow_smul_of_natCast_eq_zero` gives the scalar identity for powers whose
exponent vanishes in the ring. In prime characteristic, `TauCeti.DeRham.d_frobenius_smul`
gives the scalar identity for the action through relative Frobenius in Bhatt,
*p-adic derived de Rham cohomology*, Notation 3.1. The complex `frobeniusComplex`
packages this linearity over the Frobenius twist, and `pullback_relativeFrobenius_smul`
gives compatibility with pullback of forms.

The underlying scalar law is `TauCeti.DeRham.d_smul_of_D_eq_zero` for scalars with vanishing
Kähler differential. The vanishing on powers follows from
`Derivation.map_pow_eq_zero_of_natCast_eq_zero`.
-/

public section

namespace TauCeti.DeRham

open _root_.KaehlerDifferential

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {n : ℕ}

/-- If `m` vanishes in `B`, the de Rham differential commutes with multiplication by
`b ^ m`. In prime characteristic this is linearity for the action through Frobenius. -/
theorem d_pow_smul_of_natCast_eq_zero {m : ℕ} (b : B) (ω : Forms A B n) (hm : (m : B) = 0) :
    d A B n (b ^ m • ω) = b ^ m • d A B n ω :=
  d_smul_of_D_eq_zero ((D A B).map_pow_eq_zero_of_natCast_eq_zero hm b) ω

/-- In characteristic `p`, the de Rham differential commutes with multiplication by
`p`-th powers. This gives the scalar identity for the action through Frobenius in prime
characteristic. -/
theorem d_frobenius_smul (p : ℕ) [CharP B p] (b : B) (ω : Forms A B n) :
    d A B n (b ^ p • ω) = b ^ p • d A B n ω :=
  d_pow_smul_of_natCast_eq_zero b ω (CharP.cast_eq_zero B p)
section RelativeFrobenius

open CategoryTheory

universe u v

variable {A : Type u} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]

/-- Scalars coming from relative Frobenius have zero Kähler differential. -/
@[simp] theorem D_relativeFrobenius (B : CommAlgCat.{max u v} A)
    (t : (CommAlgCat.frobeniusTwist A p).obj B) :
    D A B ((B.relativeFrobenius p).hom t) = 0 := by
  have hp : (p : B) = 0 := by
    rw [← map_natCast (algebraMap A B), CharP.cast_eq_zero, map_zero]
  refine @TensorProduct.inductionOn A _ A B _ _ (frobenius A p).toAlgebra.toModule _
    (fun x ↦ D A B ((B.relativeFrobenius p).hom x) = 0) t ?_ ?_
  · intro a b
    rw [CommAlgCat.relativeFrobenius_tmul, Derivation.map_smul,
      (D A B).map_pow_eq_zero_of_natCast_eq_zero hp b, smul_zero]
  · intro x y hx hy
    simp only [map_add, hx, hy, add_zero]

/-- The module of forms with scalar multiplication through relative Frobenius. -/
noncomputable abbrev frobeniusForms (B : CommAlgCat.{max u v} A) (n : ℕ) :
    ModuleCat ((CommAlgCat.frobeniusTwist A p).obj B) :=
  let T := (CommAlgCat.frobeniusTwist A p).obj B
  (@ModuleCat.restrictScalars T B T.commRing.toRing B.commRing.toRing
    (@AlgHom.toRingHom A T B _ _ _ T.algebra B.algebra (B.relativeFrobenius p).hom)).obj
    (ModuleCat.of B (Forms A B n))

/-- The differential is linear over the Frobenius twist. -/
noncomputable def frobeniusDifferential (B : CommAlgCat.{max u v} A) (n : ℕ) :
    frobeniusForms p B n ⟶ frobeniusForms p B (n + 1) := by
  let T := (CommAlgCat.frobeniusTwist A p).obj B
  let M := frobeniusForms p B n
  let N := frobeniusForms p B (n + 1)
  exact @ModuleCat.ofHom T T.commRing.toRing M N M.isAddCommGroup M.isModule
    N.isAddCommGroup N.isModule
    { toFun := d A B n
      map_add' := map_add (d A B n)
      map_smul' := fun t ω ↦ d_smul_of_D_eq_zero (D_relativeFrobenius p B t) ω }

/-- The twisted differential acts by the ordinary exterior derivative. -/
@[simp] theorem frobeniusDifferential_apply (B : CommAlgCat.{max u v} A)
    (n : ℕ) (ω : frobeniusForms p B n) :
    frobeniusDifferential p B n ω = d A B n ω :=
  (rfl)

/-- The ordinary de Rham complex with scalars restricted through relative Frobenius. -/
noncomputable def frobeniusComplex (B : CommAlgCat.{max u v} A) :
    CochainComplex (ModuleCat ((CommAlgCat.frobeniusTwist A p).obj B)) ℕ :=
  CochainComplex.of (frobeniusForms p B) (frobeniusDifferential p B) fun n ↦ by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro ω
    exact d_d ω

/-- The terms of the twisted complex are the modules of forms with the twisted action. -/
@[simp] theorem frobeniusComplex_X (B : CommAlgCat.{max u v} A) (n : ℕ) :
    (frobeniusComplex p B).X n = frobeniusForms p B n :=
  (rfl)

/-- The adjacent arrows are the twisted exterior derivatives. -/
@[simp] theorem frobeniusComplex_d (B : CommAlgCat.{max u v} A) (n : ℕ) :
    (frobeniusComplex p B).d n (n + 1) =
      eqToHom (frobeniusComplex_X p B n) ≫ frobeniusDifferential p B n ≫
        eqToHom (frobeniusComplex_X p B (n + 1)).symm := by
  -- Once the term carriers are unfolded, both transports are identity maps.
  unfold frobeniusComplex
  simp only [CochainComplex.of_d, eqToHom_refl, Category.comp_id]
  exact (Category.id_comp _).symm

/-- Pullback of forms is semilinear for the induced map of Frobenius twists. Applied to
simplicial operators, this makes the twisted scalar actions compatible across levels. -/
theorem pullback_relativeFrobenius_smul {B C : CommAlgCat.{max u v} A} (f : B ⟶ C)
    (n : ℕ) (t : (CommAlgCat.frobeniusTwist A p).obj B) (ω : Forms A B n) :
    pullback f.hom n ((B.relativeFrobenius p).hom t • ω) =
      (C.relativeFrobenius p).hom (((CommAlgCat.frobeniusTwist A p).map f).hom t) •
        pullback f.hom n ω := by
  have h := ConcreteCategory.congr_hom ((CommAlgCat.relativeFrobeniusNatTrans A p).naturality f) t
  simp only [CommAlgCat.relativeFrobeniusNatTrans_app, Functor.id_map] at h
  exact (map_smulₛₗ (pullback f.hom n) ((B.relativeFrobenius p).hom t) ω).trans
    (congrArg (· • pullback f.hom n ω) h.symm)

end RelativeFrobenius

end TauCeti.DeRham
