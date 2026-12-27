/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Decomposition
public import TauCeti.RepresentationTheory.Induction.FiniteDimensional.Basic
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic

/-!
# The Mackey decomposition of intertwining spaces

The representation-level Mackey decomposition and the two induction–restriction adjunctions
identify the intertwining space between two induced representations with a product of
intertwining spaces over the double-coset intersections. This holds over a commutative ring,
without semisimplicity or a restriction on the characteristic.

For `Rep`, only the target subgroup `K` needs finite index in `G`: `H \ G / K` is a quotient
of the finite set `G ⧸ K`, and `H ∩ sKs⁻¹` has finite index in `H` as the stabilizer of `sK`.
Thus the direct sum has finitely many summands and induction agrees with coinduction in each.
For `FDRep` over a field, both subgroups have finite index so both inductions are
finite-dimensional. This gives an equality of natural-number dimensions, rather than an
equality of their casts into the field.

The direction of Hom matters: `Hom(Ind A, Ind B)` corresponds to `Hom(Res A, Res ({}^s B))`
over `H ∩ sKs⁻¹`. In modular characteristic `Hom(X, Y)` and `Hom(Y, X)` can have different
dimensions.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.3–7.4.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory*, Vol. I, §10.
-/

public section

open CategoryTheory
open TauCeti

namespace Rep

universe u

variable {k G : Type u} [CommRing k] [Group G] {H K : Subgroup G} [K.FiniteIndex]

/-- The intertwining space from a representation induced from any subgroup `H` to one
induced from a finite-index subgroup `K` decomposes over double cosets. -/
noncomputable def indHomMackeyLinearEquiv (A : Rep.{u} k H) (B : Rep.{u} k K) :
    (ind H.subtype A ⟶ ind K.subtype B) ≃ₗ[k]
      (∀ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        res ((mackeySubgroup D.out K H).subgroupOf H).subtype A ⟶
          res (mackeyToH D.out K H) B) := by
  classical
  -- In each Mackey summand, the finite-index biadjunction moves induction out of the target.
  let e (s : G) :
      (A ⟶ mackeySummand K H s B) ≃ₗ[k]
        (res ((mackeySubgroup s K H).subgroupOf H).subtype A ⟶
          res (mackeyToH s K H) B) :=
    (Linear.homCongr k (Iso.refl A) (indCoindIso.{u, u, u}
      (res (mackeyToH s K H) B))).trans
        (resCoindHomEquiv.{u, u, u, u}
          ((mackeySubgroup s K H).subgroupOf H).subtype A
          (res (mackeyToH s K H) B)).symm
  -- First move induction out of the source, then split the restricted target over double cosets.
  let f := indResHomEquiv.{u, u, u, u} H.subtype A (ind K.subtype B)
  let g := Linear.homCongr k (Iso.refl A) (mackeyDecomposition (K := H) B)
  let h := homDirectSumLinearEquiv A
    (fun D : DoubleCoset.Quotient (H : Set G) (K : Set G) ↦ mackeySummand K H D.out B)
  exact f.trans (g.trans (h.trans (LinearEquiv.piCongrRight fun D ↦ e D.out)))

open scoped Classical in
/-- A double-coset component is obtained by Frobenius reciprocity, the Mackey decomposition,
projection onto that summand, and the finite-index induction–coinduction adjunction. -/
@[simp]
theorem indHomMackeyLinearEquiv_apply (A : Rep.{u} k H) (B : Rep.{u} k K)
    (φ : ind H.subtype A ⟶ ind K.subtype B)
    (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
    indHomMackeyLinearEquiv A B φ D =
      (resCoindHomEquiv ((mackeySubgroup D.out K H).subgroupOf H).subtype A
        (res (mackeyToH D.out K H) B)).symm
          ((homDirectSumLinearEquiv A
            (fun E : DoubleCoset.Quotient (H : Set G) (K : Set G) ↦
              mackeySummand K H E.out B)
            ((indResHomEquiv H.subtype A (ind K.subtype B) φ) ≫
              (mackeyDecomposition (K := H) B).hom) D) ≫
            (indCoindIso (res (mackeyToH D.out K H) B)).hom) := by
  classical
  simp only [indHomMackeyLinearEquiv, LinearEquiv.trans_apply,
    LinearEquiv.piCongrRight_apply, Linear.homCongr_apply, Iso.refl_inv, Category.id_comp]

end Rep

namespace FDRep

universe u

variable {k G : Type u} [Field k] [Group G] {H K : Subgroup G} [H.FiniteIndex] [K.FiniteIndex]

/-- The Mackey decomposition of intertwining spaces for finite-dimensional representations
of finite-index subgroups, over every field. -/
noncomputable def indHomMackeyLinearEquiv (A : FDRep k H) (B : FDRep k K) :
    (indFDRep A ⟶ indFDRep B) ≃ₗ[k]
      (∀ D : DoubleCoset.Quotient (H : Set G) (K : Set G),
        Subgroup.resFDRep ((mackeySubgroup D.out K H).subgroupOf H) A ⟶
          (Action.res (FGModuleCat k) (mackeyToH D.out K H)).obj B) :=
  (forget₂HomLinearEquiv (indFDRep A) (indFDRep B)).symm.trans <|
    (Linear.homCongr k (indFDRepForgetIso A) (indFDRepForgetIso B)).trans <|
    (Rep.indHomMackeyLinearEquiv
      ((forget₂ (FDRep k H) (Rep k H)).obj A)
      ((forget₂ (FDRep k K) (Rep k K)).obj B)).trans <|
    LinearEquiv.piCongrRight fun D ↦ forget₂HomLinearEquiv
      (Subgroup.resFDRep ((mackeySubgroup D.out K H).subgroupOf H) A)
      ((Action.res (FGModuleCat k) (mackeyToH D.out K H)).obj B)

/-- Each finite-dimensional component is the corresponding `Rep` component, transported
through the forgetful Hom equivalence and the induced-model comparison isomorphisms. -/
@[simp]
theorem indHomMackeyLinearEquiv_apply (A : FDRep k H) (B : FDRep k K)
    (φ : indFDRep A ⟶ indFDRep B)
    (D : DoubleCoset.Quotient (H : Set G) (K : Set G)) :
    indHomMackeyLinearEquiv A B φ D =
      forget₂HomLinearEquiv
        (Subgroup.resFDRep ((mackeySubgroup D.out K H).subgroupOf H) A)
        ((Action.res (FGModuleCat k) (mackeyToH D.out K H)).obj B)
        (Rep.indHomMackeyLinearEquiv
          ((forget₂ (FDRep k H) (Rep k H)).obj A)
          ((forget₂ (FDRep k K) (Rep k K)).obj B)
          ((indFDRepForgetIso A).inv ≫
            (forget₂HomLinearEquiv (indFDRep A) (indFDRep B)).symm φ ≫
            (indFDRepForgetIso B).hom) D) := by
  simp only [indHomMackeyLinearEquiv, LinearEquiv.trans_apply,
    Linear.homCongr_apply, Category.assoc]
  exact LinearEquiv.piCongrRight_apply _ _ D

end FDRep
