/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.CoefficientBiduality.Basic
public import TauCeti.Algebra.Homology.ModuleCat.TorAmplitude
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DerivedCochains
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Duality

/-!
# Duality for the derived cohomology of the tame group

Let `Γ` be the tame group, with generators `F` and `τ` and the relation `F * τ * F⁻¹ = τ ^ q`, and
let `A` be a representation of `Γ` over a commutative ring `k`. The derived cohomology `RΓ(Γ, A)` is
the object of the derived category of `k`-modules given by the inhomogeneous cochains of `A`
(`TauCeti.groupCohomology.derivedCochainsFunctor`). This file proves that, for `A` finite and
projective over `k`,

* `RΓ(Γ, A)` is a perfect complex,
* `RΓ(Γ, A)` has Tor amplitude in `[0, 2]`, for which `A` flat is enough, and
* if `q` is a unit of `k`, then `RΓ(Γ, A)^∨ ≅ RΓ(Γ, A^∨(1))[2]`, naturally in `A`.

Here `A^∨(1)` is the contragredient representation twisted by the character `χ` with `χ F = q` and
`χ τ = 1`, which exists exactly when `q` is a unit
(`TauCeti.GraphOfGroups.exists_baumslagSolitarRelator_character_iff`).
This is the analogue of local Tate duality for the discrete group `Γ`. If `q` is the order of the
residue field of a local field, then `Γ` is a dense subgroup of the tame quotient of the Weil group,
`F` is a lift of the arithmetic Frobenius, and `χ` is the cyclotomic character. The comparison of
`RΓ(Γ, A)` with the continuous cohomology of the Weil group is not proved here.

The statements are proved with the tame complex `A → A × A → A`, a bounded complex of finite
projective modules that computes `RΓ(Γ, A)` (`tameComplexIsoDerivedCochains`). Its dual is computed
by the linear dual complex, and the latter is the shifted tame complex of `A^∨(1)` by
`TauCeti.TameCohomology.tameDualityIso`.

## Main declarations

* `TauCeti.TameCohomology.tameComplexIsoDerivedCochains`: the tame complex computes `RΓ(Γ, A)`.
* `TauCeti.TameCohomology.isPerfect_derivedCochains`: `RΓ(Γ, A)` is perfect.
* `TauCeti.TameCohomology.torAmplitude_derivedCochains`: `RΓ(Γ, A)` has Tor amplitude in `[0, 2]`.
* `TauCeti.TameCohomology.derivedDualityIso`, `derivedDualityIso_hom_naturality`: the natural
  isomorphism `RΓ(Γ, A)^∨ ≅ RΓ(Γ, A^∨(χ))[2]`; `derivedDualityIso_hom` expresses it through the
  duality of tame complexes.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.2 and its proof.
-/

public section

noncomputable section

universe u v w w'

open CategoryTheory DerivedCategory Limits Opposite ComplexShape

namespace TauCeti.TameCohomology

open DerivedDeRham GraphOfGroups TauCeti.groupCohomology

section Complex

variable {k : Type u} {Γ : Type v} [Ring k] [Monoid Γ] {q : ℕ} {F τ : Γ}
  (h : F * τ = τ ^ q * F) (A : Rep.{w} k Γ)

/-- The tame complex of a representation on a projective module, extended by zero to a complex
indexed by `ℤ`, is K-projective. -/
instance isKProjective_extend_tameComplex [Module.Projective k A] :
    CochainComplex.IsKProjective ((tameComplex h A).extend embeddingUpNat) :=
  CochainComplex.isKProjective_extend_embeddingUpNat fun _ ↦ isZero_tameComplex_X h A

/-- The tame complex of a representation on a finite projective module represents a perfect
complex. -/
theorem isPerfect_Q_obj_extend_tameComplex [HasDerivedCategory.{w'} (ModuleCat.{w} k)]
    [Module.Finite k A] [Module.Projective k A] :
    IsPerfect k (Q.obj ((tameComplex h A).extend embeddingUpNat)) :=
  CochainComplex.isPerfect_Q_obj_extend_embeddingUpNat fun _ ↦ isZero_tameComplex_X h A

end Complex

section Group

variable {k Γ : Type u} [CommRing k] [Group Γ] {q : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ)

variable [HasDerivedCategory.{w} (ModuleCat.{u} k)] (A : Rep.{u} k Γ)

private instance isIso_Q_map_extendMap_tameComplexToCochains :
    IsIso (Q.map (HomologicalComplex.extendMap (tameComplexToCochains e A) embeddingUpNat)) := by
  rw [isIso_Q_map_iff_quasiIso, HomologicalComplex.quasiIso_extendMap_iff]
  infer_instance

/-- **The tame complex computes the derived cohomology of the tame group.** -/
def tameComplexIsoDerivedCochains :
    Q.obj ((tameComplex (of_true_mul_of_false e) A).extend embeddingUpNat) ≅
      (derivedCochainsFunctor k Γ).obj A :=
  let f := HomologicalComplex.extendMap (tameComplexToCochains e A) embeddingUpNat
  -- The instance is given by hand: the target of `Q.map f` is `(derivedCochainsFunctor k Γ).obj A`
  -- only after unfolding the composite functor, so instance search does not find it.
  @asIso _ _ _ _ (Q.map f) (isIso_Q_map_extendMap_tameComplexToCochains e A)

/-- The isomorphism `tameComplexIsoDerivedCochains` is induced by the comparison of the tame complex
with the inhomogeneous cochains. -/
@[simp]
theorem tameComplexIsoDerivedCochains_hom :
    (tameComplexIsoDerivedCochains e A).hom =
      Q.map (HomologicalComplex.extendMap (tameComplexToCochains e A) embeddingUpNat) :=
  (rfl)

variable {A} {B : Rep.{u} k Γ} (φ : A ⟶ B)

/-- The identification of the tame complex with the derived cohomology is natural in the
representation. -/
@[reassoc]
theorem tameComplexIsoDerivedCochains_hom_naturality :
    Q.map (HomologicalComplex.extendMap (tameComplexMap (of_true_mul_of_false e) φ)
        embeddingUpNat) ≫ (tameComplexIsoDerivedCochains e B).hom =
      (tameComplexIsoDerivedCochains e A).hom ≫ (derivedCochainsFunctor k Γ).map φ := by
  have h : Q.map (HomologicalComplex.extendMap (tameComplexMap (of_true_mul_of_false e) φ)
      embeddingUpNat) ≫ Q.map (HomologicalComplex.extendMap (tameComplexToCochains e B)
        embeddingUpNat) = Q.map (HomologicalComplex.extendMap (tameComplexToCochains e A)
      embeddingUpNat) ≫ Q.map (HomologicalComplex.extendMap
        (_root_.groupCohomology.cochainsMap (MonoidHom.id Γ) φ) embeddingUpNat) := by
    rw [← Q.map_comp, ← Q.map_comp, ← HomologicalComplex.extendMap_comp,
      ← HomologicalComplex.extendMap_comp, tameComplexToCochains_naturality]
  rw [tameComplexIsoDerivedCochains_hom, tameComplexIsoDerivedCochains_hom]
  -- `h` is the goal with the values of the composite functor `derivedCochainsFunctor` written out.
  -- They agree by definition, but not syntactically, so the rewrites above apply only to `h`.
  exact h

variable (A) in
include e in
/-- **The derived cohomology of the tame group is perfect** for representations on finite projective
modules. -/
theorem isPerfect_derivedCochains [Module.Finite k A] [Module.Projective k A] :
    IsPerfect k ((derivedCochainsFunctor k Γ).obj A) :=
  (isPerfect_Q_obj_extend_tameComplex _ A).of_iso (tameComplexIsoDerivedCochains e A)

variable (A) in
include e in
/-- **The derived cohomology of the tame group has Tor amplitude in `[0, 2]`** for representations
on flat modules. -/
theorem torAmplitude_derivedCochains [Module.Flat k A] :
    torAmplitude (ModuleCat.{u} k) 0 2 ((derivedCochainsFunctor k Γ).obj A) :=
  (torAmplitude _ 0 2).prop_of_iso (tameComplexIsoDerivedCochains e A)
    (CochainComplex.torAmplitude_Q_obj_extend_embeddingUpNat fun _ ↦ isZero_tameComplex_X _ A)

variable {χ : Γ →* kˣ} (hF : (χ (e (.of true)) : k) = q) (hτ : χ (e (.of false)) = 1)

variable (A) in
/-- **Tate duality for the tame group.** Let `A` be a representation of the tame group on a finite
projective module over a commutative ring `k`, and let `χ` be the character with `χ F = q` and
`χ τ = 1`. Then the dual of `RΓ(Γ, A)` is `RΓ(Γ, A^∨(χ))[2]`. -/
def derivedDualityIso [Module.Finite k A] [Module.Projective k A] :
    (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).obj
        (op ((derivedCochainsFunctor k Γ).obj A)) ≅
      ((derivedCochainsFunctor k Γ).obj (Rep.twistedDual χ A))⟦(2 : ℤ)⟧ :=
  (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).mapIso
      (tameComplexIsoDerivedCochains e A).op ≪≫
    derivedCoefficientDualQObjIso k _ ≪≫
    Q.mapIso (tameDualityIso (of_true_mul_of_false e) hF hτ A).symm ≪≫
    (Q.commShiftIso (2 : ℤ)).app _ ≪≫
    (shiftFunctor _ (2 : ℤ)).mapIso (tameComplexIsoDerivedCochains e _)

variable (A) in
/-- The duality isomorphism of derived cohomology is the inverse of the duality isomorphism
`tameDualityIso` of tame complexes, under the identifications of `RΓ(Γ, -)` with the tame complex
and of the derived dual of the tame complex with its linear dual complex. -/
theorem derivedDualityIso_hom [Module.Finite k A] [Module.Projective k A] :
    (derivedDualityIso e A hF hτ).hom =
      (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).map
          (tameComplexIsoDerivedCochains e A).hom.op ≫
        (derivedCoefficientDualQObjIso k _).hom ≫
          Q.map (tameDualityIso (of_true_mul_of_false e) hF hτ A).inv ≫
            (Q.commShiftIso (2 : ℤ)).hom.app _ ≫
              (tameComplexIsoDerivedCochains e (Rep.twistedDual χ A)).hom⟦(2 : ℤ)⟧' :=
  (rfl)

/-- **Tate duality for the tame group is natural** in the representation. -/
@[reassoc]
theorem derivedDualityIso_hom_naturality [Module.Finite k A] [Module.Projective k A]
    [Module.Finite k B] [Module.Projective k B] :
    (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k))).map
        ((derivedCochainsFunctor k Γ).map φ).op ≫
        (derivedDualityIso e A hF hτ).hom =
      (derivedDualityIso e B hF hτ).hom ≫
        ((derivedCochainsFunctor k Γ).map (Rep.twistedDualMap χ φ))⟦(2 : ℤ)⟧' := by
  let h := of_true_mul_of_false e
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} k)) (2 : ℤ)
  -- The five squares for the five isomorphisms in the definition of the duality isomorphism.
  have s₁ := (CommSq.mk (tameComplexIsoDerivedCochains_hom_naturality e φ)).flip.op.map
    (derivedDual k ((singleFunctor (ModuleCat k) 0).obj (ModuleCat.of k k)))
  have s₂ := CommSq.mk (derivedCoefficientDualQObjIso_hom_naturality k
    (HomologicalComplex.extendMap (tameComplexMap h φ) embeddingUpNat)).symm
  have s₃ := (CommSq.horiz_inv (f := tameDualityIso h hF hτ B) (i := tameDualityIso h hF hτ A)
    (CommSq.mk (tameDualityIso_hom_naturality h hF hτ φ).symm)).map Q
  have s₄ := CommSq.mk (Q.commShiftIso_hom_naturality (HomologicalComplex.extendMap
    (tameComplexMap h (Rep.twistedDualMap χ φ)) embeddingUpNat) (2 : ℤ)).symm
  have s₅ := (CommSq.mk (tameComplexIsoDerivedCochains_hom_naturality e
    (Rep.twistedDualMap χ φ)).symm).map S
  rw [derivedDualityIso_hom, derivedDualityIso_hom]
  -- The goal is the outer square of the composite of the five squares.
  exact (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp (s₄.horiz_comp s₅)))).w.symm

end Group

end TauCeti.TameCohomology
