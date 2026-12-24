/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DerivedCategory.CoefficientBiduality.Basic
public import TauCeti.Algebra.Homology.ModuleCat.Perfect.Basic
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.DerivedCochains
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Tame.Duality
import TauCeti.Algebra.Homology.Embedding.CochainComplex
import TauCeti.GroupTheory.GraphOfGroups.Cyclic.BaumslagSolitar.Abelianization

/-!
# Duality for the derived cohomology of the tame group

Let `Γ` be the tame group, with generators `F` and `τ` and the relation `F * τ * F⁻¹ = τ ^ q`, and
let `A` be a representation of `Γ` over a commutative ring `k`. The derived cohomology `RΓ(Γ, A)` is
the object of the derived category of `k`-modules given by the inhomogeneous cochains of `A`
(`TauCeti.groupCohomology.derivedCochainsFunctor`). This file proves that, for `A` finite and
projective over `k`,

* `RΓ(Γ, A)` is a perfect complex, and
* if `q` is a unit of `k`, then `RΓ(Γ, A)^∨ ≅ RΓ(Γ, A^∨(1))[2]`, naturally in `A`.

Here `A^∨(1)` is the contragredient representation twisted by the character `χ` with `χ F = q` and
`χ τ = 1`, which exists exactly when `q` is a unit. This is the tame part of local Tate duality: if
`q` is the order of the residue field of a local field, then `Γ` is a dense subgroup of the tame
quotient of the Weil group, `F` is a lift of the arithmetic Frobenius, and `χ` is the
cyclotomic character.

Both statements are proved with the tame complex `A → A × A → A`, a bounded complex of finite
projective modules that computes `RΓ(Γ, A)` (`tameComplexIsoDerivedCochains`). Its dual is computed
by the linear dual complex, and the latter is the shifted tame complex of `A^∨(1)` by
`TauCeti.TameCohomology.tameDualityIso`.

## Main declarations

* `TauCeti.TameCohomology.tameComplexIsoDerivedCochains`: the tame complex computes `RΓ(Γ, A)`.
* `TauCeti.TameCohomology.isPerfect_derivedCochains`: `RΓ(Γ, A)` is perfect.
* `TauCeti.TameCohomology.derivedDualityIso`, `derivedDualityIso_hom_naturality`: the natural
  isomorphism `RΓ(Γ, A)^∨ ≅ RΓ(Γ, A^∨(χ))[2]`.
* `TauCeti.TameCohomology.exists_character_iff`: the character `χ` exists exactly when `q` is a
  unit.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.2.2 and its proof.
-/

public section

noncomputable section

universe u w

open CategoryTheory DerivedCategory Limits Opposite ComplexShape

namespace TauCeti.TameCohomology

open DerivedDeRham GraphOfGroups TauCeti.groupCohomology

section Complex

variable {k Γ : Type u} [CommRing k] [Group Γ] {q : ℕ} {F τ : Γ} (h : F * τ = τ ^ q * F)
  (A : Rep.{u} k Γ)

/-- The tame complex of a representation on a projective module, extended by zero to a complex
indexed by `ℤ`, is K-projective: it is a bounded complex of projective modules. -/
instance isKProjective_extend_tameComplex [Module.Projective k A] :
    CochainComplex.IsKProjective ((tameComplex h A).extend embeddingUpNat) :=
  have := CochainComplex.isStrictlyLE_extend_embeddingUpNat fun _ ↦ isZero_tameComplex_X h A
  CochainComplex.isKProjective_of_projective _ (2 : ℕ)

/-- The tame complex of a representation on a finite projective module represents a perfect
complex. -/
theorem isPerfect_Q_obj_extend_tameComplex [HasDerivedCategory.{w} (ModuleCat.{u} k)]
    [Module.Finite k A] [Module.Projective k A] :
    IsPerfect k (Q.obj ((tameComplex h A).extend embeddingUpNat)) := by
  have hX (i : ℤ) : Module.Finite k (((tameComplex h A).extend embeddingUpNat).X i) ∧
      Module.Projective k (((tameComplex h A).extend embeddingUpNat).X i) := by
    by_cases hi : ∃ n, embeddingUpNat.f n = i
    · obtain ⟨n, hn⟩ := hi
      let e := ((tameComplex h A).extendXIso embeddingUpNat hn).toLinearEquiv.symm
      exact ⟨.equiv e, .of_equiv e⟩
    · have := ModuleCat.subsingleton_of_isZero
        ((tameComplex h A).isZero_extend_X embeddingUpNat i fun n hn ↦ hi ⟨n, hn⟩)
      exact ⟨inferInstance, inferInstance⟩
  have := fun i ↦ (hX i).1
  have := fun i ↦ (hX i).2
  exact CochainComplex.isPerfect_Q_obj _ ((CochainComplex.bounded_iff _ _).2 ⟨0, (2 : ℕ),
    inferInstance, CochainComplex.isStrictlyLE_extend_embeddingUpNat fun _ ↦
      isZero_tameComplex_X h A⟩)

end Complex

section Group

variable {k Γ : Type u} [CommRing k] [Group Γ] {q : ℕ}
  (e : PresentedGroup {baumslagSolitarRelator (q : ℤ) 1} ≃* Γ)

/-- The character `χ` of the tame group with `χ F = q` and `χ τ = 1`, by which the dual is twisted,
exists exactly when `q` is a unit. -/
theorem exists_character_iff :
    (∃ χ : Γ →* kˣ, (χ (e (.of true)) : k) = q ∧ χ (e (.of false)) = 1) ↔ IsUnit (q : k) := by
  refine ⟨fun ⟨χ, hF, _⟩ ↦ hF ▸ (χ _).isUnit, fun hq ↦ ?_⟩
  refine ⟨((baumslagSolitarRelatorHomEquiv q 1 kˣ).symm (1, hq.unit)).comp e.symm.toMonoidHom,
    ?_, ?_⟩ <;> simp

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
  @asIso _ _ _ _ (Q.map f) (isIso_Q_map_extendMap_tameComplexToCochains e A)

variable {A} {B : Rep.{u} k Γ} (φ : A ⟶ B)

/-- The identification of the tame complex with the derived cohomology is natural in the
representation. -/
@[reassoc]
theorem tameComplexIsoDerivedCochains_hom_naturality :
    Q.map (HomologicalComplex.extendMap (tameComplexMap (of_true_mul_of_false e) φ)
        embeddingUpNat) ≫ (tameComplexIsoDerivedCochains e B).hom =
      (tameComplexIsoDerivedCochains e A).hom ≫ (derivedCochainsFunctor k Γ).map φ := by
  let E := embeddingUpNat.extendFunctor (ModuleCat.{u} k)
  exact (Q.map_comp _ _).symm.trans <| Eq.trans (congrArg Q.map <| (E.map_comp _ _).symm.trans <|
    (congrArg E.map (tameComplexToCochains_naturality e φ)).trans (E.map_comp _ _)) (Q.map_comp _ _)

variable (A) in
include e in
/-- **The derived cohomology of the tame group is perfect** for representations on finite projective
modules. -/
theorem isPerfect_derivedCochains [Module.Finite k A] [Module.Projective k A] :
    IsPerfect k ((derivedCochainsFunctor k Γ).obj A) :=
  (isPerfect_Q_obj_extend_tameComplex _ A).of_iso (tameComplexIsoDerivedCochains e A)

variable {χ : Γ →* kˣ} (hF : (χ (e (.of true)) : k) = q) (hτ : χ (e (.of false)) = 1)

variable (A) in
/-- **Tate duality for the tame group.** Let `A` be a representation of the tame group on a finite
projective module over a commutative ring `k`, and let `χ` be the character with `χ F = q` and
`χ τ = 1`. Then the dual of `RΓ(Γ, A)` is `RΓ(Γ, A^∨(χ))[2]`. -/
def derivedDualityIso [Module.Finite k A] [Module.Projective k A] :
    (derivedCoefficientDual k).obj (op ((derivedCochainsFunctor k Γ).obj A)) ≅
      ((derivedCochainsFunctor k Γ).obj (Rep.twistedDual χ A))⟦((2 : ℕ) : ℤ)⟧ :=
  (derivedCoefficientDual k).mapIso (tameComplexIsoDerivedCochains e A).op ≪≫
    derivedCoefficientDualQObjIso k _ ≪≫
    Q.mapIso (tameDualityIso (of_true_mul_of_false e) hF hτ A).symm ≪≫
    (Q.commShiftIso ((2 : ℕ) : ℤ)).app _ ≪≫
    (shiftFunctor _ ((2 : ℕ) : ℤ)).mapIso (tameComplexIsoDerivedCochains e _)

/-- **Tate duality for the tame group is natural** in the representation. -/
@[reassoc]
theorem derivedDualityIso_hom_naturality [Module.Finite k A] [Module.Projective k A]
    [Module.Finite k B] [Module.Projective k B] :
    (derivedCoefficientDual k).map ((derivedCochainsFunctor k Γ).map φ).op ≫
        (derivedDualityIso e A hF hτ).hom =
      (derivedDualityIso e B hF hτ).hom ≫
        ((derivedCochainsFunctor k Γ).map (Rep.twistedDualMap χ φ))⟦((2 : ℕ) : ℤ)⟧' := by
  let h := of_true_mul_of_false e
  let S := shiftFunctor (DerivedCategory (ModuleCat.{u} k)) ((2 : ℕ) : ℤ)
  -- The five squares for the five isomorphisms in the definition of the duality isomorphism.
  have s₁ := (CommSq.mk (tameComplexIsoDerivedCochains_hom_naturality e φ)).flip.op.map
    (derivedCoefficientDual k)
  have s₂ := CommSq.mk (derivedCoefficientDualQObjIso_hom_naturality k
    (HomologicalComplex.extendMap (tameComplexMap h φ) embeddingUpNat)).symm
  have s₃ := (CommSq.horiz_inv (f := tameDualityIso h hF hτ B) (i := tameDualityIso h hF hτ A)
    (CommSq.mk (tameDualityIso_hom_naturality h hF hτ φ).symm)).map Q
  have s₄ := CommSq.mk (Q.commShiftIso_hom_naturality (HomologicalComplex.extendMap
    (tameComplexMap h (Rep.twistedDualMap χ φ)) embeddingUpNat) ((2 : ℕ) : ℤ)).symm
  have s₅ := (CommSq.mk (tameComplexIsoDerivedCochains_hom_naturality e
    (Rep.twistedDualMap χ φ)).symm).map S
  exact (s₁.horiz_comp (s₂.horiz_comp (s₃.horiz_comp (s₄.horiz_comp s₅)))).w.symm

end Group

end TauCeti.TameCohomology
