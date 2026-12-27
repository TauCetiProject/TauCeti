/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.Algebra
import TauCeti.RingTheory.Ideal.Colon

/-!
# Ideals and quotients of almost algebras

Let `S = (V, m)` be a basic setup and `A` an almost `V`-algebra. An ideal of `A` is represented by
an ideal `I` of the ring `A_*` of almost elements, and two ideals of `A_*` represent the same ideal
of `A` when they have the same saturation `{x | m • x ⊆ I}`. This file defines the saturation and
the quotient `A / I`, and describes the kernel and the image of `A_* → (A / I)_*`.

## Main definitions

* `TauCeti.Almost.Algebra.idealElements`: the saturation of an ideal `I` of `A_*`, that is the
  almost elements `x` with `ε • x ∈ I` for all `ε ∈ m`.
* `TauCeti.Almost.Algebra.quotient` and `TauCeti.Almost.Algebra.toQuotient`: the almost algebra
  `A / I` and the projection `A ⟶ A / I`, an epimorphism.
* `TauCeti.Almost.Algebra.quotientDesc`: the morphism `A / I ⟶ B` induced by a morphism `f : A ⟶ B`
  such that `f_*` is zero on `I`.

## Main results

* `TauCeti.Almost.Algebra.le_idealElements_iff`: an ideal `K` lies in the saturation of `I` iff
  `m K ≤ I`.
* `TauCeti.Almost.Algebra.idealElements_idealElements`: the saturation is idempotent.
* `TauCeti.Almost.Algebra.elements_map_toQuotient_eq_zero_iff`: the kernel of `A_* → (A / I)_*` is
  the saturation of `I`.
* `TauCeti.Almost.Algebra.exists_elements_map_toQuotient_eq_smul`: for `ε ∈ m` and `y ∈ (A / I)_*`,
  the multiple `ε • y` lifts to `A_*`.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §2.2 and §5.1.
-/

public section

universe u

open CategoryTheory

namespace TauCeti.Almost.Algebra

variable {V : Type u} [CommRing V] (S : BasicSetup V) (A : Algebra S)

/-! ### The saturation of an ideal -/

/-- The **saturation** of an ideal `I` of `A_*`: the almost elements `x` with `ε • x ∈ I` for all
`ε ∈ m` (`mem_idealElements`), that is the colon ideal `(I : m A_*)`. These are the almost elements
of the ideal of `A` that `I` represents. -/
noncomputable def idealElements (I : Ideal ((elements S).obj A)) : Ideal ((elements S).obj A) :=
  I.colon (S.ideal.map (algebraMap V ((elements S).obj A)) : Set ((elements S).obj A))

variable {S A} {I J K : Ideal ((elements S).obj A)}

/-- An almost element `x` lies in the saturation of `I` iff `m • x ⊆ I`. -/
@[simp]
theorem mem_idealElements {x : (elements S).obj A} :
    x ∈ idealElements S A I ↔ ∀ ε ∈ S.ideal, ε • x ∈ I := by
  rw [idealElements, Ideal.map, Ideal.colon_span]
  simp [Submodule.mem_colon, _root_.Algebra.smul_def, mul_comm x]

/-- An ideal lies in its saturation. -/
theorem le_idealElements : I ≤ idealElements S A I :=
  Ideal.le_colon

/-- An ideal `K` lies in the saturation of `I` iff the product of `m` with `K` lies in `I`. -/
theorem le_idealElements_iff :
    K ≤ idealElements S A I ↔ S.ideal.map (algebraMap V ((elements S).obj A)) * K ≤ I := by
  rw [mul_comm]
  exact Ideal.le_colon_iff

/-- The product of `m` with the saturation of `I` lies in `I`. -/
theorem ideal_map_mul_idealElements_le :
    S.ideal.map (algebraMap V ((elements S).obj A)) * idealElements S A I ≤ I :=
  le_idealElements_iff.mp le_rfl

/-- A larger ideal has a larger saturation. -/
@[gcongr]
theorem idealElements_mono (h : I ≤ J) : idealElements S A I ≤ idealElements S A J :=
  Submodule.colon_mono h subset_rfl

/-- The saturation is idempotent. -/
@[simp]
theorem idealElements_idealElements :
    idealElements S A (idealElements S A I) = idealElements S A I := by
  have h : IsIdempotentElem (S.ideal.map (algebraMap V ((elements S).obj A))) :=
    S.isIdempotentElem.map (Ideal.mapHom _)
  refine le_antisymm (le_idealElements_iff.mpr ?_) le_idealElements
  rw [← h.eq, mul_assoc]
  exact (Ideal.mul_mono_right ideal_map_mul_idealElements_le).trans ideal_map_mul_idealElements_le

/-- The powers of the saturation of `I` lie in the saturations of the powers of `I`. -/
theorem idealElements_pow_le (n : ℕ) : idealElements S A I ^ n ≤ idealElements S A (I ^ n) := by
  have h : IsIdempotentElem (S.ideal.map (algebraMap V ((elements S).obj A))) :=
    S.isIdempotentElem.map (Ideal.mapHom _)
  rw [le_idealElements_iff]
  calc _ ≤ S.ideal.map (algebraMap V ((elements S).obj A)) ^ n * idealElements S A I ^ n :=
        Ideal.mul_mono_left ((h.pow_succ_eq n).ge.trans (Ideal.pow_le_pow_right n.le_succ))
    _ ≤ I ^ n := by
        rw [← mul_pow]
        exact Ideal.pow_right_mono ideal_map_mul_idealElements_le n

/-! ### The quotient by an ideal -/

variable (S A)

/-- The **quotient** `A / I` of an almost algebra by an ideal: the almostification of `A_* ⧸ I`.
It is reducible because the lemmas on `toAlmost` apply to it. -/
noncomputable abbrev quotient (I : Ideal ((elements S).obj A)) : Algebra S :=
  (toAlmost S).obj (CommAlgCat.of V ((elements S).obj A ⧸ I))

/-- The quotient map `A_* → A_* ⧸ I` as a morphism of `CommAlgCat V`. -/
private noncomputable abbrev quotientMk (I : Ideal ((elements S).obj A)) :
    (elements S).obj A ⟶ CommAlgCat.of V ((elements S).obj A ⧸ I) :=
  ConcreteCategory.ofHom (C := CommAlgCat.{u} V) (Ideal.Quotient.mkₐ V I)

/-- The **projection** `A ⟶ A / I`: the almostification of `A_* → A_* ⧸ I`, composed with
`A ≅ (A_*)^a`. Its values on almost elements are in `elements_map_toQuotient_apply`. -/
noncomputable def toQuotient (I : Ideal ((elements S).obj A)) : A ⟶ quotient S A I :=
  inv ((adj S).counit.app A) ≫ (toAlmost S).map (quotientMk S A I)

/-- The linear map of almost modules underlying the projection `A ⟶ A / I` is an epimorphism. -/
private theorem epi_toQuotient_hom_hom (I : Ideal ((elements S).obj A)) :
    Epi (toQuotient S A I).hom.hom := by
  have h : Epi ((Module.toAlmost S).map
      (ModuleCat.ofHom (quotientMk S A I).hom.toLinearMap)) := by
    rw [Module.epi_toAlmost_map_iff]
    have : Subsingleton (((elements S).obj A ⧸ I) ⧸
        LinearMap.range (quotientMk S A I).hom.toLinearMap) :=
      Submodule.Quotient.subsingleton_iff.mpr
        (LinearMap.range_eq_top.mpr (Ideal.Quotient.mkₐ_surjective V I))
    exact S.isAlmostZero_of_subsingleton
  have : Epi ((toAlmost S).map (quotientMk S A I)).hom.hom := by
    rw [toAlmost_map_hom_hom]
    exact h
  exact epi_comp (inv ((adj S).counit.app A)).hom.hom
    ((toAlmost S).map (quotientMk S A I)).hom.hom

/-- The projection `A ⟶ A / I` is an epimorphism. -/
instance epi_toQuotient (I : Ideal ((elements S).obj A)) : Epi (toQuotient S A I) :=
  have := epi_toQuotient_hom_hom S A I
  (CommMon.forget (Module S)).epi_of_epi_map this

variable {S A}

/-- The morphism `A / I ⟶ B` **induced** by a morphism `f : A ⟶ B` such that `f_*` is zero on `I`.
It is the only one whose composite with the projection is `f`, since `toQuotient S A I` is an
epimorphism. -/
noncomputable def quotientDesc {B : Algebra S} (f : A ⟶ B)
    (hf : ∀ x ∈ I, (elements S).map f x = 0) : quotient S A I ⟶ B :=
  (toAlmost S).map (CommAlgCat.ofHom (Ideal.Quotient.liftₐ I ((elements S).map f).hom hf)) ≫
    (adj S).counit.app B

/-- The projection `A ⟶ A / I` followed by the morphism that `f` induces is `f`. -/
@[reassoc (attr := simp)]
theorem toQuotient_quotientDesc {B : Algebra S} (f : A ⟶ B)
    (hf : ∀ x ∈ I, (elements S).map f x = 0) : toQuotient S A I ≫ quotientDesc f hf = f := by
  have h : quotientMk S A I ≫
      CommAlgCat.ofHom (Ideal.Quotient.liftₐ I ((elements S).map f).hom hf) =
        (elements S).map f :=
    CommAlgCat.hom_ext (Ideal.Quotient.liftₐ_comp I _ hf)
  rw [toQuotient, quotientDesc, Category.assoc, ← Functor.map_comp_assoc, h, IsIso.inv_comp_eq]
  exact (adj S).counit.naturality f

/-- On almost elements, the projection `A ⟶ A / I` is the quotient map `A_* → A_* ⧸ I` followed by
the unit of the adjunction between almostification and almost elements. -/
theorem elements_map_toQuotient_apply (x : (elements S).obj A) :
    (elements S).map (toQuotient S A I) x = ((adj S).unit.app
      (CommAlgCat.of V ((elements S).obj A ⧸ I))).hom (Ideal.Quotient.mk I x) := by
  have h : (elements S).map (toQuotient S A I) = quotientMk S A I ≫
      (adj S).unit.app (CommAlgCat.of V ((elements S).obj A ⧸ I)) := by
    rw [toQuotient, Functor.map_comp, Functor.map_inv,
      IsIso.inv_eq_of_inv_hom_id ((adj S).right_triangle_components A)]
    exact (adj S).unit_naturality _
  rw [h, CommAlgCat.comp_apply]
  -- The value of `quotientMk S A I` at `x` is `Ideal.Quotient.mk I x` by definition.
  rfl

-- Not a `simp` lemma: `elements_map_apply` rewrites the left-hand side first.
/-- The kernel of `A_* → (A / I)_*` is the saturation of `I`. -/
theorem elements_map_toQuotient_eq_zero_iff {x : (elements S).obj A} :
    (elements S).map (toQuotient S A I) x = 0 ↔ x ∈ idealElements S A I := by
  have h := (BasicSetup.isAlmostIso_iff.mp
    (isAlmostIso_adj_unit_app S (CommAlgCat.of V ((elements S).obj A ⧸ I)))).1
  have hmk {ε : V} : ε • Ideal.Quotient.mk I x = 0 ↔ ε • x ∈ I := by
    rw [← Ideal.Quotient.mkₐ_eq_mk V, ← map_smul, Ideal.Quotient.mkₐ_eq_mk,
      Ideal.Quotient.eq_zero_iff_mem]
  rw [elements_map_toQuotient_apply, mem_idealElements]
  refine ⟨fun hx ε hε ↦ hmk.mp ?_, fun hx ↦ eq_zero_of_forall_smul_eq_zero fun ε hε ↦ ?_⟩
  · have hx' := congrArg Subtype.val (h.smul_eq_zero hε ⟨_, LinearMap.mem_ker.mpr hx⟩)
    rwa [Submodule.coe_smul, ZeroMemClass.coe_zero] at hx'
  · rw [← map_smul, hmk.mpr (hx ε hε), map_zero]

/-- For `ε ∈ m`, the multiple `ε • y` of an almost element `y` of `A / I` lifts to `A_*`. -/
theorem exists_elements_map_toQuotient_eq_smul (y : (elements S).obj (quotient S A I)) {ε : V}
    (hε : ε ∈ S.ideal) : ∃ x, (elements S).map (toQuotient S A I) x = ε • y := by
  have := epi_toQuotient_hom_hom S A I
  -- By unfolding `elements`, `(elements S).map` is `Module.elements` on the underlying linear map.
  exact Module.exists_elements_lift_smul S (toQuotient S A I).hom.hom y hε

end TauCeti.Almost.Algebra
