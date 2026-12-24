/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Restrict
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Smooth.CompactInduction.Frobenius

/-!
# Compact induction from an open subgroup is algebraic induction

Let `H` be an open subgroup of a topological group `G` and `σ` a smooth representation of `H`
over a commutative ring `A`. Mathlib's algebraic induction `Representation.ind H.subtype σ` is the
coinvariants `(A[G] ⊗ σ)_H`. This file identifies it with the compact induction
`σ.compactInduction`, which consists of the smooth functions `f` on `G` with `f (h g) = σ h (f g)`
whose support is compact modulo `H`. The map from compact induction is the extension
`Representation.IntertwiningMap.compactInductionLift` of `w ↦ ⟦1 ⊗ w⟧`, which sums over the
finitely many cosets `H x` in the support of a function.

Both sides are characterized by Frobenius reciprocity: the map out of the algebraic induction is
the adjoint of the identity-coset embedding of `σ`, and the map out of compact induction is its
extension `Representation.IntertwiningMap.compactInductionLift` of the class `⟦1 ⊗ w⟧`.

The equivalences form a natural isomorphism between compact induction, followed by the inclusion
of smooth representations into all representations, and Mathlib's functor `Rep.indFunctor`. Under
this isomorphism Frobenius reciprocity for compact induction, `TauCeti.SmoothRep.cIndResAdjunction`,
is the restriction of Mathlib's `Rep.indResAdjunction` to smooth representations.

## Main definitions

* `Representation.indToCompactInduction`: the intertwining map `⟦x ⊗ w⟧ ↦ x⁻¹ • 1_H w`, where
  `1_H w` is the identity-coset vector of `w`.
* `Representation.compactInductionToInd`: the intertwining map out of compact induction that
  sends the identity-coset vector of `w` to `⟦1 ⊗ w⟧`.
* `Representation.compactInductionEquivInd`: the equivalence of representations of `G`
  between compact induction and algebraic induction.
* `TauCeti.SmoothRep.cIndCompιIso`: the natural isomorphism between compact induction and
  `Rep.indFunctor`, as functors from smooth representations of `H` to representations of `G`.

## Main results

* `Representation.indToCompactInduction_mk`: the value of `indToCompactInduction` on a class.
* `Representation.compactInductionToInd_compactInductionOfSmooth`,
  `Representation.compactInductionToInd_compactInductionUnit`: the value of
  `compactInductionToInd` on an identity-coset vector.
* `Representation.compactInductionToInd_eq_sum`: the explicit formula for `compactInductionToInd`
  as a finite sum over cosets.
* `Representation.compactInductionToInd_natural`: `compactInductionToInd` is natural in `σ`.
* `Representation.indToCompactInduction_comp_compactInductionToInd`,
  `Representation.compactInductionToInd_comp_indToCompactInduction`: the two comparison maps are
  inverse to each other.
* `TauCeti.SmoothRep.restrictFullyFaithful_indResAdjunction`: the adjunction
  `Rep.indResAdjunction`, restricted to smooth representations along `cIndCompιIso`, is
  `TauCeti.SmoothRep.cIndResAdjunction`.
* `TauCeti.SmoothRep.cIndUnit_hom_eq`, `TauCeti.SmoothRep.cIndResAdjunction_counit_app_hom`,
  `TauCeti.SmoothRep.cIndResAdjunction_homEquiv_apply_hom`,
  `TauCeti.SmoothRep.cIndResAdjunction_homEquiv_symm_apply_hom`: the units, the counits and the
  hom-set bijections of the two adjunctions correspond under `cIndCompιIso`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §2.4, Theorem 2.4.1(d).
* C. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften **335**, Springer (2006), §2.5.
-/

public section

namespace Representation

variable {A G V W : Type*} [CommRing A] [Group G]
  [AddCommGroup V] [Module A V] [AddCommGroup W] [Module A W] {H : Subgroup G}
  {σ : Representation A H V} {τ : Representation A H W}

variable [TopologicalSpace G] [SeparatelyContinuousMul G] [IsSmooth σ]

/-- The comparison map from algebraic induction `(A[G] ⊗ σ)_H` to compact induction. It is the
extension `IndV.lift` to algebraic induction of the identity-coset embedding `compactInductionUnit`
of `σ`, and sends `⟦x ⊗ w⟧` to the translate of the identity-coset vector of `w` by `x⁻¹`. -/
noncomputable def indToCompactInduction (hH : IsOpen (H : Set G)) :
    (σ.ind H.subtype).IntertwiningMap σ.compactInduction.toRepresentation where
  toLinearMap := IndV.lift (B := σ.compactInduction.toSubmodule)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g
  isIntertwining' := IndV.lift_comp_ind (B := σ.compactInduction.toSubmodule)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g

/-- The comparison map from algebraic induction sends `⟦x ⊗ w⟧` to the translate by `x⁻¹` of the
identity-coset vector of `w`. -/
theorem indToCompactInduction_mk (hH : IsOpen (H : Set G)) (x : G) (w : V) :
    indToCompactInduction hH (IndV.mk H.subtype σ x w) =
      σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w) := by
  rw [indToCompactInduction, IntertwiningMap.coe_mk]
  exact IndV.lift_mk (B := σ.compactInduction.toSubmodule) (ρ := σ)
    (τ := σ.compactInduction.toRepresentation) H.subtype
    (compactInductionUnit (τ := σ) hH).toLinearMap
    (fun g ↦ (compactInductionUnit (τ := σ) hH).isIntertwining' g) x w

/-- The comparison map on a generator of algebraic induction, in the form that `simp` uses:
`IndV.mk` is an abbreviation that `simp` unfolds to the class of a pure tensor. -/
@[simp]
theorem indToCompactInduction_coinvariantsMk (hH : IsOpen (H : Set G)) (x : G) (w : V) :
    indToCompactInduction hH (Coinvariants.mk
        (Representation.tprod (MonoidHom.comp (leftRegular A G) H.subtype) σ)
        (MonoidAlgebra.single x 1 ⊗ₜ[A] w)) =
      σ.compactInduction.toRepresentation x⁻¹ (compactInductionUnit hH w) :=
  indToCompactInduction_mk hH x w

/-- The comparison map from compact induction to algebraic induction. It is the extension
`compactInductionLift` to compact induction of the embedding `w ↦ ⟦1 ⊗ w⟧`. -/
noncomputable def compactInductionToInd (hH : IsOpen (H : Set G)) :
    σ.compactInduction.toRepresentation.IntertwiningMap (σ.ind H.subtype) :=
  IntertwiningMap.compactInductionLift (τ := σ) (ρ := σ.ind H.subtype)
    { toLinearMap := IndV.mk H.subtype σ 1
      isIntertwining' g := LinearMap.ext fun w ↦ (ind_apply_map_mk_one H.subtype σ g w).symm } hH

omit [IsSmooth σ] in
/-- The comparison map from compact induction sends the identity-coset vector of a vector `w` with
open stabilizer to `⟦1 ⊗ w⟧`. The representation `σ` need not be smooth. -/
@[simp]
theorem compactInductionToInd_compactInductionOfSmooth (hH : IsOpen (H : Set G)) {w : V}
    (hw : IsOpen (σ.stabilizer w : Set H)) :
    compactInductionToInd hH (compactInductionOfSmooth hH hw) = IndV.mk H.subtype σ 1 w := by
  rw [compactInductionToInd, IntertwiningMap.compactInductionLift_apply_compactInductionOfSmooth,
    IntertwiningMap.coe_mk]

/-- The comparison map from compact induction sends the identity-coset vector of `w` to
`⟦1 ⊗ w⟧`. -/
@[simp]
theorem compactInductionToInd_compactInductionUnit (hH : IsOpen (H : Set G)) (w : V) :
    compactInductionToInd hH (compactInductionUnit hH w) = IndV.mk H.subtype σ 1 w := by
  rw [compactInductionUnit_apply hH w (IsSmooth.isOpen_stabilizer w),
    compactInductionToInd_compactInductionOfSmooth]

omit [IsSmooth σ] in
/-- **The explicit formula.** The comparison map from compact induction sends a function `v` to the
finite sum `∑ ⟦x⁻¹ ⊗ v (x⁻¹)⟧` over representatives `x` of the cosets `x H` with `v (x⁻¹) ≠ 0`. In
Mathlib's convention `⟦x⁻¹ ⊗ w⟧` is the class that is written `x ⊗ w` in `A[G] ⊗_{A[H]} σ`. -/
theorem compactInductionToInd_eq_sum (hH : IsOpen (H : Set G))
    (v : σ.compactInduction.toSubmodule) :
    compactInductionToInd hH v = ∑ q ∈ (finite_coindSupport_of_isOpen hH v).toFinset,
      IndV.mk H.subtype σ q.out⁻¹ (v.val.val q.out⁻¹) := by
  conv_lhs => rw [compactInduction_eq_sum_translate_compactInductionOfSmooth hH v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [IntertwiningMap.isIntertwining, compactInductionToInd_compactInductionOfSmooth, ind_mk,
    one_mul]

/-- The comparison map to algebraic induction followed by the comparison map back is the identity of
compact induction. -/
@[simp]
theorem indToCompactInduction_comp_compactInductionToInd (hH : IsOpen (H : Set G)) :
    (indToCompactInduction hH).comp (compactInductionToInd hH) =
      IntertwiningMap.id σ.compactInduction.toRepresentation := by
  refine IntertwiningMap.compactInduction_ext hH fun w hw ↦ ?_
  rw [← compactInductionUnit_apply hH w hw, IntertwiningMap.comp_apply,
    compactInductionToInd_compactInductionUnit, indToCompactInduction_mk]
  simp

/-- The comparison map to compact induction followed by the comparison map back is the identity of
algebraic induction. -/
@[simp]
theorem compactInductionToInd_comp_indToCompactInduction (hH : IsOpen (H : Set G)) :
    (compactInductionToInd hH).comp (indToCompactInduction hH) =
      IntertwiningMap.id (σ.ind H.subtype) := by
  -- Algebraic induction is spanned by the classes `⟦x ⊗ w⟧`.
  refine IntertwiningMap.ext (IndV.hom_ext H.subtype σ fun x ↦ LinearMap.ext fun w ↦ ?_)
  have h : compactInductionToInd hH (indToCompactInduction hH (IndV.mk H.subtype σ x w)) =
      IndV.mk H.subtype σ x w := by
    rw [indToCompactInduction_mk, IntertwiningMap.isIntertwining,
      compactInductionToInd_compactInductionUnit, ind_mk, one_mul, inv_inv]
  simpa using h

/-- The comparison map from algebraic induction is a left inverse of the one from compact
induction. -/
@[simp]
theorem indToCompactInduction_compactInductionToInd (hH : IsOpen (H : Set G))
    (f : σ.compactInduction.toSubmodule) :
    indToCompactInduction hH (compactInductionToInd hH f) = f :=
  DFunLike.congr_fun (indToCompactInduction_comp_compactInductionToInd hH) f

/-- The comparison map from compact induction is a left inverse of the one from algebraic
induction. -/
@[simp]
theorem compactInductionToInd_indToCompactInduction (hH : IsOpen (H : Set G))
    (z : IndV H.subtype σ) :
    compactInductionToInd hH (indToCompactInduction hH z) = z :=
  DFunLike.congr_fun (compactInductionToInd_comp_indToCompactInduction hH) z

/-- **Compact induction from an open subgroup is algebraic induction.** For an open subgroup `H`
of `G` and a smooth representation `σ` of `H` over a commutative ring, compact induction
`c-Ind_H^G σ` is equivalent, as a representation of `G`, to Mathlib's algebraic induction
`(A[G] ⊗ σ)_H` along `H.subtype`. The forward map is `compactInductionToInd`. -/
noncomputable def compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    σ.compactInduction.toRepresentation.Equiv (σ.ind H.subtype) :=
  Representation.Equiv.mk
    (LinearEquiv.ofLinearMap (compactInductionToInd hH).toLinearMap
      (indToCompactInduction hH).toLinearMap
      (congrArg IntertwiningMap.toLinearMap (compactInductionToInd_comp_indToCompactInduction hH))
      (congrArg IntertwiningMap.toLinearMap
        (indToCompactInduction_comp_compactInductionToInd hH)))
    fun g ↦ (compactInductionToInd hH).isIntertwining' g

/-- The equivalence is the comparison map `compactInductionToInd`. -/
@[simp]
theorem coe_compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    ⇑(compactInductionEquivInd (σ := σ) hH) = compactInductionToInd hH :=
  (rfl)

/-- The inverse of the equivalence is the comparison map `indToCompactInduction`. -/
@[simp]
theorem coe_compactInductionEquivInd_symm (hH : IsOpen (H : Set G)) :
    ⇑(compactInductionEquivInd (σ := σ) hH).symm = indToCompactInduction hH :=
  (rfl)

/-- As an intertwining map, the equivalence is the comparison map `compactInductionToInd`. -/
@[simp]
theorem toIntertwiningMap_compactInductionEquivInd (hH : IsOpen (H : Set G)) :
    (compactInductionEquivInd (σ := σ) hH).toIntertwiningMap = compactInductionToInd hH :=
  (rfl)

/-- As an intertwining map, the inverse of the equivalence is the comparison map
`indToCompactInduction`. -/
@[simp]
theorem toIntertwiningMap_compactInductionEquivInd_symm (hH : IsOpen (H : Set G)) :
    (compactInductionEquivInd (σ := σ) hH).symm.toIntertwiningMap = indToCompactInduction hH :=
  (rfl)

omit [IsSmooth σ] in
/-- **Naturality in `σ`.** The comparison map from compact induction to algebraic induction
commutes with an intertwining map `φ : σ → τ`, acting by `compactInductionMap φ` on compact
induction and by `IntertwiningMap.ind` on algebraic induction. The representations `σ` and `τ`
need not be smooth. -/
theorem compactInductionToInd_natural (hH : IsOpen (H : Set G)) (φ : σ.IntertwiningMap τ) :
    (compactInductionToInd hH).comp (compactInductionMap φ) =
      (φ.ind H.subtype).comp (compactInductionToInd hH) := by
  refine IntertwiningMap.compactInduction_ext hH fun w hw ↦ ?_
  have hw' : IsOpen (τ.stabilizer (φ w) : Set H) := Subgroup.isOpen_mono (φ.stabilizer_le w) hw
  rw [IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
    compactInductionMap_compactInductionOfSmooth hH φ hw hw',
    compactInductionToInd_compactInductionOfSmooth, compactInductionToInd_compactInductionOfSmooth]
  exact (IntertwiningMap.ind_mk H.subtype φ 1 w).symm

end Representation

namespace TauCeti.SmoothRep

open CategoryTheory _root_.Representation

universe u v w

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {H : Subgroup G}

/-- **Compact induction from an open subgroup is algebraic induction, as functors.** For an open
subgroup `H` of `G`, compact induction of smooth representations of `H`, regarded as a functor to
all representations of `G`, is naturally isomorphic to Mathlib's `Rep.indFunctor` along
`H.subtype`. The components are the equivalences `Representation.compactInductionEquivInd`. -/
noncomputable def cIndCompιIso (hH : IsOpen (H : Set G)) :
    cIndFunctor.{u, v, max u w} A H ⋙ ι A G ≅ ι A H ⋙ Rep.indFunctor A H.subtype :=
  NatIso.ofComponents (fun X ↦ Rep.mkIso (compactInductionEquivInd (σ := X.obj.ρ) hH)) fun f ↦
    Rep.hom_ext ((compactInductionToInd_natural hH f.hom.hom).trans
      (congrArg (fun φ ↦ φ.comp (compactInductionToInd hH)) (Rep.indMap_hom H.subtype f.hom).symm))

/-- The components of `cIndCompιIso` are the comparison maps `compactInductionToInd`. -/
@[simp]
theorem cIndCompιIso_hom_app_hom (hH : IsOpen (H : Set G)) (X : SmoothRep.{max u v w} A H) :
    ((cIndCompιIso.{u, v, w} hH).hom.app X).hom = compactInductionToInd (σ := X.obj.ρ) hH :=
  (rfl)

/-- The components of the inverse of `cIndCompιIso` are the comparison maps
`indToCompactInduction`. -/
@[simp]
theorem cIndCompιIso_inv_app_hom (hH : IsOpen (H : Set G)) (X : SmoothRep.{max u v w} A H) :
    ((cIndCompιIso.{u, v, w} hH).inv.app X).hom = indToCompactInduction (σ := X.obj.ρ) hH :=
  (rfl)

/-- **The units correspond.** The identity-coset embedding `σ → (c-Ind_H^G σ)|_H` is the unit
`w ↦ ⟦1 ⊗ w⟧` of `Rep.indResAdjunction` followed by the comparison of algebraic induction with
compact induction. -/
theorem cIndUnit_hom_eq (hH : IsOpen (H : Set G)) (X : SmoothRep.{max u v w} A H) :
    (cIndUnit.{u, v, max u w} hH X).hom = (Rep.indResAdjunction.{w} A H.subtype).unit.app X.obj ≫
      (Rep.resFunctor H.subtype).map ((cIndCompιIso.{u, v, w} hH).inv.app X) := by
  refine Rep.hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ ?_))
  have h : indToCompactInduction (σ := X.obj.ρ) hH (IndV.mk H.subtype X.obj.ρ 1 x) =
      compactInductionUnit hH x := by
    simp
  refine (cIndUnit_hom_hom_apply hH X x).trans (h.symm.trans ?_)
  rw [← Rep.indResAdjunction_unit_app_hom_apply, ← cIndCompιIso_inv_app_hom]
  -- Restriction to `H` keeps the linear map of a morphism (`Rep.resMap_hom_apply`).
  exact (Rep.resMap_hom_apply H.subtype ((cIndCompιIso.{u, v, w} hH).inv.app X) _).symm

/-- **Frobenius reciprocity for compact induction is Mathlib's `Rep.indResAdjunction`.** For an open
subgroup `H` of `G`, restrict the adjunction between algebraic induction and restriction to the full
subcategories of smooth representations, where `cIndCompιIso` identifies algebraic induction with
compact induction. The result is the adjunction `cIndResAdjunction`. -/
theorem restrictFullyFaithful_indResAdjunction (hH : IsOpen (H : Set G)) :
    (Rep.indResAdjunction.{w} A H.subtype).restrictFullyFaithful
      (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
      (cIndCompιIso.{u, v, w} hH).symm
      (Iso.refl (ι A G ⋙ Rep.resFunctor H.subtype) :
        _ ≅ resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙ ι A H) =
      cIndResAdjunction.{u, v, max u w} hH := by
  refine Adjunction.ext (NatTrans.ext (funext fun X ↦ (ι A H).map_injective ?_))
  refine Eq.trans ((Rep.indResAdjunction.{w} A H.subtype).map_restrictFullyFaithful_unit_app
    (isSmoothProperty A H).fullyFaithfulι (isSmoothProperty A G).fullyFaithfulι _ _ X) ?_
  refine Eq.trans ?_ ((cIndUnit_hom_eq.{u, v, w} hH X).symm.trans
    (congrArg (ι A H).map (cIndResAdjunction_unit_app hH X)).symm)
  -- The comparison on the side of restriction is the identity.
  exact congrArg ((Rep.indResAdjunction.{w} A H.subtype).unit.app X.obj ≫ ·)
    (Category.comp_id ((Rep.resFunctor H.subtype).map ((cIndCompιIso.{u, v, w} hH).inv.app X)))

/-- **The hom-set bijections correspond.** Under Frobenius reciprocity for compact induction, a
`G`-map `F : c-Ind_H^G σ → π` corresponds to the `H`-map that `Rep.indResAdjunction` attaches to
the composite of `F` with the comparison of algebraic induction with compact induction. -/
theorem cIndResAdjunction_homEquiv_apply_hom (hH : IsOpen (H : Set G))
    {X : SmoothRep.{max u v w} A H} {Y : SmoothRep.{max u v w} A G}
    (F : (cIndFunctor.{u, v, max u w} A H).obj X ⟶ Y) :
    ((cIndResAdjunction.{u, v, max u w} hH).homEquiv X Y F).hom =
      (Rep.indResAdjunction.{w} A H.subtype).homEquiv X.obj Y.obj
        ((cIndCompιIso.{u, v, w} hH).inv.app X ≫ F.hom) := by
  rw [cIndResAdjunction_homEquiv_apply, ObjectProperty.FullSubcategory.comp_hom, cIndUnit_hom_eq,
    Adjunction.homEquiv_unit, CategoryTheory.Functor.map_comp]
  -- On morphisms, restriction of smooth representations is `Rep.resMap` (`resFunctor_map_hom`).
  exact Category.assoc _ _ _

/-- **The inverse hom-set bijections correspond.** Under Frobenius reciprocity for compact
induction, an `H`-map `f : σ → π|_H` corresponds to the comparison of compact induction with
algebraic induction followed by the `G`-map that `Rep.indResAdjunction` attaches to `f`. -/
theorem cIndResAdjunction_homEquiv_symm_apply_hom (hH : IsOpen (H : Set G))
    {X : SmoothRep.{max u v w} A H} {Y : SmoothRep.{max u v w} A G}
    (f : X ⟶ (resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj Y) :
    (((cIndResAdjunction.{u, v, max u w} hH).homEquiv X Y).symm f).hom =
      (cIndCompιIso.{u, v, w} hH).hom.app X ≫
        ((Rep.indResAdjunction.{w} A H.subtype).homEquiv X.obj Y.obj).symm f.hom := by
  refine (Iso.inv_comp_eq ((cIndCompιIso.{u, v, w} hH).app X)).1 ((Equiv.eq_symm_apply _).2 ?_)
  exact (cIndResAdjunction_homEquiv_apply_hom.{u, v, w} hH _).symm.trans
    (congrArg (ι A H).map
      (((cIndResAdjunction.{u, v, max u w} hH).homEquiv X Y).apply_symm_apply f))

/-- **The counits correspond.** The counit `c-Ind_H^G (π|_H) → π` of Frobenius reciprocity for
compact induction is the comparison of compact induction with algebraic induction followed by the
counit of `Rep.indResAdjunction`. -/
theorem cIndResAdjunction_counit_app_hom (hH : IsOpen (H : Set G))
    (Y : SmoothRep.{max u v w} A G) :
    ((cIndResAdjunction.{u, v, max u w} hH).counit.app Y).hom =
      (cIndCompιIso.{u, v, w} hH).hom.app
          ((resFunctor A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj Y) ≫
        (Rep.indResAdjunction.{w} A H.subtype).counit.app Y.obj := by
  rw [← Adjunction.homEquiv_symm_id, cIndResAdjunction_homEquiv_symm_apply_hom]
  exact congrArg _ (Adjunction.homEquiv_symm_id (Rep.indResAdjunction.{w} A H.subtype) Y.obj)

end TauCeti.SmoothRep
