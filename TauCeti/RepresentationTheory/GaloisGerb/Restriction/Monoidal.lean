/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GaloisGerb.Restriction.Functor
public import TauCeti.RepresentationTheory.GaloisGerb.Tensor.Monoidal
import TauCeti.CategoryTheory.Monoidal.Functor.LiftFaithful

/-!
# Restriction of gerb representations is monoidal

For a homomorphism over the common quotient inducing the dual of an intertwining map on
bands, the functor `Representation.IntertwiningMap.gerbRepRestrictFunctor` is strong monoidal
when the carriers lie in the universe of the coefficient field. The unit and tensor
comparisons fix every scalar and every pure tensor, also when weights merge.

## Main results

* `Representation.IntertwiningMap.instGerbRepRestrictFunctorMonoidal`: the monoidal structure.
* `Representation.IntertwiningMap.gerbRepRestrictFunctor_ε_apply` and
  `Representation.IntertwiningMap.gerbRepRestrictFunctor_η_apply`: the unit comparison and its
  inverse fix each scalar.
* `Representation.IntertwiningMap.gerbRepRestrictFunctor_μ_tmul` and
  `Representation.IntertwiningMap.gerbRepRestrictFunctor_δ_tmul`: the tensor comparison and its
  inverse fix each pure tensor.

## References

* R. Kottwitz, *B(G) for all local and global fields* (2014), §2.
* `CategoryTheory.Functor.CoreMonoidal.ofFaithful`.
-/

public section

open CategoryTheory TauCeti SemilinearTensor GroupExtension Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace Representation.IntertwiningMap

universe f k x y e d

variable {F : Type f} {K : Type k} {X : Type x} {Y : Type y} {E : Type e} {D : Type d}
    [Field F] [Field K] [Algebra F K]
    [AddCommGroup X] [AddCommGroup Y] [Group E] [Group D] [DecidableEq X] [DecidableEq Y]
    {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
    {T : GroupExtension (Multiplicative Y →* Kˣ) D (K ≃ₐ[F] K)}
    {ρ : Representation ℤ (K ≃ₐ[F] K) X} {τ : Representation ℤ (K ≃ₐ[F] K) Y}
    (f : Representation.IntertwiningMap τ ρ) (φ : E →* D)
    (hq : ∀ a, T.rightHom (φ a) = S.rightHom a)
    (hb : ∀ d, φ (S.inl d) = T.inl (d.comp f.toLinearMap.toAddMonoidHom.toMultiplicative))

/-- The unit and its restriction have the same carrier, action and weight zero. -/
private noncomputable def unitIso :
    GerbRep.tensorUnit S ρ ≅ (GerbRep.tensorUnit T τ).restrict f φ hq hb := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine GerbRep.gradedIsoOfSymm (A := GerbRep.tensorUnit S ρ)
    (B := (GerbRep.tensorUnit T τ).restrict f φ hq hb) (LinearEquiv.refl K K) ?_ ?_
  · intro g a
    refine (GerbRep.tensorUnit_smul S ρ g a).trans ?_
    refine Eq.trans ?_ ((GerbRep.tensorUnit T τ).restrict_smul f φ hq hb g a).symm
    exact (congrArg (fun σ : K ≃ₐ[F] K ↦ σ a) (hq g)).symm.trans
      (GerbRep.tensorUnit_smul T τ (φ g) a).symm
  · apply LinearMap.isHomogeneous_def.2
    intro n a ha
    rw [add_zero]
    rw [GerbRep.restrict_piece] at ha
    refine coarsenGrading_induction
      (motive := fun a : K ↦ a ∈ (GerbRep.tensorUnit S ρ).grading.piece n) ha ?_
      (zero_mem _) fun _ _ ↦ add_mem
    rintro i rfl b hb
    apply (InternalGrading.mem_concentrated_piece K K).mpr
    exact ((InternalGrading.mem_concentrated_piece K K).mp hb).imp_left
      fun h ↦ by rw [h, map_zero]

private theorem unitIso_hom_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    (unitIso (S := S) (T := T) f φ hq hb).hom.hom.hom a = a := by
  let := MulSemiringAction.compHom K S.rightHom
  exact LinearMap.congr_fun (GerbRep.gradedIsoOfSymm_hom_hom_hom
    (A := GerbRep.tensorUnit S ρ) (B := (GerbRep.tensorUnit T τ).restrict f φ hq hb) _ _ _) a

private theorem unitIso_inv_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    (unitIso (S := S) (T := T) f φ hq hb).inv.hom.hom a = a := by
  let := MulSemiringAction.compHom K S.rightHom
  exact LinearMap.congr_fun (GerbRep.gradedIsoOfSymm_inv_hom_hom
    (A := GerbRep.tensorUnit S ρ) (B := (GerbRep.tensorUnit T τ).restrict f φ hq hb) _ _ _) a

/-- Tensoring before and after restriction gives the same carrier, action and weights. -/
private noncomputable def tensorIso (V W : GerbRep.{f, k, y, d, k} T τ) :
    (V.restrict f φ hq hb).tensorProduct (W.restrict f φ hq hb) ≅
      (V.tensorProduct W).restrict f φ hq hb := by
  letI := MulSemiringAction.compHom K S.rightHom
  refine GerbRep.gradedIsoOfSymm
    (A := (V.restrict f φ hq hb).tensorProduct (W.restrict f φ hq hb))
    (B := (V.tensorProduct W).restrict f φ hq hb)
    (LinearEquiv.refl K (SemilinearTensor K V.toEquivariant W.toEquivariant)) ?_ ?_
  · intro g z
    refine Eq.trans ?_ ((V.tensorProduct W).restrict_smul f φ hq hb g z).symm
    induction z using SemilinearTensor.induction_on with
    | tmul v w =>
      refine (GerbRep.tensorProduct_smul_tmul _ _ g v w).trans ?_
      refine Eq.trans ?_ (V.tensorProduct_smul_tmul W (φ g) v w).symm
      exact congrArg₂ (tmul K) (V.restrict_smul f φ hq hb g v) (W.restrict_smul f φ hq hb g w)
    | add a b ha hb =>
      exact (smul_add g _ _).trans ((congrArg₂ (· + ·) ha hb).trans
        (smul_add (A := (V.tensorProduct W).toEquivariant) (φ g) _ _).symm)
  · apply LinearMap.isHomogeneous_def.2
    intro n z hz
    rw [add_zero]
    rw [GerbRep.restrict_piece] at hz
    let P := ((V.restrict f φ hq hb).tensorProduct (W.restrict f φ hq hb)).grading.piece n
    refine coarsenGrading_induction (motive := fun z ↦ z ∈ P) hz ?_ P.zero_mem
      fun _ _ ↦ P.add_mem
    rintro i rfl z hz
    refine V.tensorProduct_induction_on W (motive := fun z ↦ z ∈ P) hz ?_ P.zero_mem
      fun _ _ ↦ P.add_mem
    rintro p q rfl v hv w hw
    have h := (V.restrict f φ hq hb).tmul_mem_tensorProduct (W.restrict f φ hq hb)
      (V.grading.mem_coarsen_of_mem f hv) (W.grading.mem_coarsen_of_mem f hw)
    rwa [← map_add] at h

private theorem tensorIso_hom_apply (V W : GerbRep.{f, k, y, d, k} T τ)
    (z : SemilinearTensor K V.toEquivariant W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (tensorIso f φ hq hb V W).hom.hom.hom z = z := by
  let := MulSemiringAction.compHom K S.rightHom
  exact LinearMap.congr_fun (GerbRep.gradedIsoOfSymm_hom_hom_hom
    (A := (V.restrict f φ hq hb).tensorProduct (W.restrict f φ hq hb))
    (B := (V.tensorProduct W).restrict f φ hq hb) _ _ _) z

private theorem tensorIso_inv_apply (V W : GerbRep.{f, k, y, d, k} T τ)
    (z : SemilinearTensor K V.toEquivariant W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (tensorIso f φ hq hb V W).inv.hom.hom z = z := by
  let := MulSemiringAction.compHom K S.rightHom
  exact LinearMap.congr_fun (GerbRep.gradedIsoOfSymm_inv_hom_hom
    (A := (V.restrict f φ hq hb).tensorProduct (W.restrict f φ hq hb))
    (B := (V.tensorProduct W).restrict f φ hq hb) _ _ _) z

/-- Restriction does not change the underlying vector spaces and linear maps. -/
private noncomputable def forgetIso :
    letI := MulSemiringAction.compHom K S.rightHom
    letI := MulSemiringAction.compHom K T.rightHom
    gerbRepRestrictFunctor.{k} f φ hq hb ⋙
        GerbRep.forgetToEquivariant S ρ ⋙ EquivariantModuleCat.forget K E ≅
      GerbRep.forgetToEquivariant T τ ⋙ EquivariantModuleCat.forget K D :=
  letI := MulSemiringAction.compHom K S.rightHom
  letI := MulSemiringAction.compHom K T.rightHom
  NatIso.ofComponents (fun V ↦ Iso.refl (ModuleCat.of K V.toEquivariant)) fun u ↦ by
    refine (Category.comp_id _).trans (Eq.trans ?_ (Category.id_comp _).symm)
    exact ModuleCat.hom_ext (LinearMap.ext fun v ↦
      gerbRepRestrictFunctor_map_hom_hom_apply f φ hq hb u v)

/-- The components of the comparison of underlying vector spaces are identities. -/
private theorem forgetIso_hom_app (V : GerbRep.{f, k, y, d, k} T τ) :
    letI := MulSemiringAction.compHom K S.rightHom
    letI := MulSemiringAction.compHom K T.rightHom
    (forgetIso f φ hq hb).hom.app V = 𝟙 (ModuleCat.of K V.toEquivariant) :=
  NatIso.ofComponents_hom_app _ _ V

/-- The comparisons satisfy the coherence laws because they do on underlying vector spaces. -/
private noncomputable def coreMonoidal : (gerbRepRestrictFunctor.{k} f φ hq hb).CoreMonoidal := by
  letI := MulSemiringAction.compHom K S.rightHom
  letI := MulSemiringAction.compHom K T.rightHom
  refine .ofFaithful (forgetIso f φ hq hb) (unitIso f φ hq hb) (tensorIso f φ hq hb) ?_ ?_
  · rw [GerbRep.forgetToEquivariant_comp_forget_ε, GerbRep.forgetToEquivariant_comp_forget_ε,
      forgetIso_hom_app]
    refine (Category.id_comp _).trans ((Category.comp_id _).trans ?_)
    exact ModuleCat.hom_ext (LinearMap.ext fun a ↦ unitIso_hom_apply f φ hq hb a)
  · intro V W
    rw [forgetIso_hom_app, forgetIso_hom_app, forgetIso_hom_app]
    refine ((Category.assoc _ _ _).symm.trans (Category.comp_id _)).trans (Eq.trans ?_
      ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans (Category.id_comp _)).symm)
    refine ModuleCat.hom_ext (TensorProduct.ext' fun v w ↦ ?_)
    refine (congrArg (tensorIso f φ hq hb V W).hom.hom.hom
      (GerbRep.forgetToEquivariant_comp_forget_μ_tmul (V.restrict f φ hq hb)
        (W.restrict f φ hq hb) v w)).trans ?_
    exact (tensorIso_hom_apply f φ hq hb V W (tmul K v w)).trans
      (GerbRep.forgetToEquivariant_comp_forget_μ_tmul V W v w).symm

/-- Restriction along a homomorphism over the common quotient that induces the dual of `f` on
bands is a strong monoidal functor for the diagonal tensor product with sum grading. -/
@[no_expose]
noncomputable instance instGerbRepRestrictFunctorMonoidal :
    (gerbRepRestrictFunctor.{k} f φ hq hb).Monoidal :=
  (coreMonoidal f φ hq hb).toMonoidal

/-- The unit comparison of restriction fixes each scalar. -/
@[simp] theorem gerbRepRestrictFunctor_ε_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    (ε (gerbRepRestrictFunctor.{k} f φ hq hb)).hom.hom a = a := by
  let := MulSemiringAction.compHom K S.rightHom
  have h : ε (gerbRepRestrictFunctor f φ hq hb) = (unitIso f φ hq hb).hom :=
    congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _)
  rw [h]
  exact unitIso_hom_apply f φ hq hb a

/-- The inverse unit comparison of restriction fixes each scalar. -/
@[simp] theorem gerbRepRestrictFunctor_η_apply (a : K) :
    letI := MulSemiringAction.compHom K S.rightHom
    (η (gerbRepRestrictFunctor.{k} f φ hq hb)).hom.hom a = a := by
  let := MulSemiringAction.compHom K S.rightHom
  have h : η (gerbRepRestrictFunctor f φ hq hb) = (unitIso f φ hq hb).inv :=
    congrArg Iso.inv (Functor.CoreMonoidal.ofFaithful_εIso _ _ _ _ _)
  rw [h]
  exact unitIso_inv_apply f φ hq hb a

variable (V W : GerbRep.{f, k, y, d, k} T τ)

/-- The tensor comparison of restriction fixes each pure tensor. -/
@[simp] theorem gerbRepRestrictFunctor_μ_tmul (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (μ (gerbRepRestrictFunctor f φ hq hb) V W).hom.hom (tmul K v w) = tmul K v w := by
  let := MulSemiringAction.compHom K S.rightHom
  have h : μ (gerbRepRestrictFunctor f φ hq hb) V W = (tensorIso f φ hq hb V W).hom :=
    congrArg Iso.hom (Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ V W)
  rw [h]
  exact tensorIso_hom_apply f φ hq hb V W _

-- Type the factors on the right as vectors of the restricted representations, so that the
-- formulas for tensor products of morphisms apply to the result.
/-- The inverse tensor comparison of restriction fixes each pure tensor. -/
@[simp] theorem gerbRepRestrictFunctor_δ_tmul (v : V.toEquivariant) (w : W.toEquivariant) :
    letI := MulSemiringAction.compHom K S.rightHom
    (δ (gerbRepRestrictFunctor f φ hq hb) V W).hom.hom (tmul K v w) =
      tmul K (D := ((gerbRepRestrictFunctor f φ hq hb).obj V).toEquivariant)
        (D' := ((gerbRepRestrictFunctor f φ hq hb).obj W).toEquivariant) v w := by
  let := MulSemiringAction.compHom K S.rightHom
  have h : δ (gerbRepRestrictFunctor f φ hq hb) V W = (tensorIso f φ hq hb V W).inv :=
    congrArg Iso.inv (Functor.CoreMonoidal.ofFaithful_μIso _ _ _ _ _ V W)
  rw [h]
  exact tensorIso_inv_apply f φ hq hb V W _

end Representation.IntertwiningMap
