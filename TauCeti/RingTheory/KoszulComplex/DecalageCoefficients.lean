/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.ModuleCat.Decalage.Basic
public import TauCeti.RingTheory.KoszulComplex.Coefficients

/-!
# Dividing scalar Koszul factors with complex coefficients

If all scalar Koszul operators are divisible by `f`, the divisibility condition on the
total complex is the condition on each column separately. This yields the chain
isomorphism of Bhatt–Morrow–Scholze, Lemma 7.9, for complex coefficients.
-/

public section

open CategoryTheory

universe v u

namespace CochainComplex

variable {R : Type u} [CommRing R] (C : CochainComplex (ModuleCat.{v} R) ℤ)
  (f g : R)

lemma mem_decalageSubmodule_koszulStep_iff (i : ℤ) (x : C.X i × C.X (i - 1)) :
    x ∈ (C.koszulStep (f * g)).decalageSubmodule f i ↔
      x.1 ∈ C.decalageSubmodule f i ∧ x.2 ∈ C.decalageSubmodule f (i - 1) := by
  rw [mem_decalageSubmodule_iff, koszulStep_d_apply _ _ _ _ rfl, mem_decalageSubmodule_iff,
    mem_decalageSubmodule_iff]
  have he : i + 1 - 1 = i - 1 + 1 := by omega
  let t := g • KoszulStep.cast C (show i = i + 1 - 1 by omega) x.1
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨⟨a, congrArg Prod.fst h⟩, KoszulStep.cast C he (t - b), ?_⟩
    have hb : f • b = f • t - C.d (i - 1) (i + 1 - 1) x.2 := by
      simpa only [Prod.smul_snd, mul_smul, t] using congrArg Prod.snd h
    rw [← map_smul, smul_sub, hb, sub_sub_cancel, KoszulStep.cast_d]
  · rintro ⟨⟨a, ha⟩, b, hb⟩
    refine ⟨(a, t - KoszulStep.cast C he.symm b), Prod.ext ha ?_⟩
    change f • (t - KoszulStep.cast C he.symm b) = _ - _
    rw [smul_sub, ← map_smul, hb, KoszulStep.cast_d, mul_smul]

/-- Splitting the two divisibility conditions gives the component comparison. -/
def decalageKoszulStepEquiv (i : ℤ) :
    (C.koszulStep (f * g)).decalageSubmodule f i ≃ₗ[R]
      C.decalageSubmodule f i × C.decalageSubmodule f (i - 1) where
  toFun x :=
    let hx := (C.mem_decalageSubmodule_koszulStep_iff f g i x.val).1 x.property
    (⟨x.val.1, hx.1⟩, ⟨x.val.2, hx.2⟩)
  invFun x := ⟨(x.1.val, x.2.val), (C.mem_decalageSubmodule_koszulStep_iff f g i _).2
    ⟨x.1.property, x.2.property⟩⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

variable {C f} (hC : ∀ i, IsSMulRegular (C.X i) f)

private lemma cast_val {i j : ℤ} (h : i = j) (x : C.decalageSubmodule f i) :
    Subtype.val (KoszulStep.cast (C.principalDecalage f hC) h x) =
      KoszulStep.cast C h x.val := by
  subst j
  rw [KoszulStep.cast_rfl, KoszulStep.cast_rfl]

/-- Removing a common factor from one scalar Koszul step divides the differential
of the coefficient complex at the same time. -/
noncomputable def principalDecalageKoszulStepIso :
    (C.koszulStep (f * g)).principalDecalage f (isSMulRegular_koszulStep _ hC) ≅
      (C.principalDecalage f hC).koszulStep g :=
  HomologicalComplex.Hom.isoOfComponents
    (fun i ↦ (C.decalageKoszulStepEquiv f g i).toModuleIso) fun i j hij ↦ by
      refine ConcreteCategory.ext_apply fun x ↦ ?_
      rw [ModuleCat.comp_apply, ModuleCat.comp_apply, koszulStep_d_apply _ _ i j hij]
      have e := smul_principalDecalage_d (isSMulRegular_koszulStep (f * g) hC) i j x
      rw [koszulStep_d_apply _ _ i j hij] at e
      refine Prod.ext (Subtype.ext (hC j ?_)) (Subtype.ext (hC (j - 1) ?_))
      · beta_reduce
        rw [smul_principalDecalage_d]
        exact (congrArg Prod.fst e).symm
      · beta_reduce
        simp (config := { index := false }) only [Submodule.coe_sub, Submodule.coe_smul,
          smul_sub, smul_principalDecalage_d, cast_val, ← mul_smul]
        exact (congrArg Prod.snd e).symm

@[simp]
lemma principalDecalageKoszulStepIso_hom_f_apply (i : ℤ)
    (x : (C.koszulStep (f * g)).decalageSubmodule f i) :
    (principalDecalageKoszulStepIso g hC).hom.f i x = C.decalageKoszulStepEquiv f g i x := by
  rfl

/-- The scalar Koszul calculation of BMS1, Lemma 7.9, when every operator is divisible
by `f`, for a finite ordered family and an arbitrary complex of termwise regular modules. -/
noncomputable def principalDecalageKoszulCoefficientsIso (rs : List R) :
    (C.koszulCoefficients (rs.map (f * ·))).principalDecalage f
      (isSMulRegular_koszulCoefficients hC _) ≅
    (C.principalDecalage f hC).koszulCoefficients rs := by
  induction rs with
  | nil => exact Iso.refl _
  | cons r rs ih =>
    exact principalDecalageKoszulStepIso r
      (isSMulRegular_koszulCoefficients hC (rs.map (f * ·))) ≪≫ (koszulStepFunctor r).mapIso ih

variable {D : CochainComplex (ModuleCat.{v} R) ℤ} (hD : ∀ i, IsSMulRegular (D.X i) f)

@[reassoc]
lemma principalDecalageKoszulStepIso_naturality (φ : C ⟶ D) :
    principalDecalageMap (isSMulRegular_koszulStep (f * g) hC)
        (isSMulRegular_koszulStep (f * g) hD) (koszulStepMap (f * g) φ) ≫
      (principalDecalageKoszulStepIso g hD).hom =
    (principalDecalageKoszulStepIso g hC).hom ≫ koszulStepMap g (principalDecalageMap hC hD φ) := by
  refine HomologicalComplex.hom_ext _ _ fun i ↦ ConcreteCategory.ext_apply fun x ↦ ?_
  rw [HomologicalComplex.comp_f, HomologicalComplex.comp_f, ModuleCat.comp_apply,
    ModuleCat.comp_apply, principalDecalageKoszulStepIso_hom_f_apply,
    principalDecalageKoszulStepIso_hom_f_apply, koszulStepMap_f_apply]
  have e := principalDecalageMap_f_apply (isSMulRegular_koszulStep (f * g) hC)
    (isSMulRegular_koszulStep (f * g) hD) (koszulStepMap (f * g) φ) i x
  rw [koszulStepMap_f_apply] at e
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · exact (congrArg Prod.fst e).trans
      (principalDecalageMap_f_apply hC hD φ i (C.decalageKoszulStepEquiv f g i x).1).symm
  · exact (congrArg Prod.snd e).trans
      (principalDecalageMap_f_apply hC hD φ (i - 1) (C.decalageKoszulStepEquiv f g i x).2).symm

/-- The Koszul division isomorphism is natural for arbitrary coefficient chain maps. -/
@[reassoc]
lemma principalDecalageKoszulCoefficientsIso_naturality (φ : C ⟶ D) (rs : List R) :
    principalDecalageMap (isSMulRegular_koszulCoefficients hC (rs.map (f * ·)))
        (isSMulRegular_koszulCoefficients hD _) (koszulCoefficientsMap φ _) ≫
      (principalDecalageKoszulCoefficientsIso hD rs).hom =
    (principalDecalageKoszulCoefficientsIso hC rs).hom ≫
      koszulCoefficientsMap (principalDecalageMap hC hD φ) rs := by
  induction rs with
  | nil => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | cons r rs ih =>
    let t := rs.map (f * ·)
    let h₁ := isSMulRegular_koszulCoefficients hC t
    let h₂ := isSMulRegular_koszulCoefficients hD t
    refine (principalDecalageKoszulStepIso_naturality_assoc r h₁ h₂
      (koszulCoefficientsMap φ t)
      (koszulStepMap r (principalDecalageKoszulCoefficientsIso hD rs).hom)).trans ?_
    rw [← koszulStepMap_comp, ih, koszulStepMap_comp, ← Category.assoc]
    rfl

end CochainComplex
