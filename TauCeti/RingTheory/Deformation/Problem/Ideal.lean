/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Coefficient.Quotient
public import TauCeti.RingTheory.Deformation.Complete.StrictClass

/-!
# Ideals cutting out deformation problems

Given a continuous lift over a complete coefficient ring, the ideal cutting out a deformation
problem is the intersection of the kernels of maps for which the base-changed lift satisfies the
problem. The quotient carries a lift satisfying the problem, because membership can be tested
on a family of coefficient maps with jointly zero kernel. Applied to a universal lift or a
representative of a universal strict class, this constructs the corresponding representing
quotient.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), Lemma 3.17.
* L. Clozel, M. Harris and R. Taylor, *Automorphy for some l-adic lifts of automorphic mod l
  Galois representations*, Publ. Math. Inst. Hautes Études Sci. 108 (2008), Lemma 2.2.3.
-/

public section

open CategoryTheory IsLocalRing Matrix

universe u v w x

namespace TauCeti.Deformation.DeformationProblem

open ArtinLocalAlg (toCompleteLocalAlg residue)
open CompleteLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {R A : CompleteLocalAlg Λ k}
  (D : DeformationProblem Λ ρbar) (ρ : ContinuousLift ρbar R)

/-- The ideal cutting out the locus where the base change of `ρ` satisfies `D`. -/
def conditionIdeal : Ideal R.obj.left :=
  ⨅ (B : CompleteLocalAlg Λ k) (f : R ⟶ B) (_ : ρ.map f ∈ D.continuousLiftSubfunctor.obj B),
    RingHom.ker (f.hom.left.hom : R.obj.left →+* B.obj.left)

/-- An element is in the condition ideal exactly when every map along which the lift satisfies
the problem kills it. -/
theorem mem_conditionIdeal_iff {a : R.obj.left} :
    a ∈ D.conditionIdeal ρ ↔ ∀ (B : CompleteLocalAlg Λ k) (f : R ⟶ B),
      ρ.map f ∈ D.continuousLiftSubfunctor.obj B → f.hom.left.hom a = 0 := by
  simp only [conditionIdeal, Submodule.mem_iInf, RingHom.mem_ker, RingHom.coe_coe]

/-- Weakening the deformation problem shrinks its condition ideal. -/
theorem conditionIdeal_antitone :
    Antitone (fun E : DeformationProblem Λ ρbar ↦ E.conditionIdeal ρ) :=
  fun _ _ h _ ha ↦ (mem_conditionIdeal_iff _ ρ).mpr fun B f hf ↦
    (mem_conditionIdeal_iff _ ρ).mp ha B f (continuousLiftSubfunctor_le_iff.mpr h B hf)

/-- The condition ideal is contained in the maximal ideal because the residual lift satisfies
every deformation problem. -/
theorem conditionIdeal_le_maximalIdeal :
    D.conditionIdeal ρ ≤ maximalIdeal R.obj.left := by
  let f : R ⟶ (toCompleteLocalAlg Λ k).obj (residue Λ k) :=
    homMk' R.augmentation (by
      rw [ArtinLocalAlg.augmentation_toCompleteLocalAlg_obj, ArtinLocalAlg.augmentation_residue]
      exact AlgHom.id_comp _)
  have hf : ρ.map f ∈ D.continuousLiftSubfunctor.obj _ := by
    rw [← Lift.equivContinuousLift.apply_symm_apply (ρ.map f),
      D.equivContinuousLift_mem_continuousLiftSubfunctor_obj_iff]
    exact D.residue_mem _
  intro a ha
  have hz := (D.mem_conditionIdeal_iff ρ).mp ha _ f hf
  apply augmentation_eq_zero_iff.mp
  rw [← augmentation_hom_apply f a, hz, map_zero]

/-- The condition ideal is proper, so it defines a complete coefficient quotient. -/
theorem conditionIdeal_ne_top : D.conditionIdeal ρ ≠ ⊤ :=
  ne_top_of_le_ne_top (maximalIdeal.isMaximal R.obj.left).ne_top
    (D.conditionIdeal_le_maximalIdeal ρ)

/-- The base change to the condition quotient satisfies the problem. -/
theorem map_toQuotient_conditionIdeal_mem :
    ρ.map (toQuotient (D.conditionIdeal_ne_top ρ)) ∈ D.continuousLiftSubfunctor.obj _ := by
  let hI := D.conditionIdeal_ne_top ρ
  let T := Σ B : CompleteLocalAlg Λ k, {f : R ⟶ B // ρ.map f ∈ D.continuousLiftSubfunctor.obj B}
  have hker (t : T) : D.conditionIdeal ρ ≤
      RingHom.ker (t.2.val.hom.left.hom : R.obj.left →+* t.1.obj.left) :=
    fun a ha ↦ RingHom.mem_ker.mpr ((D.mem_conditionIdeal_iff ρ).mp ha _ t.2.val t.2.property)
  let g (t : T) := quotientLift hI t.2.val (hker t)
  have hg (t : T) : toQuotient hI ≫ g t = t.2.val :=
    toQuotient_comp_quotientLift hI t.2.val (hker t)
  have hsep : (⨅ t : T, RingHom.ker ((g t).hom.left.hom :
      (R.quotient (D.conditionIdeal ρ) hI).obj.left →+* t.1.obj.left)) = ⊥ := by
    refine le_antisymm (fun y hy ↦ ?_) bot_le
    obtain ⟨a, rfl⟩ := toQuotient_surjective hI y
    have ha : a ∈ D.conditionIdeal ρ := by
      refine (D.mem_conditionIdeal_iff ρ).mpr fun B f hf ↦ ?_
      have ht := RingHom.mem_ker.mp ((Submodule.mem_iInf _).mp hy ⟨B, f, hf⟩)
      simpa only [RingHom.coe_coe, ← comp_hom_left_hom_apply, hg] using ht
    simpa only [Submodule.mem_bot, RingHom.coe_coe] using
      RingHom.mem_ker.mp ((ker_toQuotient hI).symm.le ha)
  refine (D.mem_continuousLiftSubfunctor_obj_iff_forall_map_mem g hsep).mpr fun t ↦ ?_
  rw [← ContinuousLift.map_comp, hg]
  exact t.2.property

/-- A base change of the lift satisfies the deformation problem exactly when the coefficient
map kills the condition ideal. -/
theorem map_mem_iff_conditionIdeal_le_ker (f : R ⟶ A) :
    ρ.map f ∈ D.continuousLiftSubfunctor.obj A ↔
      D.conditionIdeal ρ ≤ RingHom.ker (f.hom.left.hom : R.obj.left →+* A.obj.left) := by
  refine ⟨fun h a ha ↦ RingHom.mem_ker.mpr ((D.mem_conditionIdeal_iff ρ).mp ha _ f h),
    fun hf ↦ ?_⟩
  let hI := D.conditionIdeal_ne_top ρ
  have h := D.map_mem_continuousLiftSubfunctor_obj (quotientLift hI f hf)
    (D.map_toQuotient_conditionIdeal_mem ρ)
  rwa [← ContinuousLift.map_comp, toQuotient_comp_quotientLift] at h

/-- The condition ideal is zero exactly when the original lift satisfies the deformation problem. -/
theorem conditionIdeal_eq_bot_iff :
    D.conditionIdeal ρ = ⊥ ↔ ρ ∈ D.continuousLiftSubfunctor.obj R := by
  have h := D.map_mem_iff_conditionIdeal_le_ker ρ (𝟙 R)
  rw [ContinuousLift.map_id, ObjectProperty.FullSubcategory.id_hom, Over.id_left,
    CommAlgCat.hom_id, AlgHom.id_toRingHom,
    (RingHom.injective_iff_ker_eq_bot _).mp Function.injective_id, le_bot_iff] at h
  exact h.symm

/-- The condition ideal is characterized by the deformation condition tested on all
coefficient maps. -/
theorem conditionIdeal_eq_iff {I : Ideal R.obj.left} :
    D.conditionIdeal ρ = I ↔ ∀ (B : CompleteLocalAlg Λ k) (f : R ⟶ B),
      ρ.map f ∈ D.continuousLiftSubfunctor.obj B ↔
        I ≤ RingHom.ker (f.hom.left.hom : R.obj.left →+* B.obj.left) := by
  refine ⟨fun h _ f ↦ h ▸ D.map_mem_iff_conditionIdeal_le_ker ρ f, fun h ↦ ?_⟩
  have hle : I ≤ D.conditionIdeal ρ := by
    simpa only [ker_toQuotient] using (h _ _).mp (D.map_toQuotient_conditionIdeal_mem ρ)
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top (D.conditionIdeal_ne_top ρ) hle
  have hm := (h _ (toQuotient hI)).mpr (ker_toQuotient hI).ge
  refine le_antisymm ?_ hle
  simpa only [ker_toQuotient] using (D.map_mem_iff_conditionIdeal_le_ker ρ _).mp hm

/-- Base change sends the condition ideal to its extension in the new coefficient ring.
In particular, imposing a deformation problem on a fixed-determinant quotient uses
the image of its ideal under the determinant quotient map. -/
theorem conditionIdeal_map (f : R ⟶ A) :
    D.conditionIdeal (ρ.map f) = (D.conditionIdeal ρ).map
      (f.hom.left.hom : R.obj.left →+* A.obj.left) := by
  refine (D.conditionIdeal_eq_iff (ρ.map f)).mpr fun B g ↦ ?_
  rw [← ContinuousLift.map_comp, D.map_mem_iff_conditionIdeal_le_ker,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker, ObjectProperty.FullSubcategory.comp_hom,
    Over.comp_left, CommAlgCat.hom_comp, AlgHom.comp_toRingHom]

/-- Imposing a family of deformation problems simultaneously sums their condition ideals. -/
theorem conditionIdeal_iInf {ι : Sort*} (F : ι → DeformationProblem Λ ρbar) :
    (⨅ i, F i).conditionIdeal ρ = ⨆ i, (F i).conditionIdeal ρ := by
  refine ((⨅ i, F i).conditionIdeal_eq_iff ρ).mpr fun B f ↦ ?_
  simp only [mem_continuousLiftSubfunctor_obj_iff, mem_iInf_obj, iSup_le_iff,
    ← map_mem_iff_conditionIdeal_le_ker, forall_comm (α := ℕ) (β := ι)]

/-- The condition ideal of an unrestricted lift is zero. -/
@[simp]
theorem conditionIdeal_top : (⊤ : DeformationProblem Λ ρbar).conditionIdeal ρ = ⊥ := by
  simpa only [iInf_of_empty, iSup_of_empty] using
    conditionIdeal_iInf ρ (PEmpty.elim : PEmpty.{1} → DeformationProblem Λ ρbar)

/-- Imposing two deformation problems simultaneously adds their condition ideals. -/
theorem conditionIdeal_inf (E : DeformationProblem Λ ρbar) :
    (D ⊓ E).conditionIdeal ρ = D.conditionIdeal ρ ⊔ E.conditionIdeal ρ := by
  simpa only [iInf_bool_eq, iSup_bool_eq, Bool.cond_true, Bool.cond_false] using
    conditionIdeal_iInf ρ (fun b : Bool ↦ cond b D E)

/-- The ideal depends only on the strict class of the lift. -/
theorem conditionIdeal_eq_of_mk_eq {ρ' : ContinuousLift ρbar R}
    (h : ContinuousStrictClass.mk ρ = ContinuousStrictClass.mk ρ') :
    D.conditionIdeal ρ = D.conditionIdeal ρ' := by
  refine (D.conditionIdeal_eq_iff ρ).mpr fun B f ↦ ?_
  have hf := congrArg (ContinuousStrictClass.map f) h
  rw [ContinuousStrictClass.map_mk, ContinuousStrictClass.map_mk] at hf
  rw [← D.mk_mem_continuousStrictClassSubfunctor_obj_iff, hf,
    D.mk_mem_continuousStrictClassSubfunctor_obj_iff, D.map_mem_iff_conditionIdeal_le_ker]

section Corepresentable

variable {E : DeformationProblem Λ ρbar} (hDE : D ≤ E)

/-- A subproblem of a corepresented lifting problem is corepresented by the quotient
that imposes the subproblem on the universal lift. -/
noncomputable def continuousLiftCorepresentableByQuotient
    (e : E.continuousLiftSubfunctor.toFunctor.CorepresentableBy R) :
    D.continuousLiftSubfunctor.toFunctor.CorepresentableBy
      (R.quotient _ (D.conditionIdeal_ne_top (e.homEquiv (𝟙 R)).val)) :=
  e.completeLocalQuotientOfLE (continuousLiftSubfunctor_le_iff.mpr hDE) _ fun {_} f ↦ by
    rw [e.homEquiv_eq, Subfunctor.toFunctor_map, TypeCat.ofHom_apply, Subtype.coe_mk]
    -- The ambient functor's object is the type of continuous lifts.
    erw [continuousLiftFunctor_map_apply]
    exact D.map_mem_iff_conditionIdeal_le_ker _ f

/-- The lift over a map from the condition quotient is the base change of the
universal lift through the composite with the quotient map. -/
@[simp↓]
theorem continuousLiftCorepresentableByQuotient_homEquiv_val
    (e : E.continuousLiftSubfunctor.toFunctor.CorepresentableBy R)
    (f : R.quotient _ (D.conditionIdeal_ne_top (e.homEquiv (𝟙 R)).val) ⟶ A) :
    ((D.continuousLiftCorepresentableByQuotient hDE e).homEquiv f).val =
      (e.homEquiv (toQuotient _ ≫ f)).val :=
  e.completeLocalQuotientOfLE_homEquiv_val _ _ _ f

/-- The classifying map of a lift satisfying the subproblem restricts to its ambient
classifying map along the condition quotient morphism. -/
@[reassoc]
theorem toQuotient_comp_continuousLiftCorepresentableByQuotient_homEquiv_symm
    (e : E.continuousLiftSubfunctor.toFunctor.CorepresentableBy R)
    (x : D.continuousLiftSubfunctor.toFunctor.obj A) :
    toQuotient (D.conditionIdeal_ne_top (e.homEquiv (𝟙 R)).val) ≫
        (D.continuousLiftCorepresentableByQuotient hDE e).homEquiv.symm x =
      e.homEquiv.symm ⟨x.val, continuousLiftSubfunctor_le_iff.mpr hDE A x.property⟩ :=
  e.toQuotient_comp_completeLocalQuotientOfLE_homEquiv_symm _ _ _ x

/-- A subproblem of a corepresented strict-class functor is corepresented by the quotient
that imposes the subproblem on a representative of the universal class. -/
noncomputable def continuousStrictClassCorepresentableByQuotient
    (e : E.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
    (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val) :
    D.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy
      (R.quotient _ (D.conditionIdeal_ne_top ρ)) :=
  e.completeLocalQuotientOfLE (D.continuousStrictClassSubfunctor_mono hDE)
    _ fun {_} f ↦ by
      rw [← E.mk_map_eq_homEquiv e ρ hρ]
      exact (D.mk_mem_continuousStrictClassSubfunctor_obj_iff).trans
        (D.map_mem_iff_conditionIdeal_le_ker ρ f)

/-- The strict class over a map from the condition quotient is the class of the
base change of the universal representative through the composite with the quotient map. -/
@[simp↓]
theorem continuousStrictClassCorepresentableByQuotient_homEquiv_val
    (e : E.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
    (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val)
    (f : R.quotient _ (D.conditionIdeal_ne_top ρ) ⟶ A) :
    ((D.continuousStrictClassCorepresentableByQuotient ρ hDE e hρ).homEquiv f).val =
      ContinuousStrictClass.mk (ρ.map (toQuotient (D.conditionIdeal_ne_top ρ) ≫ f)) := by
  rw [E.mk_map_eq_homEquiv e ρ hρ]
  exact e.completeLocalQuotientOfLE_homEquiv_val _ _ _ f

/-- The classifying map of a strict class satisfying the subproblem restricts to its
ambient classifying map along the condition quotient morphism. -/
@[reassoc]
theorem toQuotient_comp_continuousStrictClassCorepresentableByQuotient_homEquiv_symm
    (e : E.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
    (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val)
    (x : D.continuousStrictClassSubfunctor.toFunctor.obj A) :
    toQuotient (D.conditionIdeal_ne_top ρ) ≫
        (D.continuousStrictClassCorepresentableByQuotient ρ hDE e hρ).homEquiv.symm x =
      e.homEquiv.symm ⟨x.val, D.continuousStrictClassSubfunctor_mono hDE A x.property⟩ :=
  e.toQuotient_comp_completeLocalQuotientOfLE_homEquiv_symm _ _ _ x

end Corepresentable

end TauCeti.Deformation.DeformationProblem
