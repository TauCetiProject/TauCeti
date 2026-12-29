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

/-- The condition quotient has the original residue field. -/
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

/-- The condition ideal of an unrestricted lift is zero. -/
@[simp]
theorem conditionIdeal_top : (⊤ : DeformationProblem Λ ρbar).conditionIdeal ρ = ⊥ := by
  have h : ρ.map (𝟙 R) ∈ (⊤ : DeformationProblem Λ ρbar).continuousLiftSubfunctor.obj R :=
    (mem_continuousLiftSubfunctor_obj_iff _).mpr fun _ ↦ mem_top_obj _
  refine le_antisymm (fun a ha ↦ ?_) bot_le
  rw [Submodule.mem_bot]
  exact (mem_conditionIdeal_iff _ ρ).mp ha R (𝟙 R) h

/-- A proper ideal is determined by the deformation condition tested on all coefficient maps. -/
theorem conditionIdeal_eq_iff {I : Ideal R.obj.left} (hI : I ≠ ⊤) :
    D.conditionIdeal ρ = I ↔ ∀ (B : CompleteLocalAlg Λ k) (f : R ⟶ B),
      ρ.map f ∈ D.continuousLiftSubfunctor.obj B ↔
        I ≤ RingHom.ker (f.hom.left.hom : R.obj.left →+* B.obj.left) := by
  refine ⟨fun h _ f ↦ h ▸ D.map_mem_iff_conditionIdeal_le_ker ρ f, fun h ↦ le_antisymm ?_ ?_⟩
  · have hm := (h _ (toQuotient hI)).mpr (ker_toQuotient hI).ge
    simpa only [ker_toQuotient] using (D.map_mem_iff_conditionIdeal_le_ker ρ _).mp hm
  · simpa only [ker_toQuotient] using (h _ _).mp (D.map_toQuotient_conditionIdeal_mem ρ)

/-- Base change sends the condition ideal to its extension in the new coefficient ring.
In particular, imposing a deformation problem on a fixed-determinant quotient uses
the image of its ideal under the determinant quotient map. -/
theorem conditionIdeal_map (f : R ⟶ A) :
    D.conditionIdeal (ρ.map f) = (D.conditionIdeal ρ).map
      (f.hom.left.hom : R.obj.left →+* A.obj.left) := by
  let f₀ : R.obj.left →+* A.obj.left := f.hom.left.hom
  have hI : (D.conditionIdeal ρ).map f₀ ≠ ⊤ :=
    ne_top_of_le_ne_top (map_maximalIdeal_lt_top f₀).ne
      (Ideal.map_mono (D.conditionIdeal_le_maximalIdeal ρ))
  refine (D.conditionIdeal_eq_iff (ρ.map f) hI).mpr fun B g ↦ ?_
  rw [← ContinuousLift.map_comp, D.map_mem_iff_conditionIdeal_le_ker,
    Ideal.map_le_iff_le_comap, RingHom.comap_ker]
  rfl

/-- Imposing two deformation problems simultaneously adds their condition ideals. -/
theorem conditionIdeal_inf (E : DeformationProblem Λ ρbar) :
    (D ⊓ E).conditionIdeal ρ = D.conditionIdeal ρ ⊔ E.conditionIdeal ρ := by
  have hI : D.conditionIdeal ρ ⊔ E.conditionIdeal ρ ≠ ⊤ :=
    ne_top_of_le_ne_top (maximalIdeal.isMaximal R.obj.left).ne_top
      (sup_le (D.conditionIdeal_le_maximalIdeal ρ) (E.conditionIdeal_le_maximalIdeal ρ))
  refine ((D ⊓ E).conditionIdeal_eq_iff ρ hI).mpr fun B f ↦ ?_
  rw [mem_inf_continuousLiftSubfunctor_obj_iff, D.map_mem_iff_conditionIdeal_le_ker,
    E.map_mem_iff_conditionIdeal_le_ker, sup_le_iff]

/-- The ideal depends only on the strict class of the lift. -/
theorem conditionIdeal_eq_of_mk_eq {ρ' : ContinuousLift ρbar R}
    (h : ContinuousStrictClass.mk ρ = ContinuousStrictClass.mk ρ') :
    D.conditionIdeal ρ = D.conditionIdeal ρ' := by
  refine (D.conditionIdeal_eq_iff ρ (D.conditionIdeal_ne_top ρ')).mpr fun B f ↦ ?_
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
    rw [e.homEquiv_eq, Subfunctor.toFunctor_map, TypeCat.ofHom_apply]
    exact D.map_mem_iff_conditionIdeal_le_ker _ f

/-- The lift over a map from the condition quotient is the base change of the
universal lift through the composite with the quotient map. -/
theorem continuousLiftCorepresentableByQuotient_homEquiv_val
    (e : E.continuousLiftSubfunctor.toFunctor.CorepresentableBy R)
    (f : R.quotient _ (D.conditionIdeal_ne_top (e.homEquiv (𝟙 R)).val) ⟶ A) :
    ((D.continuousLiftCorepresentableByQuotient hDE e).homEquiv f).val =
      (e.homEquiv (toQuotient _ ≫ f)).val :=
  e.completeLocalQuotientOfLE_homEquiv_val _ _ _ f

/-- A subproblem of a corepresented strict-class functor is corepresented by the quotient
that imposes the subproblem on a representative of the universal class. -/
noncomputable def continuousStrictClassCorepresentableByQuotient
    (e : E.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
    (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val) :
    D.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy
      (R.quotient _ (D.conditionIdeal_ne_top ρ)) :=
  e.completeLocalQuotientOfLE
    (fun _ c hc ↦ by
      obtain ⟨x, rfl⟩ := ContinuousStrictClass.mk_surjective c
      exact (E.mk_mem_continuousStrictClassSubfunctor_obj_iff).mpr
        (continuousLiftSubfunctor_le_iff.mpr hDE _
          ((D.mk_mem_continuousStrictClassSubfunctor_obj_iff).mp hc)))
    _ fun {_} f ↦ by
      rw [← E.mk_map_eq_homEquiv e ρ hρ]
      exact (D.mk_mem_continuousStrictClassSubfunctor_obj_iff).trans
        (D.map_mem_iff_conditionIdeal_le_ker ρ f)

/-- The strict class over a map from the condition quotient is the class of the
base change of the universal representative through the composite with the quotient map. -/
theorem continuousStrictClassCorepresentableByQuotient_homEquiv_val
    (e : E.continuousStrictClassSubfunctor.toFunctor.CorepresentableBy R)
    (hρ : ContinuousStrictClass.mk ρ = (e.homEquiv (𝟙 R)).val)
    (f : R.quotient _ (D.conditionIdeal_ne_top ρ) ⟶ A) :
    ((D.continuousStrictClassCorepresentableByQuotient ρ hDE e hρ).homEquiv f).val =
      ContinuousStrictClass.mk (ρ.map (toQuotient (D.conditionIdeal_ne_top ρ) ≫ f)) := by
  rw [E.mk_map_eq_homEquiv e ρ hρ]
  exact e.completeLocalQuotientOfLE_homEquiv_val _ _ _ f

end Corepresentable

end TauCeti.Deformation.DeformationProblem
