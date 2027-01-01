/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Complete.Framed.Lift
public import TauCeti.RingTheory.Deformation.DeformationType

/-!
# Continuous framed deformations satisfying global conditions

A deformation problem cuts out continuous framed classes by imposing its extension to complete
coefficients on the underlying lift. This gives the complete-coefficient framed deformation
functor of a global deformation type. Its local representatives satisfy the specified local
problems and are natural in the coefficients. With no frames, forgetting frames is an isomorphism.
On Artinian coefficients the construction recovers the existing framed subfunctor. There is at
most one residual point, and exactly one when `IsLocallyConstant ρbar`.

Membership in a global type is characterized by the determinant equation over the complete ring
itself and the extended local conditions. The determinant equation is detected on all Artinian
truncations because the coefficient ring is separated.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §§3.20–3.23.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*,
  Invent. Math. 178 (2009), §4.1.
-/

public section

open CategoryTheory Matrix

universe u v w w' x y

namespace TauCeti.Deformation

open ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]
  {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {A B : CompleteLocalAlg Λ k}

namespace DeformationProblem

variable (D : DeformationProblem Λ ρbar)

/-- The continuous `T`-framed deformations satisfying a deformation problem. -/
def continuousFramedStrictClassSubfunctor (T : Type y) :
    Subfunctor (continuousFramedStrictClassFunctor Λ ρbar T) where
  obj A := {c | c.forgetFraming ∈ D.continuousStrictClassSubfunctor.obj A}
  map f c hc := (congrArg (· ∈ D.continuousStrictClassSubfunctor.obj _)
    (ContinuousFramedStrictClass.forgetFraming_map f c)).mpr
      (D.continuousStrictClassSubfunctor.map f hc)

@[simp]
theorem mem_continuousFramedStrictClassSubfunctor_obj_iff {T : Type y}
    {c : ContinuousFramedStrictClass ρbar T A} :
    c ∈ (D.continuousFramedStrictClassSubfunctor T).obj A ↔
      c.forgetFraming ∈ D.continuousStrictClassSubfunctor.obj A := Iff.rfl

/-- A continuous framed class satisfies `D` exactly when its underlying lift does. -/
theorem mk_mem_continuousFramedStrictClassSubfunctor_obj_iff {T : Type y}
    {x : ContinuousFramedLift ρbar T A} :
    ContinuousFramedStrictClass.mk x ∈ (D.continuousFramedStrictClassSubfunctor T).obj A ↔
      x.toContinuousLift ∈ D.continuousLiftSubfunctor.obj A := by
  simp

/-- The framed condition over an Artinian algebra is the original Artinian condition. -/
theorem equivContinuousFramedStrictClass_mem_iff {T : Type y} {A : ArtinLocalAlg Λ k}
    {c : FramedStrictClass ρbar T A} :
    FramedStrictClass.equivContinuousFramedStrictClass c ∈
        (D.continuousFramedStrictClassSubfunctor T).obj ((toCompleteLocalAlg Λ k).obj A) ↔
      c ∈ (D.framedStrictClassSubfunctor T).obj A := by
  obtain ⟨x, rfl⟩ := FramedStrictClass.mk_surjective c
  simp

/-- Reindex frames without changing the underlying deformation satisfying `D`. -/
def comapContinuousFrame {T T' : Type y} (e : T' → T) :
    (D.continuousFramedStrictClassSubfunctor T).toFunctor ⟶
      (D.continuousFramedStrictClassSubfunctor T').toFunctor where
  app A := TypeCat.ofHom fun c ↦ ⟨c.val.comapFrame e, by
    apply (D.mem_continuousFramedStrictClassSubfunctor_obj_iff).mpr
    exact (congrArg (· ∈ D.continuousStrictClassSubfunctor.obj A)
      (ContinuousFramedStrictClass.forgetFraming_comapFrame e c.val)).mpr c.property⟩
  naturality A B f := by
    ext c : 3
    exact Subtype.ext (ContinuousFramedStrictClass.comapFrame_map e f c.val)

@[simp↓]
theorem coe_comapContinuousFrame_app_apply {T T' : Type y} (e : T' → T)
    (c : (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) :
    ((D.comapContinuousFrame e).app A c).val = c.val.comapFrame e := (rfl)

@[simp]
theorem comapContinuousFrame_id (T : Type y) :
    D.comapContinuousFrame (id : T → T) = 𝟙 _ := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro c
  exact Subtype.ext (ContinuousFramedStrictClass.comapFrame_id c.val)

@[reassoc (attr := simp)]
theorem comapContinuousFrame_comp {T T' T'' : Type y} (e : T' → T) (e' : T'' → T') :
    D.comapContinuousFrame e ≫ D.comapContinuousFrame e' = D.comapContinuousFrame (e ∘ e') := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro c
  exact Subtype.ext (ContinuousFramedStrictClass.comapFrame_comp e e' c.val).symm

/-- Forgetting continuous frames as a natural transformation on deformations satisfying `D`. -/
def forgetContinuousFraming (T : Type w) :
    (D.continuousFramedStrictClassSubfunctor T).toFunctor ⟶
      D.continuousStrictClassSubfunctor.toFunctor where
  app A := TypeCat.ofHom fun c ↦ ⟨c.val.forgetFraming, c.property⟩
  naturality A B f := by
    ext c : 3
    exact Subtype.ext (ContinuousFramedStrictClass.forgetFraming_map f c.val)

theorem coe_forgetContinuousFraming_app_apply (T : Type w) (A : CompleteLocalAlg Λ k)
    (c : (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) :
    ((D.forgetContinuousFraming T).app A c).val = c.val.forgetFraming := (rfl)

/-- Reindexing the frames preserves the underlying unframed deformation. -/
@[reassoc (attr := simp)]
theorem comapContinuousFrame_comp_forgetContinuousFraming {T T' : Type w} (e : T' → T) :
    D.comapContinuousFrame e ≫ D.forgetContinuousFraming T' = D.forgetContinuousFraming T := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro c
  exact Subtype.ext (ContinuousFramedStrictClass.forgetFraming_comapFrame e c.val)

/-- Every continuous deformation satisfying `D` carries frames. -/
theorem forgetContinuousFraming_app_surjective (T : Type w) (A : CompleteLocalAlg Λ k) :
    Function.Surjective ((D.forgetContinuousFraming T).app A) := by
  intro c
  obtain ⟨c', hc'⟩ := ContinuousFramedStrictClass.forgetFraming_surjective (T := T) c.val
  exact ⟨⟨c', (D.mem_continuousFramedStrictClassSubfunctor_obj_iff).mpr
    (hc' ▸ c.property)⟩, Subtype.ext hc'⟩

/-- With no frames, forgetting continuous frames is injective. -/
theorem forgetContinuousFraming_app_injective (T : Type w) [IsEmpty T]
    (A : CompleteLocalAlg Λ k) : Function.Injective ((D.forgetContinuousFraming T).app A) := by
  intro c c' h
  exact Subtype.ext (ContinuousFramedStrictClass.forgetFraming_injective_of_isEmpty
    (congrArg Subtype.val h))

/-- With an empty framing set the continuous framed and unframed functors of `D` agree. -/
instance (T : Type w) [IsEmpty T] : IsIso (D.forgetContinuousFraming T) :=
  (NatTrans.isIso_iff_isIso_app _).mpr fun A ↦ (isIso_iff_bijective _).mpr
    ⟨D.forgetContinuousFraming_app_injective T A, D.forgetContinuousFraming_app_surjective T A⟩

/-- The continuous local representative satisfies a local problem exactly when the framed
class satisfies its pullback. -/
theorem continuousLocalLift_mem_iff {H : Type w'} [Monoid H] [TopologicalSpace H]
    (ι : H →ₜ* G) (D' : DeformationProblem Λ (ρbar.comp (ι : H →* G)))
    {T : Type y} (t : T) {c : ContinuousFramedStrictClass ρbar T A} :
    c.localLift ι t ∈ D'.continuousLiftSubfunctor.obj A ↔
      c ∈ ((D'.comap ι).continuousFramedStrictClassSubfunctor T).obj A := by
  obtain ⟨x, rfl⟩ := ContinuousFramedStrictClass.mk_surjective c
  rw [ContinuousFramedStrictClass.localLift_mk, ContinuousFramedLift.localLift_def,
    D'.smul_mem_continuousLiftSubfunctor_obj_iff,
    mk_mem_continuousFramedStrictClassSubfunctor_obj_iff,
    mem_comap_continuousLiftSubfunctor_obj_iff]

/-- There is at most one continuous framed deformation satisfying `D` over the residue field. -/
instance (T : Type y) : Subsingleton
    ((D.continuousFramedStrictClassSubfunctor T).toFunctor.obj
      ((toCompleteLocalAlg Λ k).obj (residue Λ k))) := by
  have : Subsingleton (ContinuousFramedStrictClass ρbar T
      ((toCompleteLocalAlg Λ k).obj (residue Λ k))) :=
    FramedStrictClass.equivContinuousFramedStrictClass.symm.injective.subsingleton
  exact ⟨fun c c' ↦ Subtype.ext (Subsingleton.elim
    (α := ContinuousFramedStrictClass ρbar T
      ((toCompleteLocalAlg Λ k).obj (residue Λ k))) c.val c'.val)⟩

/-- The residue field has a continuous framed deformation satisfying `D` exactly when the
residual representation is continuous for the discrete topology. -/
theorem nonempty_continuousFramedStrictClassSubfunctor_residue_iff (T : Type y) :
    Nonempty ((D.continuousFramedStrictClassSubfunctor T).toFunctor.obj
      ((toCompleteLocalAlg Λ k).obj (residue Λ k))) ↔ IsLocallyConstant ρbar := by
  constructor
  · rintro ⟨c⟩
    obtain ⟨x, _⟩ := ContinuousFramedStrictClass.mk_surjective c.val
    exact x.toContinuousLift.isLocallyConstant_residual
  · intro h
    obtain ⟨c⟩ := (D.nonempty_framedStrictClassSubfunctor_residue_iff T).mpr h
    exact ⟨⟨FramedStrictClass.equivContinuousFramedStrictClass c.val,
      (D.equivContinuousFramedStrictClass_mem_iff).mpr c.property⟩⟩

end DeformationProblem

namespace DeformationType

variable {S : Type*} {H : S → Type*} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]
  {ι : ∀ v, H v →ₜ* G} (𝒮 : DeformationType Λ ρbar ι)

/-- A continuous lift has global type `𝒮` precisely when it has the prescribed determinant
over the complete ring and satisfies every extended local problem. -/
theorem mem_problem_continuousLiftSubfunctor_obj_iff {ρ : ContinuousLift ρbar A} :
    ρ ∈ 𝒮.problem.continuousLiftSubfunctor.obj A ↔
      (∀ g, GeneralLinearGroup.det (ρ g) = Units.map (algebraMap Λ A.obj.left) (𝒮.det g)) ∧
        ∀ v, ρ.restrict (ι v) ∈ (𝒮.localProblem v).continuousLiftSubfunctor.obj A := by
  rw [← DeformationProblem.mem_fixedDet_continuousLiftSubfunctor_obj_iff 𝒮.det 𝒮.det_residual]
  simp only [DeformationProblem.mem_continuousLiftSubfunctor_obj_iff, mem_problem_obj_iff,
    DeformationProblem.mem_fixedDet_obj_iff, forall_and,
    ContinuousLift.truncation_restrict]
  exact and_congr Iff.rfl forall_comm

/-- The two conditions seen by the local representing ring over complete coefficients. -/
@[simp high]
theorem mem_localProblemFixedDet_continuousLiftSubfunctor_obj_iff (v : S)
    {ρ : ContinuousLift (ρbar.comp (ι v : H v →* G)) A} :
    ρ ∈ (𝒮.localProblemFixedDet v).continuousLiftSubfunctor.obj A ↔
      ρ ∈ (𝒮.localProblem v).continuousLiftSubfunctor.obj A ∧
        ∀ h, GeneralLinearGroup.det (ρ h) =
          Units.map (algebraMap Λ A.obj.left) (𝒮.det (ι v h)) := by
  rw [localProblemFixedDet_def, DeformationProblem.mem_inf_continuousLiftSubfunctor_obj_iff,
    DeformationProblem.mem_fixedDet_continuousLiftSubfunctor_obj_iff]
  rfl

/-- The framed local representative belongs to the determinant-restricted problem. -/
theorem continuousLocalLift_mem_localProblemFixedDet {U : Type y}
    {c : ContinuousFramedStrictClass ρbar U A}
    (hc : c ∈ (𝒮.problem.continuousFramedStrictClassSubfunctor U).obj A) (v : S) (t : U) :
    c.localLift (ι v) t ∈ (𝒮.localProblemFixedDet v).continuousLiftSubfunctor.obj A := by
  obtain ⟨x, rfl⟩ := ContinuousFramedStrictClass.mk_surjective c
  rw [DeformationProblem.mk_mem_continuousFramedStrictClassSubfunctor_obj_iff,
    mem_problem_continuousLiftSubfunctor_obj_iff] at hc
  rw [ContinuousFramedStrictClass.localLift_mk, ContinuousFramedLift.localLift_def,
    DeformationProblem.smul_mem_continuousLiftSubfunctor_obj_iff,
    mem_localProblemFixedDet_continuousLiftSubfunctor_obj_iff]
  exact ⟨hc.2 v, fun h ↦ by rw [ContinuousLift.restrict_apply, hc.1]⟩

/-- The invariant local lift of a continuous framed deformation of type `𝒮` satisfies its
local condition over the complete coefficient algebra. -/
theorem continuousLocalLift_mem_localProblem {T : Type y}
    {c : ContinuousFramedStrictClass ρbar T A}
    (hc : c ∈ (𝒮.problem.continuousFramedStrictClassSubfunctor T).obj A) (v : S) (t : T) :
    c.localLift (ι v) t ∈ (𝒮.localProblem v).continuousLiftSubfunctor.obj A :=
  ((𝒮.mem_localProblemFixedDet_continuousLiftSubfunctor_obj_iff v).mp
    (𝒮.continuousLocalLift_mem_localProblemFixedDet hc v t)).1

end DeformationType

namespace DeformationType

variable {S : Type*} {H : S → Type w} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]
  {ι : ∀ v, H v →ₜ* G} (𝒮 : DeformationType Λ ρbar ι) {T : Type w}

/-- The local representative at a frame of a deformation of type `𝒮`, as a natural transformation
on complete coefficient rings, taking values in the prescribed local problem. -/
def continuousLocalLift (v : S) (t : T) :
    (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor ⟶
      (𝒮.localProblem v).continuousLiftSubfunctor.toFunctor where
  app A := TypeCat.ofHom fun c ↦ ⟨c.val.localLift (ι v) t,
    𝒮.continuousLocalLift_mem_localProblem c.property v t⟩
  naturality A B f := by
    ext c : 3
    exact Subtype.ext (ContinuousFramedStrictClass.localLift_map (ι v) t f c.val)

theorem coe_continuousLocalLift_app_apply (v : S) (t : T) (A : CompleteLocalAlg Λ k)
    (c : (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) :
    ((𝒮.continuousLocalLift v t).app A c).val = c.val.localLift (ι v) t := (rfl)

end DeformationType

end TauCeti.Deformation
