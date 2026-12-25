/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Complete.Framed.Problem
import Mathlib.Order.KonigLemma
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse

/-!
# Framed deformations over a complete ring and its Artinian quotients

For a complete coefficient ring with finite residue field, taking simultaneous strict classes
commutes with passage to the limit of the maximal-ideal truncations. This is the step from
Artinian coefficients to complete coefficients in the universal property of a global framed
deformation ring (T. Gee, *Modularity lifting theorems*, §§3.20–3.22).

Representatives of a compatible sequence of classes need not themselves be compatible.
Also, two lifts conjugate at every level might a priori require unrelated conjugators.
In both cases Kőnig's lemma applies to finite nonempty sets at the individual levels.
Only the strict kernels need to be finite there, even for infinitely many frames. The
argument includes the unframed case, with no distinguished frame or Schur hypothesis.

`ContinuousFramedStrictClass.truncationEquiv` uses `ContinuousLift.truncationEquiv` for the
underlying representations. Given a natural classification on Artinian rings,
`DeformationProblem.continuousFramedStrictClassCorepresentableByOfArtinian` extends it to
complete rings by specialization of `DeformationProblem.universalFramedClass`.
-/

public section

open CategoryTheory Matrix IsLocalRing

universe u v w x y

namespace TauCeti.Deformation

open ArtinLocalAlg

noncomputable section

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {A B : CompleteLocalAlg Λ k}

namespace CompleteLocalAlg

/-- Strict matrices over Artinian truncations are finite when the residue field is finite. -/
instance [Finite k] (A : CompleteLocalAlg Λ k) (m : ℕ) :
    Finite ((A.truncation m).strictKernel n) := by
  have : Finite (A.obj.left ⧸ maximalIdeal A.obj.left) := by
    rw [← A.ker_augmentation]
    exact Finite.of_injective _
      (RingHom.quotientKerEquivOfSurjective A.augmentation_surjective).injective
  have : Finite (A.truncation m).obj.left :=
    Ideal.finite_quotient_pow (IsNoetherian.noetherian _) _
  infer_instance

/-- Reduction of a strict matrix commutes with the transition maps. -/
@[simp]
theorem strictKernelMap_truncationMap_strictKernelTruncation (a : A.strictKernel n)
    {m l : ℕ} (h : m ≤ l) :
    ArtinLocalAlg.strictKernelMap n (A.truncationMap h) (strictKernelTruncation a l) =
      strictKernelTruncation a m := by
  refine Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ ?_
  simp only [ArtinLocalAlg.coe_strictKernelMap_apply, coe_strictKernelTruncation,
    GeneralLinearGroup.map_apply]
  exact A.truncationMap_hom_left_hom_mk h _

/-- All truncations together distinguish strict matrices. -/
theorem strictKernel_ext_of_truncation {a b : A.strictKernel n}
    (h : ∀ m, strictKernelTruncation a m = strictKernelTruncation b m) : a = b := by
  refine Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ eq_of_forall_toTruncation_eq fun m ↦ ?_
  rw [toTruncation_hom_left_hom_apply, toTruncation_hom_left_hom_apply]
  have hm := congrArg (fun c : (A.truncation m).strictKernel n ↦ c.val i j) (h m)
  simp only [coe_strictKernelTruncation, GeneralLinearGroup.map_apply] at hm
  exact hm

/-- A compatible sequence of strict matrices comes from a strict matrix over the complete
ring. Invertibility can already be tested at level zero. -/
theorem exists_strictKernelTruncation_eq (a : ∀ m, (A.truncation m).strictKernel n)
    (ha : ∀ ⦃m l : ℕ⦄ (h : m ≤ l),
      ArtinLocalAlg.strictKernelMap n (A.truncationMap h) (a l) = a m) :
    ∃ b : A.strictKernel n, ∀ m, strictKernelTruncation b m = a m := by
  choose x hx using fun i j : n ↦
    A.exists_forall_toTruncation_eq (fun m ↦ (a m).val i j) fun m l h ↦ by
      have he := congrArg (fun c : (A.truncation m).strictKernel n ↦ c.val i j) (ha h)
      simpa only [ArtinLocalAlg.coe_strictKernelMap_apply, GeneralLinearGroup.map_apply,
        RingHom.coe_coe] using he
  let M := Matrix.of x
  have hM (m : ℕ) : M.map (A.toTruncation m).hom.left.hom = ((a m).val :
      Matrix n n (A.truncation m).obj.left) :=
    Matrix.ext fun i j ↦ hx i j m
  have hu : IsUnit M := (Matrix.isUnit_map_iff (A.toTruncation 0).hom.left.hom M).mp
    ((hM 0).symm ▸ (a 0).val.isUnit)
  have hb : GeneralLinearGroup.map
      (A.toTruncation 0).hom.left.hom.toRingHom hu.unit = (a 0).val :=
    GeneralLinearGroup.ext fun i j ↦ by
      rw [GeneralLinearGroup.map_apply]
      exact hx i j 0
  have hs : hu.unit ∈ A.strictKernel n := by
    rw [mem_strictKernel_iff, ← map_augmentation_map (A.toTruncation 0)]
    -- The Artinian truncation and its image in the complete category have the same carrier.
    erw [hb, augmentation_toCompleteLocalAlg_obj]
    exact ArtinLocalAlg.mem_strictKernel_iff.mp (a 0).property
  refine ⟨⟨hu.unit, hs⟩, fun m ↦ Subtype.ext ?_⟩
  rw [coe_strictKernelTruncation]
  refine GeneralLinearGroup.ext fun i j ↦ ?_
  rw [GeneralLinearGroup.map_apply, ← A.toTruncation_hom_left_hom_apply]
  exact hx i j m

end CompleteLocalAlg

variable {G : Type w} [Monoid G] [TopologicalSpace G] {ρbar : G →* GL n k} {T : Type y}

namespace ContinuousFramedLift

open CompleteLocalAlg (strictKernelTruncation)

/-- Reduce both the representation and its frames modulo the maximal ideal to power `m + 1`. -/
def truncation (x : ContinuousFramedLift ρbar T A) (m : ℕ) : FramedLift ρbar T (A.truncation m) :=
  ⟨x.toContinuousLift.truncation m, fun t ↦ strictKernelTruncation (x.frame t) m⟩

@[simp]
theorem toLift_truncation (x : ContinuousFramedLift ρbar T A) (m : ℕ) :
    (x.truncation m).toLift = x.toContinuousLift.truncation m := (rfl)

@[simp]
theorem frame_truncation (x : ContinuousFramedLift ρbar T A) (m : ℕ) (t : T) :
    (x.truncation m).frame t = strictKernelTruncation (x.frame t) m := (rfl)

@[simp]
theorem truncation_smul (a : A.strictKernel n) (x : ContinuousFramedLift ρbar T A) (m : ℕ) :
    (a • x).truncation m = strictKernelTruncation a m • x.truncation m := by
  refine FramedLift.ext (ContinuousLift.truncation_smul _ _ _) (funext fun t ↦ ?_)
  apply Subtype.ext
  -- The truncation carrier is the quotient ring.
  simp
  rfl

@[simp]
theorem map_truncationMap_truncation (x : ContinuousFramedLift ρbar T A)
    {m l : ℕ} (h : m ≤ l) : (x.truncation l).map (A.truncationMap h) = x.truncation m :=
  FramedLift.ext (by simp) (funext fun t ↦ by simp)

/-- Truncation agrees with pushforward to the corresponding complete coefficient object. -/
theorem map_toTruncation (x : ContinuousFramedLift ρbar T A) (m : ℕ) :
    x.map (A.toTruncation m) = FramedLift.equivContinuousFramedLift (x.truncation m) := by
  refine ContinuousFramedLift.ext (by simp [ContinuousLift.map_toTruncation]) (funext fun t ↦ ?_)
  refine Subtype.ext (GeneralLinearGroup.ext fun i j ↦ ?_)
  -- Both coefficient categories use the same quotient ring.
  simp
  rfl

/-- A framed lift is determined by all of its truncations. -/
theorem ext_of_truncation {x y : ContinuousFramedLift ρbar T A}
    (h : ∀ m, x.truncation m = y.truncation m) : x = y :=
  ContinuousFramedLift.ext
    (ContinuousLift.ext_of_truncation fun m ↦ congrArg FramedLift.toLift (h m))
    (funext fun t ↦ CompleteLocalAlg.strictKernel_ext_of_truncation fun m ↦
      congrArg (fun z ↦ z.frame t) (h m))

/-- Compatible framed lifts over the truncations glue over the complete ring. -/
theorem exists_truncation_eq (x : ∀ m, FramedLift ρbar T (A.truncation m))
    (hx : ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (x l).map (A.truncationMap h) = x m) :
    ∃ y : ContinuousFramedLift ρbar T A, ∀ m, y.truncation m = x m := by
  choose a ha using fun t : T ↦ CompleteLocalAlg.exists_strictKernelTruncation_eq
    (fun m ↦ (x m).frame t) fun _ _ h ↦ by rw [← FramedLift.frame_map, hx h]
  let ρ := (ContinuousLift.truncationEquiv ρbar A).symm
    ⟨fun m ↦ (x m).toLift, fun _ _ h ↦ by rw [← FramedLift.toLift_map, hx h]⟩
  exact ⟨⟨ρ, a⟩, fun m ↦ FramedLift.ext
    (ContinuousLift.truncation_truncationEquiv_symm_apply _ m) (funext fun t ↦ ha t m)⟩

end ContinuousFramedLift

namespace ContinuousFramedStrictClass

/-- The Artinian class obtained by reducing a continuous framed class at level `m`. -/
def truncation (c : ContinuousFramedStrictClass ρbar T A) (m : ℕ) :
    FramedStrictClass ρbar T (A.truncation m) :=
  FramedStrictClass.equivContinuousFramedStrictClass.symm (c.map (A.toTruncation m))

@[simp]
theorem truncation_mk (x : ContinuousFramedLift ρbar T A) (m : ℕ) :
    (mk x).truncation m = FramedStrictClass.mk (x.truncation m) := by
  rw [truncation, map_mk, ContinuousFramedLift.map_toTruncation,
    ← FramedStrictClass.equivContinuousFramedStrictClass_mk, Equiv.symm_apply_apply]

/-- Pushforward to an Artinian quotient agrees with taking the truncation. -/
theorem map_toTruncation (c : ContinuousFramedStrictClass ρbar T A) (m : ℕ) :
    c.map (A.toTruncation m) =
      FramedStrictClass.equivContinuousFramedStrictClass (c.truncation m) :=
  (Equiv.apply_symm_apply _ _).symm

@[simp]
theorem map_truncationMap_truncation (c : ContinuousFramedStrictClass ρbar T A)
    {m l : ℕ} (h : m ≤ l) : (c.truncation l).map (A.truncationMap h) = c.truncation m := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

/-- Reduction of framed classes is natural in the complete coefficients. -/
@[simp]
theorem map_truncationHom_truncation (c : ContinuousFramedStrictClass ρbar T A)
    (f : A ⟶ B) {m l : ℕ} (h : m ≤ l) :
    (c.truncation l).map (CompleteLocalAlg.truncationHom f h) = (c.map f).truncation m := by
  apply FramedStrictClass.equivContinuousFramedStrictClass.injective
  rw [FramedStrictClass.equivContinuousFramedStrictClass_map, ← map_toTruncation,
    ← map_toTruncation, ← map_comp, ← map_comp, CompleteLocalAlg.toTruncation_comp_truncationHom]

variable [Finite k]

/-- If two continuous framed lifts are strictly conjugate at every level, a single strict
matrix over the complete algebra conjugates the lifts and transports every frame. -/
theorem ext_of_truncation {c d : ContinuousFramedStrictClass ρbar T A}
    (h : ∀ m, c.truncation m = d.truncation m) : c = d := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  obtain ⟨y, rfl⟩ := mk_surjective d
  let C (m : ℕ) := {a : (A.truncation m).strictKernel n // a • x.truncation m = y.truncation m}
  have (m : ℕ) : Nonempty (C m) := by
    have hm := h m
    rw [truncation_mk, truncation_mk] at hm
    obtain ⟨a, ha⟩ := FramedStrictClass.mk_eq_mk_iff.mp hm
    exact ⟨⟨a, ha⟩⟩
  let π {m l : ℕ} (hml : m ≤ l) (a : C l) : C m :=
    ⟨strictKernelMap n (A.truncationMap hml) a.val, by
      simpa only [FramedLift.map_smul, ContinuousFramedLift.map_truncationMap_truncation]
        using congrArg (FramedLift.map (A.truncationMap hml)) a.property⟩
  obtain ⟨a, ha⟩ := exists_seq_forall_proj_of_forall_finite (α := C) π
    (fun _ a ↦ Subtype.ext (by simp [π]))
    (fun _ _ _ h₁ h₂ a ↦ Subtype.ext (by simp [π, ← strictKernelMap_comp]))
    (fun _ _ ↦ Set.toFinite _)
  obtain ⟨b, hb⟩ := CompleteLocalAlg.exists_strictKernelTruncation_eq (fun m ↦ (a m).val)
    fun _ _ hml ↦ congrArg Subtype.val (ha hml)
  refine mk_eq_mk_iff.mpr ⟨b, ContinuousFramedLift.ext_of_truncation fun m ↦ ?_⟩
  rw [ContinuousFramedLift.truncation_smul, hb]
  exact (a m).property

/-- Choose compatible representatives. Each fibre is a single finite orbit, regardless
of the size of the ambient set of lifts. -/
private theorem exists_compatible_representatives
    (c : ∀ m, FramedStrictClass ρbar T (A.truncation m))
    (hc : ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (c l).map (A.truncationMap h) = c m) :
    ∃ x : ∀ m, FramedLift ρbar T (A.truncation m),
      (∀ m, FramedStrictClass.mk (x m) = c m) ∧
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (x l).map (A.truncationMap h) = x m := by
  let X (m : ℕ) := {x : FramedLift ρbar T (A.truncation m) // FramedStrictClass.mk x = c m}
  have hX (m : ℕ) : Nonempty (X m) := by
    obtain ⟨x, hx⟩ := FramedStrictClass.mk_surjective (c m)
    exact ⟨⟨x, hx⟩⟩
  have (m : ℕ) : Finite (X m) := by
    obtain ⟨x⟩ := hX m
    have hf : (MulAction.orbit ((A.truncation m).strictKernel n) x.val).Finite :=
      Finite.finite_mulAction_orbit _
    exact (hf.subset (t := {y | FramedStrictClass.mk y = c m}) fun y hy ↦
      MulAction.mem_orbit_iff.mpr (FramedStrictClass.mk_eq_mk_iff.mp
        (x.property.trans (Eq.symm hy)))).to_subtype
  let π {m l : ℕ} (h : m ≤ l) (x : X l) : X m :=
    ⟨x.val.map (A.truncationMap h), by rw [← FramedStrictClass.map_mk, x.property, hc h]⟩
  obtain ⟨x, hx⟩ := exists_seq_forall_proj_of_forall_finite (α := X) π
    (fun _ x ↦ Subtype.ext (by simp [π]))
    (fun _ _ _ h₁ h₂ x ↦ Subtype.ext (by simp [π, ← FramedLift.map_comp]))
    (fun _ _ ↦ Set.toFinite _)
  exact ⟨fun m ↦ (x m).val, fun m ↦ (x m).property, fun _ _ h ↦ congrArg Subtype.val (hx h)⟩

/-- Continuous framed strict classes are exactly the compatible families of Artinian
framed strict classes. The framing set may be empty. -/
def truncationEquiv (ρbar : G →* GL n k) (T : Type y) (A : CompleteLocalAlg Λ k) :
    ContinuousFramedStrictClass ρbar T A ≃
    {c : ∀ m, FramedStrictClass ρbar T (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (c l).map (A.truncationMap h) = c m} := by
  refine Equiv.ofBijective (fun c ↦ ⟨c.truncation, fun _ _ h ↦ c.map_truncationMap_truncation h⟩)
    ⟨fun _ _ e ↦ ext_of_truncation fun m ↦ congrFun (congrArg Subtype.val e) m, ?_⟩
  intro c
  obtain ⟨x, hxc, hx⟩ := exists_compatible_representatives c.val c.property
  obtain ⟨y, hy⟩ := ContinuousFramedLift.exists_truncation_eq x hx
  exact ⟨mk y, Subtype.ext (funext fun m ↦ (truncation_mk y m).trans
    ((congrArg FramedStrictClass.mk (hy m)).trans (hxc m)))⟩

@[simp]
theorem coe_truncationEquiv_apply (c : ContinuousFramedStrictClass ρbar T A) (m : ℕ) :
    (truncationEquiv ρbar T A c).val m = c.truncation m := (rfl)

@[simp]
theorem truncation_truncationEquiv_symm_apply
    (c : {c : ∀ m, FramedStrictClass ρbar T (A.truncation m) //
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (c l).map (A.truncationMap h) = c m}) (m : ℕ) :
    ((truncationEquiv ρbar T A).symm c).truncation m = c.val m :=
  congrFun (congrArg Subtype.val ((truncationEquiv ρbar T A).apply_symm_apply c)) m

end ContinuousFramedStrictClass

namespace DeformationProblem

open ContinuousFramedStrictClass

variable (D : DeformationProblem Λ ρbar)

/-- A continuous framed class satisfies a deformation problem exactly when every truncation
does. For a global deformation type this tests both the determinant and all local conditions. -/
theorem mem_continuousFramedStrictClassSubfunctor_obj_iff_forall_truncation
    {c : ContinuousFramedStrictClass ρbar T A} :
    c ∈ (D.continuousFramedStrictClassSubfunctor T).obj A ↔
      ∀ m, c.truncation m ∈ (D.framedStrictClassSubfunctor T).obj (A.truncation m) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp only [mk_mem_continuousFramedStrictClassSubfunctor_obj_iff,
    mem_continuousLiftSubfunctor_obj_iff, truncation_mk, mk_mem_framedStrictClassSubfunctor_obj_iff,
    ContinuousFramedLift.toLift_truncation]

variable [Finite k] {R : CompleteLocalAlg Λ k}
  (e : ∀ C : ArtinLocalAlg Λ k, (R ⟶ (toCompleteLocalAlg Λ k).obj C) ≃
    (D.framedStrictClassSubfunctor T).obj C)
  (he : ∀ ⦃C C' : ArtinLocalAlg Λ k⦄ (f : C ⟶ C') (φ : R ⟶ (toCompleteLocalAlg Λ k).obj C),
    (e C' (φ ≫ (toCompleteLocalAlg Λ k).map f)).val = FramedStrictClass.map f (e C φ).val)

/-- The universal framed class over the complete ring `R` prorepresenting the functor on
Artinian coefficients. Its reductions are the classes of the quotient maps. -/
def universalFramedClass :
    {c : ContinuousFramedStrictClass ρbar T R //
      c ∈ (D.continuousFramedStrictClassSubfunctor T).obj R} := by
  let c : ContinuousFramedStrictClass ρbar T R := (truncationEquiv ρbar T R).symm
    ⟨fun m ↦ (e _ (R.toTruncation m)).val, fun _ _ h ↦ by
      rw [← he, R.toTruncation_comp_truncationMap]⟩
  refine ⟨c, D.mem_continuousFramedStrictClassSubfunctor_obj_iff_forall_truncation.mpr fun m ↦ ?_⟩
  rw [truncation_truncationEquiv_symm_apply]
  exact (e _ _).property

/-- The reduction of the universal class classifies the corresponding quotient map. -/
@[simp]
theorem truncation_universalFramedClass (m : ℕ) :
    (D.universalFramedClass e he).val.truncation m = (e _ (R.toTruncation m)).val :=
  truncation_truncationEquiv_symm_apply _ m

/-- Specializing the universal class and reducing gives the original Artinian classification
of the composite morphism. -/
@[simp]
theorem truncation_map_universalFramedClass (φ : R ⟶ A) (m : ℕ) :
    ((D.universalFramedClass e he).val.map φ).truncation m =
      (e _ (φ ≫ A.toTruncation m)).val := by
  rw [← map_truncationHom_truncation (D.universalFramedClass e he).val φ (le_refl m),
    truncation_universalFramedClass, ← he,
    CompleteLocalAlg.toTruncation_comp_truncationHom]

/-- On every Artinian coefficient algebra the universal class recovers the given
classification, under the comparison between Artinian and continuous framed classes. -/
theorem map_universalFramedClass_of_artinian {C : ArtinLocalAlg Λ k}
    (φ : R ⟶ (toCompleteLocalAlg Λ k).obj C) :
    (D.universalFramedClass e he).val.map φ =
      FramedStrictClass.equivContinuousFramedStrictClass (e C φ).val := by
  obtain ⟨m, f, rfl⟩ := R.exists_toTruncation_comp_eq φ
  rw [map_comp, map_toTruncation, truncation_universalFramedClass, he]
  exact (FramedStrictClass.equivContinuousFramedStrictClass_map f _).symm

/-- An Artinian prorepresentation of the framed classes satisfying `D` corepresents their
continuous extension on complete coefficients. In particular this applies to `𝒮.problem`
for a global deformation type `𝒮` and any set of frames. -/
def continuousFramedStrictClassCorepresentableByOfArtinian :
    (D.continuousFramedStrictClassSubfunctor T).toFunctor.CorepresentableBy R where
  homEquiv {A} := Equiv.ofBijective
    (fun φ ↦ (D.continuousFramedStrictClassSubfunctor T).toFunctor.map φ
      (D.universalFramedClass e he)) (by
      constructor
      · intro φ ψ h
        apply A.hom_ext_of_toTruncation
        intro m
        apply (e _).injective
        apply Subtype.ext
        have hval : (D.universalFramedClass e he).val.map φ =
            (D.universalFramedClass e he).val.map ψ := congrArg Subtype.val h
        rw [← D.truncation_map_universalFramedClass e he, hval, truncation_map_universalFramedClass]
      · intro c
        have hc := D.mem_continuousFramedStrictClassSubfunctor_obj_iff_forall_truncation.mp
          c.property
        let π : (Functor.const ℕᵒᵖ).obj R ⟶ A.truncationDiagram ⋙ toCompleteLocalAlg Λ k :=
          { app m := (e _).symm ⟨c.val.truncation m.unop, hc m.unop⟩
            naturality m l f := (Category.id_comp _).trans <| (Equiv.symm_apply_eq _).mpr <|
              Subtype.ext <| by
                rw [Functor.comp_map, he, Equiv.apply_symm_apply]
                exact (map_truncationMap_truncation _ (leOfHom f.unop)).symm }
        refine ⟨A.isLimitTruncationCone.homEquiv.symm π, Subtype.ext ?_⟩
        refine ext_of_truncation fun m ↦ (D.truncation_map_universalFramedClass e he _ m).trans ?_
        have hπ : A.isLimitTruncationCone.homEquiv.symm π ≫ A.toTruncation m =
            (e _).symm ⟨c.val.truncation m, hc m⟩ :=
          A.isLimitTruncationCone.homEquiv_symm_π_app π (.op m)
        exact congrArg Subtype.val ((Equiv.eq_symm_apply _).mp hπ))
  homEquiv_comp _ _ := Subtype.ext (map_comp _ _ _)

-- Normalize the implicit subfunctor object types so both computation rules match under simp.
/-- The extended corepresentation sends a morphism to the specialization of the
universal framed class. -/
@[simp]
theorem continuousFramedStrictClassCorepresentableByOfArtinian_homEquiv_apply
    (φ : R ⟶ A) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      ((D.continuousFramedStrictClassCorepresentableByOfArtinian e he).homEquiv φ).val) =
      (D.universalFramedClass e he).val.map φ := (rfl)

/-- The classifying morphism of a continuous framed class reduces to the Artinian
classifying morphism of each truncation. -/
@[simp]
theorem continuousFramedStrictClassCorepresentableByOfArtinian_symm_comp_toTruncation
    (c : (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) (m : ℕ) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (D.continuousFramedStrictClassCorepresentableByOfArtinian e he).homEquiv.symm c) ≫
      A.toTruncation m =
      (e _).symm ⟨c.val.truncation m,
        D.mem_continuousFramedStrictClassSubfunctor_obj_iff_forall_truncation.mp c.property m⟩ := by
  apply (Equiv.eq_symm_apply _).mpr
  apply Subtype.ext
  rw [← D.truncation_map_universalFramedClass e he,
    ← D.continuousFramedStrictClassCorepresentableByOfArtinian_homEquiv_apply e he,
    Equiv.apply_symm_apply]

end DeformationProblem

end

end TauCeti.Deformation
