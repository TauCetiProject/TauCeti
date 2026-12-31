/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Complete.Framed.Problem
public import TauCeti.RingTheory.Deformation.LocalLift
import Mathlib.CategoryTheory.Limits.Types.Images

/-!
# Framed deformations over a complete ring and its Artinian quotients

For a complete coefficient ring, taking simultaneous strict classes
commutes with passage to the limit of the maximal-ideal truncations. This is the step from
Artinian coefficients to complete coefficients in the universal property of a global framed
deformation ring (T. Gee, *Modularity lifting theorems*, §§3.20–3.22).

To choose compatible representatives, lift a correcting strict matrix at each step.
For injectivity, any one frame determines the conjugator. With no frames, Chevalley's
lemma gives an exact intertwiner reducing to the identity from the existence of such
intertwiners at every finite level. Neither argument needs a finite residue field.

`ContinuousFramedStrictClass.truncationEquiv` uses `ContinuousLift.truncationEquiv` for the
underlying representations. Given a natural classification on Artinian rings,
`DeformationProblem.continuousFramedStrictClassCorepresentableByOfArtinian` extends it to
complete rings by specialization of `DeformationProblem.universalFramedClass`.
-/

public section

open CategoryTheory Matrix

universe u v w x y

namespace TauCeti.Deformation

open ArtinLocalAlg

noncomputable section

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n] {A B : CompleteLocalAlg Λ k}

variable {G : Type w} [Monoid G] [TopologicalSpace G] {ρbar : G →* GL n k} {T T' : Type y}
  {H : Type*} [Monoid H] [TopologicalSpace H]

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
  rw [frame_truncation, frame_smul, FramedLift.frame_smul, frame_truncation,
    CompleteLocalAlg.strictKernelTruncation_mul]

@[simp]
theorem map_truncationMap_truncation (x : ContinuousFramedLift ρbar T A)
    {m l : ℕ} (h : m ≤ l) : (x.truncation l).map (A.truncationMap h) = x.truncation m :=
  FramedLift.ext (by simp) (funext fun t ↦ by simp)

@[simp]
theorem map_truncationHom_truncation (x : ContinuousFramedLift ρbar T A)
    (f : A ⟶ B) {m l : ℕ} (h : m ≤ l) :
    (x.truncation l).map (CompleteLocalAlg.truncationHom f h) = (x.map f).truncation m :=
  FramedLift.ext (by simp) (funext fun t ↦ by simp)

@[simp]
theorem truncation_comapFrame (e : T' → T) (x : ContinuousFramedLift ρbar T A) (m : ℕ) :
    (x.comapFrame e).truncation m = (x.truncation m).comapFrame e :=
  FramedLift.ext (by simp) (funext fun t ↦ by simp)

@[simp]
theorem truncation_localLift (ι : H →ₜ* G) (t : T) (x : ContinuousFramedLift ρbar T A)
    (m : ℕ) : (x.localLift ι t).truncation m = (x.truncation m).localLift ι t := by
  refine Lift.ext fun g ↦ ?_
  rw [ContinuousLift.truncation_apply_eq_map, localLift_apply, FramedLift.localLift_apply,
    frame_truncation, toLift_truncation, ContinuousLift.truncation_apply_eq_map,
    CompleteLocalAlg.coe_strictKernelTruncation, map_mul, map_mul, map_inv]
  -- The Artinian coefficient carrier is the defining quotient.
  rfl

/-- Truncation agrees with pushforward to the corresponding complete coefficient object. -/
theorem map_toTruncation (x : ContinuousFramedLift ρbar T A) (m : ℕ) :
    x.map (A.toTruncation m) = FramedLift.equivContinuousFramedLift (x.truncation m) := by
  refine ContinuousFramedLift.ext (by simp [ContinuousLift.map_toTruncation]) (funext fun t ↦ ?_)
  rw [frame_map, FramedLift.frame_equivContinuousFramedLift, frame_truncation,
    CompleteLocalAlg.strictKernelMap_toTruncation]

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
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

@[simp]
theorem truncation_comapFrame (e : T' → T) (c : ContinuousFramedStrictClass ρbar T A)
    (m : ℕ) : (c.comapFrame e).truncation m = (c.truncation m).comapFrame e := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

@[simp]
theorem truncation_localLift (ι : H →ₜ* G) (t : T) (c : ContinuousFramedStrictClass ρbar T A)
    (m : ℕ) : (c.localLift ι t).truncation m = (c.truncation m).localLift ι t := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

/-- If two continuous framed lifts are strictly conjugate at every level, a single strict
matrix over the complete algebra conjugates the lifts and transports every frame. -/
theorem ext_of_truncation {c d : ContinuousFramedStrictClass ρbar T A}
    (h : ∀ m, c.truncation m = d.truncation m) : c = d := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  obtain ⟨y, rfl⟩ := mk_surjective d
  have hc (m : ℕ) : ∃ a : (A.truncation m).strictKernel n,
      a • x.truncation m = y.truncation m := by
    apply FramedStrictClass.mk_eq_mk_iff.mp
    simpa only [truncation_mk] using h m
  apply mk_eq_mk_iff.mpr
  rcases isEmpty_or_nonempty T with ht | ht
  · obtain ⟨a, ha⟩ := ContinuousLift.exists_smul_eq_of_forall_truncation
      (ρ := x.toContinuousLift) (σ := y.toContinuousLift) fun m ↦ by
        obtain ⟨a, ha⟩ := hc m
        exact ⟨a, by simpa using congrArg FramedLift.toLift ha⟩
    exact ⟨a, ContinuousFramedLift.ext ha (funext fun t ↦ isEmptyElim t)⟩
  · obtain ⟨t⟩ := ht
    let b := y.frame t * (x.frame t)⁻¹
    have hb : (b • x).frame t = y.frame t := by simp [b]
    refine ⟨b, ContinuousFramedLift.ext_of_truncation fun m ↦ ?_⟩
    obtain ⟨a, ha⟩ := hc m
    have he : CompleteLocalAlg.strictKernelTruncation b m = a := by
      apply mul_right_cancel (b := (x.truncation m).frame t)
      rw [← FramedLift.frame_smul, ← FramedLift.frame_smul, ha,
        ← ContinuousFramedLift.truncation_smul, ContinuousFramedLift.frame_truncation, hb,
        ContinuousFramedLift.frame_truncation]
    rw [ContinuousFramedLift.truncation_smul, he, ha]

/-- Lift a correcting conjugator at each successor stage to make representatives compatible. -/
private theorem exists_compatible_representatives
    (c : ∀ m, FramedStrictClass ρbar T (A.truncation m))
    (hc : ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (c l).map (A.truncationMap h) = c m) :
    ∃ x : ∀ m, FramedLift ρbar T (A.truncation m),
      (∀ m, FramedStrictClass.mk (x m) = c m) ∧
      ∀ ⦃m l : ℕ⦄ (h : m ≤ l), (x l).map (A.truncationMap h) = x m := by
  let X : Subfunctor (A.truncationDiagram ⋙ framedLiftFunctor Λ ρbar T) :=
    { obj m := {x | FramedStrictClass.mk x = c m.unop}
      map f x hx :=
        (FramedStrictClass.map_mk (A.truncationMap (leOfHom f.unop)) x).symm.trans
          ((congrArg (FramedStrictClass.map _) hx).trans (hc (leOfHom f.unop))) }
  have step (m : ℕ) : Function.Surjective (X.toFunctor.map (homOfLE m.le_succ).op) := by
    intro x
    obtain ⟨y, hy⟩ := FramedStrictClass.mk_surjective (c (m + 1))
    obtain ⟨a, ha⟩ := FramedStrictClass.mk_eq_mk_iff.mp
      (show FramedStrictClass.mk (y.map (A.truncationMap m.le_succ)) = FramedStrictClass.mk x.val
        by rw [← FramedStrictClass.map_mk, hy, hc, x.property])
    obtain ⟨b, hb⟩ := strictKernelMap_surjective _ (A.truncationMap_surjective m.le_succ) a
    refine ⟨⟨b • y, (FramedStrictClass.mk_smul b y).trans hy⟩, Subtype.ext ?_⟩
    -- Rewriting the diagram map leaves its source and target folded. Unfold X.toFunctor
    -- and the composite on (homOfLE m.le_succ).op together to expose the transition on lifts.
    change (b • y).map (A.truncationMap m.le_succ) = x.val
    rw [FramedLift.map_smul, hb, ha]
  obtain ⟨x₀, h₀⟩ := FramedStrictClass.mk_surjective (c 0)
  obtain ⟨x, _⟩ := Limits.Types.surjective_π_app_zero_of_surjective_map
    (Limits.Types.limitConeIsLimit X.toFunctor) step ⟨x₀, h₀⟩
  exact ⟨fun m ↦ (x.val (.op m)).val, fun m ↦ (x.val (.op m)).property,
    fun _ _ h ↦ congrArg Subtype.val (x.property (homOfLE h).op)⟩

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

variable {R : CompleteLocalAlg Λ k}
  (e : ∀ C : ArtinLocalAlg Λ k, (R ⟶ (toCompleteLocalAlg Λ k).obj C) ≃
    (D.framedStrictClassSubfunctor T).obj C)
  (he : ∀ ⦃C C' : ArtinLocalAlg Λ k⦄ (f : C ⟶ C') (φ : R ⟶ (toCompleteLocalAlg Λ k).obj C),
    (e C' (φ ≫ (toCompleteLocalAlg Λ k).map f)).val = FramedStrictClass.map f (e C φ).val)

/-- An Artinian prorepresentation of the framed classes satisfying `D` corepresents their
continuous extension on complete coefficients. In particular this applies to `𝒮.problem`
for a global deformation type `𝒮` and any set of frames. -/
def continuousFramedStrictClassCorepresentableByOfArtinian :
    (D.continuousFramedStrictClassSubfunctor T).toFunctor.CorepresentableBy R :=
  CompleteLocalAlg.subfunctorCorepresentableByOfArtinian (D.framedStrictClassSubfunctor T)
    (D.continuousFramedStrictClassSubfunctor T) e he (truncationEquiv ρbar T)
    (fun _ _ f c m ↦ by
      -- The goal has functor objects as carriers, so use erw to expose the two class maps.
      erw [continuousFramedStrictClassFunctor_map_apply, framedStrictClassFunctor_map_apply,
        coe_truncationEquiv_apply, coe_truncationEquiv_apply]
      exact map_truncationHom_truncation c f (le_refl m))
    (fun A c ↦ (D.mem_continuousFramedStrictClassSubfunctor_obj_iff_forall_truncation
      (c := c)).trans (forall_congr' fun m ↦ iff_of_eq (congrArg
        (· ∈ (D.framedStrictClassSubfunctor T).obj (A.truncation m))
        (coe_truncationEquiv_apply c m).symm)))

/-- The classifying morphism of a continuous framed class reduces to the Artinian
classifying morphism of each truncation. -/
@[reassoc (attr := simp)]
theorem continuousFramedStrictClassCorepresentableByOfArtinian_homEquiv_symm_comp_toTruncation
    (c : (D.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) (m : ℕ) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      (D.continuousFramedStrictClassCorepresentableByOfArtinian e he).homEquiv.symm c) ≫
      A.toTruncation m =
      (e _).symm ⟨c.val.truncation m,
        D.mem_continuousFramedStrictClassSubfunctor_obj_iff_forall_truncation.mp c.property m⟩ := by
  -- Identify the object of the subfunctor with its underlying subtype.
  unfold continuousFramedStrictClassCorepresentableByOfArtinian
  erw [CompleteLocalAlg.subfunctorCorepresentableByOfArtinian_homEquiv_symm_apply_comp_toTruncation]
  exact congrArg (e _).symm (Subtype.ext (coe_truncationEquiv_apply c.val m))

/-- The universal framed class over the complete ring `R` prorepresenting the functor on
Artinian coefficients. Its reductions are the classes of the quotient maps. -/
def universalFramedClass :
    {c : ContinuousFramedStrictClass ρbar T R //
      c ∈ (D.continuousFramedStrictClassSubfunctor T).obj R} :=
  (D.continuousFramedStrictClassCorepresentableByOfArtinian e he).homEquiv (𝟙 R)

-- Normalize the implicit subfunctor object types so both computation rules match under simp.
/-- The extended corepresentation sends a morphism to the specialization of the
universal framed class. -/
@[simp]
theorem continuousFramedStrictClassCorepresentableByOfArtinian_homEquiv_apply
    (φ : R ⟶ A) :
    (dsimp% only [Subfunctor.toFunctor_obj]
      ((D.continuousFramedStrictClassCorepresentableByOfArtinian e he).homEquiv φ).val) =
      (D.universalFramedClass e he).val.map φ :=
  congrArg Subtype.val
    ((D.continuousFramedStrictClassCorepresentableByOfArtinian e he).homEquiv_eq φ)

/-- The reduction of the universal class classifies the corresponding quotient map. -/
@[simp]
theorem truncation_universalFramedClass (m : ℕ) :
    (D.universalFramedClass e he).val.truncation m = (e _ (R.toTruncation m)).val := by
  rw [← coe_truncationEquiv_apply]
  unfold universalFramedClass continuousFramedStrictClassCorepresentableByOfArtinian
  rw [← Category.id_comp (R.toTruncation m)]
  exact CompleteLocalAlg.subfunctorCorepresentableByOfArtinian_homEquiv_apply
    (D.framedStrictClassSubfunctor T) (D.continuousFramedStrictClassSubfunctor T) e he
    (truncationEquiv ρbar T) _ _ (𝟙 R) m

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

end DeformationProblem

end

end TauCeti.Deformation
