/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.RingTheory.Deformation.Complete.StrictClass
public import TauCeti.RingTheory.Deformation.Framed.Lift

/-!
# Framed deformations over complete coefficient algebras

A continuous `T`-framed lift is a continuous lift together with a strict frame at every index.
The simultaneous action `(ρ, α) ↦ (βρβ⁻¹, βα)` defines its strict class over the complete ring.
The invariant local representative at `t` along `ι` is `α(t)⁻¹ρ(ι(-))α(t)`; it is a continuous
lift, natural in the coefficient algebra. Forgetting frames gives an unframed strict class,
and is a bijection when the frame set is empty.

These constructions extend the Artinian framed API of
`TauCeti.RingTheory.Deformation.Framed.Lift` and the local-lift construction of
`TauCeti.RingTheory.Deformation.LocalLift` to complete coefficient algebras.

## References

* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §§3.20–3.23.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*,
  Invent. Math. 178 (2009), §4.1.
-/

public section

open CategoryTheory Matrix

universe u v w w' x y

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]
  {G : Type w} [Monoid G] [TopologicalSpace G]
  {H : Type w'} [Monoid H] [TopologicalSpace H]
  {ρbar : G →* GL n k} {T T' : Type y} {A B C : CompleteLocalAlg Λ k}

/-- A continuous lift with a family of frames reducing to the identity. -/
@[ext]
structure ContinuousFramedLift (ρbar : G →* GL n k) (T : Type y)
    (A : CompleteLocalAlg Λ k) where
  /-- The underlying continuous lift. -/
  toContinuousLift : ContinuousLift ρbar A
  /-- The strict frame at each index. -/
  frame : T → A.strictKernel n

namespace ContinuousFramedLift

/-- Simultaneous conjugation of the lift and left translation of all frames. -/
instance : SMul (A.strictKernel n) (ContinuousFramedLift ρbar T A) where
  smul b x := ⟨b • x.toContinuousLift, fun t ↦ b * x.frame t⟩

@[simp]
theorem toContinuousLift_smul (b : A.strictKernel n) (x : ContinuousFramedLift ρbar T A) :
    (b • x).toContinuousLift = b • x.toContinuousLift := (rfl)

@[simp]
theorem frame_smul (b : A.strictKernel n) (x : ContinuousFramedLift ρbar T A) (t : T) :
    (b • x).frame t = b * x.frame t := (rfl)

instance : MulAction (A.strictKernel n) (ContinuousFramedLift ρbar T A) where
  one_smul _ := ContinuousFramedLift.ext (one_smul _ _) (funext fun _ ↦ one_mul _)
  mul_smul _ _ _ := ContinuousFramedLift.ext (mul_smul _ _ _) (funext fun _ ↦ mul_assoc _ _ _)

/-- Pushforward of the lift and all frames along a complete coefficient morphism. -/
def map (f : A ⟶ B) (x : ContinuousFramedLift ρbar T A) : ContinuousFramedLift ρbar T B :=
  ⟨x.toContinuousLift.map f, fun t ↦ CompleteLocalAlg.strictKernelMap n f (x.frame t)⟩

@[simp]
theorem toContinuousLift_map (f : A ⟶ B) (x : ContinuousFramedLift ρbar T A) :
    (x.map f).toContinuousLift = x.toContinuousLift.map f := (rfl)

@[simp]
theorem frame_map (f : A ⟶ B) (x : ContinuousFramedLift ρbar T A) (t : T) :
    (x.map f).frame t = CompleteLocalAlg.strictKernelMap n f (x.frame t) := (rfl)

@[simp]
theorem map_id (x : ContinuousFramedLift ρbar T A) : x.map (𝟙 A) = x :=
  ContinuousFramedLift.ext (ContinuousLift.map_id _) (funext fun _ ↦
    CompleteLocalAlg.strictKernelMap_id _)

theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (x : ContinuousFramedLift ρbar T A) :
    x.map (f ≫ f') = (x.map f).map f' :=
  ContinuousFramedLift.ext (ContinuousLift.map_comp _ _ _) (funext fun _ ↦
    CompleteLocalAlg.strictKernelMap_comp _ _ _)

/-- Coefficient pushforward is equivariant for simultaneous strict conjugation. -/
theorem map_smul (f : A ⟶ B) (b : A.strictKernel n) (x : ContinuousFramedLift ρbar T A) :
    (b • x).map f = CompleteLocalAlg.strictKernelMap n f b • x.map f :=
  ContinuousFramedLift.ext (ContinuousLift.map_smul _ _ _) (funext fun _ ↦ map_mul _ _ _)

/-- Reindexing frames, in particular forgetting a subset of them. -/
def comapFrame (e : T' → T) (x : ContinuousFramedLift ρbar T A) :
    ContinuousFramedLift ρbar T' A := ⟨x.toContinuousLift, x.frame ∘ e⟩

@[simp]
theorem toContinuousLift_comapFrame (e : T' → T) (x : ContinuousFramedLift ρbar T A) :
    (x.comapFrame e).toContinuousLift = x.toContinuousLift := (rfl)

@[simp]
theorem frame_comapFrame (e : T' → T) (x : ContinuousFramedLift ρbar T A) (t : T') :
    (x.comapFrame e).frame t = x.frame (e t) := (rfl)

theorem comapFrame_smul (e : T' → T) (b : A.strictKernel n)
    (x : ContinuousFramedLift ρbar T A) :
    (b • x).comapFrame e = b • x.comapFrame e := (rfl)

@[simp]
theorem comapFrame_id (x : ContinuousFramedLift ρbar T A) : x.comapFrame id = x := (rfl)

theorem comapFrame_comp {T'' : Type y} (e : T' → T) (e' : T'' → T')
    (x : ContinuousFramedLift ρbar T A) :
    x.comapFrame (e ∘ e') = (x.comapFrame e).comapFrame e' := (rfl)

/-- The restricted continuous lift read in the chosen frame. -/
def localLift (ι : H →ₜ* G) (t : T) (x : ContinuousFramedLift ρbar T A) :
    ContinuousLift (ρbar.comp (ι : H →* G)) A :=
  (x.frame t)⁻¹ • x.toContinuousLift.restrict ι

theorem localLift_def (ι : H →ₜ* G) (t : T) (x : ContinuousFramedLift ρbar T A) :
    x.localLift ι t = (x.frame t)⁻¹ • x.toContinuousLift.restrict ι := (rfl)

/-- The strict class of the restricted lift is independent of the chosen frame. -/
@[simp]
theorem mk_localLift (ι : H →ₜ* G) (t : T) (x : ContinuousFramedLift ρbar T A) :
    ContinuousStrictClass.mk (x.localLift ι t) =
      ContinuousStrictClass.mk (x.toContinuousLift.restrict ι) := by
  rw [localLift_def, ContinuousStrictClass.mk_smul]

@[simp]
theorem localLift_apply (ι : H →ₜ* G) (t : T) (x : ContinuousFramedLift ρbar T A) (h : H) :
    x.localLift ι t h = (x.frame t : GL n A.obj.left)⁻¹ * x.toContinuousLift (ι h) * x.frame t := by
  simp [localLift]

/-- Simultaneous strict conjugation leaves the local representative unchanged. -/
@[simp]
theorem localLift_smul (ι : H →ₜ* G) (t : T) (b : A.strictKernel n)
    (x : ContinuousFramedLift ρbar T A) : (b • x).localLift ι t = x.localLift ι t :=
  ContinuousLift.ext fun h ↦ by simp [mul_assoc]

/-- Local representatives commute with coefficient pushforward. -/
theorem localLift_map (ι : H →ₜ* G) (t : T) (f : A ⟶ B)
    (x : ContinuousFramedLift ρbar T A) : (x.map f).localLift ι t = (x.localLift ι t).map f :=
  ContinuousLift.ext fun h ↦ by simp

@[simp]
theorem localLift_comapFrame (ι : H →ₜ* G) (e : T' → T) (t : T')
    (x : ContinuousFramedLift ρbar T A) : (x.comapFrame e).localLift ι t = x.localLift ι (e t) :=
  (rfl)

end ContinuousFramedLift

/-- Continuous framed lifts up to simultaneous strict conjugation over the complete ring. -/
-- Exposed so downstream quotient constructions can use the orbit relation.
@[expose] def ContinuousFramedStrictClass (ρbar : G →* GL n k) (T : Type y)
    (A : CompleteLocalAlg Λ k) :=
  MulAction.orbitRel.Quotient (A.strictKernel n) (ContinuousFramedLift ρbar T A)

namespace ContinuousFramedStrictClass

/-- The strict class of a continuous framed lift. -/
def mk (x : ContinuousFramedLift ρbar T A) : ContinuousFramedStrictClass ρbar T A :=
  Quotient.mk'' x

theorem mk_surjective : Function.Surjective
    (mk : ContinuousFramedLift ρbar T A → ContinuousFramedStrictClass ρbar T A) :=
  Quotient.mk''_surjective

/-- Two continuous framed lifts represent the same class exactly when one simultaneous strict
conjugation relates them. -/
theorem mk_eq_mk_iff {x x' : ContinuousFramedLift ρbar T A} :
    mk x = mk x' ↔ ∃ b : A.strictKernel n, b • x = x' := by
  refine Quotient.eq''.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]

@[simp]
theorem mk_smul (b : A.strictKernel n) (x : ContinuousFramedLift ρbar T A) : mk (b • x) = mk x :=
  (mk_eq_mk_iff.mpr ⟨b, rfl⟩).symm

/-- Descent of a function invariant under simultaneous strict conjugation. -/
def lift {β : Sort*} (f : ContinuousFramedLift ρbar T A → β)
    (hf : ∀ (b : A.strictKernel n) x, f (b • x) = f x) :
    ContinuousFramedStrictClass ρbar T A → β :=
  Quotient.lift f fun _ _ h ↦ by
    obtain ⟨b, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact hf b _

@[simp]
theorem lift_mk {β : Sort*} (f : ContinuousFramedLift ρbar T A → β)
    (hf : ∀ (b : A.strictKernel n) x, f (b • x) = f x) (x : ContinuousFramedLift ρbar T A) :
    lift f hf (mk x) = f x := (rfl)

/-- The descent of an invariant function to continuous framed strict classes is unique. -/
theorem lift_unique {β : Sort*} (f : ContinuousFramedLift ρbar T A → β)
    (hf : ∀ (b : A.strictKernel n) x, f (b • x) = f x)
    (g : ContinuousFramedStrictClass ρbar T A → β) (hg : ∀ x, g (mk x) = f x) :
    g = lift f hf :=
  funext fun c ↦ by
    obtain ⟨x, rfl⟩ := mk_surjective c
    exact hg x

/-- Pushforward of continuous framed classes. -/
def map (f : A ⟶ B) : ContinuousFramedStrictClass ρbar T A → ContinuousFramedStrictClass ρbar T B :=
  lift (fun x ↦ mk (x.map f)) fun b x ↦ by rw [ContinuousFramedLift.map_smul, mk_smul]

@[simp]
theorem map_mk (f : A ⟶ B) (x : ContinuousFramedLift ρbar T A) : map f (mk x) = mk (x.map f) :=
  (rfl)

@[simp]
theorem map_id (c : ContinuousFramedStrictClass ρbar T A) : map (𝟙 A) c = c := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (c : ContinuousFramedStrictClass ρbar T A) :
    map (f ≫ f') c = map f' (map f c) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp [ContinuousFramedLift.map_comp]

/-- Forgetting the frames of a continuous framed deformation. -/
def forgetFraming : ContinuousFramedStrictClass ρbar T A → ContinuousStrictClass ρbar A :=
  lift (fun x ↦ ContinuousStrictClass.mk x.toContinuousLift) fun b x ↦
    ContinuousStrictClass.mk_smul b x.toContinuousLift

@[simp]
theorem forgetFraming_mk (x : ContinuousFramedLift ρbar T A) :
    forgetFraming (mk x) = ContinuousStrictClass.mk x.toContinuousLift := (rfl)

/-- Forgetting frames commutes with pushforward. -/
theorem forgetFraming_map (f : A ⟶ B) (c : ContinuousFramedStrictClass ρbar T A) :
    (c.map f).forgetFraming = c.forgetFraming.map f := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [map_mk, forgetFraming_mk, forgetFraming_mk, ContinuousStrictClass.map_mk,
    ContinuousFramedLift.toContinuousLift_map]

/-- Every continuous strict class can be equipped with frames. -/
theorem forgetFraming_surjective : Function.Surjective
    (forgetFraming : ContinuousFramedStrictClass ρbar T A → ContinuousStrictClass ρbar A) := by
  intro c
  obtain ⟨ρ, rfl⟩ := ContinuousStrictClass.mk_surjective c
  exact ⟨mk ⟨ρ, fun _ ↦ 1⟩, rfl⟩

/-- With an empty frame set, forgetting frames is a bijection. -/
def forgetFramingEquivOfIsEmpty [IsEmpty T] :
    ContinuousFramedStrictClass ρbar T A ≃ ContinuousStrictClass ρbar A :=
  MulAction.orbitRelQuotientCongr (MulEquiv.refl (A.strictKernel n))
    { toFun := ContinuousFramedLift.toContinuousLift
      invFun := fun ρ ↦ ⟨ρ, isEmptyElim⟩
      left_inv := fun _ ↦ ContinuousFramedLift.ext rfl (funext isEmptyElim)
      right_inv := fun _ ↦ rfl }
    (fun _ _ ↦ rfl)

@[simp]
theorem forgetFramingEquivOfIsEmpty_apply [IsEmpty T] (c : ContinuousFramedStrictClass ρbar T A) :
    forgetFramingEquivOfIsEmpty c = c.forgetFraming := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [forgetFraming_mk, ContinuousStrictClass.mk_eq_quotient_mk, forgetFramingEquivOfIsEmpty, mk]
  exact MulAction.orbitRelQuotientCongr_mk (MulEquiv.refl (A.strictKernel n))
    (Y := ContinuousLift ρbar A) _ _ x

/-- With no frames, a continuous strict class carries at most one framing. -/
theorem forgetFraming_injective_of_isEmpty [IsEmpty T] :
    Function.Injective
      (forgetFraming : ContinuousFramedStrictClass ρbar T A → ContinuousStrictClass ρbar A) := by
  intro c c' h
  apply forgetFramingEquivOfIsEmpty.injective
  simpa only [forgetFramingEquivOfIsEmpty_apply] using h

@[simp]
theorem forgetFramingEquivOfIsEmpty_symm_mk [IsEmpty T] (ρ : ContinuousLift ρbar A) :
    (forgetFramingEquivOfIsEmpty.symm (ContinuousStrictClass.mk ρ) :
      ContinuousFramedStrictClass ρbar T A) = mk ⟨ρ, isEmptyElim⟩ := by
  rw [forgetFramingEquivOfIsEmpty, ContinuousStrictClass.mk_eq_quotient_mk, mk]
  exact MulAction.orbitRelQuotientCongr_symm_mk (MulEquiv.refl (A.strictKernel n))
    (X := ContinuousFramedLift ρbar T A) _ _ ρ

/-- Reindexing the frames of a continuous deformation. -/
def comapFrame (e : T' → T) :
    ContinuousFramedStrictClass ρbar T A → ContinuousFramedStrictClass ρbar T' A :=
  lift (fun x ↦ mk (x.comapFrame e)) fun b x ↦ by
    rw [ContinuousFramedLift.comapFrame_smul, mk_smul]

@[simp]
theorem comapFrame_mk (e : T' → T) (x : ContinuousFramedLift ρbar T A) :
    comapFrame e (mk x) = mk (x.comapFrame e) := (rfl)

@[simp]
theorem comapFrame_id (c : ContinuousFramedStrictClass ρbar T A) : c.comapFrame id = c := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  simp

theorem comapFrame_comp {T'' : Type y} (e : T' → T) (e' : T'' → T')
    (c : ContinuousFramedStrictClass ρbar T A) :
    c.comapFrame (e ∘ e') = (c.comapFrame e).comapFrame e' := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rfl

@[simp]
theorem forgetFraming_comapFrame (e : T' → T) (c : ContinuousFramedStrictClass ρbar T A) :
    (c.comapFrame e).forgetFraming = c.forgetFraming := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rfl

theorem comapFrame_map (e : T' → T) (f : A ⟶ B) (c : ContinuousFramedStrictClass ρbar T A) :
    (c.map f).comapFrame e = (c.comapFrame e).map f := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rfl

/-- The invariant continuous local lift, independent of the representative of the class. -/
def localLift (ι : H →ₜ* G) (t : T) :
    ContinuousFramedStrictClass ρbar T A → ContinuousLift (ρbar.comp (ι : H →* G)) A :=
  lift (ContinuousFramedLift.localLift ι t) (ContinuousFramedLift.localLift_smul ι t)

@[simp]
theorem localLift_mk (ι : H →ₜ* G) (t : T) (x : ContinuousFramedLift ρbar T A) :
    (mk x).localLift ι t = x.localLift ι t := (rfl)

/-- Passing to the strict class removes the local change of frame. -/
@[simp]
theorem mk_localLift (ι : H →ₜ* G) (t : T) (c : ContinuousFramedStrictClass ρbar T A) :
    ContinuousStrictClass.mk (c.localLift ι t) = c.forgetFraming.restrict ι := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [localLift_mk, ContinuousFramedLift.mk_localLift,
    forgetFraming_mk, ContinuousStrictClass.restrict_mk]

/-- The invariant local lift is natural in the complete coefficient ring. -/
theorem localLift_map (ι : H →ₜ* G) (t : T) (f : A ⟶ B)
    (c : ContinuousFramedStrictClass ρbar T A) :
    (c.map f).localLift ι t = (c.localLift ι t).map f := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  exact ContinuousFramedLift.localLift_map ι t f x

@[simp]
theorem localLift_comapFrame (ι : H →ₜ* G) (e : T' → T) (t : T')
    (c : ContinuousFramedStrictClass ρbar T A) :
    (c.comapFrame e).localLift ι t = c.localLift ι (e t) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rfl

end ContinuousFramedStrictClass

/-- The continuous `T`-framed deformation functor on complete coefficient algebras. -/
-- Exposed so its object types are continuous framed classes in downstream statements.
@[expose] def continuousFramedStrictClassFunctor (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) (T : Type y) : CompleteLocalAlg Λ k ⥤ Type (max w v x y) where
  obj A := ContinuousFramedStrictClass ρbar T A
  map f := TypeCat.ofHom (ContinuousFramedStrictClass.map f)
  map_id _ := by ext c : 3; exact ContinuousFramedStrictClass.map_id c
  map_comp _ _ := by ext c : 3; exact ContinuousFramedStrictClass.map_comp _ _ c

@[simp]
theorem continuousFramedStrictClassFunctor_obj (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) (T : Type y) (A : CompleteLocalAlg Λ k) :
    (continuousFramedStrictClassFunctor Λ ρbar T).obj A = ContinuousFramedStrictClass ρbar T A :=
  (rfl)

@[simp]
theorem continuousFramedStrictClassFunctor_map_apply (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) (T : Type y) {A B : CompleteLocalAlg Λ k} (f : A ⟶ B)
    (c : ContinuousFramedStrictClass ρbar T A) :
    (continuousFramedStrictClassFunctor Λ ρbar T).map f c = ContinuousFramedStrictClass.map f c :=
  (rfl)

end TauCeti.Deformation

namespace TauCeti.Deformation

open CategoryTheory Matrix ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]
  {G : Type w} [Monoid G] [TopologicalSpace G]
  {ρbar : G →* GL n k} {T : Type y} {A B : ArtinLocalAlg Λ k}

namespace FramedLift

/-- A framed lift over Artinian coefficients is the same as a continuous framed lift over the
associated complete coefficient algebra. -/
def equivContinuousFramedLift :
    FramedLift ρbar T A ≃ ContinuousFramedLift ρbar T ((toCompleteLocalAlg Λ k).obj A) where
  toFun x := ⟨Lift.equivContinuousLift x.toLift, fun t ↦ strictKernelEquivComplete A (x.frame t)⟩
  invFun x := ⟨Lift.equivContinuousLift.symm x.toContinuousLift,
    fun t ↦ (strictKernelEquivComplete A).symm (x.frame t)⟩
  left_inv _ := FramedLift.ext (Equiv.symm_apply_apply _ _) (funext fun _ ↦
    Equiv.symm_apply_apply _ _)
  right_inv _ := ContinuousFramedLift.ext (Equiv.apply_symm_apply _ _) (funext fun _ ↦
    Equiv.apply_symm_apply _ _)

@[simp]
theorem toContinuousLift_equivContinuousFramedLift (x : FramedLift ρbar T A) :
    (equivContinuousFramedLift x).toContinuousLift = Lift.equivContinuousLift x.toLift := (rfl)

@[simp]
theorem frame_equivContinuousFramedLift (x : FramedLift ρbar T A) (t : T) :
    (equivContinuousFramedLift x).frame t = strictKernelEquivComplete A (x.frame t) := (rfl)

@[simp]
theorem toLift_equivContinuousFramedLift_symm
    (x : ContinuousFramedLift ρbar T ((toCompleteLocalAlg Λ k).obj A)) :
    (equivContinuousFramedLift.symm x).toLift = Lift.equivContinuousLift.symm x.toContinuousLift :=
  (rfl)

@[simp]
theorem frame_equivContinuousFramedLift_symm
    (x : ContinuousFramedLift ρbar T ((toCompleteLocalAlg Λ k).obj A)) (t : T) :
    (equivContinuousFramedLift.symm x).frame t = (strictKernelEquivComplete A).symm (x.frame t) :=
  (rfl)

/-- The Artinian comparison intertwines strict conjugation. -/
theorem equivContinuousFramedLift_smul (b : A.strictKernel n) (x : FramedLift ρbar T A) :
    equivContinuousFramedLift (b • x) = strictKernelEquivComplete A b •
      equivContinuousFramedLift x := by
  apply ContinuousFramedLift.ext
  · rw [toContinuousLift_equivContinuousFramedLift, toLift_smul, Lift.equivContinuousLift_smul,
      ContinuousFramedLift.toContinuousLift_smul, toContinuousLift_equivContinuousFramedLift]
  · funext t
    exact map_mul _ _ _

theorem equivContinuousFramedLift_symm_smul (b : A.strictKernel n)
    (x : ContinuousFramedLift ρbar T ((toCompleteLocalAlg Λ k).obj A)) :
    equivContinuousFramedLift.symm (strictKernelEquivComplete A b • x) =
      b • equivContinuousFramedLift.symm x := by
  apply equivContinuousFramedLift.injective
  rw [Equiv.apply_symm_apply, equivContinuousFramedLift_smul, Equiv.apply_symm_apply]

/-- The Artinian comparison commutes with coefficient pushforward. -/
theorem equivContinuousFramedLift_map (f : A ⟶ B) (x : FramedLift ρbar T A) :
    equivContinuousFramedLift (x.map f) =
      (equivContinuousFramedLift x).map ((toCompleteLocalAlg Λ k).map f) := by
  apply ContinuousFramedLift.ext
  · rw [toContinuousLift_equivContinuousFramedLift, toLift_map,
      ContinuousFramedLift.toContinuousLift_map, toContinuousLift_equivContinuousFramedLift]
    exact Lift.equivContinuousLift_map f x.toLift
  · funext t
    apply Subtype.ext
    apply GeneralLinearGroup.ext
    intro i j
    simp
    rfl

end FramedLift

namespace FramedStrictClass

/-- Continuous framed deformations over an Artinian algebra are its original framed deformations. -/
def equivContinuousFramedStrictClass : FramedStrictClass ρbar T A ≃
    ContinuousFramedStrictClass ρbar T ((toCompleteLocalAlg Λ k).obj A) :=
  MulAction.orbitRelQuotientCongr (strictKernelEquivComplete A)
    FramedLift.equivContinuousFramedLift FramedLift.equivContinuousFramedLift_smul

@[simp]
theorem equivContinuousFramedStrictClass_mk (x : FramedLift ρbar T A) :
    equivContinuousFramedStrictClass (mk x) =
      ContinuousFramedStrictClass.mk (FramedLift.equivContinuousFramedLift x) := by
  rw [equivContinuousFramedStrictClass, mk_eq_quotient_mk, ContinuousFramedStrictClass.mk]
  exact MulAction.orbitRelQuotientCongr_mk (strictKernelEquivComplete A)
    FramedLift.equivContinuousFramedLift FramedLift.equivContinuousFramedLift_smul x

@[simp]
theorem equivContinuousFramedStrictClass_symm_mk
    (x : ContinuousFramedLift ρbar T ((toCompleteLocalAlg Λ k).obj A)) :
    equivContinuousFramedStrictClass.symm (ContinuousFramedStrictClass.mk x) =
      mk (FramedLift.equivContinuousFramedLift.symm x) := by
  apply (Equiv.symm_apply_eq _).mpr
  rw [equivContinuousFramedStrictClass_mk, Equiv.apply_symm_apply]

/-- The comparison of framed deformation classes is natural in Artinian coefficients. -/
theorem equivContinuousFramedStrictClass_map (f : A ⟶ B) (c : FramedStrictClass ρbar T A) :
    equivContinuousFramedStrictClass (c.map f) =
      (equivContinuousFramedStrictClass c).map ((toCompleteLocalAlg Λ k).map f) := by
  obtain ⟨x, rfl⟩ := mk_surjective c
  rw [map_mk, equivContinuousFramedStrictClass_mk, equivContinuousFramedStrictClass_mk,
    ContinuousFramedStrictClass.map_mk, FramedLift.equivContinuousFramedLift_map]

end FramedStrictClass

/-- The continuous framed deformation functor restricts to the Artinian framed deformation
functor, naturally in the coefficients. -/
def framedStrictClassFunctorIsoContinuous (Λ : Type u) [CommRing Λ] [Algebra Λ k]
    (ρbar : G →* GL n k) (T : Type y) : framedStrictClassFunctor Λ ρbar T ≅
      toCompleteLocalAlg Λ k ⋙ continuousFramedStrictClassFunctor Λ ρbar T :=
  NatIso.ofComponents (fun _ ↦ FramedStrictClass.equivContinuousFramedStrictClass.toIso) fun f ↦ by
    ext c : 3
    exact FramedStrictClass.equivContinuousFramedStrictClass_map f c

/-- The forward components of the Artinian comparison are the framed-class equivalences. -/
@[simp]
theorem framedStrictClassFunctorIsoContinuous_hom_app_apply
    (c : FramedStrictClass ρbar T A) :
    ConcreteCategory.hom (X := (framedStrictClassFunctor Λ ρbar T).obj A)
        (Y := (continuousFramedStrictClassFunctor Λ ρbar T).obj ((toCompleteLocalAlg Λ k).obj A))
        ((framedStrictClassFunctorIsoContinuous Λ ρbar T).hom.app A) c =
      FramedStrictClass.equivContinuousFramedStrictClass c := (rfl)

/-- The inverse components of the Artinian comparison are the inverse framed-class equivalences. -/
@[simp]
theorem framedStrictClassFunctorIsoContinuous_inv_app_apply
    (c : ContinuousFramedStrictClass ρbar T ((toCompleteLocalAlg Λ k).obj A)) :
    ConcreteCategory.hom
        (X := (continuousFramedStrictClassFunctor Λ ρbar T).obj ((toCompleteLocalAlg Λ k).obj A))
        (Y := (framedStrictClassFunctor Λ ρbar T).obj A)
        ((framedStrictClassFunctorIsoContinuous Λ ρbar T).inv.app A) c =
      FramedStrictClass.equivContinuousFramedStrictClass.symm c := (rfl)

end TauCeti.Deformation
