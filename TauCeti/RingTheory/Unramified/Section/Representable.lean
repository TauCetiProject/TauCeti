/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Unramified.Finite
public import TauCeti.RingTheory.Idempotents.Corner.Basic
import TauCeti.RingTheory.TensorProduct.Maps

/-!
# Graphs of points of unramified algebras

For an essentially finite type formally unramified algebra `A` over `R`, a `B`-point cuts out
an open and closed graph in the base change. The graph idempotents are precisely those for
which projection to the second factor identifies the selected component with the base.
This describes points of finite étale algebras even over disconnected rings.

The statement for finite étale algebras is motivated by Kedlaya–Liu, *Relative p-adic Hodge
theory: foundations*, [Definition 1.2.2 and Lemma 1.2.3](https://arxiv.org/pdf/1301.0792v5#page=13).
We use Mathlib's `Algebra.FormallyUnramified.equalizerIdempotent` for the two maps from `A`.
-/

public section

open scoped TensorProduct
open Algebra.TensorProduct Algebra.FormallyUnramified

noncomputable section

variable {R A B C : Type*} [CommRing R] [CommRing A] [CommRing B] [CommRing C]
  [Algebra R A] [Algebra R B] [Algebra R C]

local notation "πₑ" h:max => IsIdempotentElem.compressAlgHom h R
  (Set.mem_center_iff.mp (Semigroup.mem_center_iff.mpr fun _ ↦ mul_comm _ _))

namespace AlgHom

variable [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A] (f : A →ₐ[R] B)

/-- The idempotent of the graph of the point `f` in the base change of `A` to `B`. -/
def graphIdempotent : A ⊗[R] B :=
  equalizerIdempotent includeLeft (includeRight.comp f)

theorem graphIdempotent_def :
    f.graphIdempotent = equalizerIdempotent includeLeft (includeRight.comp f) := (rfl)

/-- The graph is an open and closed summand. -/
theorem isIdempotentElem_graphIdempotent : IsIdempotentElem f.graphIdempotent :=
  isIdempotentElem_equalizerIdempotent _ _

/-- The graph is natural in the target algebra. Base change along `g : B →ₐ[R] C` carries
the graph of `f` to the graph of `g.comp f`. -/
@[simp]
theorem map_graphIdempotent (g : B →ₐ[R] C) :
    Algebra.TensorProduct.map (AlgHom.id R A) g f.graphIdempotent =
      (g.comp f).graphIdempotent := by
  simp only [graphIdempotent_def, map_equalizerIdempotent, map_comp_includeLeft,
    comp_id, ← comp_assoc, map_comp_includeRight]

@[simp]
theorem productMap_graphIdempotent (g : A →ₐ[R] C) (h : B →ₐ[R] C) :
    productMap g h f.graphIdempotent = equalizerIdempotent g (h.comp f) := by
  rw [graphIdempotent_def, map_equalizerIdempotent, productMap_left, ← comp_assoc,
    productMap_right]

/-- Two points coincide exactly when they cut out the same graph. -/
@[simp]
theorem graphIdempotent_inj (g : A →ₐ[R] B) :
    f.graphIdempotent = g.graphIdempotent ↔ f = g := by
  refine ⟨fun h ↦ ?_, congrArg graphIdempotent⟩
  apply equalizerIdempotent_eq_one_iff.mp
  simpa using congrArg (productMap f (AlgHom.id R B)) h.symm

/-- Restricting to the graph substitutes `f a` for the first coordinate `a`. -/
theorem tmul_one_mul_graphIdempotent (a : A) :
    (a ⊗ₜ[R] 1) * f.graphIdempotent = (1 ⊗ₜ[R] f a) * f.graphIdempotent := by
  simpa only [graphIdempotent_def, comp_apply, includeLeft_apply, includeRight_apply] using
    apply_mul_equalizerIdempotent (includeLeft : A →ₐ[R] A ⊗[R] B) (includeRight.comp f) a

/-- On the graph, evaluation followed by inclusion of the coefficients is the identity. -/
theorem mul_graphIdempotent (x : A ⊗[R] B) :
    x * f.graphIdempotent =
      (1 ⊗ₜ[R] productMap f (AlgHom.id R B) x) * f.graphIdempotent := by
  induction x with
  | tmul a b =>
    calc
      _ = (1 ⊗ₜ[R] b) * ((a ⊗ₜ[R] 1) * f.graphIdempotent) := by simp [← mul_assoc]
      _ = _ := by rw [tmul_one_mul_graphIdempotent]; simp [← mul_assoc, mul_comm b]
  | add x y hx hy => simp only [add_mul, map_add, TensorProduct.tmul_add, hx, hy]

/-- Projection from the graph to the base is an isomorphism. -/
theorem compressAlgHom_comp_includeRight_bijective :
    Function.Bijective ((πₑ f.isIdempotentElem_graphIdempotent).comp
      (includeRight : B →ₐ[R] A ⊗[R] B)) := by
  have he := f.isIdempotentElem_graphIdempotent
  constructor
  · intro b c h
    have h' := congrArg (he.restrictCorner (productMap f (AlgHom.id R B))
      (by simp)) h
    simp only [comp_apply, IsIdempotentElem.compressAlgHom_apply,
      IsIdempotentElem.restrictCorner_compress] at h'
    simpa only [← comp_apply, productMap_right, id_apply] using h'
  · intro y
    refine ⟨productMap f (AlgHom.id R B) y.val, Subtype.ext ?_⟩
    rw [comp_apply, IsIdempotentElem.val_compressAlgHom, includeRight_apply,
      mul_comm, ← mul_graphIdempotent, IsIdempotentElem.corner_val_mul]

end AlgHom

namespace TauCeti.Algebra.FormallyUnramified

variable [Algebra.FormallyUnramified R A] [Algebra.EssFiniteType R A]

private theorem exists_graphIdempotent (e : A ⊗[R] B) (he : IsIdempotentElem e)
    (h : Function.Bijective ((πₑ he).comp (includeRight : B →ₐ[R] A ⊗[R] B))) :
    ∃ f : A →ₐ[R] B, f.graphIdempotent = e := by
  let i := AlgEquiv.ofBijective _ h
  let p := i.symm.toAlgHom.comp (πₑ he)
  let f := p.comp includeLeft
  have hr : p.comp includeRight = AlgHom.id R B := by
    ext b
    -- The forward map of `i` is compression after the second inclusion.
    exact i.symm_apply_apply b
  have hp : productMap f (AlgHom.id R B) = p := by
    rw [← hr]
    exact p.productMap_comp_includeLeft_includeRight
  have hev : productMap f (AlgHom.id R B) e = 1 := by
    rw [hp]
    simp only [p, AlgHom.comp_apply, IsIdempotentElem.compressAlgHom_self, map_one]
  have hge : f.graphIdempotent * e = e := by
    have hg : p f.graphIdempotent = 1 := by
      rw [← hp, AlgHom.productMap_graphIdempotent, AlgHom.id_comp, equalizerIdempotent_self]
    have hc : (πₑ he) f.graphIdempotent = 1 :=
      i.symm.injective (hg.trans (map_one i.symm).symm)
    rw [mul_comm]
    simpa only [IsIdempotentElem.val_compressAlgHom, IsIdempotentElem.Corner.val_one] using
      congrArg Subtype.val hc
  have h' := f.mul_graphIdempotent e
  rw [mul_comm, hge, hev, ← Algebra.TensorProduct.one_def, one_mul] at h'
  exact ⟨f, h'.symm⟩

/-- Points of an essentially finite type unramified algebra correspond to idempotents
whose component is isomorphic to the base via the second inclusion. The component ring
is the corner with unit the idempotent itself. -/
def algHomEquivGraphIdempotent :
    (A →ₐ[R] B) ≃ {e : A ⊗[R] B // ∃ he : IsIdempotentElem e,
      Function.Bijective ((πₑ he) ∘ (includeRight : B →ₐ[R] A ⊗[R] B))} :=
  Equiv.ofBijective (fun f ↦ ⟨f.graphIdempotent, f.isIdempotentElem_graphIdempotent,
    f.compressAlgHom_comp_includeRight_bijective⟩) <| by
    constructor
    · intro f g h
      exact (f.graphIdempotent_inj g).mp (congrArg Subtype.val h)
    · rintro ⟨e, he, h⟩
      obtain ⟨f, hf⟩ := exists_graphIdempotent e he h
      exact ⟨f, Subtype.ext hf⟩

@[simp]
theorem _root_.AlgHom.algHomEquivGraphIdempotent_apply (f : A →ₐ[R] B) :
    (algHomEquivGraphIdempotent f).val = f.graphIdempotent := (rfl)

/-- The inverse reads off the unique coefficient whose restriction to the component
agrees with that of the given element of the source. -/
theorem algHomEquivGraphIdempotent_symm_apply_eq_iff
    (e : {e : A ⊗[R] B // ∃ he : IsIdempotentElem e,
      Function.Bijective ((πₑ he) ∘ (includeRight : B →ₐ[R] A ⊗[R] B))}) (a : A) (b : B) :
    algHomEquivGraphIdempotent.symm e a = b ↔
      (a ⊗ₜ[R] 1) * e.val = (1 ⊗ₜ[R] b) * e.val := by
  obtain ⟨f, rfl⟩ := algHomEquivGraphIdempotent.surjective e
  rw [Equiv.symm_apply_apply, f.algHomEquivGraphIdempotent_apply]
  refine ⟨fun h ↦ h ▸ f.tmul_one_mul_graphIdempotent a, fun h ↦ ?_⟩
  simpa using congrArg (productMap f (AlgHom.id R B)) h

end TauCeti.Algebra.FormallyUnramified
