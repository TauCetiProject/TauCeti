/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.RingTheory.Deformation.ArtinLocalAlg.GeneralLinearGroup

/-!
# Strict kernels over Artinian coefficient algebras

The strict kernel `Γ̂ₙ(A)` consists of invertible matrices over an Artinian coefficient algebra
`A` whose augmentation is the identity matrix. Coefficient morphisms induce homomorphisms of
strict kernels, surjective coefficient morphisms induce surjections, and compatible strict-kernel
elements glue uniquely over coefficient pullbacks.
-/

public section

open CategoryTheory Matrix

universe u v x

namespace TauCeti.Deformation.ArtinLocalAlg

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]

/-- Reducing a matrix over `A` to `k` after pushing it forward along a morphism `f : A ⟶ B` of
`C_Λ` is reducing it to `k`. -/
@[simp]
theorem map_augmentation_map {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (a : GL n A.obj.left) :
    GeneralLinearGroup.map (B.augmentation : B.obj.left →+* k)
        (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a) =
      GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a :=
  GeneralLinearGroup.ext fun i j ↦ by simp

/-- Reduction to `k` is the identity on matrices over the residue field. -/
theorem map_augmentation_residue (a : GL n (residue Λ k).obj.left) :
    GeneralLinearGroup.map ((residue Λ k).augmentation : (residue Λ k).obj.left →+* k) a = a := by
  rw [augmentation_residue]
  -- The carrier of `residue Λ k` is `k`, and `AlgHom.id Λ k` is `RingHom.id k` as a ring map.
  exact DFunLike.congr_fun GeneralLinearGroup.map_id a

variable (n) in
/-- The *strict kernel* `Γ̂ₙ(A)` of an object `A` of `C_Λ`: the kernel of the reduction
`GL n A →* GL n k` along the augmentation, the matrices reducing to the identity. -/
def strictKernel (A : ArtinLocalAlg Λ k) : Subgroup (GL n A.obj.left) :=
  (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).ker

theorem mem_strictKernel_iff {A : ArtinLocalAlg Λ k} {a : GL n A.obj.left} :
    a ∈ A.strictKernel n ↔ GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a = 1 :=
  MonoidHom.mem_ker

/-- A matrix lies in the strict kernel exactly when each of its entries reduces to the
corresponding entry of the identity matrix. -/
theorem mem_strictKernel_iff_apply {A : ArtinLocalAlg Λ k} {a : GL n A.obj.left} :
    a ∈ A.strictKernel n ↔ ∀ i j, A.augmentation (a i j) = (1 : Matrix n n k) i j := by
  rw [mem_strictKernel_iff, GeneralLinearGroup.ext_iff]
  simp

/-- Strict-kernel membership is preserved and reflected by any coefficient morphism,
since the morphism commutes with the augmentations. -/
@[simp↓]
theorem map_mem_strictKernel_iff {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    {a : GL n A.obj.left} :
    GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a ∈ B.strictKernel n ↔
      a ∈ A.strictKernel n := by
  rw [mem_strictKernel_iff, mem_strictKernel_iff, map_augmentation_map]

private theorem strictKernel_eq_comap {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    A.strictKernel n = (B.strictKernel n).comap
      (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)) := by
  ext a
  exact (map_mem_strictKernel_iff f).symm

variable (n) in
/-- The homomorphism `Γ̂ₙ(A) →* Γ̂ₙ(B)` of strict kernels induced by a morphism `f : A ⟶ B` of
`C_Λ`, applying `f` to the matrix entries. -/
def strictKernelMap {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) :
    A.strictKernel n →* B.strictKernel n :=
  ((GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).subgroupComap
    (B.strictKernel n)).comp (MulEquiv.subgroupCongr (strictKernel_eq_comap f)).toMonoidHom

@[simp]
theorem coe_strictKernelMap_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (a : A.strictKernel n) :
    (strictKernelMap n f a : GL n B.obj.left) =
      GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a :=
  (rfl)

@[simp]
theorem strictKernelMap_id {A : ArtinLocalAlg Λ k} (a : A.strictKernel n) :
    strictKernelMap n (𝟙 A) a = a :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

theorem strictKernelMap_comp {A B C : ArtinLocalAlg Λ k} (f : A ⟶ B) (g : B ⟶ C)
    (a : A.strictKernel n) :
    strictKernelMap n (f ≫ g) a = strictKernelMap n g (strictKernelMap n f a) :=
  Subtype.ext <| GeneralLinearGroup.ext fun i j ↦ by simp

/-- A surjection of coefficient rings induces a surjection on the strict kernels. -/
theorem strictKernelMap_surjective {A B : ArtinLocalAlg Λ k}
    (f : A ⟶ B) (hf : Function.Surjective f.hom.left.hom) :
    Function.Surjective (strictKernelMap n f) := by
  have h := ((GeneralLinearGroup.map _).subgroupComap_surjective (B.strictKernel n)
    (GeneralLinearGroup.map_surjective
      (f.hom.left.hom : A.obj.left →+* B.obj.left) hf)).comp
        (MulEquiv.subgroupCongr (strictKernel_eq_comap f)).surjective
  intro b
  obtain ⟨a, ha⟩ := h b
  refine ⟨a, Subtype.ext ?_⟩
  rw [coe_strictKernelMap_apply]
  have hcoe := (GeneralLinearGroup.map
    (f.hom.left.hom : A.obj.left →+* B.obj.left)).subgroupComap_apply_coe
      (B.strictKernel n) (MulEquiv.subgroupCongr (strictKernel_eq_comap f) a)
  rw [MulEquiv.subgroupCongr_apply] at hcoe
  exact hcoe.symm.trans (congrArg Subtype.val ha)

/-- Over the residue field the strict kernel is trivial: reduction to `k` is the identity. -/
@[simp]
theorem strictKernel_residue : (residue Λ k).strictKernel n = ⊥ :=
  eq_bot_iff.mpr fun a ha ↦ by
    rw [Subgroup.mem_bot, ← map_augmentation_residue a]
    exact mem_strictKernel_iff.mp ha

instance : Subsingleton ((residue Λ k).strictKernel n) := by
  rw [strictKernel_residue]
  infer_instance

section Pullback

variable {A₁ A₂ B : ArtinLocalAlg Λ k} (f : A₁ ⟶ B) (g : A₂ ⟶ B)
  (hg : Function.Surjective g.hom.left.hom)

local notation "P" => ArtinLocalAlg.pullback f g hg
local notation "p₁" => pullbackFst f g hg
local notation "p₂" => pullbackSnd f g hg

/-- Compatible matrices reducing to the identity glue uniquely to a matrix reducing to the
identity. -/
theorem existsUnique_strictKernelMap_pullback {a₁ : A₁.strictKernel n}
    {a₂ : A₂.strictKernel n} (h : strictKernelMap n f a₁ = strictKernelMap n g a₂) :
    ∃! a : (P).strictKernel n, strictKernelMap n p₁ a = a₁ ∧ strictKernelMap n p₂ a = a₂ := by
  have hab : GeneralLinearGroup.map (f.hom.left.hom : A₁.obj.left →+* B.obj.left) a₁.val =
      GeneralLinearGroup.map (g.hom.left.hom : A₂.obj.left →+* B.obj.left) a₂.val := by
    simpa only [coe_strictKernelMap_apply] using congrArg Subtype.val h
  let e := RingHom.pullbackGLEquiv f.hom.left.hom.toRingHom g.hom.left.hom.toRingHom n
  let pair := Subtype.mk (a₁.val, a₂.val)
    ((RingHom.mem_pullbackGLEquiv_eqLocus f.hom.left.hom.toRingHom g.hom.left.hom.toRingHom
      (a₁.val, a₂.val)).mpr hab)
  let b : GL n (P).obj.left := e.symm pair
  have hb₁ : GeneralLinearGroup.map ((p₁).hom.left.hom : (P).obj.left →+* A₁.obj.left) b =
      a₁.val := map_pullbackFst_pullbackGLEquiv_symm f g hg pair
  have hb₂ : GeneralLinearGroup.map ((p₂).hom.left.hom : (P).obj.left →+* A₂.obj.left) b =
      a₂.val := map_pullbackSnd_pullbackGLEquiv_symm f g hg pair
  have hb : b ∈ (P).strictKernel n :=
    (map_mem_strictKernel_iff p₁).mp (hb₁.symm ▸ a₁.property)
  refine ⟨⟨b, hb⟩, ⟨Subtype.ext ((coe_strictKernelMap_apply p₁ _).trans hb₁),
    Subtype.ext ((coe_strictKernelMap_apply p₂ _).trans hb₂)⟩, ?_⟩
  intro a ha
  apply Subtype.ext
  apply pullbackGL_ext f g hg
  · exact (coe_strictKernelMap_apply p₁ a).symm.trans
      ((congrArg Subtype.val ha.1).trans hb₁.symm)
  · exact (coe_strictKernelMap_apply p₂ a).symm.trans
      ((congrArg Subtype.val ha.2).trans hb₂.symm)

end Pullback

end TauCeti.Deformation.ArtinLocalAlg
