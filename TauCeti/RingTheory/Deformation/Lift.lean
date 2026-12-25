/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Subfunctor.Image
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.GroupTheory.Solvable
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.Topology.LocallyConstant.Basic
public import TauCeti.RingTheory.Deformation.ArtinLocalAlg

import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.Pullback

/-!
# Lifts of a residual representation and their strict classes

Let `G` be a topological monoid (in practice a profinite group, such as a Galois group), `k` a
field and `ρbar : G →* GL n k` a residual representation. For an object `A` of the Artinian
coefficient category `C_Λ`, a *lift* of `ρbar` to `A` is a homomorphism `ρ : G →* GL n A` which
is continuous for the discrete topology on `A` and whose reduction along the augmentation
`A → k` is `ρbar`. Lifts are framed: they are matrices in a basis reducing to the standard basis
of `kⁿ`. Pushing a lift forward along a morphism `A ⟶ B` of `C_Λ` makes lifts a functor
`C_Λ ⥤ Type`, the *framed lifting functor* of Mazur's deformation theory.

The *strict kernel* `Γ̂ₙ(A)`, the kernel of the reduction `GL n A →* GL n k`, acts on lifts by
conjugation, and pushforward is equivariant. The orbits are the *strict classes* of lifts, which
form the unframed deformation functor `Def_ρbar : C_Λ ⥤ Type`. Strict classes are finer than
`GL n A`-conjugacy classes: two lifts that are conjugate only by a matrix not reducing to the
identity are in general different deformations.

Since an object of `C_Λ` carries no topology, continuity for the discrete topology is expressed as
`IsLocallyConstant`. A residual representation admitting a lift is itself locally constant, and
over the residue field `k` its only lift is itself; so both functors take a single value on `k`
exactly when `ρbar` is continuous for the discrete topology on `k`.

## Main definitions

* `TauCeti.Deformation.ArtinLocalAlg.strictKernel n A`: the kernel `Γ̂ₙ(A)` of the reduction
  `GL n A →* GL n k`.
* `TauCeti.Deformation.ArtinLocalAlg.strictKernelMap n f`: the homomorphism of strict kernels
  induced by a morphism `f` of `C_Λ`.
* `TauCeti.Deformation.Lift ρbar A`: the lifts of `ρbar` to `A`.
* `TauCeti.Deformation.Lift.map f`: the pushforward of lifts along a morphism `f` of `C_Λ`.
* `TauCeti.Deformation.liftFunctor Λ ρbar`: the framed lifting functor `C_Λ ⥤ Type`.
* `TauCeti.Deformation.StrictClass ρbar A`: strict classes of lifts, the orbits of the
  conjugation action of `Γ̂ₙ(A)`.
* `TauCeti.Deformation.strictClassFunctor Λ ρbar`: the deformation functor `Def_ρbar : C_Λ ⥤ Type`
  of strict classes, with the natural quotient map `TauCeti.Deformation.toStrictClass Λ ρbar`.

## Main results

* `TauCeti.Deformation.ArtinLocalAlg.isOfFinOrder_map_augmentation_iff`: in positive
  characteristic, a matrix over `A` has finite order exactly when its reduction does.
* `TauCeti.Deformation.Lift.isLocallyConstant_residual`: a residual representation with a lift is
  locally constant.
* `TauCeti.Deformation.Lift.nonempty_residue_iff`: `ρbar` lifts to `k` exactly when it is locally
  constant, and the lift is then unique.
* `TauCeti.Deformation.Lift.not_isSolvable_residue_range`: nonsolvability of the specified
  residual image implies nonsolvability of the image under canonical residue reduction.
* `TauCeti.Deformation.Lift.map_smul`: pushforward of lifts is equivariant for the conjugation
  actions of the strict kernels.
* `TauCeti.Deformation.StrictClass.mk_eq_mk_iff`: two lifts have the same strict class exactly
  when they are conjugate by an element of the strict kernel.
* `TauCeti.Deformation.StrictClass.mk_mem_image_toStrictClass_obj_iff`: for a subfunctor of the
  framed lifting functor stable under strict conjugation, a strict class lies in its image exactly
  when a representative lies in it.

## References

* B. Mazur, *Deforming Galois representations*, in *Galois groups over `ℚ`*, MSRI Publ. 16
  (1989), 385–437, §§1.1–1.2.
* T. Gee, *Modularity lifting theorems*, Essent. Number Theory 1 (2022), §3.1.
* M. Kisin, *Moduli of finite flat group schemes and modularity*, Ann. of Math. 170 (2009),
  §1.1 (lecture notes version: *Lectures on deformations of Galois representations*, Lecture 1).
-/

public section

open CategoryTheory Matrix

universe u v w x

namespace TauCeti.Deformation

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]

namespace ArtinLocalAlg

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

/-- If `k` has positive characteristic, an invertible matrix over an object `A` of `C_Λ` has finite
order exactly when its reduction to `k` does. -/
theorem isOfFinOrder_map_augmentation_iff {A : ArtinLocalAlg Λ k} {m : ℕ} (hm₀ : m ≠ 0)
    (hm : (m : k) = 0) {a : GL n A.obj.left} :
    IsOfFinOrder (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a) ↔
      IsOfFinOrder a := by
  refine ⟨fun h ↦ ?_, fun h ↦ MonoidHom.isOfFinOrder _ h⟩
  obtain ⟨r, hr, ha⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hI : IsNilpotent (IsLocalRing.maximalIdeal A.obj.left) :=
    (isArtinianRing_iff_isNilpotent_maximalIdeal _).mp inferInstance
  -- The matrix `a ^ r` reduces to one, so `a ^ r - 1` has entries in the maximal ideal.
  have hX : IsNilpotent (((a ^ r : GL n A.obj.left) : Matrix n n A.obj.left) - 1) := by
    refine isNilpotent_of_forall_apply_mem hI fun i j ↦ ?_
    rw [← map_pow, ← mem_strictKernel_iff, mem_strictKernel_iff_apply] at ha
    rw [← augmentation_eq_zero_iff, Matrix.sub_apply, map_sub, ha, Matrix.one_apply,
      Matrix.one_apply]
    split_ifs <;> simp
  have hmA : IsNilpotent (m : A.obj.left) :=
    Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
      (by rw [← augmentation_eq_zero_iff, map_natCast, hm])
  obtain ⟨s, hs⟩ := hmA.map (Matrix.scalar n)
  obtain ⟨e, he⟩ := exists_one_add_pow_eq_one_of_natCast_eq_zero (p := m ^ s)
    (by simpa using hs) hX
  have hfin := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by positivity, he⟩
  rw [add_sub_cancel, Units.isOfFinOrder_val] at hfin
  exact hfin.of_pow hr.ne'

/-- A morphism of `C_Λ` maps the strict kernel of its source into that of its target. -/
theorem map_mem_strictKernel {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) {a : GL n A.obj.left}
    (ha : a ∈ A.strictKernel n) :
    GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a ∈ B.strictKernel n := by
  rw [mem_strictKernel_iff, map_augmentation_map, ← mem_strictKernel_iff]
  exact ha

variable (n) in
/-- The homomorphism `Γ̂ₙ(A) →* Γ̂ₙ(B)` of strict kernels induced by a morphism `f : A ⟶ B` of
`C_Λ`, applying `f` to the matrix entries. -/
def strictKernelMap {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) : A.strictKernel n →* B.strictKernel n :=
  ((GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp
    (A.strictKernel n).subtype).codRestrict _ fun a ↦ map_mem_strictKernel f a.property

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

section Pullback

variable {A A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- Compatible strict changes of basis glue over a fibre product whose second leg is surjective. -/
theorem exists_strictKernelMap_pullback_eq {a : A₁.strictKernel n} {b : A₂.strictKernel n}
    (hab : strictKernelMap n f a = strictKernelMap n g b) :
    ∃ c : (pullback f g hg).strictKernel n, strictKernelMap n (pullbackFst f g hg) c = a ∧
      strictKernelMap n (pullbackSnd f g hg) c = b := by
  have h := congrArg Subtype.val hab
  rw [coe_strictKernelMap_apply, coe_strictKernelMap_apply] at h
  -- The carrier of `pullback f g hg` is the algebra pullback by definition.
  obtain ⟨(c : GL n (pullback f g hg).obj.left), hc₁, hc₂⟩ :=
    AlgHom.exists_generalLinearGroup_map_pullback_eq f.hom.left.hom g.hom.left.hom h
  have h₁ : (pullbackFst f g hg).hom.left.hom = f.hom.left.hom.pullbackFst g.hom.left.hom :=
    AlgHom.ext fun x ↦ (pullbackFst_hom_left_hom_apply f g hg x).trans
      (AlgHom.pullbackFst_apply _ _ x).symm
  have h₂ : (pullbackSnd f g hg).hom.left.hom = f.hom.left.hom.pullbackSnd g.hom.left.hom :=
    AlgHom.ext fun x ↦ (pullbackSnd_hom_left_hom_apply f g hg x).trans
      (AlgHom.pullbackSnd_apply _ _ x).symm
  rw [← h₁] at hc₁
  rw [← h₂] at hc₂
  have hc : c ∈ (pullback f g hg).strictKernel n := by
    rw [mem_strictKernel_iff, ← map_augmentation_map (pullbackFst f g hg)]
    exact (congrArg (GeneralLinearGroup.map A₁.augmentation.toRingHom) hc₁).trans
      (mem_strictKernel_iff.mp a.property)
  exact ⟨⟨c, hc⟩, Subtype.ext ((coe_strictKernelMap_apply _ _).trans hc₁),
    Subtype.ext ((coe_strictKernelMap_apply _ _).trans hc₂)⟩

end Pullback

/-- Over the residue field the strict kernel is trivial: reduction to `k` is the identity. -/
@[simp]
theorem strictKernel_residue : (residue Λ k).strictKernel n = ⊥ :=
  eq_bot_iff.mpr fun a ha ↦ by
    rw [Subgroup.mem_bot, ← map_augmentation_residue a]
    exact mem_strictKernel_iff.mp ha

instance : Subsingleton ((residue Λ k).strictKernel n) := by
  rw [strictKernel_residue]
  infer_instance

end ArtinLocalAlg

open ArtinLocalAlg

variable {G : Type w} [Monoid G] [TopologicalSpace G]

/-- A *lift* of the residual representation `ρbar : G →* GL n k` to an object `A` of `C_Λ`: a
homomorphism `G →* GL n A`, continuous for the discrete topology on `A`, whose reduction along
the augmentation `A → k` is `ρbar`. -/
structure Lift (ρbar : G →* GL n k) (A : ArtinLocalAlg Λ k) where
  /-- The underlying homomorphism `G →* GL n A`. -/
  toMonoidHom : G →* GL n A.obj.left
  /-- The lift is continuous for the discrete topology on `A`. -/
  isLocallyConstant' : IsLocallyConstant toMonoidHom
  /-- The lift reduces to `ρbar`. -/
  map_augmentation_comp' :
    (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k)).comp toMonoidHom = ρbar

namespace Lift

variable {ρbar : G →* GL n k} {A B C : ArtinLocalAlg Λ k}

instance : FunLike (Lift ρbar A) G (GL n A.obj.left) where
  coe ρ := ρ.toMonoidHom
  coe_injective ρ ρ' h := by
    cases ρ
    cases ρ'
    congr
    exact DFunLike.coe_injective h

instance : MonoidHomClass (Lift ρbar A) G (GL n A.obj.left) where
  map_mul ρ := ρ.toMonoidHom.map_mul
  map_one ρ := ρ.toMonoidHom.map_one

/-- Lifts are determined by their values. -/
@[ext]
theorem ext {ρ ρ' : Lift ρbar A} (h : ∀ g, ρ g = ρ' g) : ρ = ρ' :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_toMonoidHom (ρ : Lift ρbar A) : ⇑ρ.toMonoidHom = ρ :=
  (rfl)

@[simp]
theorem coe_mk (ρ : G →* GL n A.obj.left) (h₁ h₂) : ⇑(⟨ρ, h₁, h₂⟩ : Lift ρbar A) = ρ :=
  (rfl)

/-- A lift is continuous for the discrete topology on `A`. -/
theorem isLocallyConstant (ρ : Lift ρbar A) : IsLocallyConstant ρ :=
  ρ.isLocallyConstant'

/-- A lift reduces to the residual representation. -/
@[simp]
theorem map_augmentation_apply (ρ : Lift ρbar A) (g : G) :
    GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) (ρ g) = ρbar g :=
  DFunLike.congr_fun ρ.map_augmentation_comp' g

/-- The entries of a lift reduce to those of the residual representation. -/
@[simp]
theorem augmentation_apply_apply (ρ : Lift ρbar A) (g : G) (i j : n) :
    A.augmentation (ρ g i j) = ρbar g i j := by
  rw [← ρ.map_augmentation_apply g, GeneralLinearGroup.map_apply, RingHom.coe_coe]

/-- A residual representation admitting a lift is continuous for the discrete topology on `k`. -/
theorem isLocallyConstant_residual (ρ : Lift ρbar A) : IsLocallyConstant ρbar := by
  have h : ⇑ρbar = GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) ∘ ρ :=
    funext fun g ↦ (ρ.map_augmentation_apply g).symm
  rw [h]
  exact ρ.isLocallyConstant.comp _

section Map

/-- The pushforward `g ↦ GL n f (ρ g)` of a lift `ρ` along a morphism `f : A ⟶ B` of `C_Λ`. -/
def map (f : A ⟶ B) (ρ : Lift ρbar A) : Lift ρbar B where
  toMonoidHom :=
    (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp ρ.toMonoidHom
  isLocallyConstant' :=
    ρ.isLocallyConstant.comp (GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left))
  map_augmentation_comp' := MonoidHom.ext fun g ↦ by simp

@[simp]
theorem map_apply (f : A ⟶ B) (ρ : Lift ρbar A) (g : G) :
    map f ρ g = GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) (ρ g) :=
  (rfl)

/-- Pushing a lift forward along `f` applies `f` to the entries of `(ρ g - 1) ^ m`. -/
theorem coe_map_apply_sub_one_pow (f : A ⟶ B) (ρ : Lift ρbar A) (g : G) (m : ℕ) :
    ((map f ρ g : Matrix n n B.obj.left) - 1) ^ m =
      (((ρ g : Matrix n n A.obj.left) - 1) ^ m).map f.hom.left.hom := by
  rw [map_apply, GeneralLinearGroup.val_map_apply, RingHom.coe_coe, ← AlgHom.mapMatrix_apply,
    ← AlgHom.mapMatrix_apply, map_pow, map_sub, map_one]

/-- Pushforward along the identity is the identity. -/
@[simp]
theorem map_id (ρ : Lift ρbar A) : map (𝟙 A) ρ = ρ :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by simp

/-- Pushforward along a composite is the composite of the pushforwards. -/
theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (ρ : Lift ρbar A) :
    map (f ≫ f') ρ = map f' (map f ρ) :=
  ext fun g ↦ GeneralLinearGroup.ext fun i j ↦ by simp

/-- Lifts over a fibre product with surjective second leg are determined by their projections. -/
theorem pullback_ext {A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
    (hg : Function.Surjective g.hom.left.hom) {ρ ρ' : Lift ρbar (pullback f g hg)}
    (h₁ : ρ.map (pullbackFst f g hg) = ρ'.map (pullbackFst f g hg))
    (h₂ : ρ.map (pullbackSnd f g hg) = ρ'.map (pullbackSnd f g hg)) : ρ = ρ' := by
  refine Lift.ext fun σ ↦ GeneralLinearGroup.ext fun i j ↦
    ArtinLocalAlg.pullback_ext f g hg ?_ ?_
  · simpa using GeneralLinearGroup.ext_iff _ _ |>.mp (DFunLike.congr_fun h₁ σ) i j
  · simpa using GeneralLinearGroup.ext_iff _ _ |>.mp (DFunLike.congr_fun h₂ σ) i j

end Map

section Residue

/-- Over the residue field there is at most one lift: it is the residual representation. -/
instance : Subsingleton (Lift ρbar (residue Λ k)) where
  allEq ρ ρ' := ext fun g ↦ by
    rw [← map_augmentation_residue (ρ g), ← map_augmentation_residue (ρ' g),
      map_augmentation_apply, map_augmentation_apply]

/-- The residual representation lifts to `k` exactly when it is continuous for the discrete
topology on `k`; the lift is then unique. -/
theorem nonempty_residue_iff : Nonempty (Lift ρbar (residue Λ k)) ↔ IsLocallyConstant ρbar :=
  ⟨fun ⟨ρ⟩ ↦ ρ.isLocallyConstant_residual,
   fun h ↦ ⟨⟨ρbar, h, MonoidHom.ext fun g ↦ map_augmentation_residue (ρbar g)⟩⟩⟩

/-- If the image of the specified residual representation is nonsolvable, then so is the image
of the lift reduced along the canonical residue map. -/
theorem not_isSolvable_residue_range {Γ : Type*} [Group Γ] [TopologicalSpace Γ]
    {rbar : Γ →* GL n k} (ρ : Lift rbar A)
    (hr : ¬ Group.IsSolvable rbar.range) :
    ¬ Group.IsSolvable
      ((GeneralLinearGroup.map (IsLocalRing.residue A.obj.left)).comp ρ.toMonoidHom).range := by
  intro h
  let : IsLocalHom A.augmentation.toRingHom :=
    IsLocalHom.of_surjective _ A.augmentation_surjective
  let f := IsLocalRing.ResidueField.lift A.augmentation.toRingHom
  let r := (GeneralLinearGroup.map (IsLocalRing.residue A.obj.left)).comp ρ.toMonoidHom
  have hf : f.comp (IsLocalRing.residue A.obj.left) = A.augmentation.toRingHom :=
    IsLocalRing.ResidueField.lift_comp_residue _
  have heq : (GeneralLinearGroup.map f).comp r = rbar := by
    dsimp only [r]
    rw [← MonoidHom.comp_assoc, ← GeneralLinearGroup.map_comp, hf]
    exact ρ.map_augmentation_comp'
  apply hr
  rw [← heq, MonoidHom.range_comp]
  exact Group.isSolvable_of_surjective (MonoidHom.subgroupMap_surjective _ r.range)

end Residue

section Conjugation

/-- The strict kernel `Γ̂ₙ(A)` acts on lifts to `A` by conjugation. -/
instance : SMul (A.strictKernel n) (Lift ρbar A) where
  smul a ρ :=
    { toMonoidHom := (MulAut.conj (a : GL n A.obj.left)).toMonoidHom.comp ρ.toMonoidHom
      isLocallyConstant' := ρ.isLocallyConstant.comp (MulAut.conj (a : GL n A.obj.left))
      map_augmentation_comp' := MonoidHom.ext fun g ↦ by simp [mem_strictKernel_iff.mp a.property] }

@[simp]
theorem smul_apply (a : A.strictKernel n) (ρ : Lift ρbar A) (g : G) :
    (a • ρ) g = a * ρ g * (a : GL n A.obj.left)⁻¹ :=
  (rfl)

instance : MulAction (A.strictKernel n) (Lift ρbar A) where
  one_smul ρ := ext fun g ↦ by simp
  mul_smul a b ρ := ext fun g ↦ by simp [mul_assoc]

/-- Pushforward along a morphism `f` of `C_Λ` intertwines conjugation by `a` with conjugation by
the image of `a`. -/
theorem map_smul (f : A ⟶ B) (a : A.strictKernel n) (ρ : Lift ρbar A) :
    map f (a • ρ) = strictKernelMap n f a • map f ρ :=
  ext fun g ↦ by simp

end Conjugation

end Lift

variable (ρbar : G →* GL n k)

variable (Λ) in
/-- The *framed lifting functor* `C_Λ ⥤ Type` of the residual representation `ρbar`, sending
`A` to the lifts of `ρbar` to `A` and a morphism to pushforward of lifts. -/
-- Exposed so that `(liftFunctor Λ ρbar).obj A` unfolds to `Lift ρbar A` in statements.
@[expose] def liftFunctor : ArtinLocalAlg Λ k ⥤ Type (max w v x) where
  obj A := Lift ρbar A
  map f := TypeCat.ofHom (Lift.map f)
  map_id A := by
    ext ρ : 3
    exact Lift.map_id ρ
  map_comp f f' := by
    ext ρ : 3
    exact Lift.map_comp f f' ρ

variable (Λ) in
@[simp]
theorem liftFunctor_obj (A : ArtinLocalAlg Λ k) : (liftFunctor Λ ρbar).obj A = Lift ρbar A :=
  (rfl)

variable (Λ) in
@[simp]
theorem liftFunctor_map_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) (ρ : Lift ρbar A) :
    (liftFunctor Λ ρbar).map f ρ = Lift.map f ρ :=
  (rfl)

/-- The *strict classes* of lifts of `ρbar` to `A`: lifts up to conjugation by the strict kernel
`Γ̂ₙ(A)`. These are the values of the deformation functor of `ρbar`. -/
-- Exposed as a quotient type: code generation needs its representation in other modules.
@[expose] def StrictClass (A : ArtinLocalAlg Λ k) : Type (max w v x) :=
  MulAction.orbitRel.Quotient (A.strictKernel n) (Lift ρbar A)

namespace StrictClass

variable {ρbar} {A B C : ArtinLocalAlg Λ k}

/-- The strict class of a lift. -/
def mk (ρ : Lift ρbar A) : StrictClass ρbar A :=
  Quotient.mk'' ρ

/-- The strict class of a lift agrees with its orbit under the strict kernel. -/
theorem mk_eq_quotient_mk (ρ : Lift ρbar A) : mk ρ = Quotient.mk'' ρ := (rfl)

/-- Every strict class is the class of a lift. -/
theorem mk_surjective : Function.Surjective (mk : Lift ρbar A → StrictClass ρbar A) :=
  Quotient.mk''_surjective

/-- Two lifts have the same strict class exactly when they are conjugate by an element of the
strict kernel. -/
theorem mk_eq_mk_iff {ρ ρ' : Lift ρbar A} :
    mk ρ = mk ρ' ↔ ∃ a : A.strictKernel n, a • ρ = ρ' := by
  refine Quotient.eq''.trans ?_
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_symm, MulAction.mem_orbit_iff]

/-- A function on lifts that is invariant under conjugation by the strict kernel descends to strict
classes. -/
def lift {β : Sort*} (f : Lift ρbar A → β) (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ) :
    StrictClass ρbar A → β :=
  Quotient.lift f fun ρ ρ' h ↦ by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact hf a ρ'

@[simp]
theorem lift_mk {β : Sort*} (f : Lift ρbar A → β) (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ)
    (ρ : Lift ρbar A) : lift f hf (mk ρ) = f ρ :=
  (rfl)

/-- The descent of an invariant function to strict classes is unique. -/
theorem lift_unique {β : Sort*} (f : Lift ρbar A → β)
    (hf : ∀ (a : A.strictKernel n) ρ, f (a • ρ) = f ρ) (g : StrictClass ρbar A → β)
    (hg : ∀ ρ, g (mk ρ) = f ρ) : g = lift f hf :=
  funext fun c ↦ by
    obtain ⟨ρ, rfl⟩ := mk_surjective c
    exact hg ρ

/-- The pushforward of strict classes along a morphism `f : A ⟶ B` of `C_Λ`. -/
def map (f : A ⟶ B) : StrictClass ρbar A → StrictClass ρbar B :=
  Quotient.map' (Lift.map f) fun ρ ρ' h ↦ by
    obtain ⟨a, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp h)
    exact MulAction.orbitRel_apply.mpr
      (MulAction.mem_orbit_iff.mpr ⟨_, (Lift.map_smul f a ρ').symm⟩)

@[simp]
theorem map_mk (f : A ⟶ B) (ρ : Lift ρbar A) : map f (mk ρ) = mk (Lift.map f ρ) :=
  (rfl)

/-- Pushforward of strict classes along the identity is the identity. -/
@[simp]
theorem map_id (c : StrictClass ρbar A) : map (𝟙 A) c = c := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp

/-- Pushforward of strict classes along a composite is the composite of the pushforwards. -/
theorem map_comp (f : A ⟶ B) (f' : B ⟶ C) (c : StrictClass ρbar A) :
    map (f ≫ f') c = map f' (map f c) := by
  obtain ⟨ρ, rfl⟩ := mk_surjective c
  simp [Lift.map_comp]

/-- Over the residue field there is at most one strict class. -/
instance : Subsingleton (StrictClass ρbar (residue Λ k)) :=
  Quotient.instSubsingletonQuotient _

end StrictClass

variable (Λ) in
/-- The *deformation functor* `Def_ρbar : C_Λ ⥤ Type` of the residual representation `ρbar`,
sending `A` to the strict classes of lifts of `ρbar` to `A`. -/
-- Exposed so that `(strictClassFunctor Λ ρbar).obj A` unfolds to `StrictClass ρbar A` in
-- statements.
@[expose] def strictClassFunctor : ArtinLocalAlg Λ k ⥤ Type (max w v x) where
  obj A := StrictClass ρbar A
  map f := TypeCat.ofHom (StrictClass.map f)
  map_id A := by
    ext c : 3
    exact StrictClass.map_id c
  map_comp f f' := by
    ext c : 3
    exact StrictClass.map_comp f f' c

variable (Λ) in
@[simp]
theorem strictClassFunctor_obj (A : ArtinLocalAlg Λ k) :
    (strictClassFunctor Λ ρbar).obj A = StrictClass ρbar A :=
  (rfl)

variable (Λ) in
@[simp]
theorem strictClassFunctor_map_apply {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (c : StrictClass ρbar A) : (strictClassFunctor Λ ρbar).map f c = StrictClass.map f c :=
  (rfl)

variable (Λ) in
/-- The natural map from lifts to their strict classes. -/
def toStrictClass : liftFunctor Λ ρbar ⟶ strictClassFunctor Λ ρbar where
  app A := TypeCat.ofHom StrictClass.mk

variable (Λ) in
@[simp]
theorem toStrictClass_app_apply (A : ArtinLocalAlg Λ k) (ρ : Lift ρbar A) :
    (toStrictClass Λ ρbar).app A ρ = StrictClass.mk ρ :=
  (rfl)

variable {ρbar} in
/-- For a subfunctor `F` of the framed lifting functor whose values are stable under conjugation
by the strict kernel, a strict class lies in the image of `F` exactly when a representative lies in
`F`; every representative then does. -/
theorem StrictClass.mk_mem_image_toStrictClass_obj_iff {A : ArtinLocalAlg Λ k}
    {F : Subfunctor (liftFunctor Λ ρbar)}
    (hF : ∀ (a : A.strictKernel n) (ρ : Lift ρbar A), ρ ∈ F.obj A → a • ρ ∈ F.obj A)
    {ρ : Lift ρbar A} :
    StrictClass.mk ρ ∈ (F.image (toStrictClass Λ ρbar)).obj A ↔ ρ ∈ F.obj A := by
  refine ⟨?_, fun hρ ↦ ⟨ρ, hρ, toStrictClass_app_apply Λ ρbar A ρ⟩⟩
  rintro ⟨ρ', hρ', h⟩
  obtain ⟨a, rfl⟩ :=
    StrictClass.mk_eq_mk_iff.mp ((toStrictClass_app_apply Λ ρbar A ρ').symm.trans h)
  exact hF a ρ' hρ'

end TauCeti.Deformation
