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
import TauCeti.Algebra.Algebra.NatCast
import TauCeti.Algebra.Group.Subgroup.Ker
import TauCeti.Algebra.Ring.SubOnePow
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Lift
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Pullback
import TauCeti.LinearAlgebra.Matrix.IdealEntries
import TauCeti.RingTheory.Nilpotent.UnipotentRoot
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
* `TauCeti.Deformation.Lift.epsCoeffMatrix`: the `ε`-coefficient `Y` of a lift `ρ = ρbar + εY` to
  the dual numbers `k[ε]`.
* `TauCeti.Deformation.Lift.glue`: the lift to a fibre product `A₁ ×_A A₂` glued from lifts to
  `A₁` and `A₂` with the same pushforward to `A`.
* `TauCeti.Deformation.liftFunctor Λ ρbar`: the framed lifting functor `C_Λ ⥤ Type`.
* `TauCeti.Deformation.StrictClass ρbar A`: strict classes of lifts, the orbits of the
  conjugation action of `Γ̂ₙ(A)`.
* `TauCeti.Deformation.strictClassFunctor Λ ρbar`: the deformation functor `Def_ρbar : C_Λ ⥤ Type`
  of strict classes, with the natural quotient map `TauCeti.Deformation.toStrictClass Λ ρbar`.

## Main results

* `TauCeti.Deformation.ArtinLocalAlg.isNilpotent_coe_sub_one_of_mem_strictKernel`: the elements of
  the strict kernel are unipotent, and
  `TauCeti.Deformation.ArtinLocalAlg.eq_one_of_pow_eq_one_of_mem_strictKernel`: none but the
  identity has order dividing an integer nonzero in `k`.
* `TauCeti.Deformation.ArtinLocalAlg.isOfFinOrder_map_augmentation_iff`: in positive
  characteristic, a matrix over `A` has finite order exactly when its reduction does.
* `TauCeti.Deformation.Lift.isLocallyConstant_residual`: a residual representation with a lift is
  locally constant.
* `TauCeti.Deformation.Lift.nonempty_residue_iff`: `ρbar` lifts to `k` exactly when it is locally
  constant, and the lift is then unique.
* `TauCeti.Deformation.Lift.not_isSolvable_residue_range`: nonsolvability of the specified
  residual image implies nonsolvability of the image under canonical residue reduction.
* `TauCeti.Deformation.Lift.epsCoeffMatrix_mul`: the coefficient of a lift satisfies
  `Y(gh) = ρbar(g) Y(h) + Y(g) ρbar(h)`, and
  `TauCeti.Deformation.Lift.epsCoeffMatrix_injective`: a lift to `k[ε]` is determined by it.
* `TauCeti.Deformation.Lift.map_smul`: pushforward of lifts is equivariant for the conjugation
  actions of the strict kernels.
* `TauCeti.Deformation.ArtinLocalAlg.strictKernelMap_surjective`: strict kernels map onto each
  other along surjective morphisms.
* `TauCeti.Deformation.Lift.pullback_ext` and `TauCeti.Deformation.Lift.eq_glue_iff`: a lift to a
  fibre product is determined by its two projections, and every compatible pair of projections
  arises, from `TauCeti.Deformation.Lift.glue`.
* `TauCeti.Deformation.StrictClass.nonempty_residue_iff`: `ρbar` has a strict class of lifts to `k`
  exactly when it is locally constant.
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

/-- The strict kernel consists of unipotent matrices: `a - 1` has entries in the nilpotent maximal
ideal of `A`. -/
theorem isNilpotent_coe_sub_one_of_mem_strictKernel {A : ArtinLocalAlg Λ k} {a : GL n A.obj.left}
    (ha : a ∈ A.strictKernel n) : IsNilpotent ((a : Matrix n n A.obj.left) - 1) := by
  refine isNilpotent_of_forall_apply_mem
    ((isArtinianRing_iff_isNilpotent_maximalIdeal A.obj.left).mp inferInstance) fun i j ↦ ?_
  rw [mem_strictKernel_iff_apply] at ha
  rw [← augmentation_eq_zero_iff, Matrix.sub_apply, map_sub, ha, Matrix.one_apply,
    Matrix.one_apply]
  split_ifs <;> simp

/-- **The strict kernel has no torsion of order invertible in `k`**: if `r` is nonzero in `k`, a
matrix over an object `A` of `C_Λ` reducing to the identity with `a ^ r = 1` is the identity. -/
theorem eq_one_of_pow_eq_one_of_mem_strictKernel {A : ArtinLocalAlg Λ k} {r : ℕ}
    (hr : (r : k) ≠ 0) {a : GL n A.obj.left} (ha : a ∈ A.strictKernel n) (h : a ^ r = 1) :
    a = 1 := by
  have hrA : IsUnit (r : A.obj.left) := by
    rwa [isUnit_iff_augmentation_ne_zero, map_natCast]
  -- Both `a` and `1` are unipotent `r`-th roots of `1`, and such a root is unique.
  refine Units.ext ((hrA.natCast_of_algebra.existsUnique_isNilpotent_sub_one_and_pow_eq
    (u := (1 : Matrix n n A.obj.left)) (by simp)).unique
      ⟨isNilpotent_coe_sub_one_of_mem_strictKernel ha, ?_⟩ (by simp))
  rw [← Units.val_pow_eq_pow_val, h, Units.val_one]

/-- If `k` has positive characteristic, an invertible matrix over an object `A` of `C_Λ` has finite
order exactly when its reduction to `k` does. -/
theorem isOfFinOrder_map_augmentation_iff {A : ArtinLocalAlg Λ k} {m : ℕ} (hm₀ : m ≠ 0)
    (hm : (m : k) = 0) {a : GL n A.obj.left} :
    IsOfFinOrder (GeneralLinearGroup.map (A.augmentation : A.obj.left →+* k) a) ↔
      IsOfFinOrder a := by
  refine ⟨fun h ↦ ?_, fun h ↦ MonoidHom.isOfFinOrder _ h⟩
  obtain ⟨r, hr, ha⟩ := isOfFinOrder_iff_pow_eq_one.mp h
  have hX := isNilpotent_coe_sub_one_of_mem_strictKernel (a := a ^ r)
    (by rwa [mem_strictKernel_iff, map_pow])
  have hmA : IsNilpotent (m : A.obj.left) :=
    Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.mpr
      (by rw [← augmentation_eq_zero_iff, map_natCast, hm])
  obtain ⟨s, hs⟩ := hmA.map (Matrix.scalar n)
  obtain ⟨e, he⟩ := exists_one_add_pow_eq_one_of_natCast_eq_zero (p := m ^ s)
    (by simpa using hs) hX
  have hfin := isOfFinOrder_iff_pow_eq_one.mpr ⟨_, by positivity, he⟩
  rw [add_sub_cancel, Units.isOfFinOrder_val] at hfin
  exact hfin.of_pow hr.ne'

/-- A matrix over the source of a morphism `f` of `C_Λ` lies in the strict kernel exactly when
its image along `f` does: both conditions say that it reduces to the identity over `k`. -/
theorem map_mem_strictKernel_iff {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) {a : GL n A.obj.left} :
    GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a ∈ B.strictKernel n ↔
      a ∈ A.strictKernel n := by
  rw [mem_strictKernel_iff, map_augmentation_map, ← mem_strictKernel_iff]

variable (n) in
/-- The homomorphism `Γ̂ₙ(A) →* Γ̂ₙ(B)` of strict kernels induced by a morphism `f : A ⟶ B` of
`C_Λ`, applying `f` to the matrix entries. -/
def strictKernelMap {A B : ArtinLocalAlg Λ k} (f : A ⟶ B) : A.strictKernel n →* B.strictKernel n :=
  ((GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left)).comp
    (A.strictKernel n).subtype).codRestrict _ fun a ↦ (map_mem_strictKernel_iff f).mpr a.property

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

/-- Along a surjective morphism of `C_Λ`, every strict change of basis lifts: the strict kernels
map onto each other. -/
theorem strictKernelMap_surjective {A B : ArtinLocalAlg Λ k} (f : A ⟶ B)
    (hf : Function.Surjective f.hom.left.hom) : Function.Surjective (strictKernelMap n f) := by
  intro b
  have : IsLocalHom f.hom.left.hom.toRingHom := .of_surjective _ hf
  obtain ⟨a, ha⟩ := GeneralLinearGroup.map_surjective _ hf (b : GL n B.obj.left)
  -- `AlgHom.toRingHom` and the coercion to a ring homomorphism agree by definition.
  replace ha : GeneralLinearGroup.map (f.hom.left.hom : A.obj.left →+* B.obj.left) a = b := ha
  exact ⟨⟨a, (map_mem_strictKernel_iff f).mp (ha ▸ b.property)⟩,
    Subtype.ext ((coe_strictKernelMap_apply _ _).trans ha)⟩

section Pullback

variable {A A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

/-- An invertible matrix over a fibre product is determined by its two projections. -/
theorem generalLinearGroup_pullback_ext {a b : GL n (pullback f g hg).obj.left}
    (h₁ : GeneralLinearGroup.map ((pullbackFst f g hg).hom.left.hom : _ →+* A₁.obj.left) a =
      GeneralLinearGroup.map ((pullbackFst f g hg).hom.left.hom : _ →+* A₁.obj.left) b)
    (h₂ : GeneralLinearGroup.map ((pullbackSnd f g hg).hom.left.hom : _ →+* A₂.obj.left) a =
      GeneralLinearGroup.map ((pullbackSnd f g hg).hom.left.hom : _ →+* A₂.obj.left) b) :
    a = b :=
  GeneralLinearGroup.ext fun i j ↦ pullback_ext f g hg
    (by simpa using GeneralLinearGroup.ext_iff _ _ |>.mp h₁ i j)
    (by simpa using GeneralLinearGroup.ext_iff _ _ |>.mp h₂ i j)

/-- Invertible matrices over `A₁` and `A₂` with the same image over `A` glue to an invertible
matrix over the fibre product `A₁ ×_A A₂`. -/
theorem exists_generalLinearGroup_map_pullback_eq {a : GL n A₁.obj.left} {b : GL n A₂.obj.left}
    (hab : GeneralLinearGroup.map (f.hom.left.hom : A₁.obj.left →+* A.obj.left) a =
      GeneralLinearGroup.map (g.hom.left.hom : A₂.obj.left →+* A.obj.left) b) :
    ∃ c : GL n (pullback f g hg).obj.left,
      GeneralLinearGroup.map ((pullbackFst f g hg).hom.left.hom : _ →+* A₁.obj.left) c = a ∧
        GeneralLinearGroup.map ((pullbackSnd f g hg).hom.left.hom : _ →+* A₂.obj.left) c = b := by
  -- The carrier of `pullback f g hg` is the algebra pullback by definition.
  obtain ⟨(c : GL n (pullback f g hg).obj.left), hc₁, hc₂⟩ :=
    AlgHom.exists_generalLinearGroup_map_pullback_eq f.hom.left.hom g.hom.left.hom hab
  rw [← pullbackFst_hom_left_hom f g hg] at hc₁
  rw [← pullbackSnd_hom_left_hom f g hg] at hc₂
  exact ⟨c, hc₁, hc₂⟩

/-- Compatible strict changes of basis glue over a fibre product whose second leg is surjective. -/
theorem exists_strictKernelMap_pullback_eq {a : A₁.strictKernel n} {b : A₂.strictKernel n}
    (hab : strictKernelMap n f a = strictKernelMap n g b) :
    ∃ c : (pullback f g hg).strictKernel n, strictKernelMap n (pullbackFst f g hg) c = a ∧
      strictKernelMap n (pullbackSnd f g hg) c = b := by
  have h := congrArg Subtype.val hab
  rw [coe_strictKernelMap_apply, coe_strictKernelMap_apply] at h
  obtain ⟨c, hc₁, hc₂⟩ := exists_generalLinearGroup_map_pullback_eq f g hg h
  exact ⟨⟨c, (map_mem_strictKernel_iff (pullbackFst f g hg)).mp (hc₁ ▸ a.property)⟩,
    Subtype.ext ((coe_strictKernelMap_apply _ _).trans hc₁),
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

/-- The powers of `ρ g - 1` reduce to those of `ρbar g - 1`. -/
theorem map_augmentation_coe_sub_one_pow (ρ : Lift ρbar A) (g : G) (m : ℕ) :
    (((ρ g : Matrix n n A.obj.left) - 1) ^ m).map (A.augmentation : A.obj.left →+* k) =
      ((ρbar g : Matrix n n k) - 1) ^ m := by
  rw [← RingHom.mapMatrix_apply, map_pow, map_sub, map_one, RingHom.mapMatrix_apply,
    ← GeneralLinearGroup.val_map_apply, ρ.map_augmentation_apply]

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
    (h₂ : ρ.map (pullbackSnd f g hg) = ρ'.map (pullbackSnd f g hg)) : ρ = ρ' :=
  Lift.ext fun σ ↦ generalLinearGroup_pullback_ext f g hg (DFunLike.congr_fun h₁ σ)
    (DFunLike.congr_fun h₂ σ)

end Map

section EpsCoeff

/-! ### The `ε`-coefficient of a lift to the dual numbers -/

/-- The *`ε`-coefficient* `Y(g)` of a lift `ρ` of `ρbar` to the dual numbers `k[ε]`: the matrix
with `ρ(g) = ρbar(g) + ε Y(g)`. -/
def epsCoeffMatrix (ρ : Lift ρbar (dualNumbers Λ k)) (g : G) : Matrix n n k :=
  Matrix.of fun i j ↦ epsCoeff (ρ g i j)

/-- The entries of the `ε`-coefficient of a lift are the `ε`-coefficients of its entries. -/
@[simp]
theorem epsCoeffMatrix_apply (ρ : Lift ρbar (dualNumbers Λ k)) (g : G) (i j : n) :
    ρ.epsCoeffMatrix g i j = epsCoeff (ρ g i j) :=
  (rfl)

/-- A lift to the dual numbers is determined by its `ε`-coefficient: its constant term is
`ρbar`. -/
theorem epsCoeffMatrix_injective :
    Function.Injective (epsCoeffMatrix : Lift ρbar (dualNumbers Λ k) → G → Matrix n n k) := by
  intro ρ ρ' h
  refine Lift.ext fun g ↦ Units.ext <| Matrix.ext fun i j ↦ dualNumbers_ext ?_ (congrFun₃ h g i j)
  rw [augmentation_apply_apply, augmentation_apply_apply]

/-- **The coefficient of a lift is a twisted derivation.** If `ρ = ρbar + εY` is
multiplicative, then `Y(gh) = ρbar(g) Y(h) + Y(g) ρbar(h)`. -/
theorem epsCoeffMatrix_mul (ρ : Lift ρbar (dualNumbers Λ k)) (g h : G) :
    ρ.epsCoeffMatrix (g * h) =
      (ρbar g : Matrix n n k) * ρ.epsCoeffMatrix h + ρ.epsCoeffMatrix g * ρbar h := by
  ext i j
  simp only [epsCoeffMatrix_apply, map_mul, Units.val_mul, Matrix.mul_apply, Matrix.add_apply,
    ← Finset.sum_add_distrib, epsCoeff_sum, epsCoeff_mul, augmentation_apply_apply]

/-- On the kernel of `ρbar`, the coefficient of a lift is additive. -/
theorem epsCoeffMatrix_mul_of_eq_one (ρ : Lift ρbar (dualNumbers Λ k)) {g h : G}
    (hg : ρbar g = 1) (hh : ρbar h = 1) :
    ρ.epsCoeffMatrix (g * h) = ρ.epsCoeffMatrix g + ρ.epsCoeffMatrix h := by
  rw [epsCoeffMatrix_mul, hg, hh, Units.val_one, one_mul, mul_one, add_comm]

/-- The coefficient of a lift vanishes at the identity. -/
@[simp]
theorem epsCoeffMatrix_one (ρ : Lift ρbar (dualNumbers Λ k)) : ρ.epsCoeffMatrix 1 = 0 := by
  have h := ρ.epsCoeffMatrix_mul_of_eq_one (map_one ρbar) (map_one ρbar)
  rwa [mul_one, left_eq_add] at h

/-- The `ε`-coefficient of a lift is continuous for the discrete topology on `Mₙ(k)`. -/
theorem isLocallyConstant_epsCoeffMatrix (ρ : Lift ρbar (dualNumbers Λ k)) :
    IsLocallyConstant ρ.epsCoeffMatrix :=
  ρ.isLocallyConstant.comp fun a ↦ Matrix.of fun i j ↦ epsCoeff (a i j)

/-- Pushing a lift forward along the scaling `ε ↦ cε` scales its coefficient by `c`. -/
@[simp]
theorem epsCoeffMatrix_map_dualNumbersSMul (c : k) (ρ : Lift ρbar (dualNumbers Λ k)) :
    (ρ.map (dualNumbersSMul Λ k c)).epsCoeffMatrix = c • ρ.epsCoeffMatrix := by
  ext g i j
  simp

/-- Pushing a lift to `k[ε] ×_k k[ε]` forward along the addition map adds the coefficients of
its two projections. -/
@[simp]
theorem epsCoeffMatrix_map_dualNumbersAdd (ρ : Lift ρbar (dualNumbersPullback Λ k)) :
    (ρ.map (dualNumbersAdd Λ k)).epsCoeffMatrix =
      (ρ.map (pullbackFst _ _ _)).epsCoeffMatrix + (ρ.map (pullbackSnd _ _ _)).epsCoeffMatrix := by
  ext g i j
  simp

end EpsCoeff

section Glue

variable {A₁ A₂ : ArtinLocalAlg Λ k} (f : A₁ ⟶ A) (g : A₂ ⟶ A)
  (hg : Function.Surjective g.hom.left.hom)

variable {f g hg} in
/-- The homomorphism `G →* GL n (A₁ ×_A A₂)` underlying the gluing of two lifts: `(ρ₁, ρ₂)` takes
values in the fibre product of `GL n A₁` and `GL n A₂` over `GL n A`, which
`RingHom.pullbackGLEquiv` identifies with `GL n (A₁ ×_A A₂)`. -/
private noncomputable def glueHom {ρ₁ : Lift ρbar A₁} {ρ₂ : Lift ρbar A₂}
    (h : ρ₁.map f = ρ₂.map g) : G →* GL n (pullback f g hg).obj.left :=
  -- The carrier of `pullback f g hg` is the algebra pullback by definition; naming it as the
  -- codomain keeps the type of `glueHom` in terms of `pullback f g hg`.
  (GeneralLinearGroup.map (RingEquiv.toRingHom (S := (pullback f g hg).obj.left)
    (f.hom.left.hom.pullbackRingEquiv g.hom.left.hom))).comp <|
    (RingHom.pullbackGLEquiv (f.hom.left.hom : A₁.obj.left →+* A.obj.left)
      (g.hom.left.hom : A₂.obj.left →+* A.obj.left) n).symm.toMonoidHom.comp <|
      (ρ₁.toMonoidHom.prod ρ₂.toMonoidHom).codRestrict _ fun σ ↦ by
        rw [MonoidHom.mem_eqLocus]
        simpa only [MonoidHom.comp_apply, MonoidHom.prod_apply, MonoidHom.fst_apply,
          MonoidHom.snd_apply, coe_toMonoidHom, map_apply, GeneralLinearGroup.map_eq_unitsMap]
          using DFunLike.congr_fun h σ

variable {f g hg} in
/-- The first projection of `glueHom h σ` is `ρ₁ σ`. -/
private theorem map_pullbackFst_glueHom {ρ₁ : Lift ρbar A₁} {ρ₂ : Lift ρbar A₂}
    (h : ρ₁.map f = ρ₂.map g) (σ : G) :
    GeneralLinearGroup.map ((pullbackFst f g hg).hom.left.hom : _ →+* A₁.obj.left)
      (glueHom h σ) = ρ₁ σ := by
  -- The carrier of `pullback f g hg` is the algebra pullback by definition, so the projection
  -- lemma for the algebra pullback applies after rewriting with `pullbackFst_hom_left_hom`.
  have hc := AlgHom.map_pullbackFst_map_pullbackRingEquiv_pullbackGLEquiv_symm (n := n)
    f.hom.left.hom g.hom.left.hom
  rw [← pullbackFst_hom_left_hom f g hg] at hc
  -- `glueHom h σ` unfolds to the glued matrix of the pair `(ρ₁ σ, ρ₂ σ)`, whose first component
  -- is `ρ₁ σ` by `MonoidHom.codRestrict_apply` and `MonoidHom.prod_apply`.
  exact hc _

variable {f g hg} in
/-- The second projection of `glueHom h σ` is `ρ₂ σ`. -/
private theorem map_pullbackSnd_glueHom {ρ₁ : Lift ρbar A₁} {ρ₂ : Lift ρbar A₂}
    (h : ρ₁.map f = ρ₂.map g) (σ : G) :
    GeneralLinearGroup.map ((pullbackSnd f g hg).hom.left.hom : _ →+* A₂.obj.left)
      (glueHom h σ) = ρ₂ σ := by
  -- The carrier of `pullback f g hg` is the algebra pullback by definition, so the projection
  -- lemma for the algebra pullback applies after rewriting with `pullbackSnd_hom_left_hom`.
  have hc := AlgHom.map_pullbackSnd_map_pullbackRingEquiv_pullbackGLEquiv_symm (n := n)
    f.hom.left.hom g.hom.left.hom
  rw [← pullbackSnd_hom_left_hom f g hg] at hc
  -- `glueHom h σ` unfolds to the glued matrix of the pair `(ρ₁ σ, ρ₂ σ)`, whose second component
  -- is `ρ₂ σ` by `MonoidHom.codRestrict_apply` and `MonoidHom.prod_apply`.
  exact hc _

/-- **Gluing lifts.** Lifts `ρ₁` to `A₁` and `ρ₂` to `A₂` with the same pushforward to `A` glue
to a lift to the fibre product `A₁ ×_A A₂`, whose projections are `ρ₁` and `ρ₂`
(`TauCeti.Deformation.Lift.map_pullbackFst_glue`, `TauCeti.Deformation.Lift.map_pullbackSnd_glue`);
by `TauCeti.Deformation.Lift.pullback_ext` it is the only such lift. -/
noncomputable def glue (ρ₁ : Lift ρbar A₁) (ρ₂ : Lift ρbar A₂) (h : ρ₁.map f = ρ₂.map g) :
    Lift ρbar (pullback f g hg) where
  toMonoidHom := glueHom h
  isLocallyConstant' := by
    -- Near `σ` both `ρ₁` and `ρ₂` are constant, hence so is the matrix they determine.
    refine (IsLocallyConstant.iff_eventually_eq _).mpr fun σ ↦ ?_
    filter_upwards [(IsLocallyConstant.iff_eventually_eq _).mp ρ₁.isLocallyConstant σ,
      (IsLocallyConstant.iff_eventually_eq _).mp ρ₂.isLocallyConstant σ] with τ h₁ h₂
    exact generalLinearGroup_pullback_ext f g hg
      (by rw [map_pullbackFst_glueHom, map_pullbackFst_glueHom, h₁])
      (by rw [map_pullbackSnd_glueHom, map_pullbackSnd_glueHom, h₂])
  map_augmentation_comp' := MonoidHom.ext fun σ ↦ by
    rw [MonoidHom.comp_apply, ← map_augmentation_map (pullbackFst f g hg),
      map_pullbackFst_glueHom, map_augmentation_apply]

variable {f g hg}

/-- The first projection of the gluing of `ρ₁` and `ρ₂` is `ρ₁`. -/
@[simp]
theorem map_pullbackFst_glue (ρ₁ : Lift ρbar A₁) (ρ₂ : Lift ρbar A₂) (h : ρ₁.map f = ρ₂.map g) :
    (glue f g hg ρ₁ ρ₂ h).map (pullbackFst f g hg) = ρ₁ :=
  ext fun σ ↦ map_pullbackFst_glueHom h σ

/-- The second projection of the gluing of `ρ₁` and `ρ₂` is `ρ₂`. -/
@[simp]
theorem map_pullbackSnd_glue (ρ₁ : Lift ρbar A₁) (ρ₂ : Lift ρbar A₂) (h : ρ₁.map f = ρ₂.map g) :
    (glue f g hg ρ₁ ρ₂ h).map (pullbackSnd f g hg) = ρ₂ :=
  ext fun σ ↦ map_pullbackSnd_glueHom h σ

/-- A lift to `A₁ ×_A A₂` is the gluing of `ρ₁` and `ρ₂` exactly when its projections are `ρ₁`
and `ρ₂`. -/
theorem eq_glue_iff {ρ₁ : Lift ρbar A₁} {ρ₂ : Lift ρbar A₂} (h : ρ₁.map f = ρ₂.map g)
    {ρ : Lift ρbar (pullback f g hg)} :
    ρ = glue f g hg ρ₁ ρ₂ h ↔ ρ.map (pullbackFst f g hg) = ρ₁ ∧ ρ.map (pullbackSnd f g hg) = ρ₂ :=
  ⟨by rintro rfl; simp, fun ⟨h₁, h₂⟩ ↦ pullback_ext f g hg (by simp [h₁]) (by simp [h₂])⟩

end Glue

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

/-- Conjugating a lift by `a` conjugates the powers of `ρ g - 1` by `a`. -/
theorem coe_smul_apply_sub_one_pow (a : A.strictKernel n) (ρ : Lift ρbar A) (g : G) (m : ℕ) :
    (((a • ρ) g : Matrix n n A.obj.left) - 1) ^ m =
      ((a : GL n A.obj.left) : Matrix n n A.obj.left) * ((ρ g : Matrix n n A.obj.left) - 1) ^ m *
        (((a : GL n A.obj.left)⁻¹ : GL n A.obj.left) : Matrix n n A.obj.left) := by
  rw [← Units.conj_pow, smul_apply, Units.val_mul, Units.val_mul, mul_sub, sub_mul, mul_one,
    Units.mul_inv]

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

/-- Conjugating a lift by an element of the strict kernel does not change its strict class. -/
@[simp]
theorem mk_smul (a : A.strictKernel n) (ρ : Lift ρbar A) : mk (a • ρ) = mk ρ :=
  (mk_eq_mk_iff.mpr ⟨a, rfl⟩).symm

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

/-- There is a strict class of lifts of `ρbar` to `k` exactly when `ρbar` is continuous for the
discrete topology on `k`. -/
theorem nonempty_residue_iff :
    Nonempty (StrictClass ρbar (residue Λ k)) ↔ IsLocallyConstant ρbar :=
  ⟨fun ⟨c⟩ ↦ Lift.nonempty_residue_iff.mp (mk_surjective c).nonempty,
   fun h ↦ (Lift.nonempty_residue_iff.mpr h).map mk⟩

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
