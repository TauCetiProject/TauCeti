/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import TauCeti.RingTheory.Morita.Corner.Basic
import TauCeti.Algebra.Category.ModuleCat.RestrictScalars
import TauCeti.RingTheory.Morita.Corner.Simple

/-!
# The corner functor over a ring identified with the corner

Let `e` be an idempotent of a ring `A` and let `φ : B ≃+* eAe` identify a ring `B` with the corner
ring. The corner functor followed by restriction of scalars along `φ`,

`F = he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom : ModuleCat A ⥤ ModuleCat B`,

sends an `A`-module `M` to `eM`, regarded as a `B`-module. This file transports the correspondence
between the simple modules of a ring and of a corner ring (`IsIdempotentElem.Corner`) to `F`, so
that it can be used when the corner is known under another name: the group algebra of a symmetric
group inside a Schur algebra, for instance.

* `F V` is zero or simple for a simple `V`.
* Every simple `B`-module `U` is `F V` for a simple `A`-module `V`, which is unique up to
  isomorphism.

It also proves that `eM` is finitely generated over `eAe` when `M` is finitely generated over `A`
and `A` is a finite algebra over a commutative ring, so that `F` restricts to finitely generated
modules. Some finiteness of `A` is needed: over an arbitrary ring, `eA` need not be finitely
generated as a left module over `eAe`.

## Main results

* `IsIdempotentElem.linear_restrictScalars_corner`: `F` is linear over a base ring of `A`.
* `IsIdempotentElem.isSimpleModule_restrictScalars_corner_iff`: for simple `V`, the module `F V` is
  simple exactly when it is nonzero.
* `IsIdempotentElem.nonempty_iso_of_restrictScalars_corner_iso`: a simple `V` with `F V ≠ 0` is
  determined by `F V`.
* `IsIdempotentElem.exists_isSimpleModule_restrictScalars_corner_iso`: every simple `B`-module is
  `F V` for a simple `V`.
* `IsIdempotentElem.finite_corner_smul_top` and `IsIdempotentElem.finite_restrictScalars_corner`:
  finite generation of `eM` and of `F M`.

## References

* J. A. Green, *Polynomial Representations of `GL_n`*, Lecture Notes in Math. 830, §6.2.
-/

public section

open CategoryTheory
open scoped Pointwise

universe v u u'

namespace IsIdempotentElem

variable {A : Type u} {B : Type u'} [Ring A] [Ring B] {e : A} (he : IsIdempotentElem e)
  (φ : B ≃+* he.Corner)

/-! ### Linearity -/

section Linear

open scoped ModuleCat.Algebra

variable (R : Type*) [CommRing R] [Algebra R A]

/-- For an algebra over a commutative ring `R`, the functor `M ↦ eM` is `R`-linear. -/
instance linear_cornerFunctor : (he.cornerFunctor.{v}).Linear R where
  map_smul {M N} f r := by
    ext x
    have hx : e • f.hom x.val = f.hom x.val := by
      rw [← map_smul, he.smul_eq_self_of_mem_smul_top x.property]
    refine Subtype.ext ((he.coe_cornerFunctor_map_hom_apply (r • f) x).trans
      (.trans ?_ (congrArg ((r • e) • ·) (he.coe_cornerFunctor_map_hom_apply f x).symm)))
    -- on `eN`, a scalar `r` acts as the element `r • e` of the corner
    change algebraMap R A r • f.hom x.val = (r • e) • f.hom x.val
    rw [Algebra.smul_def, mul_smul, hx]

/-- Over an `R`-algebra identified with the corner algebra, the functor `M ↦ eM` is `R`-linear. -/
theorem linear_restrictScalars_corner {R} [CommRing R] [Algebra R A] [Algebra R B]
    (φ : B ≃ₐ[R] he.Corner) :
    (he.cornerFunctor.{v} ⋙ ModuleCat.restrictScalars φ.toRingEquiv.toRingHom).Linear R :=
  have : (ModuleCat.restrictScalars.{v} φ.toRingEquiv.toRingHom).Linear R :=
    ModuleCat.Algebra.instLinearRestrictScalars φ.toAlgHom
  inferInstance

end Linear

/-! ### Simple modules -/

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- **The corner of a simple module is zero or simple**, over a ring `B` identified with the corner
ring. -/
theorem isSimpleModule_restrictScalars_corner_iff (V : ModuleCat.{v} A) [IsSimpleModule A V] :
    IsSimpleModule B ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V) ↔
      Nontrivial ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V) :=
  ((φ.restrictScalarsSemilinearEquiv (he.cornerFunctor.obj V)).toLinearMap
    |>.isSimpleModule_iff_of_bijective (LinearEquiv.bijective _)).trans <|
      (he.isSimpleModule_corner_smul_top_iff (S := ℤ) (V := V)).trans
        Submodule.nontrivial_iff_ne_bot.symm

/-- **A simple module with nonzero corner is determined by its corner**, over a ring `B` identified
with the corner ring. -/
theorem nonempty_iso_of_restrictScalars_corner_iso {V V' : ModuleCat.{v} A}
    [IsSimpleModule A V] [IsSimpleModule A V']
    [Nontrivial ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V)]
    (f : (he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V ≅
      (he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V') : Nonempty (V ≅ V') := by
  have h : e • (⊤ : Submodule ℤ V) ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.1
    ‹Nontrivial ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V)›
  obtain ⟨g⟩ := he.nonempty_linearEquiv_of_corner (V := V) (V' := V') h
    ((ModuleCat.restrictScalarsEquivalenceOfRingEquiv φ).functor.preimageIso f).toLinearEquiv
  exact ⟨g.toModuleIso⟩

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm in
/-- **Every simple `B`-module is the corner of a simple `A`-module**, for a ring `B` identified with
the corner ring. By `IsIdempotentElem.nonempty_iso_of_restrictScalars_corner_iso` this simple module
is unique up to isomorphism. -/
theorem exists_isSimpleModule_restrictScalars_corner_iso (U : ModuleCat.{max u v} B)
    [IsSimpleModule B U] :
    ∃ V : ModuleCat.{max u v} A, IsSimpleModule A V ∧
      Nonempty ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj V ≅ U) := by
  let E : ModuleCat.{max u v} he.Corner ≌ ModuleCat.{max u v} B :=
    ModuleCat.restrictScalarsEquivalenceOfRingEquiv φ
  let N := E.inverse.obj U
  have : IsSimpleModule he.Corner N :=
    ((φ.symm.restrictScalarsSemilinearEquiv U).toLinearMap.isSimpleModule_iff_of_bijective
      (LinearEquiv.bijective _)).2 inferInstance
  exact ⟨ModuleCat.of A (he.cornerLift N), inferInstanceAs (IsSimpleModule A (he.cornerLift N)),
    ⟨E.functor.mapIso (he.cornerLiftEquiv N).toModuleIso ≪≫ E.counitIso.app U⟩⟩

/-! ### Finite generation -/

/-- **The corner of a finitely generated module over a finite algebra is finitely generated** over
the corner ring. -/
theorem finite_corner_smul_top (R : Type*) [CommRing R] [Algebra R A] [Module.Finite R A]
    (M : Type*) [AddCommGroup M] [Module A M] [Module.Finite A M] :
    Module.Finite he.Corner ↥(e • (⊤ : Submodule ℤ M)) := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := .of_compHom R A M
  have : Module.Finite R M := .trans A M
  -- over `R`, the piece `eM` is the image of `M` under `m ↦ e • m`
  have : Module.Finite R ↥(e • (⊤ : Submodule R M)) :=
    .of_surjective (TauCeti.smulTopRetraction e) fun x ↦
      ⟨x.val, Subtype.ext <| (TauCeti.coe_smulTopRetraction_apply e x.val).trans
        (he.smul_eq_self_of_mem_smul_top x.property)⟩
  have : Module.Finite he.Corner ↥(e • (⊤ : Submodule R M)) := .of_restrictScalars_finite R _ _
  -- the pieces formed with `R`-submodules and with additive subgroups agree
  let f : ↥(e • (⊤ : Submodule R M)) →ₗ[he.Corner] ↥(e • (⊤ : Submodule ℤ M)) :=
    { toFun := fun x ↦ ⟨x.val, he.mem_smul_top_iff_smul_eq_self.2
        (he.smul_eq_self_of_mem_smul_top x.property)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  exact .of_surjective f fun x ↦ ⟨⟨x.val, he.mem_smul_top_iff_smul_eq_self.2
    (he.smul_eq_self_of_mem_smul_top x.property)⟩, rfl⟩

/-- The corner of a finitely generated module over a finite algebra is finitely generated over a
ring `B` identified with the corner ring. -/
theorem finite_restrictScalars_corner (R : Type*) [CommRing R] [Algebra R A] [Module.Finite R A]
    (M : ModuleCat.{v} A) [Module.Finite A M] :
    Module.Finite B ((he.cornerFunctor ⋙ ModuleCat.restrictScalars φ.toRingHom).obj M) :=
  (φ.toRingHom.finite_restrictScalars_iff φ.surjective (he.cornerFunctor.obj M)).2
    (he.finite_corner_smul_top R M)

end IsIdempotentElem
