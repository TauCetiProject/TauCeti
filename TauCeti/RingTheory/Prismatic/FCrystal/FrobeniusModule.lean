/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.BaseChange
import Mathlib.RingTheory.Flat.Equalizer

/-!
# The étale Frobenius module of an F-crystal over a prism

An F-crystal over `(A, φ)` with coefficients in `L = A` is a finite projective `A`-module `M` with
an isomorphism `A ⊗_{A,φ} M ≅ A ⊗_A M ≅ M`, that is, a linearized Frobenius module over `(A, φ)`
(`TauCeti.Prismatic.FCrystal.OverPrism.toFrobeniusModuleCat`).

Let now `L` be any coefficient algebra, `B` a ring with an endomorphism `ψ` and `g : L →+* B` a ring
homomorphism which intertwines `φ` and `ψ` on the image of `A`. For a prism `(A, I)` and
`L = A[1/I]`, this is a map `A → B` compatible with the Frobenii for which `I` generates the unit
ideal of `B`, such as `A → A[1/I]^∧_p`. Base change of F-crystals along `A → L → B`, with
coefficients in `B` itself, then sends an F-crystal `M` to a linearized Frobenius module with
underlying module `B ⊗_A M`, its **étale Frobenius module**
(`TauCeti.Prismatic.FCrystal.OverPrism.etaleModule`). Its Frobenius is `b ⊗ m ↦ ψ b • g_*(F m)`,
where `F : M → L ⊗_A M` is the Frobenius of `M` and `g_* : L ⊗_A M → B ⊗_A M` is `s ⊗ m ↦ g s ⊗ m`
(`ModuleCat.ExtendScalars.mapRingHom`).

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.toFrobeniusModuleCat φ`: F-crystals over `(A, φ)` with
  coefficients in `A` as linearized Frobenius modules.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleModule g hg`: the functor from F-crystals over
  `(A, φ)` with coefficients in `L` to linearized Frobenius modules over `(B, ψ)`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.etaleModule_frobenius_tmul`: the Frobenius of the étale
  Frobenius module.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleModule_map_injective`,
  `TauCeti.Prismatic.FCrystal.OverPrism.exact_etaleModule_map`,
  `TauCeti.Prismatic.FCrystal.OverPrism.etaleModule_map_surjective`: `etaleModule` carries short
  exact sequences to short exact sequences.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), Definition 4.1 and §7.
-/

public section

noncomputable section

open CategoryTheory Function
open scoped ChangeOfRings

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

section Self

variable {A : Type u} [CommRing A] {φ : A →+* A}

/-- The linearized Frobenius module of an F-crystal with coefficients in `A` itself, with
linearization `A ⊗_{A,φ} M ≅ A ⊗_A M ≅ M`. -/
@[expose] def toFrobeniusModuleCatObj (M : OverPrism φ A) : FrobeniusModuleCat φ where
  carrier := M.carrier
  -- `algebraMap A A` is the identity by definition, so the source is `A ⊗_{A,φ} M`.
  linearization := M.identification ≪≫ (ModuleCat.extendScalarsId A).app M.carrier

/-- The Frobenius of `toFrobeniusModuleCatObj M` is that of `M` followed by `A ⊗_A M ≅ M`. -/
private theorem toFrobeniusModuleCatObj_frobenius_apply (M : OverPrism φ A) (m : M.carrier) :
    M.toFrobeniusModuleCatObj.frobenius m =
      (ModuleCat.extendScalarsId A).hom.app M.carrier (M.frobenius m) :=
  (FrobeniusModuleCat.frobenius_apply M.toFrobeniusModuleCatObj m).trans
    (congrArg ((ModuleCat.extendScalarsId A).hom.app M.carrier) (M.frobenius_apply m).symm)

variable (φ) in
/-- An F-crystal over `(A, φ)` with coefficients in `A` itself is a linearized Frobenius module over
`(A, φ)` with the same underlying module. Its Frobenius is that of the F-crystal followed by
`A ⊗_A M ≅ M`. -/
@[expose] def toFrobeniusModuleCat : OverPrism φ A ⥤ FrobeniusModuleCat φ where
  obj := toFrobeniusModuleCatObj
  map {M N} α := FrobeniusModuleCat.homMkOfFrobenius (M := M.toFrobeniusModuleCatObj)
    (N := N.toFrobeniusModuleCatObj) α.hom.hom fun m ↦ by
      refine (congrArg α.hom.hom (toFrobeniusModuleCatObj_frobenius_apply M m)).trans ?_
      refine Eq.trans ?_ (toFrobeniusModuleCatObj_frobenius_apply N _).symm
      refine Eq.trans ?_ (congrArg ((ModuleCat.extendScalarsId A).hom.app N.carrier)
        (map_frobenius α m))
      exact (ConcreteCategory.congr_hom
        ((ModuleCat.extendScalarsId A).hom.naturality α.hom.hom) (M.frobenius m)).symm
  -- The carrier of `toFrobeniusModuleCatObj M` is `M.carrier` only by unfolding, so the functor
  -- laws are chained with `Eq.trans` rather than rewritten.
  map_id M := FrobeniusModuleCat.hom_ext (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _)
  map_comp α β := FrobeniusModuleCat.hom_ext <| by
    refine (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _).trans ?_
    refine Eq.trans ?_ (FrobeniusModuleCat.comp_hom_f _ _).symm
    exact Eq.symm (congrArg₂ (· ≫ ·) (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _)
      (FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _))

/-- The linearized Frobenius module of an F-crystal has the same underlying module. -/
@[simp]
theorem toFrobeniusModuleCat_obj_carrier (M : OverPrism φ A) :
    ((toFrobeniusModuleCat φ).obj M).carrier = M.carrier :=
  (rfl)

/-- The functor to linearized Frobenius modules is the identity on underlying module maps. -/
@[simp]
theorem toFrobeniusModuleCat_map_hom_f {M N : OverPrism φ A} (α : M ⟶ N) :
    ((toFrobeniusModuleCat φ).map α).hom.f = α.hom.hom :=
  FrobeniusModuleCat.homMkOfFrobenius_hom_f _ _

/-- The Frobenius of the linearized Frobenius module of an F-crystal `M` with coefficients in `A` is
the Frobenius of `M` followed by `A ⊗_A M ≅ M`. -/
@[simp]
theorem toFrobeniusModuleCat_frobenius_apply (M : OverPrism φ A) (m : M.carrier) :
    ((toFrobeniusModuleCat φ).obj M).frobenius m =
      (ModuleCat.extendScalarsId A).hom.app M.carrier (M.frobenius m) :=
  toFrobeniusModuleCatObj_frobenius_apply M m

end Self

variable {A B L : Type u} [CommRing A] [CommRing B] [CommRing L] [Algebra A L] {φ : A →+* A}
  {ψ : B →+* B} (g : L →+* B)

variable (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L)))

/-- The **étale Frobenius module** of an F-crystal `M` over `(A, φ)` with coefficients in `L`, for a
ring homomorphism `g : L →+* B` intertwining `φ` with an endomorphism `ψ` of `B` on the image of
`A`: the module `B ⊗_A M`, with Frobenius `b ⊗ m ↦ ψ b • g_*(F m)`. -/
@[expose] def etaleModule : OverPrism φ L ⥤ FrobeniusModuleCat ψ :=
  baseChange (L' := B) (g.comp (algebraMap A L)) g hg (RingHom.id_comp _) ⋙ toFrobeniusModuleCat ψ

/-- The underlying module of the étale Frobenius module of `M` is `B ⊗_A M`. -/
@[simp]
theorem etaleModule_obj_carrier (M : OverPrism φ L) :
    ((etaleModule g hg).obj M).carrier =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier := by
  rw [etaleModule, Functor.comp_obj, toFrobeniusModuleCat_obj_carrier]
  simp only [RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChange_obj_obj_obj]

instance (M : OverPrism φ L) : Module.Finite B ((etaleModule g hg).obj M).carrier := by
  rw [etaleModule, Functor.comp_obj, toFrobeniusModuleCat_obj_carrier]
  infer_instance

instance (M : OverPrism φ L) : Module.Projective B ((etaleModule g hg).obj M).carrier := by
  rw [etaleModule, Functor.comp_obj, toFrobeniusModuleCat_obj_carrier]
  infer_instance

/-- On underlying modules, `etaleModule` is extension of scalars along `A → B`. -/
@[simp]
theorem etaleModule_map_hom_f {M N : OverPrism φ L} (α : M ⟶ N) :
    ((etaleModule g hg).map α).hom.f =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).map α.hom.hom :=
  (toFrobeniusModuleCat_map_hom_f _).trans
    (RingHom.BaseChangeIdentifiedFiniteProjectiveModules.baseChange_map_hom_hom
      (g.comp (algebraMap A L)) g (RingHom.comp_intertwines hg.symm (RingHom.id_comp _))
      (RingHom.id_comp _) α)

/-- The Frobenius of the étale Frobenius module of `M` sends `1 ⊗ m` to `g_*(F m)`. -/
@[simp]
theorem etaleModule_frobenius_oneTmul (M : OverPrism φ L) (m : M.carrier) :
    ((etaleModule g hg).obj M).frobenius
        (ModuleCat.ExtendScalars.oneTmul (g.comp (algebraMap A L)) M.carrier m) =
      ModuleCat.ExtendScalars.mapRingHom (f := algebraMap A L) M.carrier g rfl (M.frobenius m) := by
  let e := (ModuleCat.extendScalarsSquareIso (g.comp (algebraMap A L)) (algebraMap B B)
    (algebraMap A L) g (RingHom.id_comp _)).inv.app M.carrier ≫
      (ModuleCat.extendScalarsId B).hom.app
        ((ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier)
  -- `mapRingHom` is the comparison `L ⊗_A M → B ⊗_B (B ⊗_A M) ≅ B ⊗_A M`, as both are semilinear
  -- along `g` and send `1 ⊗ m` to `1 ⊗ m`
  have h : e.hom ∘ₛₗ ModuleCat.ExtendScalars.oneTmul g _ =
      ModuleCat.ExtendScalars.mapRingHom (f := algebraMap A L) M.carrier g rfl := by
    refine LinearMap.ext_on_range
      (ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap A L) M.carrier) fun m ↦ ?_
    rw [ModuleCat.ExtendScalars.mapRingHom_oneTmul, LinearMap.comp_apply]
    -- `e` is a composite in `ModuleCat` between iterated extensions of scalars, whose carriers
    -- agree with those in the lemmas below only by unfolding `ModuleCat.extendScalars` and the
    -- composition of functors, so its two factors are computed with `Eq.trans`, not rewritten.
    refine (congrArg e.hom (ModuleCat.ExtendScalars.oneTmul_apply g _ _)).trans ?_
    rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
    refine (congrArg ((ModuleCat.extendScalarsId B).hom.app _)
      (ModuleCat.extendScalarsSquareIso_inv_app_tmul (g.comp (algebraMap A L)) (algebraMap B B)
        (algebraMap A L) g (RingHom.id_comp _) M.carrier 1 m)).trans ?_
    exact ModuleCat.extendScalarsId_hom_app_one_tmul _ _
  rw [← h, LinearMap.comp_apply, ModuleCat.ExtendScalars.oneTmul_apply,
    ModuleCat.ExtendScalars.oneTmul_apply]
  -- `etaleModule` is `baseChange ⋙ toFrobeniusModuleCat` by definition, and the carrier of the base
  -- change of `M` is `B ⊗_A M` by definition of `baseChange`. The two Frobenius formulas are stated
  -- for these functors, so they match the goal only after unfolding, and they are chained with
  -- `Eq.trans` rather than rewritten.
  refine (toFrobeniusModuleCat_frobenius_apply _ _).trans ?_
  exact congrArg ((ModuleCat.extendScalarsId B).hom.app _)
    (baseChange_frobenius_one_tmul (g.comp (algebraMap A L)) g hg (RingHom.id_comp _) M m)

/-- The Frobenius of the étale Frobenius module of `M` sends `b ⊗ m` to `ψ b • g_*(F m)`. -/
@[simp]
theorem etaleModule_frobenius_tmul (M : OverPrism φ L) (b : B) (m : M.carrier) :
    ((etaleModule g hg).obj M).frobenius (b ⊗ₜ[A,g.comp (algebraMap A L)] m) =
      ψ b •
        ModuleCat.ExtendScalars.mapRingHom (f := algebraMap A L) M.carrier g rfl
          (M.frobenius m) := by
  -- `b ⊗ m = b • (1 ⊗ m)`, and the Frobenius is semilinear along `ψ`. The carrier of the étale
  -- Frobenius module is `B ⊗_A M` only by unfolding `etaleModule`, hence `Eq.trans`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul _ b m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  have h := etaleModule_frobenius_oneTmul g hg M m
  rw [ModuleCat.ExtendScalars.oneTmul_apply] at h
  exact congrArg _ h

section Exact

variable {M N P : OverPrism φ L} {α : M ⟶ N} {β : N ⟶ P}

/-- The étale Frobenius module carries short exact sequences of F-crystals to short exact sequences:
injectivity on the left. -/
theorem etaleModule_map_injective (hα : Injective α.hom.hom) (h : Exact α.hom.hom β.hom.hom)
    (hβ : Surjective β.hom.hom) : Injective ((etaleModule g hg).map α).hom.f := by
  rw [etaleModule_map_hom_f]
  let := (g.comp (algebraMap A L)).toAlgebra
  -- `B ⊗_A α` is `α.hom.hom.hom.lTensor B` by definition of `ModuleCat.extendScalars`, and `P` is
  -- projective, hence flat.
  exact LinearMap.lTensor_injective_of_exact_of_flat _ hβ _ hα h B

/-- The étale Frobenius module carries short exact sequences of F-crystals to short exact sequences:
exactness in the middle. This needs only the exactness of `M → N → P → 0`. -/
theorem exact_etaleModule_map (h : Exact α.hom.hom β.hom.hom) (hβ : Surjective β.hom.hom) :
    Exact ((etaleModule g hg).map α).hom.f ((etaleModule g hg).map β).hom.f := by
  rw [etaleModule_map_hom_f, etaleModule_map_hom_f]
  let := (g.comp (algebraMap A L)).toAlgebra
  -- As in `etaleModule_map_injective`, these maps are `lTensor`s by definition.
  exact lTensor_exact B h hβ

/-- The étale Frobenius module carries surjective morphisms of F-crystals to surjective maps. -/
theorem etaleModule_map_surjective (hβ : Surjective β.hom.hom) :
    Surjective ((etaleModule g hg).map β).hom.f := by
  rw [etaleModule_map_hom_f]
  let := (g.comp (algebraMap A L)).toAlgebra
  -- As in `etaleModule_map_injective`, this map is an `lTensor` by definition.
  exact LinearMap.lTensor_surjective B hβ

end Exact

end TauCeti.Prismatic.FCrystal.OverPrism
