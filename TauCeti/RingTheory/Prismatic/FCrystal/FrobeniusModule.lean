/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.BaseChange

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
(`TauCeti.Prismatic.FCrystal.OverPrism.coeffMap`).

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.toFrobeniusModuleCat φ`: F-crystals over `(A, φ)` with
  coefficients in `A` as linearized Frobenius modules.
* `TauCeti.Prismatic.FCrystal.OverPrism.coeffMap g M`: the map `L ⊗_A M → B ⊗_A M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleModule g hg`: the functor from F-crystals over
  `(A, φ)` with coefficients in `L` to linearized Frobenius modules over `(B, ψ)`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.etaleModule_frobenius_tmul`: the Frobenius of the étale
  Frobenius module.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), Definition 4.1 and §7.
-/

public section

noncomputable section

open CategoryTheory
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
  linearization := M.linearization ≪≫ (ModuleCat.extendScalarsId A).app M.carrier

/-- The Frobenius of `toFrobeniusModuleCatObj M` is that of `M` followed by `A ⊗_A M ≅ M`. -/
theorem toFrobeniusModuleCatObj_frobenius_apply (M : OverPrism φ A) (m : M.carrier) :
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
theorem toFrobeniusModuleCat_frobenius_apply (M : OverPrism φ A) (m : M.carrier) :
    ((toFrobeniusModuleCat φ).obj M).frobenius m =
      (ModuleCat.extendScalarsId A).hom.app M.carrier (M.frobenius m) :=
  toFrobeniusModuleCatObj_frobenius_apply M m

end Self

variable {A B L : Type u} [CommRing A] [CommRing B] [CommRing L] [Algebra A L] {φ : A →+* A}
  {ψ : B →+* B} (g : L →+* B)

/-- The map `g_* : L ⊗_A M → B ⊗_A M`, `s ⊗ m ↦ g s ⊗ m`, induced by a ring homomorphism
`g : L →+* B`, semilinear along `g`. -/
def coeffMap (M : ModuleCat.{u} A) :
    (ModuleCat.extendScalars (algebraMap A L)).obj M →ₛₗ[g]
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M :=
  ((ModuleCat.extendScalarsComp (algebraMap A L) g).inv.app M).hom ∘ₛₗ
    ModuleCat.ExtendScalars.oneTmul g _

@[simp]
theorem coeffMap_oneTmul (M : ModuleCat.{u} A) (m : M) :
    coeffMap g M (ModuleCat.ExtendScalars.oneTmul (algebraMap A L) M m) =
      ModuleCat.ExtendScalars.oneTmul (g.comp (algebraMap A L)) M m := by
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
  have h := ModuleCat.extendScalarsComp'_inv_app_one_tmul (algebraMap A L) g _ rfl M m
  rw [ModuleCat.extendScalarsComp'_rfl] at h
  exact (congrArg ((ModuleCat.extendScalarsComp (algebraMap A L) g).inv.app M)
    (ModuleCat.ExtendScalars.oneTmul_apply g _ _)).trans h

@[simp]
theorem coeffMap_tmul (M : ModuleCat.{u} A) (s : L) (m : M) :
    coeffMap g M (s ⊗ₜ[A,algebraMap A L] m) = g s ⊗ₜ[A,g.comp (algebraMap A L)] m := by
  -- `s ⊗ m = s • (1 ⊗ m)`, and `coeffMap` is semilinear along `g`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul _ s m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  refine Eq.trans ?_ (ModuleCat.ExtendScalars.smul_one_tmul _ (g s) m)
  have h := coeffMap_oneTmul g M m
  rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply] at h
  exact congrArg _ h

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
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier :=
  (rfl)

instance (M : OverPrism φ L) : Module.Finite B ((etaleModule g hg).obj M).carrier :=
  inferInstanceAs (Module.Finite B
    ((baseChange (L' := B) (g.comp (algebraMap A L)) g hg (RingHom.id_comp _)).obj M).carrier)

instance (M : OverPrism φ L) : Module.Projective B ((etaleModule g hg).obj M).carrier :=
  inferInstanceAs (Module.Projective B
    ((baseChange (L' := B) (g.comp (algebraMap A L)) g hg (RingHom.id_comp _)).obj M).carrier)

/-- On underlying modules, `etaleModule` is extension of scalars along `A → B`. -/
@[simp]
theorem etaleModule_map_hom_f {M N : OverPrism φ L} (α : M ⟶ N) :
    ((etaleModule g hg).map α).hom.f =
      (ModuleCat.extendScalars (g.comp (algebraMap A L))).map α.hom.hom :=
  (toFrobeniusModuleCat_map_hom_f _).trans (baseChange_map_hom_hom _ _ _ _ α)

/-- The Frobenius of the étale Frobenius module of `M` sends `1 ⊗ m` to `g_*(F m)`. -/
@[simp]
theorem etaleModule_frobenius_oneTmul (M : OverPrism φ L) (m : M.carrier) :
    ((etaleModule g hg).obj M).frobenius
        (ModuleCat.ExtendScalars.oneTmul (g.comp (algebraMap A L)) M.carrier m) =
      coeffMap g M.carrier (M.frobenius m) := by
  let e := (ModuleCat.extendScalarsSquareIso (g.comp (algebraMap A L)) (algebraMap B B)
    (algebraMap A L) g (RingHom.id_comp _)).inv.app M.carrier ≫
      (ModuleCat.extendScalarsId B).hom.app
        ((ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier)
  -- `coeffMap` is the comparison `L ⊗_A M → B ⊗_B (B ⊗_A M) ≅ B ⊗_A M`, as both are semilinear
  -- along `g` and send `1 ⊗ m` to `1 ⊗ m`
  have h : e.hom ∘ₛₗ ModuleCat.ExtendScalars.oneTmul g _ = coeffMap g M.carrier := by
    refine LinearMap.ext_on_range
      (ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap A L) M.carrier) fun m ↦ ?_
    rw [coeffMap_oneTmul, LinearMap.comp_apply]
    refine (congrArg e.hom (ModuleCat.ExtendScalars.oneTmul_apply g _ _)).trans ?_
    rw [ModuleCat.ExtendScalars.oneTmul_apply, ModuleCat.ExtendScalars.oneTmul_apply]
    refine (congrArg ((ModuleCat.extendScalarsId B).hom.app _)
      (ModuleCat.extendScalarsSquareIso_inv_app_tmul (g.comp (algebraMap A L)) (algebraMap B B)
        (algebraMap A L) g (RingHom.id_comp _) M.carrier 1 m)).trans ?_
    exact ModuleCat.extendScalarsId_hom_app_one_tmul _ _
  rw [← h, LinearMap.comp_apply, ModuleCat.ExtendScalars.oneTmul_apply,
    ModuleCat.ExtendScalars.oneTmul_apply]
  refine (toFrobeniusModuleCat_frobenius_apply _ _).trans ?_
  exact congrArg ((ModuleCat.extendScalarsId B).hom.app _)
    (baseChange_frobenius_one_tmul (g.comp (algebraMap A L)) g hg (RingHom.id_comp _) M m)

/-- The Frobenius of the étale Frobenius module of `M` sends `b ⊗ m` to `ψ b • g_*(F m)`. -/
@[simp]
theorem etaleModule_frobenius_tmul (M : OverPrism φ L) (b : B) (m : M.carrier) :
    ((etaleModule g hg).obj M).frobenius (b ⊗ₜ[A,g.comp (algebraMap A L)] m) =
      ψ b • coeffMap g M.carrier (M.frobenius m) := by
  -- `b ⊗ m = b • (1 ⊗ m)`, and the Frobenius is semilinear along `ψ`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul _ b m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  have h := etaleModule_frobenius_oneTmul g hg M m
  rw [ModuleCat.ExtendScalars.oneTmul_apply] at h
  exact congrArg _ h

end TauCeti.Prismatic.FCrystal.OverPrism
