/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.FrobeniusModuleCat.Dual
public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Dual
public import TauCeti.RingTheory.Prismatic.FCrystal.FrobeniusModule

/-!
# The dual of an F-crystal over a prism

Let `A` be a commutative ring with an endomorphism `φ` and `L` an `A`-algebra; for a prism
`(A, I)` with Frobenius `φ`, `L = A[1/I]`. An F-crystal `M` over `(A, φ)` with coefficients in `L`
is a finite projective `A`-module with an isomorphism `φ_M : L ⊗_{A,φ} M ≅ L ⊗_A M`. Its dual
module `M^∨ = Hom_A(M, A)` is finite projective, and extension of scalars along any `f : A →+* L`
commutes with duals, `L ⊗_{A,f} M^∨ ≅ (L ⊗_{A,f} M)^∨` (`ModuleCat.extendScalarsDualIso`). The
**dual F-crystal** `M^∨` (`TauCeti.Prismatic.FCrystal.OverPrism.dual`) has the inverse transpose
of `φ_M` as linearization,

`L ⊗_{A,φ} M^∨ ≅ (L ⊗_{A,φ} M)^∨ ≅ (L ⊗_A M)^∨ ≅ L ⊗_A M^∨`, `λ ↦ λ ∘ φ_M⁻¹`.

Equivalently, its Frobenius `F^∨ : M^∨ → L ⊗_A M^∨` is characterized by
`⟨F^∨ f, F m⟩ = φ (f m)` (`TauCeti.Prismatic.FCrystal.OverPrism.eq_dual_frobenius_iff`). Over the
Breuil–Kisin prism `(𝔖, (E))` this is the dual `𝔐^∨` of a Breuil–Kisin module, with the inverse
transpose Frobenius.

For a ring homomorphism `g : L →+* B` intertwining `φ` with an endomorphism `ψ` of `B` on the image
of `A`, the étale Frobenius module `B ⊗_A M^∨` of the dual is the dual of the étale Frobenius module
`B ⊗_A M` (`TauCeti.Prismatic.FCrystal.OverPrism.etaleModuleDualIso`).

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.dual`: the dual of an F-crystal.
* `TauCeti.Prismatic.FCrystal.OverPrism.dualMap`: the transpose `α^∨ : N^∨ → M^∨` of a morphism.
* `TauCeti.Prismatic.FCrystal.OverPrism.etaleModuleDualIso`: the isomorphism between the étale
  Frobenius module of `M^∨` and the dual of that of `M`.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.extendScalarsDualIso_hom_dual_linearization_hom`: the
  linearization of `M^∨` is the inverse transpose of that of `M`.
* `TauCeti.Prismatic.FCrystal.OverPrism.extendScalarsDualIso_hom_dual_frobenius_frobenius` and
  `TauCeti.Prismatic.FCrystal.OverPrism.eq_dual_frobenius_iff`: `⟨F^∨ f, F m⟩ = φ (f m)`, and this
  characterizes the Frobenius of `M^∨`.
* `TauCeti.Prismatic.FCrystal.OverPrism.dualMap_id` and
  `TauCeti.Prismatic.FCrystal.OverPrism.dualMap_comp`: the transpose is contravariantly functorial.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), §4.
* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Convention 1.5.1.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

variable {A L : Type u} [CommRing A] [CommRing L] [Algebra A L] {φ : A →+* A}

section Dual

variable (M : OverPrism φ L)

/-- The **dual** of an F-crystal `M`: the dual module `M^∨ = Hom_A(M, A)`, with the inverse
transpose of the linearized Frobenius of `M`. -/
@[expose] def dual : OverPrism φ L :=
  of (ModuleCat.of A (Module.Dual A M.carrier))
    (ModuleCat.extendScalarsDualIso _ M.carrier ≪≫
      M.linearization.toLinearEquiv.dualMap.symm.toModuleIso ≪≫
      (ModuleCat.extendScalarsDualIso _ M.carrier).symm)

/-- The underlying module of the dual is the module of linear forms. -/
@[simp] theorem dual_carrier : M.dual.carrier = ModuleCat.of A (Module.Dual A M.carrier) := (rfl)

/-- The linearized Frobenius of the dual is the inverse transpose of that of `M`. -/
@[simp]
theorem extendScalarsDualIso_hom_dual_linearization_hom
    (x : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj
      (ModuleCat.of A (Module.Dual A M.carrier)))
    (y : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj M.carrier) :
    (ModuleCat.extendScalarsDualIso (algebraMap A L) M.carrier).hom (M.dual.linearization.hom x)
        (M.linearization.hom y) =
      (ModuleCat.extendScalarsDualIso ((algebraMap A L).comp φ) M.carrier).hom x y := by
  have hl : M.dual.linearization = ModuleCat.extendScalarsDualIso _ M.carrier ≪≫
      M.linearization.toLinearEquiv.dualMap.symm.toModuleIso ≪≫
        (ModuleCat.extendScalarsDualIso _ M.carrier).symm :=
    of_linearization _ _
  -- The carrier of `M.dual` is the module of linear forms only by unfolding `dual`, so `x` does
  -- not have the type of the source of `hl` syntactically, and `rw [hl]` cannot find
  -- `M.dual.linearization` in the goal. The motive is given explicitly instead.
  refine (congrArg (fun e : (ModuleCat.extendScalars ((algebraMap A L).comp φ)).obj
      (ModuleCat.of A (Module.Dual A M.carrier)) ≅ (ModuleCat.extendScalars (algebraMap A L)).obj
        (ModuleCat.of A (Module.Dual A M.carrier)) ↦
    (ModuleCat.extendScalarsDualIso (algebraMap A L) M.carrier).hom (e.hom x)
      (M.linearization.hom y)) hl).trans ?_
  simp

/-- The Frobenius of the dual pairs with the Frobenius of `M` through `φ`:
`⟨F^∨ f, F m⟩ = φ (f m)`. -/
@[simp]
theorem extendScalarsDualIso_hom_dual_frobenius_frobenius (f : Module.Dual A M.carrier)
    (m : M.carrier) :
    (ModuleCat.extendScalarsDualIso (algebraMap A L) M.carrier).hom (M.dual.frobenius f)
        (M.frobenius m) = algebraMap A L (φ (f m)) := by
  -- The carrier of `M.dual` is the module of linear forms by definition, so the Frobenius of the
  -- dual is rewritten with `Eq.trans`.
  refine (congrArg₂ (fun u v ↦ (ModuleCat.extendScalarsDualIso (algebraMap A L) M.carrier).hom u v)
    (M.dual.frobenius_apply f) (M.frobenius_apply m)).trans ?_
  refine (M.extendScalarsDualIso_hom_dual_linearization_hom _ _).trans ?_
  exact (ModuleCat.extendScalarsDualIso_hom_tmul_tmul _ M.carrier 1 1 f m).trans (by simp)

/-- The Frobenius of the dual is characterized by its pairing with the Frobenius of `M`, whose
image spans `L ⊗_A M`. -/
theorem eq_dual_frobenius_iff {f : Module.Dual A M.carrier}
    {x : (ModuleCat.extendScalars (algebraMap A L)).obj
      (ModuleCat.of A (Module.Dual A M.carrier))} :
    x = M.dual.frobenius f ↔ ∀ m, (ModuleCat.extendScalarsDualIso (algebraMap A L) M.carrier).hom x
      (M.frobenius m) = algebraMap A L (φ (f m)) := by
  refine ⟨fun h m ↦ h ▸ M.extendScalarsDualIso_hom_dual_frobenius_frobenius f m, fun h ↦ ?_⟩
  refine (ModuleCat.extendScalarsDualIso (algebraMap A L) M.carrier).toLinearEquiv.injective
    (LinearMap.ext_on_range M.span_range_frobenius fun m ↦ ?_)
  exact (h m).trans (M.extendScalarsDualIso_hom_dual_frobenius_frobenius f m).symm

section DualMap

variable {M} {N P : OverPrism φ L}

/-- The **transpose** `α^∨ : N^∨ → M^∨`, `f ↦ f ∘ α`, of a morphism of F-crystals `α : M ⟶ N`. It
commutes with the Frobenii because `⟨F^∨ f, F (α m)⟩ = φ (f (α m))`. -/
def dualMap (α : M ⟶ N) : N.dual ⟶ M.dual :=
  homMkOfFrobenius (ModuleCat.ofHom α.hom.hom.hom.dualMap) fun f ↦ by
    refine (M.eq_dual_frobenius_iff).2 fun m ↦ ?_
    -- `⟨(L ⊗ α^∨) (F^∨ f), F m⟩ = ⟨F^∨ f, (L ⊗ α) (F m)⟩ = ⟨F^∨ f, F (α m)⟩ = φ (f (α m))`.
    refine (ModuleCat.extendScalarsDualIso_hom_map_dualMap _ α.hom.hom _ _).trans ?_
    rw [map_frobenius]
    exact N.extendScalarsDualIso_hom_dual_frobenius_frobenius f _

/-- The underlying module map of the transpose is the transpose of linear maps. -/
@[simp]
theorem dualMap_hom_hom (α : M ⟶ N) :
    (dualMap α).hom.hom = ModuleCat.ofHom α.hom.hom.hom.dualMap :=
  homMkOfFrobenius_hom_hom _ _

variable (M) in
/-- The transpose of the identity is the identity. -/
@[simp]
theorem dualMap_id : dualMap (𝟙 M) = 𝟙 M.dual :=
  hom_ext <| by rw [dualMap_hom_hom]; rfl

/-- The transpose reverses composition. -/
@[simp]
theorem dualMap_comp (α : M ⟶ N) (β : N ⟶ P) : dualMap (α ≫ β) = dualMap β ≫ dualMap α :=
  hom_ext <| by
    simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom, dualMap_hom_hom]
    rfl

end DualMap

end Dual

section EtaleModule

variable {B : Type u} [CommRing B] {ψ : B →+* B} (g : L →+* B)
  (hg : (g.comp (algebraMap A L)).comp φ = ψ.comp (g.comp (algebraMap A L))) (M : OverPrism φ L)

/-- The Frobenii of the étale Frobenius modules of `M^∨` and `M` pair through `ψ`. -/
private theorem etaleModule_dual_pairing
    (x : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.dual.carrier)
    (y : (ModuleCat.extendScalars (g.comp (algebraMap A L))).obj M.carrier) :
    (ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier).hom
        (((etaleModule g hg).obj M.dual).frobenius x) (((etaleModule g hg).obj M).frobenius y) =
      ψ ((ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier).hom x y) := by
  set D := ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier
  set F := ((etaleModule g hg).obj M).frobenius
  set F' := ((etaleModule g hg).obj M.dual).frobenius
  -- Both sides are `ψ`-semilinear in `x`, and then in `y`, so it suffices to take `x = 1 ⊗ f`
  -- and `y = 1 ⊗ m`. The carriers of the étale Frobenius modules are the extensions of scalars
  -- only by unfolding `etaleModule`, so the reductions are stated for semilinear maps.
  suffices hy : ∀ y, D.hom.hom.flip (F y) ∘ₛₗ F' = ψ.toSemilinearMap ∘ₛₗ D.hom.hom.flip y from
    LinearMap.congr_fun (hy y) x
  intro y
  refine LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul _ M.dual.carrier)
    fun (f : Module.Dual A M.carrier) ↦ ?_
  suffices h : (D.hom (F' (ModuleCat.ExtendScalars.oneTmul _ M.dual.carrier f)) :
      Module.Dual B _) ∘ₛₗ F =
        ψ.toSemilinearMap ∘ₛₗ (D.hom (ModuleCat.ExtendScalars.oneTmul _ M.dual.carrier f)) from
    LinearMap.congr_fun h y
  refine LinearMap.ext_on_range (ModuleCat.ExtendScalars.span_range_oneTmul _ M.carrier)
    fun m ↦ ?_
  refine (congrArg₂ (fun u v ↦ D.hom u v) (etaleModule_frobenius_oneTmul g hg M.dual f)
    (etaleModule_frobenius_oneTmul g hg M m)).trans ?_
  refine (ModuleCat.extendScalarsDualIso_hom_mapRingHom _ M.carrier g rfl _ _).trans ?_
  refine (congrArg g (M.extendScalarsDualIso_hom_dual_frobenius_frobenius f m)).trans ?_
  refine (RingHom.congr_fun hg (f m)).trans ?_
  exact congrArg ψ (ModuleCat.extendScalarsDualIso_hom_oneTmul_oneTmul _ M.carrier f m).symm

/-- **The étale Frobenius module of the dual is the dual of the étale Frobenius module**:
`B ⊗_A M^∨ ≅ (B ⊗_A M)^∨`, compatibly with the Frobenii. -/
def etaleModuleDualIso : (etaleModule g hg).obj M.dual ≅ ((etaleModule g hg).obj M).dual :=
  FrobeniusModuleCat.isoMkOfFrobenius
    (ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier) fun x ↦ by
      rw [FrobeniusModuleCat.frobenius_dual]
      exact (FrobeniusModuleCat.eq_dualFrobenius_iff _).2 (etaleModule_dual_pairing g hg M x)

/-- On underlying modules, `etaleModuleDualIso` is `B ⊗_A M^∨ ≅ (B ⊗_A M)^∨`. -/
@[simp]
theorem etaleModuleDualIso_hom_hom_f :
    (etaleModuleDualIso g hg M).hom.hom.f =
      (ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier).hom :=
  FrobeniusModuleCat.isoMkOfFrobenius_hom_hom_f _ _

/-- On underlying modules, the inverse of `etaleModuleDualIso` is `(B ⊗_A M)^∨ ≅ B ⊗_A M^∨`. -/
@[simp]
theorem etaleModuleDualIso_inv_hom_f :
    (etaleModuleDualIso g hg M).inv.hom.f =
      (ModuleCat.extendScalarsDualIso (g.comp (algebraMap A L)) M.carrier).inv :=
  FrobeniusModuleCat.isoMkOfFrobenius_inv_hom_f _ _

end EtaleModule

end TauCeti.Prismatic.FCrystal.OverPrism
