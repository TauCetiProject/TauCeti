/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.ExtendScalars.Square
public import TauCeti.RingTheory.Prismatic.FCrystal.OverPrism

/-!
# Base change of F-crystals over a prism

Let `f : A →+* B` be a morphism of commutative rings intertwining endomorphisms `φ` of `A` and
`ψ` of `B`, `f ∘ φ = ψ ∘ f`, and let `g : L →+* L'` be a morphism from an `A`-algebra `L` to a
`B`-algebra `L'` lying over `f`, `(B → L') ∘ f = g ∘ (A → L)`. For a map of prisms
`(A, I) → (B, J)` these are the map itself and the induced map `A[1/I] → B[1/J]`. An F-crystal
`M` over `(A, φ)` with coefficients in `L` then has a **base change**
(`TauCeti.Prismatic.FCrystal.OverPrism.baseChange`), an F-crystal over `(B, ψ)` with coefficients
in `L'` whose underlying module is `B ⊗_{A,f} M`, for F-crystals as in Bhatt and Scholze,
*Prismatic F-crystals*, Definition 4.1. Its linearized Frobenius
(`TauCeti.Prismatic.FCrystal.OverPrism.baseChangeLinearization`) is

`L' ⊗_{B,ψ} (B ⊗_{A,f} M) ≅ L' ⊗_{L,g} (L ⊗_{A,φ} M) ≅ L' ⊗_{L,g} (L ⊗_A M)
  ≅ L' ⊗_B (B ⊗_{A,f} M)`,

the middle isomorphism being the extension of scalars along `g` of the linearized Frobenius of
`M`, and the outer ones the identifications of both sides with `L' ⊗_A M` around commutative
squares of rings (`ModuleCat.extendScalarsSquareIso`). So the Frobenius of the base change sends
`b ⊗ m` to `ψ b • g_*(F m)`, where `g_* : L ⊗_A M → L' ⊗_B (B ⊗_{A,f} M)`, the comparison around
the square `(B → L') ∘ f = g ∘ (A → L)` precomposed with `x ↦ 1 ⊗ x`, sends `s ⊗ m` to
`g s ⊗ (1 ⊗ m)` (`TauCeti.Prismatic.FCrystal.OverPrism.baseChange_frobenius_tmul`).

The construction needs no hypothesis on `f` or `g` beyond the two commutative squares. In
particular `B` may be a ring in which the image of `I` is invertible, with `L' = B`. For
`B = A[1/I]^∧_p`, base change is the étale realisation of F-crystals. For the Breuil–Kisin prism
and Fontaine's ring `B = W(C♭)`, base change gives an étale `φ`-module over `W(C♭)`, whose
`φ`-fixed points give the associated Galois representation.

Base change is a functor lifting extension of scalars along the forgetful functors
(`TauCeti.Prismatic.FCrystal.OverPrism.baseChangeCompForgetIso`) and it preserves effectivity
(`TauCeti.Prismatic.FCrystal.OverPrism.IsEffective.baseChange`). There are comparison
isomorphisms for the identities and for composites, given on underlying modules by the identity
and composition isomorphisms of extension of scalars.

## Main definitions

* `TauCeti.Prismatic.FCrystal.OverPrism.baseChange f g hf hg`: base change along `f` and `g`, a
  functor `OverPrism φ L ⥤ OverPrism ψ L'`.
* `TauCeti.Prismatic.FCrystal.OverPrism.baseChangeLinearization`: its linearized Frobenius.
* `TauCeti.Prismatic.FCrystal.OverPrism.baseChangeCompForgetIso`: base change lifts extension of
  scalars `ModuleCat.extendScalars f`.
* `TauCeti.Prismatic.FCrystal.OverPrism.baseChangeId` and
  `TauCeti.Prismatic.FCrystal.OverPrism.baseChangeComp`: base change along the identities and
  along a composite.

## Main results

* `TauCeti.Prismatic.FCrystal.OverPrism.baseChange_frobenius_one_tmul` and
  `TauCeti.Prismatic.FCrystal.OverPrism.baseChange_frobenius_tmul`: the Frobenius of the base
  change.
* `TauCeti.Prismatic.FCrystal.OverPrism.map_baseChange_frobenius`: a module map out of a base
  change commutes with the Frobenii as soon as it does on the elements `1 ⊗ m`.
* `TauCeti.Prismatic.FCrystal.OverPrism.IsEffective.baseChange`: the base change of an effective
  F-crystal is effective.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), Definition 4.1.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.Prismatic.FCrystal.OverPrism

variable {A B : Type u} [CommRing A] [CommRing B] {φ : A →+* A} {ψ : B →+* B}
  {L L' : Type u} [CommRing L] [CommRing L'] [Algebra A L] [Algebra B L']
  (f : A →+* B) (g : L →+* L') (hf : f.comp φ = ψ.comp f)
  (hg : (algebraMap B L').comp f = g.comp (algebraMap A L))

include hf hg

/-- The commutative square of rings `(B → L') ∘ ψ ∘ f = g ∘ (A → L) ∘ φ` around which the source
`L' ⊗_{B,ψ} (B ⊗_{A,f} M)` of the linearized Frobenius of a base change is compared with
`L' ⊗_{L,g} (L ⊗_{A,φ} M)`. -/
private theorem baseChange_comm_frobenius :
    ((algebraMap B L').comp ψ).comp f = g.comp ((algebraMap A L).comp φ) := by
  rw [RingHom.comp_assoc, ← hf, ← RingHom.comp_assoc, hg, RingHom.comp_assoc]

/-- The linearized Frobenius of the base change of an F-crystal along `f` and `g`:
`L' ⊗_{B,ψ} (B ⊗_{A,f} M) ≅ L' ⊗_{L,g} (L ⊗_{A,φ} M) ≅ L' ⊗_{L,g} (L ⊗_A M)
  ≅ L' ⊗_B (B ⊗_{A,f} M)`,
the middle isomorphism being the extension of scalars along `g` of the linearized Frobenius of
`M`. -/
def baseChangeLinearization (M : OverPrism φ L) :
    (ModuleCat.extendScalars ((algebraMap B L').comp ψ)).obj
        ((ModuleCat.extendScalars f).obj M.carrier) ≅
      (ModuleCat.extendScalars (algebraMap B L')).obj ((ModuleCat.extendScalars f).obj M.carrier) :=
  (ModuleCat.extendScalarsSquareIso f ((algebraMap B L').comp ψ) ((algebraMap A L).comp φ) g
      (baseChange_comm_frobenius f g hf hg)).app M.carrier ≪≫
    (ModuleCat.extendScalars g).mapIso M.linearization ≪≫
      ((ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).app
        M.carrier).symm

/-- The linearized Frobenius of a base change is natural: the extension of scalars of a morphism
of F-crystals intertwines the linearized Frobenii of the base changes. -/
@[reassoc]
theorem baseChangeLinearization_hom_naturality {M N : OverPrism φ L} (α : M ⟶ N) :
    (ModuleCat.extendScalars ((algebraMap B L').comp ψ)).map
        ((ModuleCat.extendScalars f).map α.hom.hom) ≫ (baseChangeLinearization f g hf hg N).hom =
      (baseChangeLinearization f g hf hg M).hom ≫
        (ModuleCat.extendScalars (algebraMap B L')).map
          ((ModuleCat.extendScalars f).map α.hom.hom) := by
  -- Each of the three isomorphisms making up the linearization is natural.
  have n₁ := (ModuleCat.extendScalarsSquareIso f ((algebraMap B L').comp ψ)
    ((algebraMap A L).comp φ) g (baseChange_comm_frobenius f g hf hg)).hom.naturality α.hom.hom
  have n₂ := (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g
    hg).inv.naturality α.hom.hom
  simp only [Functor.comp_map, Functor.comp_obj] at n₁ n₂
  simp only [baseChangeLinearization, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
    Iso.symm_hom, Iso.app_inv, Category.assoc]
  rw [reassoc_of% n₁, ← Functor.map_comp_assoc, comm, Functor.map_comp_assoc, n₂]

/-- The linearized Frobenius of a base change sends `1 ⊗ (1 ⊗ m)` to `g_*(F m)`. -/
theorem baseChangeLinearization_hom_one_tmul (M : OverPrism φ L) (m : M.carrier) :
    (baseChangeLinearization f g hf hg M).hom
        (TensorProduct.tmul B
          (M := (ModuleCat.restrictScalars ((algebraMap B L').comp ψ)).obj (ModuleCat.of L' L'))
          (N := (ModuleCat.extendScalars f).obj M.carrier) (1 : L') ((1 : B) ⊗ₜ[A,f] m)) =
      (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
        M.carrier ((1 : L') ⊗ₜ[L,g] M.frobenius m) := by
  -- The square comparison sends `1 ⊗ (1 ⊗ m)` to `1 ⊗ (1 ⊗ m)`, and the extension of scalars of
  -- the linearization sends that to `1 ⊗ F m`.
  have h₁ := ModuleCat.extendScalarsSquareIso_hom_app_tmul f ((algebraMap B L').comp ψ)
    ((algebraMap A L).comp φ) g (baseChange_comm_frobenius f g hf hg) M.carrier 1 m
  refine congrArg ((ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g
    hg).inv.app M.carrier) ?_
  refine (congrArg ((ModuleCat.extendScalars g).map M.linearization.hom) h₁).trans ?_
  exact (ModuleCat.ExtendScalars.map_tmul g M.linearization.hom 1 _).trans
    (congrArg _ (frobenius_apply M m).symm)

/-- **Base change of F-crystals** along a morphism `f : A →+* B` with `f ∘ φ = ψ ∘ f` and a
morphism of coefficient algebras `g : L →+* L'` over `f`: the extension of scalars
`B ⊗_{A,f} M`, with linearized Frobenius
`TauCeti.Prismatic.FCrystal.OverPrism.baseChangeLinearization` and Frobenius
`b ⊗ m ↦ ψ b • g_*(F m)`. -/
@[expose] def baseChange : OverPrism φ L ⥤ OverPrism ψ L' where
  obj M := of ((ModuleCat.extendScalars f).obj M.carrier) (baseChangeLinearization f g hf hg M)
  map {M N} α := homMk ((ModuleCat.extendScalars f).map α.hom.hom) <| by
    rw [of_linearization, of_linearization]
    exact baseChangeLinearization_hom_naturality f g hf hg α
  -- `homMk` is not exposed, so its module map is read off with `homMk_hom_hom`.
  map_id M := hom_ext ((homMk_hom_hom _ _).trans ((ModuleCat.extendScalars f).map_id M.carrier))
  map_comp α β := hom_ext <| by
    refine (homMk_hom_hom _ _).trans (((ModuleCat.extendScalars f).map_comp _ _).trans ?_)
    exact Eq.symm (congrArg₂ (· ≫ ·) (homMk_hom_hom _ _) (homMk_hom_hom _ _))

/-- The underlying module of the base change is the extension of scalars `B ⊗_{A,f} M`. -/
@[simp]
theorem baseChange_obj_carrier (M : OverPrism φ L) :
    ((baseChange f g hf hg).obj M).carrier = (ModuleCat.extendScalars f).obj M.carrier := (rfl)

/-- The base change of a morphism is the extension of scalars of its underlying module map. -/
@[simp]
theorem baseChange_map_hom_hom {M N : OverPrism φ L} (α : M ⟶ N) :
    ((baseChange f g hf hg).map α).hom.hom = (ModuleCat.extendScalars f).map α.hom.hom :=
  homMk_hom_hom _ _

/-- The linearized Frobenius of the base change is
`TauCeti.Prismatic.FCrystal.OverPrism.baseChangeLinearization`. -/
@[simp]
theorem baseChange_obj_linearization (M : OverPrism φ L) :
    ((baseChange f g hf hg).obj M).linearization = baseChangeLinearization f g hf hg M :=
  of_linearization _ _

/-- The Frobenius of the base change sends `1 ⊗ m` to `g_*(F m)`. -/
theorem baseChange_frobenius_one_tmul (M : OverPrism φ L) (m : M.carrier) :
    ((baseChange f g hf hg).obj M).frobenius ((1 : B) ⊗ₜ[A,f] m) =
      (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
        M.carrier ((1 : L') ⊗ₜ[L,g] M.frobenius m) := by
  refine (frobenius_apply ((baseChange f g hf hg).obj M) _).trans ?_
  refine (DFunLike.congr_fun (congrArg (fun e ↦ ConcreteCategory.hom e.hom)
    (baseChange_obj_linearization f g hf hg M)) _).trans ?_
  exact baseChangeLinearization_hom_one_tmul f g hf hg M m

/-- The Frobenius of the base change sends `b ⊗ m` to `ψ b • g_*(F m)`. -/
@[simp]
theorem baseChange_frobenius_tmul (M : OverPrism φ L) (b : B) (m : M.carrier) :
    ((baseChange f g hf hg).obj M).frobenius (b ⊗ₜ[A,f] m) =
      algebraMap B L' (ψ b) •
        (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
          M.carrier ((1 : L') ⊗ₜ[L,g] M.frobenius m) := by
  -- `b ⊗ m = b • (1 ⊗ m)`, and the Frobenius is semilinear along `b ↦ ψ b`.
  refine (congrArg _ (ModuleCat.ExtendScalars.smul_one_tmul f b m).symm).trans ?_
  refine (map_smulₛₗ _ _ _).trans ?_
  exact congrArg _ (baseChange_frobenius_one_tmul f g hf hg M m)

/-- A module map out of a base change commutes with the Frobenii as soon as it does on the
elements `1 ⊗ m`, which span the base change. -/
theorem map_baseChange_frobenius {M : OverPrism φ L} {N : OverPrism ψ L'}
    (e : ((baseChange f g hf hg).obj M).carrier ⟶ N.carrier)
    (he : ∀ m : M.carrier,
      (ModuleCat.extendScalars (algebraMap B L')).map e
          (((baseChange f g hf hg).obj M).frobenius ((1 : B) ⊗ₜ[A,f] m)) =
        N.frobenius (e ((1 : B) ⊗ₜ[A,f] m)))
    (x : ((baseChange f g hf hg).obj M).carrier) :
    (ModuleCat.extendScalars (algebraMap B L')).map e
        (((baseChange f g hf hg).obj M).frobenius x) =
      N.frobenius (e x) := by
  -- Both sides are semilinear along `b ↦ ψ b`, so they agree once they do on a spanning set.
  refine LinearMap.congr_fun (LinearMap.ext_on_range
    (ModuleCat.ExtendScalars.span_range_oneTmul f M.carrier)
    (f := ((ModuleCat.extendScalars (algebraMap B L')).map e).hom ∘ₛₗ
      ((baseChange f g hf hg).obj M).frobenius)
    (g := N.frobenius ∘ₛₗ e.hom) fun m ↦ ?_) x
  rw [ModuleCat.ExtendScalars.oneTmul_apply]
  exact he m

/-- The base change of an effective F-crystal is effective: if the Frobenius of `M` has no poles,
neither has that of `B ⊗_{A,f} M`. -/
theorem IsEffective.baseChange {M : OverPrism φ L} (hM : M.IsEffective) :
    ((baseChange f g hf hg).obj M).IsEffective := by
  refine (isEffective_iff _).mpr fun x ↦ ?_
  induction x using TensorProduct.inductionOn with
  | tmul b m =>
    obtain ⟨m', hm'⟩ := (isEffective_iff M).mp hM m
    refine ⟨ψ b ⊗ₜ[A,f] m', ?_⟩
    -- `F (b ⊗ m) = ψ b • g_*(1 ⊗ (1 ⊗ m')) = ψ b ⊗ (1 ⊗ m') = 1 ⊗ (ψ b ⊗ m')`. The
    -- pure tensors are not type-correct at reducible transparency, so the steps are chained with
    -- `Eq.trans`.
    refine Eq.trans ?_ (baseChange_frobenius_tmul f g hf hg M b m).symm
    refine Eq.trans ?_ (congrArg (fun y ↦ algebraMap B L' (ψ b) •
      (ModuleCat.extendScalarsSquareIso f (algebraMap B L') (algebraMap A L) g hg).inv.app
        M.carrier ((1 : L') ⊗ₜ[L,g] y)) hm')
    refine Eq.trans ?_ (congrArg (algebraMap B L' (ψ b) • ·)
      (ModuleCat.extendScalarsSquareIso_inv_app_one_tmul_tmul f (algebraMap B L')
        (algebraMap A L) g hg M.carrier 1 m').symm)
    refine Eq.trans ?_ (congrArg (fun s ↦ algebraMap B L' (ψ b) •
      TensorProduct.tmul B
        (M := (ModuleCat.restrictScalars (algebraMap B L')).obj (ModuleCat.of L' L'))
        (N := (ModuleCat.extendScalars f).obj M.carrier) s ((1 : B) ⊗ₜ[A,f] m')) g.map_one).symm
    refine Eq.trans ?_ (ModuleCat.ExtendScalars.smul_one_tmul (algebraMap B L')
      (M := (ModuleCat.extendScalars f).obj M.carrier) _ _).symm
    refine Eq.trans ?_ (ModuleCat.ExtendScalars.one_tmul_smul (algebraMap B L')
      ((ModuleCat.extendScalars f).obj M.carrier) (ψ b) ((1 : B) ⊗ₜ[A,f] m'))
    exact congrArg (fun y : (ModuleCat.extendScalars f).obj M.carrier ↦
      (1 : L') ⊗ₜ[B,algebraMap B L'] y) (ModuleCat.ExtendScalars.smul_one_tmul f (ψ b) m').symm
  | add x y hx hy =>
    obtain ⟨x', hx'⟩ := hx
    obtain ⟨y', hy'⟩ := hy
    exact ⟨x' + y', (TensorProduct.tmul_add (R := B)
      (M := (ModuleCat.restrictScalars (algebraMap B L')).obj (ModuleCat.of L' L'))
      (N := (ModuleCat.extendScalars f).obj M.carrier) (1 : L') x' y').trans
      ((congrArg₂ (· + ·) hx' hy').trans (map_add _ _ _).symm)⟩

/-- Base change lifts extension of scalars along the forgetful functors. -/
def baseChangeCompForgetIso :
    baseChange f g hf hg ⋙ forget ψ L' ≅ forget φ L ⋙ ModuleCat.extendScalars f :=
  NatIso.ofComponents (fun M ↦ Iso.refl ((ModuleCat.extendScalars f).obj M.carrier))
    fun _ ↦ (Category.comp_id _).trans ((homMk_hom_hom _ _).trans (Category.id_comp _).symm)

/-- The components of `baseChangeCompForgetIso` are identities. -/
@[simp]
theorem baseChangeCompForgetIso_hom_app (M : OverPrism φ L) :
    (baseChangeCompForgetIso f g hf hg).hom.app M =
      𝟙 ((ModuleCat.extendScalars f).obj M.carrier) := (rfl)

/-- The inverse components of `baseChangeCompForgetIso` are identities. -/
@[simp]
theorem baseChangeCompForgetIso_inv_app (M : OverPrism φ L) :
    (baseChangeCompForgetIso f g hf hg).inv.app M =
      𝟙 ((ModuleCat.extendScalars f).obj M.carrier) := (rfl)

omit hf hg

section Functoriality

variable (φ L) in
/-- **Base change along the identities is the identity**: `A ⊗_A M ≅ M`. -/
def baseChangeId :
    baseChange (φ := φ) (ψ := φ) (RingHom.id A) (RingHom.id L)
        ((RingHom.id_comp φ).trans (RingHom.comp_id φ).symm)
        ((RingHom.comp_id (algebraMap A L)).trans (RingHom.id_comp (algebraMap A L)).symm) ≅
      𝟭 (OverPrism φ L) :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius ((ModuleCat.extendScalarsId A).app M.carrier)
      (map_baseChange_frobenius (RingHom.id A) (RingHom.id L) _ _ _ fun m ↦ by
        -- Both sides are `F m`.
        refine (congrArg ((ModuleCat.extendScalars (algebraMap A L)).map
          ((ModuleCat.extendScalarsId A).hom.app M.carrier))
            (baseChange_frobenius_one_tmul (RingHom.id A) (RingHom.id L) _ _ M m)).trans ?_
        refine (ConcreteCategory.congr_hom
          (ModuleCat.extendScalarsSquareIso_id_inv_app (algebraMap A L) M.carrier)
            ((1 : L) ⊗ₜ[L,RingHom.id L] M.frobenius m)).trans ?_
        refine (ModuleCat.extendScalarsId_hom_app_one_tmul _ (M.frobenius m)).trans ?_
        exact (congrArg M.frobenius (ModuleCat.extendScalarsId_hom_app_one_tmul M.carrier m)).symm))
    fun α ↦ hom_ext <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        baseChange_map_hom_hom, Functor.id_map]
      -- The carriers of the base changes are only definitionally extensions of scalars, so
      -- `isoMkOfFrobenius_hom_hom_hom` is applied with `congrArg` rather than `simp`.
      refine (congrArg (_ ≫ ·) (isoMkOfFrobenius_hom_hom_hom _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (isoMkOfFrobenius_hom_hom_hom _ _)).symm
      exact (ModuleCat.extendScalarsId A).hom.naturality α.hom.hom

/-- The components of `baseChangeId` are those of `ModuleCat.extendScalarsId`. -/
@[simp]
theorem baseChangeId_hom_app_hom_hom (M : OverPrism φ L) :
    ((baseChangeId φ L).hom.app M).hom.hom = (ModuleCat.extendScalarsId A).hom.app M.carrier :=
  isoMkOfFrobenius_hom_hom_hom _ _

/-- The inverse components of `baseChangeId` are those of `ModuleCat.extendScalarsId`. -/
@[simp]
theorem baseChangeId_inv_app_hom_hom (M : OverPrism φ L) :
    ((baseChangeId φ L).inv.app M).hom.hom = (ModuleCat.extendScalarsId A).inv.app M.carrier :=
  isoMkOfFrobenius_inv_hom_hom _ _

section Comp

variable {C : Type u} [CommRing C] {χ : C →+* C} {L'' : Type u} [CommRing L''] [Algebra C L'']
  (f₁ : A →+* B) (g₁ : L →+* L') (hf₁ : f₁.comp φ = ψ.comp f₁)
  (hg₁ : (algebraMap B L').comp f₁ = g₁.comp (algebraMap A L))
  (f₂ : B →+* C) (g₂ : L' →+* L'') (hf₂ : f₂.comp ψ = χ.comp f₂)
  (hg₂ : (algebraMap C L'').comp f₂ = g₂.comp (algebraMap B L'))

/-- **Base change along a composite is the composite of the base changes**:
`C ⊗_A M ≅ C ⊗_B (B ⊗_A M)`. -/
def baseChangeComp :
    baseChange (φ := φ) (ψ := χ) (f₂.comp f₁) (g₂.comp g₁)
        (by rw [RingHom.comp_assoc, hf₁, ← RingHom.comp_assoc, hf₂, RingHom.comp_assoc])
        (by rw [← RingHom.comp_assoc, hg₂, RingHom.comp_assoc, hg₁, RingHom.comp_assoc]) ≅
      baseChange f₁ g₁ hf₁ hg₁ ⋙ baseChange f₂ g₂ hf₂ hg₂ :=
  NatIso.ofComponents
    (fun M ↦ isoMkOfFrobenius ((ModuleCat.extendScalarsComp f₁ f₂).app M.carrier)
      (map_baseChange_frobenius (f₂.comp f₁) (g₂.comp g₁) _ _ _ fun m ↦ by
        -- Both sides are `g_*(1 ⊗ g_*(1 ⊗ F m))`.
        refine (congrArg ((ModuleCat.extendScalars (algebraMap C L'')).map
          ((ModuleCat.extendScalarsComp f₁ f₂).hom.app M.carrier))
            (baseChange_frobenius_one_tmul (f₂.comp f₁) (g₂.comp g₁) _ _ M m)).trans ?_
        refine (ConcreteCategory.congr_hom
          (ModuleCat.extendScalarsSquareIso_comp_inv_app f₁ f₂ g₁ g₂ (algebraMap A L)
            (algebraMap B L') (algebraMap C L'') hg₁ hg₂ M.carrier)
              ((1 : L'') ⊗ₜ[L,g₂.comp g₁] M.frobenius m)).trans ?_
        refine (congrArg (fun y ↦ (ModuleCat.extendScalarsSquareIso f₂ (algebraMap C L'')
            (algebraMap B L') g₂ hg₂).inv.app ((ModuleCat.extendScalars f₁).obj M.carrier)
              ((ModuleCat.extendScalars g₂).map ((ModuleCat.extendScalarsSquareIso f₁
                (algebraMap B L') (algebraMap A L) g₁ hg₁).inv.app M.carrier) y))
          (ModuleCat.extendScalarsComp_hom_app_one_tmul g₁ g₂ _ (M.frobenius m))).trans ?_
        refine (congrArg (fun y ↦ (ModuleCat.extendScalarsSquareIso f₂ (algebraMap C L'')
            (algebraMap B L') g₂ hg₂).inv.app ((ModuleCat.extendScalars f₁).obj M.carrier)
              ((1 : L'') ⊗ₜ[L',g₂] y))
          (baseChange_frobenius_one_tmul f₁ g₁ hf₁ hg₁ M m).symm).trans ?_
        refine (baseChange_frobenius_one_tmul f₂ g₂ hf₂ hg₂ ((baseChange f₁ g₁ hf₁ hg₁).obj M)
          ((1 : B) ⊗ₜ[A,f₁] m)).symm.trans ?_
        exact congrArg _ (ModuleCat.extendScalarsComp_hom_app_one_tmul f₁ f₂ M.carrier m).symm))
    fun α ↦ hom_ext <| by
      simp only [ObjectProperty.FullSubcategory.comp_hom, Inserter.comp_hom,
        baseChange_map_hom_hom, Functor.comp_map]
      -- As in `baseChangeId`, `isoMkOfFrobenius_hom_hom_hom` is applied with `congrArg`.
      refine (congrArg (_ ≫ ·) (isoMkOfFrobenius_hom_hom_hom _ _)).trans ?_
      refine Eq.trans ?_ (congrArg (· ≫ _) (isoMkOfFrobenius_hom_hom_hom _ _)).symm
      exact (ModuleCat.extendScalarsComp f₁ f₂).hom.naturality α.hom.hom

/-- The components of `baseChangeComp` are those of `ModuleCat.extendScalarsComp`. -/
@[simp]
theorem baseChangeComp_hom_app_hom_hom (M : OverPrism φ L) :
    ((baseChangeComp f₁ g₁ hf₁ hg₁ f₂ g₂ hf₂ hg₂).hom.app M).hom.hom =
      (ModuleCat.extendScalarsComp f₁ f₂).hom.app M.carrier :=
  isoMkOfFrobenius_hom_hom_hom _ _

/-- The inverse components of `baseChangeComp` are those of `ModuleCat.extendScalarsComp`. -/
@[simp]
theorem baseChangeComp_inv_app_hom_hom (M : OverPrism φ L) :
    ((baseChangeComp f₁ g₁ hf₁ hg₁ f₂ g₂ hf₂ hg₂).inv.app M).hom.hom =
      (ModuleCat.extendScalarsComp f₁ f₂).inv.app M.carrier :=
  isoMkOfFrobenius_inv_hom_hom _ _

end Comp

end Functoriality

end TauCeti.Prismatic.FCrystal.OverPrism
