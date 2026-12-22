/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.KisinModule.Basic
public import TauCeti.RingTheory.Prismatic.FCrystal.OverPrism

/-!
# Kisin modules are effective F-crystals

Let `S` be a commutative ring with an endomorphism `σ`, let `E ∈ S`, and let `L` be an
`S`-algebra in which `E` becomes a unit, such as `S[1/E]`. A Kisin module `M` of finite `E`-height
(`TauCeti.KisinModule σ E`) is an F-crystal over `(S, σ)` with coefficients in `L`
(`TauCeti.KisinModule.toOverPrism`): its Frobenius is `m ↦ 1 ⊗ φ m`, and the linearization
`L ⊗_{S,σ} M → L ⊗_S M`, `s ⊗ m ↦ s • (1 ⊗ φ m)`, is an isomorphism. It is surjective because
`E ^ h` kills the cokernel of `S ⊗_{S,σ} M → M` and `E` is a unit of `L`, and hence bijective, a
surjective map between free `L`-modules of the same finite rank. The F-crystal is effective
(`TauCeti.KisinModule.isEffective_toOverPrism`).

Over the Breuil–Kisin prism `(W(k)⟦u⟧, (E))` with `L = W(k)⟦u⟧[1/E]` this realises Kisin's modules
of finite `E`-height as Breuil–Kisin modules whose Frobenius has no poles.

This construction is a functor (`TauCeti.KisinModule.toOverPrismFunctor`), faithful, and full
when `S → L` is injective (for `L = S[1/E]`: when `E` is a non-zero-divisor). Then a linear map
between Kisin modules commutes with the Frobenii as soon as it does after extending scalars to `L`,
because `M → L ⊗_S M` is injective for the free module `M`.

## Main definitions

* `TauCeti.KisinModule.toOverPrism`: the F-crystal of a Kisin module.
* `TauCeti.KisinModule.toOverPrismFunctor`: the functor from Kisin modules to F-crystals.

## Main results

* `TauCeti.KisinModule.bijective_linearization_toOverPrismFrobenius`: the linearization
  `L ⊗_{S,σ} M → L ⊗_S M` of `m ↦ 1 ⊗ φ m` is bijective.
* `TauCeti.KisinModule.isEffective_toOverPrism`: the F-crystal of a Kisin module is effective.
* `TauCeti.KisinModule.toOverPrismFunctor_full`: for injective `S → L` the functor is full; it
  is always faithful.

## References

* B. Bhatt and P. Scholze, *Prismatic F-crystals and crystalline Galois representations*,
  Camb. J. Math. 11 (2023), Definition 4.1 and Example 4.3.
* M. Kisin, *Crystalline representations and F-crystals*, in *Algebraic geometry and number
  theory*, Progr. Math. 253 (2006), §2.1.3.
-/

public section

noncomputable section

open CategoryTheory
open scoped ChangeOfRings

universe u

namespace TauCeti.KisinModule

open Prismatic.FCrystal

variable {S : Type u} [CommRing S] {σ : S →+* S} {E : S} (L : Type u) [CommRing L] [Algebra S L]

/-- The Frobenius `m ↦ 1 ⊗ φ m` of the F-crystal of a Kisin module, with values in `L ⊗_S M`. -/
def toOverPrismFrobenius (M : KisinModule σ E) :
    M.toModuleCat →ₛₗ[(algebraMap S L).comp σ]
      (ModuleCat.extendScalars (algebraMap S L)).obj M.toModuleCat :=
  letI : RingHomCompTriple σ (algebraMap S L) ((algebraMap S L).comp σ) := ⟨rfl⟩
  (ModuleCat.ExtendScalars.oneTmul (algebraMap S L) M.toModuleCat).comp M.frobenius

@[simp]
theorem toOverPrismFrobenius_apply (M : KisinModule σ E) (m : M) :
    M.toOverPrismFrobenius L m =
      ModuleCat.ExtendScalars.oneTmul (algebraMap S L) M.toModuleCat (M.frobenius m) :=
  (rfl)

variable {L}

/-- The elements `1 ⊗ m` lie in the `L`-span of the elements `1 ⊗ φ m` once `E` is a unit of `L`:
`E ^ h • m` is an `S`-linear combination of elements `φ m'`. -/
private theorem oneTmul_mem_span_range_toOverPrismFrobenius (hE : IsUnit (algebraMap S L E))
    (M : KisinModule σ E) (m : M) :
    ModuleCat.ExtendScalars.oneTmul (algebraMap S L) M.toModuleCat m ∈
      Submodule.span L (Set.range (M.toOverPrismFrobenius L)) := by
  set P := Submodule.span L (Set.range (M.toOverPrismFrobenius L))
  obtain ⟨h, hM⟩ := M.exists_hasHeightLE
  -- `m ↦ 1 ⊗ m` carries the `S`-span of the image of `φ` into `P`.
  have hspan (x : M) (hx : x ∈ Submodule.span S (Set.range M.frobenius)) :
      ModuleCat.ExtendScalars.oneTmul (algebraMap S L) M.toModuleCat x ∈ P := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨y, rfl⟩ := hx
      exact Submodule.subset_span ⟨y, rfl⟩
    | zero => simp
    | add x y _ _ hx hy => simpa using P.add_mem hx hy
    | smul s x _ hx => simpa using P.smul_mem (algebraMap S L s) hx
  have hm := hspan _ (LinearMap.hasHeightLE_iff.mp hM m)
  rw [map_smulₛₗ, map_pow] at hm
  exact (P.smul_mem_iff' (hE.pow h).unit).mp hm

/-- The linearization `L ⊗_{S,σ} M → L ⊗_S M`, `s ⊗ m ↦ s • (1 ⊗ φ m)`, of the Frobenius of a
Kisin module is bijective when `E` is a unit of `L`. -/
theorem bijective_linearization_toOverPrismFrobenius (hE : IsUnit (algebraMap S L E))
    (M : KisinModule σ E) :
    Function.Bijective ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm
      (M.toOverPrismFrobenius L)).hom := by
  set g := ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm
    (M.toOverPrismFrobenius L)).hom
  have hsurj : Function.Surjective g := by
    rw [← LinearMap.range_eq_top, ModuleCat.range_extendScalarsHomEquivSemilinearMap_symm,
      eq_top_iff, ← ModuleCat.ExtendScalars.span_range_oneTmul (algebraMap S L) M.toModuleCat,
      Submodule.span_le]
    rintro _ ⟨m, rfl⟩
    exact oneTmul_mem_span_range_toOverPrismFrobenius hE M m
  -- Source and target are free over `L` on the bases `1 ⊗ bᵢ`: precomposing `g` with the
  -- identification of bases gives a surjective, hence injective, endomorphism of `L ⊗_S M`.
  let b := Module.Free.chooseBasis S M
  let e := (ModuleCat.ExtendScalars.basis (algebraMap S L) b).equiv
    (ModuleCat.ExtendScalars.basis ((algebraMap S L).comp σ) b) (Equiv.refl _)
  have hinj := OrzechProperty.injective_of_surjective_endomorphism (g ∘ₗ e.toLinearMap)
    (by simpa using hsurj.comp e.surjective)
  refine ⟨fun x y hxy ↦ e.symm.injective (hinj ?_), hsurj⟩
  simpa using hxy

/-- The linearization `L ⊗_{S,σ} M → L ⊗_S M` of `m ↦ 1 ⊗ φ m` is an isomorphism when `E` is a
unit of `L`. -/
theorem isIso_linearization_toOverPrismFrobenius (hE : IsUnit (algebraMap S L E))
    (M : KisinModule σ E) :
    IsIso ((ModuleCat.extendScalarsHomEquivSemilinearMap _ _ _).symm
      (M.toOverPrismFrobenius L)) :=
  (ConcreteCategory.isIso_iff_bijective _).mpr
    (bijective_linearization_toOverPrismFrobenius hE M)

/-- A morphism of Kisin modules intertwines the Frobenii `m ↦ 1 ⊗ φ m`. -/
theorem map_toOverPrismFrobenius {M N : KisinModule σ E} (f : M ⟶ N) (m : M) :
    (ModuleCat.extendScalars (algebraMap S L)).map (ModuleCat.ofHom f.hom)
        (M.toOverPrismFrobenius L m) =
      N.toOverPrismFrobenius L (f.hom m) := by
  rw [toOverPrismFrobenius_apply, toOverPrismFrobenius_apply, ModuleCat.ExtendScalars.map_oneTmul,
    ModuleCat.hom_ofHom, Hom.hom_frobenius]

/-- The **F-crystal of a Kisin module** over `(S, σ)` with coefficients in an `S`-algebra `L` in
which `E` is a unit: the module `M` with Frobenius `m ↦ 1 ⊗ φ m`. -/
@[expose] def toOverPrism (hE : IsUnit (algebraMap S L E)) (M : KisinModule σ E) :
    OverPrism σ L :=
  haveI := isIso_linearization_toOverPrismFrobenius hE M
  OverPrism.ofFrobenius M.toModuleCat (M.toOverPrismFrobenius L)

@[simp]
theorem toOverPrism_carrier (hE : IsUnit (algebraMap S L E)) (M : KisinModule σ E) :
    (M.toOverPrism hE).carrier = M.toModuleCat :=
  (rfl)

@[simp]
theorem toOverPrism_frobenius (hE : IsUnit (algebraMap S L E)) (M : KisinModule σ E) :
    (M.toOverPrism hE).frobenius = M.toOverPrismFrobenius L :=
  haveI := isIso_linearization_toOverPrismFrobenius hE M
  OverPrism.frobenius_ofFrobenius _ _

/-- The F-crystal of a Kisin module is effective: its Frobenius `m ↦ 1 ⊗ φ m` has no poles. -/
theorem isEffective_toOverPrism (hE : IsUnit (algebraMap S L E)) (M : KisinModule σ E) :
    (M.toOverPrism hE).IsEffective := by
  have := isIso_linearization_toOverPrismFrobenius hE M
  unfold toOverPrism
  rw [OverPrism.isEffective_ofFrobenius_iff]
  exact fun m ↦ ⟨M.frobenius m, rfl⟩

variable (σ L) in
/-- The functor from Kisin modules to F-crystals over `(S, σ)` with coefficients in an `S`-algebra
`L` in which `E` is a unit, sending a linear map `f` to `f`. -/
@[expose] def toOverPrismFunctor (hE : IsUnit (algebraMap S L E)) :
    KisinModule σ E ⥤ OverPrism σ L where
  obj M := M.toOverPrism hE
  map {M N} f := OverPrism.homMkOfFrobenius (M := M.toOverPrism hE) (N := N.toOverPrism hE)
    (ModuleCat.ofHom f.hom) fun m ↦ by
      rw [toOverPrism_frobenius, toOverPrism_frobenius]
      exact map_toOverPrismFrobenius f m
  -- The carrier of `M.toOverPrism hE` is `M.toModuleCat` only by unfolding `toOverPrism`, so the
  -- functor laws are proved by `Eq.trans` rather than by rewriting.
  map_id M := OverPrism.hom_ext <| (OverPrism.homMkOfFrobenius_hom_hom _ _).trans <|
    (congrArg ModuleCat.ofHom (hom_id M)).trans ModuleCat.ofHom_id
  map_comp {M N P} f g := OverPrism.hom_ext <| by
    refine (OverPrism.homMkOfFrobenius_hom_hom _ _).trans <|
      (congrArg ModuleCat.ofHom (hom_comp f g)).trans <| (ModuleCat.ofHom_comp _ _).trans ?_
    exact congrArg₂ (· ≫ ·)
      (OverPrism.homMkOfFrobenius_hom_hom (M := M.toOverPrism hE) (N := N.toOverPrism hE)
        (ModuleCat.ofHom f.hom) _).symm
      (OverPrism.homMkOfFrobenius_hom_hom (M := N.toOverPrism hE) (N := P.toOverPrism hE)
        (ModuleCat.ofHom g.hom) _).symm

variable (hE : IsUnit (algebraMap S L E))

@[simp]
theorem toOverPrismFunctor_obj (M : KisinModule σ E) :
    (toOverPrismFunctor σ L hE).obj M = M.toOverPrism hE :=
  (rfl)

@[simp]
theorem toOverPrismFunctor_map_hom_hom {M N : KisinModule σ E} (f : M ⟶ N) :
    ((toOverPrismFunctor σ L hE).map f).hom.hom = ModuleCat.ofHom f.hom :=
  OverPrism.homMkOfFrobenius_hom_hom _ _

instance : (toOverPrismFunctor σ L hE).Faithful where
  map_injective {_ _} f g h := Hom.ext <|
    (congrArg ModuleCat.Hom.hom (toOverPrismFunctor_map_hom_hom hE f)).symm.trans <|
      (congrArg (fun x ↦ x.hom.hom.hom) h).trans
        (congrArg ModuleCat.Hom.hom (toOverPrismFunctor_map_hom_hom hE g))

/-- A morphism between the F-crystals of two Kisin modules commutes with their Frobenii after
`m ↦ 1 ⊗ m`: `1 ⊗ g (φ m) = 1 ⊗ φ (g m)`. -/
theorem oneTmul_hom_frobenius {M N : KisinModule σ E} (g : M.toOverPrism hE ⟶ N.toOverPrism hE)
    (m : M) :
    ModuleCat.ExtendScalars.oneTmul (algebraMap S L) N.toModuleCat (g.hom.hom (M.frobenius m)) =
      ModuleCat.ExtendScalars.oneTmul (algebraMap S L) N.toModuleCat
        (N.frobenius (g.hom.hom m)) := by
  have h := OverPrism.map_frobenius g m
  rw [toOverPrism_frobenius, toOverPrism_frobenius] at h
  exact (ModuleCat.ExtendScalars.map_oneTmul _ g.hom.hom (M.frobenius m)).symm.trans h

/-- The functor from Kisin modules to F-crystals is full when `S → L` is injective: a linear map
`g` with `1 ⊗ g (φ m) = 1 ⊗ φ (g m)` commutes with the Frobenii, since `m ↦ 1 ⊗ m` is injective
on the free module `N`. For `L = S[1/E]`, injectivity of `S → L` says that `E` is a
non-zero-divisor. -/
instance toOverPrismFunctor_full [FaithfulSMul S L] : (toOverPrismFunctor σ L hE).Full where
  map_surjective {_ N} g :=
    ⟨⟨g.hom.hom.hom, fun m ↦ ModuleCat.ExtendScalars.oneTmul_injective (S := L) N.toModuleCat
      (oneTmul_hom_frobenius hE g m)⟩,
      OverPrism.hom_ext ((toOverPrismFunctor_map_hom_hom hE _).trans (ModuleCat.hom_ext rfl))⟩

end TauCeti.KisinModule
