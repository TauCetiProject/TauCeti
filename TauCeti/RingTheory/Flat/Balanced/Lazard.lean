/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Flat.FilteredFree
public import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Pure
public import TauCeti.RingTheory.Flat.Balanced.SingleObj

import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Abelian.Exact
import TauCeti.CategoryTheory.Presentable.CardinalPure

/-!
# Lazard's theorem for flat modules over a ring

For a left module `M` over a ring `A`, Lazard's theorem characterizes flatness
(`TauCeti.Module.BalancedFlat A M`) by finite free modules
(`TauCeti.Module.balancedFlat_lazard_tfae`): the following are equivalent.

1. `M` is flat.
2. Every linear map from a finitely presented module to `M` factors through a finite free module
   `Fin n →₀ A`.
3. The category `TauCeti.FiniteFreeOver A M` of linear maps `Aⁿ → M` is filtered.
4. `M` is a small filtered colimit of finite free modules.
5. For every epimorphism `p : L ⟶ M`, the kernel `kernel.ι p` is an `ℵ₀`-pure morphism in the
   sense of Mathlib's `CategoryTheory.IsCardinalPure`, so maps from finitely presented modules to
   `M` lift along `p`.

For a flat module, the tautological cocone over `FiniteFreeOver A M` is a colimit
(`TauCeti.Module.BalancedFlat.isDenseAt`), so constructions on finite free modules extend to flat
modules through filtered colimits.

All of this is deduced from the corresponding results for modules over a preadditive category,
`TauCeti.ModCat.flat_lazard_tfae` and `TauCeti.ModCat.Flat.denseAtIsFiniteFreeι`, through the
equivalence `TauCeti.moduleCatEquivModCat A` between left `A`-modules and modules over the
one-object category `SingleObj Aᵐᵒᵖ`. That equivalence identifies finite free modules with finite
sums of representable functors (`ModuleCat.isFiniteFree_moduleCatEquivModCat_functor_obj_iff`),
finitely presented modules with finitely presented functors, and the kernels of pure
epimorphisms with `ℵ₀`-pure monomorphisms
(`ModuleCat.isPureEpi_moduleCatEquivModCat_functor_map_iff`).

## References

* D. Lazard, *Autour de la platitude*, Bull. Soc. Math. France 97 (1969), 81–128, Chapitre I,
  Lemme 1.1, Théorème 1.2 and Corollaire 1.3, pp. 84–85, for left modules over a ring that need
  not be commutative; Lemme 2.2 and Théorème 2.3, pp. 86–87, for purity of the kernel.
* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer, 1999,
  (4.32)–(4.34), pp. 133–134.
-/

public section

noncomputable section

universe u

open CategoryTheory Limits

attribute [local instance] Cardinal.fact_isRegular_aleph0

namespace ModuleCat

open TauCeti

variable {A : Type u} [Ring A]

/-- **Transfer of finite freeness**: a left `A`-module is isomorphic to a finite free module
`Fin n →₀ A` exactly when the corresponding module over `SingleObj Aᵐᵒᵖ` is a finite sum of
representable functors. -/
theorem isFiniteFree_moduleCatEquivModCat_functor_obj_iff (N : ModuleCat.{u} A) :
    ModCat.isFiniteFree (SingleObj Aᵐᵒᵖ) ((moduleCatEquivModCat A).functor.obj N) ↔
      (finiteFreeModuleInclusion A).essImage N := by
  let E := moduleCatEquivModCat.{u} A
  -- The finite free module `Fin n →₀ A` corresponds to the sum of `n` copies of `Hom(-, ∗)`.
  let e (n : ℕ) : E.functor.obj (ModuleCat.of A (Fin n →₀ A)) ≅
      ⨁ fun _ : Fin n ↦ (ModCat.yoneda (SingleObj Aᵐᵒᵖ)).obj (SingleObj.star Aᵐᵒᵖ) :=
    E.functor.mapIso ((Finsupp.linearEquivFunOnFinite A A (Fin n)).toModuleIso ≪≫
      (ModuleCat.biproductIsoPi fun _ : Fin n ↦ ModuleCat.of A A).symm) ≪≫
      E.functor.mapBiproduct _ ≪≫ biproduct.mapIso fun _ ↦ moduleCatEquivModCatSelfIso A
  rw [ModCat.isFiniteFree_iff_exists_iso_biproduct]
  constructor
  · rintro ⟨n, Y, ⟨f⟩⟩
    obtain rfl : Y = fun _ ↦ SingleObj.star Aᵐᵒᵖ := funext fun _ ↦ Quiver.SingleObj.ext
    exact ⟨n, ⟨E.functor.preimageIso (e n ≪≫ f.symm)⟩⟩
  · rintro ⟨n, ⟨f⟩⟩
    exact ⟨n, fun _ ↦ SingleObj.star Aᵐᵒᵖ, ⟨E.functor.mapIso f.symm ≪≫ e n⟩⟩

/-- **Transfer of purity**: an epimorphism `p` of left `A`-modules has an `ℵ₀`-pure kernel
exactly when the corresponding morphism of modules over `SingleObj Aᵐᵒᵖ` is a pure epimorphism,
that is, maps from finitely presented modules lift along it. -/
theorem isPureEpi_moduleCatEquivModCat_functor_map_iff {L N : ModuleCat.{u} A} (p : L ⟶ N)
    [Epi p] : ModCat.IsPureEpi ((moduleCatEquivModCat A).functor.map p) ↔
      IsCardinalPure Cardinal.aleph0.{u} (kernel.ι p) := by
  let S := ShortComplex.mk (kernel.ι p) p (kernel.condition p)
  have hS : S.ShortExact := ⟨ShortComplex.exact_kernel p⟩
  rw [← isCardinalPure_map_iff_of_isEquivalence _ (moduleCatEquivModCat A).functor]
  exact ModCat.isPureEpi_iff_isCardinalPure (hS.map (moduleCatEquivModCat A).functor)

end ModuleCat

namespace TauCeti

variable {A : Type u} [Ring A]

/-- Finite free left `A`-modules, viewed as finite sums of representable modules over
`SingleObj Aᵐᵒᵖ`. -/
private abbrev finiteFreeModuleCatLift :
    FiniteFreeModuleCat A ⥤ (ModCat.isFiniteFree (SingleObj Aᵐᵒᵖ)).FullSubcategory :=
  ObjectProperty.lift _ (finiteFreeModuleInclusion A ⋙ (moduleCatEquivModCat A).functor)
    fun n ↦ (ModuleCat.isFiniteFree_moduleCatEquivModCat_functor_obj_iff _).2 ⟨n, ⟨Iso.refl _⟩⟩

/-- Every finite sum of representable modules over `SingleObj Aᵐᵒᵖ` comes from a finite free
left `A`-module. -/
private instance : (finiteFreeModuleCatLift (A := A)).EssSurj where
  mem_essImage Q := by
    let E := moduleCatEquivModCat.{u} A
    obtain ⟨n, ⟨f⟩⟩ := (ModuleCat.isFiniteFree_moduleCatEquivModCat_functor_obj_iff
      (E.inverse.obj Q.obj)).1 ((ModCat.isFiniteFree _).prop_of_iso (E.counitIso.app Q.obj).symm
        Q.property)
    exact ⟨n, ⟨(ObjectProperty.ι _).preimageIso (E.functor.mapIso f ≪≫ E.counitIso.app Q.obj)⟩⟩

private instance : (finiteFreeModuleCatLift (A := A)).IsEquivalence where

variable (M : Type u) [AddCommGroup M] [Module A M]

/-- The category of finite free modules over a left `A`-module `M` is equivalent to the category
of finite sums of representable modules over the corresponding module over `SingleObj Aᵐᵒᵖ`. -/
private def finiteFreeOverEquiv : FiniteFreeOver A M ≌
    ModCat.FiniteFreeOver ((moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)) :=
  (CostructuredArrow.post _ (moduleCatEquivModCat A).functor _).asEquivalence.trans
    ((CostructuredArrow.mapNatIso (ObjectProperty.liftCompιIso _ _ _).symm).trans
      (CostructuredArrow.pre finiteFreeModuleCatLift _ _).asEquivalence)

variable {M}

/-- Factorization of maps from finitely presented modules through finite free modules, for a
left `A`-module and for the corresponding module over `SingleObj Aᵐᵒᵖ`. -/
private theorem forall_exists_factorization_iff :
    (∀ (P : Type u) [AddCommGroup P] [Module A P] [Module.FinitePresentation A P]
        (φ : P →ₗ[A] M), ∃ (n : ℕ) (a : P →ₗ[A] Fin n →₀ A) (b : (Fin n →₀ A) →ₗ[A] M),
          b ∘ₗ a = φ) ↔
      ∀ ⦃P : ModCat.{u} (SingleObj Aᵐᵒᵖ)⦄, IsFinitelyPresentedFunctor P.obj →
        ∀ φ : P ⟶ (moduleCatEquivModCat A).functor.obj (ModuleCat.of A M),
          ∃ (Q : ModCat.{u} (SingleObj Aᵐᵒᵖ)) (_ : ModCat.isFiniteFree _ Q) (a : P ⟶ Q)
            (b : Q ⟶ (moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)), a ≫ b = φ := by
  let E := moduleCatEquivModCat.{u} A
  constructor
  · intro H P hP φ
    -- Replace `P` by the module over `A` it comes from.
    let e := E.counitIso.app P
    have : Module.FinitePresentation A (E.inverse.obj P) :=
      (ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff _).1
        ((isFinitelyPresentedFunctor _).prop_of_iso ((additiveFunctor _ _).ι.mapIso e.symm) hP)
    obtain ⟨n, a, b, hab⟩ := H (E.inverse.obj P) (E.functor.preimage (e.hom ≫ φ)).hom
    let a' : E.inverse.obj P ⟶ ModuleCat.of A (Fin n →₀ A) := ModuleCat.ofHom a
    have h : a' ≫ ModuleCat.ofHom b = E.functor.preimage (e.hom ≫ φ) := ModuleCat.hom_ext hab
    refine ⟨E.functor.obj (ModuleCat.of A (Fin n →₀ A)),
      (ModuleCat.isFiniteFree_moduleCatEquivModCat_functor_obj_iff _).2 ⟨n, ⟨Iso.refl _⟩⟩,
      e.inv ≫ E.functor.map a', E.functor.map (ModuleCat.ofHom b), ?_⟩
    rw [Category.assoc, ← E.functor.map_comp, h, E.functor.map_preimage, e.inv_hom_id_assoc]
  · intro H P _ _ _ φ
    obtain ⟨Q, hQ, a, b, hab⟩ :=
      H ((ModuleCat.isFinitelyPresentedFunctor_moduleCatEquivModCat_iff (ModuleCat.of A P)).2 ‹_›)
        (E.functor.map (ModuleCat.ofHom φ))
    -- The finite free module `Q` comes from some `Fin n →₀ A`.
    let f := (ObjectProperty.ι _).mapIso
      (finiteFreeModuleCatLift.objObjPreimageIso (⟨Q, hQ⟩ : ObjectProperty.FullSubcategory _))
    have h : E.functor.preimage (a ≫ f.inv) ≫ E.functor.preimage (f.hom ≫ b) =
        ModuleCat.ofHom φ :=
      E.functor.map_injective (by simp [hab])
    exact ⟨_, (E.functor.preimage (a ≫ f.inv)).hom, (E.functor.preimage (f.hom ≫ b)).hom,
      congr(($h).hom)⟩

/-- Filtered colimits of finite free modules, for a left `A`-module and for the corresponding
module over `SingleObj Aᵐᵒᵖ`. -/
private theorem ind_essImage_finiteFreeModuleInclusion_iff :
    (finiteFreeModuleInclusion A).essImage.ind.{u} (ModuleCat.of A M) ↔
      (ModCat.isFiniteFree (SingleObj Aᵐᵒᵖ)).ind.{u}
        ((moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)) := by
  have : (finiteFreeModuleInclusion A).essImage =
      (ModCat.isFiniteFree (SingleObj Aᵐᵒᵖ)).inverseImage (moduleCatEquivModCat A).functor := by
    ext N
    exact (ModuleCat.isFiniteFree_moduleCatEquivModCat_functor_obj_iff N).symm
  rw [this, ObjectProperty.ind_inverseImage_eq_of_isEquivalence,
    ObjectProperty.prop_inverseImage_iff]

/-- Purity of epimorphisms onto a left `A`-module and onto the corresponding module over
`SingleObj Aᵐᵒᵖ`. -/
private theorem forall_isCardinalPure_kernel_iff :
    (∀ (L : ModuleCat.{u} A) (p : L ⟶ ModuleCat.of A M), Epi p →
        IsCardinalPure Cardinal.aleph0.{u} (kernel.ι p)) ↔
      ∀ ⦃L : ModCat.{u} (SingleObj Aᵐᵒᵖ)⦄
        (p : L ⟶ (moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)), Epi p →
          ModCat.IsPureEpi p := by
  let E := moduleCatEquivModCat.{u} A
  refine ⟨fun H L p _ ↦ ?_, fun H L p _ ↦
    (ModuleCat.isPureEpi_moduleCatEquivModCat_functor_map_iff p).1 (H _ inferInstance)⟩
  -- Replace `L` by the module over `A` it comes from.
  let e := E.counitIso.app L
  let q := E.functor.preimage (e.hom ≫ p)
  have : Epi q := E.functor.epi_of_epi_map (by rw [E.functor.map_preimage]; infer_instance)
  have hq := (ModuleCat.isPureEpi_moduleCatEquivModCat_functor_map_iff q).2 (H _ q this)
  rw [E.functor.map_preimage] at hq
  refine ⟨fun P hP φ ↦ ?_⟩
  obtain ⟨ψ, hψ⟩ := hq.exists_lift hP φ
  exact ⟨ψ ≫ e.hom, by rwa [Category.assoc]⟩

namespace Module

variable (M) in
/-- **Lazard's theorem.** For a left module `M` over a ring `A`, the following are equivalent:
`M` is flat; every linear map from a finitely presented module to `M` factors through a finite
free module; the category `FiniteFreeOver A M` of linear maps `Aⁿ → M` is filtered; `M` is a small
filtered colimit of finite free modules; and every epimorphism onto `M` has an `ℵ₀`-pure
kernel. -/
theorem balancedFlat_lazard_tfae :
    List.TFAE
      [BalancedFlat A M,
        ∀ (P : Type u) [AddCommGroup P] [Module A P] [Module.FinitePresentation A P]
          (φ : P →ₗ[A] M), ∃ (n : ℕ) (a : P →ₗ[A] Fin n →₀ A) (b : (Fin n →₀ A) →ₗ[A] M),
            b ∘ₗ a = φ,
        IsFiltered (FiniteFreeOver A M),
        (finiteFreeModuleInclusion A).essImage.ind.{u} (ModuleCat.of A M),
        ∀ (L : ModuleCat.{u} A) (p : L ⟶ ModuleCat.of A M), Epi p →
          IsCardinalPure Cardinal.aleph0.{u} (kernel.ι p)] := by
  have h₃ : IsFiltered (FiniteFreeOver A M) ↔ IsFiltered
      ((moduleCatEquivModCat A).functor.obj (ModuleCat.of A M)).FiniteFreeOver :=
    ⟨fun _ ↦ .of_equivalence (finiteFreeOverEquiv M), fun _ ↦ .of_equivalence
      (finiteFreeOverEquiv M).symm⟩
  rw [balancedFlat_iff_flat_singleObj, forall_exists_factorization_iff, h₃,
    ind_essImage_finiteFreeModuleInclusion_iff, forall_isCardinalPure_kernel_iff]
  exact ModCat.flat_lazard_tfae _

/-- For a flat left `A`-module `M`, the category `FiniteFreeOver A M` of linear maps `Aⁿ → M` is
filtered. -/
instance BalancedFlat.isFiltered_finiteFreeOver [BalancedFlat A M] :
    IsFiltered (FiniteFreeOver A M) :=
  ((balancedFlat_lazard_tfae (A := A) M).out 1 3).1 ‹_›

variable (M) in
/-- **Lazard's theorem, colimit form.** A flat left `A`-module `M` is the colimit of the finite
free modules mapping to it: the tautological cocone over `FiniteFreeOver A M` with vertex `M` is a
colimit. -/
theorem BalancedFlat.isDenseAt [BalancedFlat A M] :
    (finiteFreeModuleInclusion A).isDenseAt (ModuleCat.of A M) := by
  let E := moduleCatEquivModCat.{u} A
  have : (E.functor.obj (ModuleCat.of A M)).Flat := balancedFlat_iff_flat_singleObj.1 ‹_›
  -- Transport the density of finite sums of representables along `E`.
  have h := (((ModCat.Flat.denseAtIsFiniteFreeι (F := E.functor.obj (ModuleCat.of A M))
    ).precompOfFinal finiteFreeModuleCatLift).ofNatIso
      (ObjectProperty.liftCompιIso _ _ _)).postcompEquivalence E.inverse
  exact ⟨(h.ofNatIso (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ E.unitIso.symm ≪≫
    Functor.rightUnitor _)).ofIso (E.unitIso.app _).symm⟩

end Module

end TauCeti
