/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Balanced.SingleObj

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.ShortExact
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.SingleObj

/-!
# Closure properties of flat modules over a ring

Flatness of left modules over a ring `A` (`TauCeti.Module.BalancedFlat`) is stable under
retracts and linear equivalences, direct sums, and extensions. In a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` with `M₃` flat, `M₂` is flat exactly when `M₁` is ([Lam-LMR, (4.13)]).
If `g : M ⟶ N` is surjective with `N` flat, then `ker g ∩ I • M = I • ker g` for every left
ideal `I`, the formula of [Lam-LMR, (4.14)] (stated there for right modules and a flat `M`).

Each statement is deduced from the corresponding statement for modules over the one-object
category `SingleObj Aᵐᵒᵖ`, through the equivalence `TauCeti.moduleCatEquivModCat A` and the
comparison `TauCeti.Module.balancedFlat_iff_flat_singleObj` of the two notions of flatness. The
modules involved in each statement live in one universe, that of the module category.

## Main results

* `TauCeti.Module.BalancedFlat.of_retract`, `TauCeti.Module.BalancedFlat.of_linearEquiv`: a
  retract of a flat module is flat.
* `TauCeti.Module.BalancedFlat.directSum_iff`: a direct sum is flat exactly when every summand is.
* `TauCeti.Module.balancedFlat_iff_of_exact`: two out of three in an exact sequence with flat
  last term.
* `LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat`: `ker g ⊓ I • ⊤ = I • ker g` for a
  surjection `g` onto a flat module.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer,
  1999, Corollary (4.13) and Proposition (4.14), p. 126, for right modules over a ring.
-/

public section

universe v u

open CategoryTheory Limits
open scoped DirectSum

namespace TauCeti.Module

variable {A : Type u} [Ring A] {M N : Type v} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

namespace BalancedFlat

/-- A retract of a flat module is flat. -/
theorem of_retract [BalancedFlat A M] (i : N →ₗ[A] M) (r : M →ₗ[A] N)
    (h : r ∘ₗ i = LinearMap.id) : BalancedFlat A N := by
  have := balancedFlat_iff_flat_singleObj.1 (inferInstance : BalancedFlat A M)
  let e : Retract (ModuleCat.of A N) (ModuleCat.of A M) :=
    ⟨ModuleCat.ofHom i, ModuleCat.ofHom r, ModuleCat.hom_ext h⟩
  exact balancedFlat_iff_flat_singleObj.2 (ModCat.Flat.of_retract (e.map _))

/-- A module linearly equivalent to a flat module is flat. -/
theorem of_linearEquiv [BalancedFlat A M] (e : N ≃ₗ[A] M) : BalancedFlat A N :=
  of_retract e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)

/-- Flatness is invariant under linear equivalence. -/
theorem equiv_iff (e : M ≃ₗ[A] N) : BalancedFlat A M ↔ BalancedFlat A N :=
  ⟨fun _ ↦ of_linearEquiv e.symm, fun _ ↦ of_linearEquiv e⟩

section DirectSum

variable {ι : Type v} {M : ι → Type v} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

/-- A direct sum of modules is flat exactly when every summand is flat. -/
theorem directSum_iff : BalancedFlat A (⨁ i, M i) ↔ ∀ i, BalancedFlat A (M i) := by
  classical
  refine ⟨fun _ i ↦ of_retract (DirectSum.lof A ι M i) (DirectSum.component A ι M i)
    (LinearMap.ext fun x ↦ by simp), fun h ↦ ?_⟩
  let E := (moduleCatEquivModCat.{v} A).functor
  let Z (i : ι) := ModuleCat.of A (M i)
  have (i : ι) : (E.obj (Z i)).Flat := balancedFlat_iff_flat_singleObj.1 (h i)
  -- The direct sum is the coproduct of the summands, which the equivalence preserves.
  let e : E.obj (ModuleCat.of A (⨁ i, M i)) ≅ ∐ fun i ↦ E.obj (Z i) :=
    E.mapIso (ModuleCat.coprodIsoDirectSum Z).symm ≪≫ PreservesCoproduct.iso E Z
  exact balancedFlat_iff_flat_singleObj.2 (ModCat.Flat.of_iso e.symm)

/-- A direct sum of flat modules is flat. -/
instance directSum [∀ i, BalancedFlat A (M i)] : BalancedFlat A (⨁ i, M i) :=
  directSum_iff.2 inferInstance

end DirectSum

end BalancedFlat

/-- **Flatness in exact sequences.** In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of left
`A`-modules with `M₃` flat, `M₂` is flat exactly when `M₁` is flat. -/
theorem balancedFlat_iff_of_exact {M₁ M₂ M₃ : Type v} [AddCommGroup M₁] [Module A M₁]
    [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃] [Module A M₃] [BalancedFlat A M₃]
    {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    BalancedFlat A M₂ ↔ BalancedFlat A M₁ := by
  let S : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk (ModuleCat.ofHom f) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext hfg.apply_apply_eq_zero))
  have hS : S.ShortExact :=
    { exact := (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 hfg
      mono_f := (ModuleCat.mono_iff_injective _).2 hf
      epi_g := (ModuleCat.epi_iff_surjective _).2 hg }
  have : (S.map (moduleCatEquivModCat.{v} A).functor).X₃.Flat :=
    balancedFlat_iff_flat_singleObj.1 inferInstance
  rw [balancedFlat_iff_flat_singleObj, balancedFlat_iff_flat_singleObj]
  exact (hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).modCat_flat_iff

end TauCeti.Module

open TauCeti TauCeti.Module

/-- **Ideal multiples and flat quotients.** If `g : M →ₗ[A] N` is surjective and `N` is flat, then
for every left ideal `I` of `A`, the elements of `ker g` lying in `I • M` are exactly those of
`I • ker g`. -/
theorem LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat {A : Type u} [Ring A]
    {M N : Type v} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [BalancedFlat A N] (I : Ideal A) (g : M →ₗ[A] N) (hg : Function.Surjective g) :
    LinearMap.ker g ⊓ I • (⊤ : Submodule A M) = I • LinearMap.ker g := by
  refine le_antisymm (fun x ⟨hxg, hxI⟩ ↦ ?_)
    (le_inf Submodule.smul_le_right (Submodule.smul_mono le_rfl le_top))
  let E := (moduleCatEquivModCat.{v} A).functor
  let K := LinearMap.ker g
  let S : ShortComplex (ModuleCat.{v} A) :=
    ShortComplex.mk (ModuleCat.ofHom K.subtype) (ModuleCat.ofHom g)
      (ModuleCat.hom_ext (LinearMap.ext fun x ↦ x.property))
  have hS : (S.map E).Exact := (S.exact_map_moduleCatEquivModCat_functor_iff).2
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact S).2 (g.exact_subtype_ker_map))
  have : Epi S.g := (ModuleCat.epi_iff_surjective _).2 hg
  have : Epi (S.map E).g := E.map_epi S.g
  have : (S.map E).X₃.Flat := balancedFlat_iff_flat_singleObj.1 inferInstance
  let J := LeftMorphismIdeal.singleObjOrderIso A I
  let X := Opposite.op (SingleObj.star Aᵐᵒᵖ)
  -- The categorical statement, evaluated at the unique object.
  have hx : x ∈ (ModCat.Submodule.range (S.map E).f ⊓ J.smul (S.map E).X₂).carrier X := by
    refine ⟨(ModCat.Submodule.mem_range _).2 ⟨⟨x, hxg⟩, rfl⟩, ?_⟩
    exact (Ideal.carrier_smul_singleObjOrderIso I (ModuleCat.of A M) X).ge hxI
  rw [hS.modCat_range_inf_smul_eq J] at hx
  obtain ⟨c, hc⟩ := (ModCat.Submodule.mem_range _).1 hx
  have hcI : (c.val : K) ∈ I • (⊤ : Submodule A K) :=
    (Ideal.carrier_smul_singleObjOrderIso I (ModuleCat.of A K) X).le c.property
  rw [← Submodule.map_subtype_top (LinearMap.ker g), ← Submodule.map_smul'']
  exact ⟨c.val, hcI, (ModCat.Submodule.ι_comp_hom_app_apply _ _ _ c).symm.trans hc⟩
