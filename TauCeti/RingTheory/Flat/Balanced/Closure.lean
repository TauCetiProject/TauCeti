/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Flat.Balanced.SingleObj

import Mathlib.Algebra.Category.ModuleCat.Products
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.LinearAlgebra.Isomorphisms
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.Colimits
import TauCeti.CategoryTheory.Preadditive.ModCat.Flat.ShortExact
import TauCeti.CategoryTheory.Preadditive.ModCat.IdealAction.SingleObj
import TauCeti.CategoryTheory.Preadditive.ModCat.ULift.Flat

/-!
# Closure properties of flat modules over a ring

Flatness of left modules over a ring `A` (`TauCeti.Module.BalancedFlat`) is stable under
retracts and linear equivalences, direct sums, and extensions. In a short exact sequence
`0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` with `M₃` flat, `M₂` is flat exactly when `M₁` is ([Lam-LMR, (4.13)]).
If `g : M ⟶ N` is surjective with `N` flat, then `ker g ∩ I • M = I • ker g` for every left
ideal `I`, the formula of [Lam-LMR, (4.14)] (stated there for right modules and a flat `M`).

Each statement is deduced from the corresponding statement for modules over the one-object
category `SingleObj Aᵐᵒᵖ`, through the equivalence `TauCeti.moduleCatEquivModCat A` and the
comparison `TauCeti.Module.balancedFlat_iff_flat_singleObj` of the two notions of flatness.
Modules in different universes are first lifted to a common one: flatness is invariant under
`ULift` (`TauCeti.Module.BalancedFlat.ulift_iff`), by the corresponding statement
`TauCeti.ModCat.flat_uliftFunctor_obj_iff` for modules over a preadditive category.

## Main results

* `TauCeti.Module.BalancedFlat.ulift_iff`: a module is flat exactly when its universe lift is.
* `TauCeti.Module.BalancedFlat.of_retract`, `TauCeti.Module.BalancedFlat.of_linearEquiv`: a
  retract of a flat module is flat.
* `TauCeti.Module.BalancedFlat.directSum_iff`: a direct sum is flat exactly when every summand is.
* `TauCeti.Module.balancedFlat_iff_of_exact`: two out of three in an exact sequence with flat
  last term.
* `LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat`: `ker g ⊓ I • ⊤ = I • ker g` for a
  surjection `g` onto a flat module.
* `LinearMap.smul_ker_eq_of_map_ker_eq`: if moreover `ker g ≤ I • ⊤`, then `I • ker f = ker f` for
  every linear map `f` whose kernel is the image of `ker g` under a linear map.

## References

* T. Y. Lam, *Lectures on modules and rings*, Graduate Texts in Mathematics 189, Springer,
  1999, Corollary (4.13) and Proposition (4.14), p. 126, for right modules over a ring.
-/

public section

universe w v' v u

open CategoryTheory Limits
open scoped DirectSum

namespace TauCeti.Module

variable {A : Type u} [Ring A] {M : Type v} {N : Type w} [AddCommGroup M] [Module A M]
  [AddCommGroup N] [Module A N]

namespace BalancedFlat

/-- A module is flat exactly when its universe lift is flat. -/
theorem ulift_iff : BalancedFlat A (ULift.{w} M) ↔ BalancedFlat A M := by
  let F := (moduleCatEquivModCat.{v} A).functor.obj (ModuleCat.of A M)
  rw [balancedFlat_iff_flat_singleObj, balancedFlat_iff_flat_singleObj,
    ← ModCat.flat_uliftFunctor_obj_iff.{v, u, 0, w} F]
  -- Both modules over `SingleObj Aᵐᵒᵖ` have values identified with `M` through
  -- `AddEquiv.ulift` and `ModCat.uliftFunctorObjEquiv`, and `op a` acts on both as `a • -`.
  refine ModCat.flat_iff_of_iso (ObjectProperty.isoMk _ (NatIso.ofComponents (fun X ↦
    (AddEquiv.ulift.trans (ModCat.uliftFunctorObjEquiv.{v, u, 0, w} F X)).toAddCommGrpIso)
    fun f ↦ ?_))
  -- The action of `f`, with scalar `a`, is `a • -` on `ULift M` and the lift of `a • -` on `M`.
  refine AddCommGrpCat.ext fun x ↦ ?_
  rw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply,
    moduleCatEquivModCat_functor_obj_obj_map]
  obtain ⟨x⟩ := x
  -- Lower `a • ULift.up x` to `a • x`, then move the lifted action inside the equivalence.
  refine (congrArg (ModCat.uliftFunctorObjEquiv.{v, u, 0, w} F _)
    ((ULift.smul_down (ULift.up.{w} x) _).trans ?_)).trans
      (ModCat.uliftFunctor_obj_map_uliftFunctorObjEquiv F f x).symm
  -- What remains is `a • x = DistribSMul.toAddMonoidHom M a x`, true by definition.
  rw [moduleCatEquivModCat_functor_obj_obj_map]
  rfl

/-- The universe lift of a flat module is flat. -/
instance ulift [BalancedFlat A M] : BalancedFlat A (ULift.{w} M) :=
  ulift_iff.2 inferInstance

/-- A retract of a flat module is flat. -/
theorem of_retract [BalancedFlat A M] (i : N →ₗ[A] M) (r : M →ₗ[A] N)
    (h : r ∘ₗ i = LinearMap.id) : BalancedFlat A N := by
  -- Lift both modules to the common universe `max v w`.
  let i' : ULift.{v} N →ₗ[A] ULift.{w} M :=
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ i ∘ₗ ULift.moduleEquiv.toLinearMap
  let r' : ULift.{w} M →ₗ[A] ULift.{v} N :=
    ULift.moduleEquiv.symm.toLinearMap ∘ₗ r ∘ₗ ULift.moduleEquiv.toLinearMap
  have := balancedFlat_iff_flat_singleObj.1 (inferInstance : BalancedFlat A (ULift.{w} M))
  let e : Retract (ModuleCat.of A (ULift.{v} N)) (ModuleCat.of A (ULift.{w} M)) :=
    ⟨ModuleCat.ofHom i', ModuleCat.ofHom r',
      ModuleCat.hom_ext (LinearMap.ext fun x ↦ congrArg ULift.up (LinearMap.congr_fun h x.down))⟩
  exact ulift_iff.{v}.1 (balancedFlat_iff_flat_singleObj.2 (ModCat.Flat.of_retract (e.map _)))

/-- A module linearly equivalent to a flat module is flat. -/
theorem of_linearEquiv [BalancedFlat A M] (e : N ≃ₗ[A] M) : BalancedFlat A N :=
  of_retract e.toLinearMap e.symm.toLinearMap (LinearMap.ext e.symm_apply_apply)

/-- Flatness is invariant under linear equivalence. -/
theorem equiv_iff (e : M ≃ₗ[A] N) : BalancedFlat A M ↔ BalancedFlat A N :=
  ⟨fun _ ↦ of_linearEquiv e.symm, fun _ ↦ of_linearEquiv e⟩

section DirectSum

variable {ι : Type v'} {M : ι → Type w} [∀ i, AddCommGroup (M i)] [∀ i, Module A (M i)]

/-- A direct sum of modules is flat exactly when every summand is flat. -/
theorem directSum_iff : BalancedFlat A (⨁ i, M i) ↔ ∀ i, BalancedFlat A (M i) := by
  classical
  refine ⟨fun _ i ↦ of_retract (DirectSum.lof A ι M i) (DirectSum.component A ι M i)
    (LinearMap.ext fun x ↦ by simp), fun h ↦ ?_⟩
  -- Lift the index type and the summands to the universe `max v' w` of the direct sum.
  let N (k : ULift.{w} ι) := ULift.{v'} (M k.down)
  let eN : (⨁ k, N k) ≃ₗ[A] ⨁ i, M i := (DirectSum.lequivCongrLeft A Equiv.ulift).trans
    (DFinsupp.mapRange.linearEquiv fun i ↦ (ULift.moduleEquiv : N ⟨i⟩ ≃ₗ[A] M i))
  refine (equiv_iff eN).1 ?_
  let E := (moduleCatEquivModCat.{max v' w} A).functor
  let Z (k : ULift.{w} ι) := ModuleCat.of A (N k)
  have (k : ULift.{w} ι) : (E.obj (Z k)).Flat := balancedFlat_iff_flat_singleObj.1 inferInstance
  -- The direct sum is the coproduct of the summands, which the equivalence preserves.
  let e : E.obj (ModuleCat.of A (⨁ k, N k)) ≅ ∐ fun k ↦ E.obj (Z k) :=
    E.mapIso (ModuleCat.coprodIsoDirectSum Z).symm ≪≫ PreservesCoproduct.iso E Z
  exact balancedFlat_iff_flat_singleObj.2 (ModCat.Flat.of_iso e.symm)

/-- A direct sum of flat modules is flat. -/
instance directSum [∀ i, BalancedFlat A (M i)] : BalancedFlat A (⨁ i, M i) :=
  directSum_iff.2 inferInstance

end DirectSum

end BalancedFlat

/-- Two out of three for a submodule `K` of `M` with flat quotient, in one universe. -/
private theorem balancedFlat_iff_of_flat_quotient (K : Submodule A M) [BalancedFlat A (M ⧸ K)] :
    BalancedFlat A M ↔ BalancedFlat A K := by
  let S := ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ
    (LinearMap.exact_subtype_mkQ K).linearMap_comp_eq_zero
  have hS : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_subtype_mkQ K) K.injective_subtype K.mkQ_surjective
  have : (S.map (moduleCatEquivModCat.{v} A).functor).X₃.Flat :=
    balancedFlat_iff_flat_singleObj.1 inferInstance
  rw [balancedFlat_iff_flat_singleObj, balancedFlat_iff_flat_singleObj]
  exact (hS.map_of_exact (moduleCatEquivModCat.{v} A).functor).modCat_flat_iff

/-- **Flatness in exact sequences.** In a short exact sequence `0 ⟶ M₁ ⟶ M₂ ⟶ M₃ ⟶ 0` of left
`A`-modules with `M₃` flat, `M₂` is flat exactly when `M₁` is flat. -/
theorem balancedFlat_iff_of_exact {M₁ : Type w} {M₂ : Type v} {M₃ : Type v'}
    [AddCommGroup M₁] [Module A M₁] [AddCommGroup M₂] [Module A M₂] [AddCommGroup M₃]
    [Module A M₃] [BalancedFlat A M₃] {f : M₁ →ₗ[A] M₂} {g : M₂ →ₗ[A] M₃}
    (hf : Function.Injective f) (hg : Function.Surjective g) (hfg : Function.Exact f g) :
    BalancedFlat A M₂ ↔ BalancedFlat A M₁ := by
  -- Replace `M₁` by `ker g` and `M₃` by `M₂ ⧸ ker g`, which live in the universe of `M₂`.
  have := BalancedFlat.of_linearEquiv (g.quotKerEquivOfSurjective hg)
  rw [balancedFlat_iff_of_flat_quotient (LinearMap.ker g)]
  exact BalancedFlat.equiv_iff
    ((LinearEquiv.ofInjective f hf).trans (LinearEquiv.ofEq _ _ hfg.linearMap_ker_eq.symm)).symm

end TauCeti.Module

open TauCeti TauCeti.Module

/-- The ideal-intersection formula for the quotient map onto a flat quotient, in one universe. -/
private theorem Submodule.inf_smul_top_eq_smul_of_balancedFlat {A : Type u} [Ring A]
    {M : Type v} [AddCommGroup M] [Module A M] (K : Submodule A M) [BalancedFlat A (M ⧸ K)]
    (I : Ideal A) : K ⊓ I • (⊤ : Submodule A M) = I • K := by
  refine le_antisymm (fun x ⟨hxK, hxI⟩ ↦ ?_)
    (le_inf Submodule.smul_le_right (Submodule.smul_mono le_rfl le_top))
  let E := (moduleCatEquivModCat.{v} A).functor
  let S := ModuleCat.shortComplexOfCompEqZero K.subtype K.mkQ
    (LinearMap.exact_subtype_mkQ K).linearMap_comp_eq_zero
  have hS' : S.ShortExact := ModuleCat.shortComplex_shortExact S
    (LinearMap.exact_subtype_mkQ K) K.injective_subtype K.mkQ_surjective
  have hS : (S.map E).Exact := (S.exact_map_moduleCatEquivModCat_functor_iff).2 hS'.exact
  have := hS'.epi_g
  have : Epi (S.map E).g := E.map_epi S.g
  have : (S.map E).X₃.Flat := balancedFlat_iff_flat_singleObj.1 inferInstance
  let J := LeftMorphismIdeal.singleObjOrderIso A I
  let X := Opposite.op (SingleObj.star Aᵐᵒᵖ)
  -- The categorical statement, evaluated at the unique object `X`. There the values of `E` on
  -- `M` and `K` are `M` and `K` by definition (`moduleCatEquivModCat_functor_obj_obj_obj`), so
  -- elements of `M` and `K` are elements of these values.
  have hx : x ∈ (ModCat.Submodule.range (S.map E).f ⊓ J.smul (S.map E).X₂).carrier X := by
    refine ⟨(ModCat.Submodule.mem_range _).2 ⟨⟨x, hxK⟩, ?_⟩, ?_⟩
    · -- At `X`, `E.map S.f` is the additive map underlying `K.subtype`.
      rw [ShortComplex.map_f, moduleCatEquivModCat_functor_map_hom_app]
      exact K.subtype_apply ⟨x, hxK⟩
    -- `carrier_smul_singleObjOrderIso` pulls `I • ⊤` back along the `eqToIso` of the
    -- definitional equality above, which is the identity of `M`.
    exact (Ideal.carrier_smul_singleObjOrderIso I (ModuleCat.of A M) X).ge hxI
  rw [hS.modCat_range_inf_smul_eq J] at hx
  obtain ⟨c, hc⟩ := (ModCat.Submodule.mem_range _).1 hx
  rw [ModCat.Submodule.ι_comp_hom_app_apply, ShortComplex.map_f,
    moduleCatEquivModCat_functor_map_hom_app] at hc
  -- As for `M`, this pulls `I • ⊤` back along the identity of `K`.
  have hcI : (c.val : K) ∈ I • (⊤ : Submodule A K) :=
    (Ideal.carrier_smul_singleObjOrderIso I (ModuleCat.of A K) X).le c.property
  rw [← Submodule.map_subtype_top K, ← Submodule.map_smul'']
  -- `hc` says that the additive map underlying `K.subtype` sends `c.val` to `x`.
  exact ⟨c.val, hcI, hc⟩

/-- **Ideal multiples and flat quotients.** If `g : M →ₗ[A] N` is surjective and `N` is flat, then
for every left ideal `I` of `A`, the elements of `ker g` lying in `I • M` are exactly those of
`I • ker g`. -/
theorem LinearMap.ker_inf_smul_top_eq_smul_of_balancedFlat {A : Type u} [Ring A]
    {M : Type v} {N : Type w} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
    [BalancedFlat A N] (I : Ideal A) (g : M →ₗ[A] N) (hg : Function.Surjective g) :
    LinearMap.ker g ⊓ I • (⊤ : Submodule A M) = I • LinearMap.ker g := by
  -- Replace `N` by `M ⧸ ker g`, which lives in the universe of `M`.
  have := BalancedFlat.of_linearEquiv (g.quotKerEquivOfSurjective hg)
  exact Submodule.inf_smul_top_eq_smul_of_balancedFlat _ I

/-- **Divisible kernels from a flat cover.** Let `g : M →ₗ[A] N` be surjective with `N` flat, and
let `I` be a left ideal of `A` with `ker g ≤ I • M`. If `q` maps `ker g` onto the kernel of a linear
map `f`, then `I • ker f = ker f`. The target of `f` need not be flat. -/
theorem LinearMap.smul_ker_eq_of_map_ker_eq {A : Type*} [Ring A] {M N M' N' : Type*}
    [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup M'] [Module A M']
    [AddCommGroup N'] [Module A N'] [BalancedFlat A N] {I : Ideal A} {g : M →ₗ[A] N}
    (hg : Function.Surjective g) (hgI : LinearMap.ker g ≤ I • ⊤) {q : M →ₗ[A] M'}
    {f : M' →ₗ[A] N'} (hq : (LinearMap.ker g).map q = LinearMap.ker f) :
    I • LinearMap.ker f = LinearMap.ker f := by
  rw [← hq, ← Submodule.map_smul'', ← ker_inf_smul_top_eq_smul_of_balancedFlat I g hg,
    inf_eq_left.2 hgI]
