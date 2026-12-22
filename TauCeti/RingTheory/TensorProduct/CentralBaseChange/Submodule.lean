/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
import Mathlib.LinearAlgebra.TensorProduct.Decomposition
import TauCeti.Algebra.DirectSum.IsCompl
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Submodules and subquotients under central base change

Let `S` be a commutative `A`-algebra, `Λ` an `A`-algebra and `M` a `Λ`-module. For a `Λ`-submodule
`P` of `M`, let `P_S` be the image of `S ⊗[A] P` in `S ⊗[A] M`, a submodule over `S ⊗[A] Λ`. If `P`
is a direct summand of `M` over `A`, then `S ⊗[A] P → P_S` is an isomorphism, `P_S` is a direct
summand of `S ⊗[A] M` over `S`, and `P_S / N_S ≃ S ⊗[A] (P / N)` for every submodule `N ≤ P`. So a
filtration of `M` by `A`-direct summands gives one of `S ⊗[A] M` with the base-changed subquotients.

## Main definitions

* `TauCeti.CentralBaseChange.submodule`: the submodule `P_S`.
* `TauCeti.CentralBaseChange.submoduleEquiv`: `S ⊗[A] P ≃ P_S` for an `A`-direct summand `P`.

## Main results

* `IsCompl.baseChange`, `TauCeti.CentralBaseChange.isCompl_submodule`: direct summands.
* `TauCeti.CentralBaseChange.subquotientEquiv`: the subquotients.
-/

public section

open scoped TensorProduct

/-- Base change preserves complementary submodules. -/
theorem IsCompl.baseChange {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {P C : Submodule A M} (h : IsCompl P C) (S : Type*) [CommRing S] [Algebra A S] :
    IsCompl (P.baseChange S) (C.baseChange S) :=
  (DirectSum.IsInternal.baseChange (S := S) _ h.isInternal_pair).isCompl_fin_two

namespace TauCeti.CentralBaseChange

variable {A : Type*} [CommRing A] (S : Type*) [CommRing S] [Algebra A S]
  {Λ : Type*} [Ring Λ] [Algebra A Λ]
  {M : Type*} [AddCommGroup M] [Module A M] [Module Λ M] [IsScalarTower A Λ M]

attribute [local instance low] module

/-- The image `P_S` of `S ⊗[A] P` in `S ⊗[A] M`. -/
noncomputable def submodule (P : Submodule Λ M) : Submodule (S ⊗[A] Λ) (S ⊗[A] M) :=
  LinearMap.range (map S P.subtype)

theorem submodule_def (P : Submodule Λ M) :
    submodule (A := A) S P = LinearMap.range (map S P.subtype) := (rfl)

variable {S} in
theorem tmul_mem_submodule {P : Submodule Λ M} (s : S) {m : M} (hm : m ∈ P) :
    s ⊗ₜ[A] m ∈ submodule S P := ⟨s ⊗ₜ ⟨m, hm⟩, map_tmul ..⟩

theorem submodule_mono {P Q : Submodule Λ M} (h : P ≤ Q) :
    submodule (A := A) S P ≤ submodule S Q := by
  have hf : P.subtype = Q.subtype ∘ₗ Submodule.inclusion h := rfl
  rw [submodule_def, hf, map_comp]
  exact LinearMap.range_comp_le_range _ _

@[simp]
theorem submodule_bot : submodule (A := A) S (⊥ : Submodule Λ M) = ⊥ := by
  rw [submodule_def, LinearMap.range_eq_bot]
  refine hom_ext fun m ↦ ?_
  rw [map_tmul, Submodule.subtype_apply, (Submodule.mem_bot Λ).1 m.property,
    TensorProduct.tmul_zero, LinearMap.zero_apply]

@[simp]
theorem submodule_top : submodule (A := A) S (⊤ : Submodule Λ M) = ⊤ :=
  LinearMap.range_eq_top.2 <| map_surjective S fun m ↦ ⟨⟨m, trivial⟩, rfl⟩

theorem restrictScalars_submodule (P : Submodule Λ M) :
    (submodule (A := A) S P).restrictScalars S = (P.restrictScalars A).baseChange S := by
  refine le_antisymm ?_
    (Submodule.baseChange_le_iff_le_comap.2 fun m hm ↦ tmul_mem_submodule 1 hm)
  rintro _ ⟨x, rfl⟩
  induction x using TensorProduct.inductionOn with
  | tmul s m =>
    rw [map_tmul]
    exact Submodule.tmul_mem_baseChange_of_mem (p := P.restrictScalars A) s m.property
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

variable {S}

/-- If `P` is a direct summand of `M` over `A`, then `S ⊗[A] P → S ⊗[A] M` is injective. -/
theorem map_subtype_injective {P : Submodule Λ M} (h : IsComplemented (P.restrictScalars A)) :
    Function.Injective (map S P.subtype : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
  rw [coe_map]
  refine LinearMap.lTensor_injective_of_isComplemented _ Subtype.val_injective ?_
  rwa [LinearMap.range_restrictScalars, Submodule.range_subtype]

/-- If `P` is a direct summand of `M` over `A`, then `S ⊗[A] P ≃ P_S`. -/
noncomputable def submoduleEquiv {P : Submodule Λ M} (h : IsComplemented (P.restrictScalars A)) :
    S ⊗[A] P ≃ₗ[S ⊗[A] Λ] submodule (A := A) S P :=
  (LinearEquiv.ofInjective _ (map_subtype_injective h)).trans (.ofEq _ _ (submodule_def S P).symm)

@[simp]
theorem coe_submoduleEquiv_apply {P : Submodule Λ M}
    (h : IsComplemented (P.restrictScalars A)) (x : S ⊗[A] P) :
    (submoduleEquiv h x : S ⊗[A] M) = map S P.subtype x := (rfl)

variable (S) in
/-- If `P` is a direct summand of `M` over `A`, then `P_S` is one of `S ⊗[A] M` over `S`. -/
theorem isCompl_submodule {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) :
    IsCompl ((submodule (A := A) S P).restrictScalars S) (C.baseChange S) := by
  rw [restrictScalars_submodule]
  exact h.baseChange S

/-- The map `P_S → S ⊗[A] Q` induced by `g : P → Q`, if `P` is a direct summand over `A`. -/
private noncomputable def submoduleMap {P : Submodule Λ M}
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] (g : P →ₗ[Λ] Q) :
    submodule (A := A) S P →ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  map S g ∘ₗ (submoduleEquiv h).symm.toLinearMap

private theorem submoduleMap_submoduleEquiv {P : Submodule Λ M}
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] (g : P →ₗ[Λ] Q) (x : S ⊗[A] P) :
    submoduleMap h g (submoduleEquiv h x) = map S g x :=
  congrArg (map S g) ((submoduleEquiv h).symm_apply_apply x)

private theorem submoduleMap_surjective {P : Submodule Λ M}
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g) :
    Function.Surjective (submoduleMap (S := S) h g) :=
  (map_surjective S hg).comp (submoduleEquiv h).symm.surjective

private theorem comap_submodule_eq_ker {P N : Submodule Λ M} (hNP : N ≤ P)
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) :
    (submodule (A := A) S N).comap (submodule (A := A) S P).subtype =
      LinearMap.ker (submoduleMap h g) := by
  have hex : Function.Exact (Submodule.inclusion hNP) g := fun y ↦ (hgN y).trans
    ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hf : N.subtype = P.subtype ∘ₗ Submodule.inclusion hNP := rfl
  ext y
  obtain ⟨x, rfl⟩ := (submoduleEquiv h).surjective y
  rw [LinearMap.mem_ker, submoduleMap_submoduleEquiv, map_exact S hex hg x, Submodule.mem_comap,
    Submodule.subtype_apply, coe_submoduleEquiv_apply, submodule_def, hf, map_comp]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, map_subtype_injective h hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, congrArg _ hy⟩⟩

/-- **Subquotients under base change.** Let `P` be a direct summand of `M` over `A`, let `N ≤ P`,
and let `Q` be the quotient `P / N`, given by a surjective map `g : P → Q` with kernel `N`. Then
`P_S / N_S ≃ S ⊗[A] Q` over `S ⊗[A] Λ`. -/
noncomputable def subquotientEquiv {P N : Submodule Λ M} (hNP : N ≤ P)
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) :
    (submodule (A := A) S P).Subquotient (submodule S N) ≃ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  (Submodule.quotEquivOfEq _ _ (comap_submodule_eq_ker hNP h hg hgN)).trans
    ((submoduleMap h g).quotKerEquivOfSurjective (submoduleMap_surjective h hg))

/-- `subquotientEquiv` sends the class of the image of `x ∈ S ⊗[A] P` to `map S g x`. -/
theorem subquotientEquiv_mk_submoduleEquiv {P N : Submodule Λ M} (hNP : N ≤ P)
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) (x : S ⊗[A] P) :
    subquotientEquiv hNP h hg hgN (Submodule.Quotient.mk (submoduleEquiv h x)) = map S g x := by
  rw [subquotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, submoduleMap_submoduleEquiv]

/-- `subquotientEquiv` sends the class of `s ⊗ x`, for `x ∈ P`, to `s ⊗ g x`. -/
@[simp]
theorem subquotientEquiv_mk_tmul {P N : Submodule Λ M} (hNP : N ≤ P)
    (h : IsComplemented (P.restrictScalars A)) {Q : Type*} [AddCommGroup Q] [Module A Q]
    [Module Λ Q] [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) (s : S) (x : P) :
    subquotientEquiv hNP h hg hgN
      (Submodule.Quotient.mk ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩) = s ⊗ₜ g x := by
  have he : submoduleEquiv h (s ⊗ₜ[A] x) = ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩ :=
    Subtype.ext (map_tmul P.subtype s x)
  have key := subquotientEquiv_mk_submoduleEquiv hNP h hg hgN (s ⊗ₜ[A] x)
  rw [he, map_tmul] at key
  exact key

end TauCeti.CentralBaseChange
