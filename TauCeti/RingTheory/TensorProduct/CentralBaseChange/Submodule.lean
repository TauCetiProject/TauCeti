/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.Algebra.DirectSum.BaseChange
import TauCeti.LinearAlgebra.TensorProduct.Range

/-!
# Submodules and subquotients under central base change

Let `S` be a commutative `A`-algebra, `Λ` an `A`-algebra and `M` a `Λ`-module. For a `Λ`-submodule
`P` of `M`, let `P_S` be the image of `S ⊗[A] P` in `S ⊗[A] M`, a submodule over `S ⊗[A] Λ`. If
`S ⊗[A] P → S ⊗[A] M` is injective, then `S ⊗[A] P ≃ P_S`, and `P_S / N_S ≃ S ⊗[A] (P / N)` for
every submodule `N ≤ P`. The map is injective for every `P` if `S` is flat over `A`, and for every
`S` if `M ⧸ P` is flat over `A` or `P` is a direct summand of `M` over `A`. In the last case `P_S`
is a direct summand of `S ⊗[A] M` over `S`. So a filtration of `M` by `A`-direct summands gives one
of `S ⊗[A] M` with the base-changed subquotients.

## Main definitions

* `TauCeti.CentralBaseChange.submodule`: the submodule `P_S`.
* `TauCeti.CentralBaseChange.submoduleEquiv`: `S ⊗[A] P ≃ P_S` if `S ⊗[A] P → S ⊗[A] M` is
  injective.

## Main results

* `TauCeti.CentralBaseChange.map_subtype_injective`,
  `TauCeti.CentralBaseChange.map_subtype_injective_of_flat`: `S ⊗[A] P → S ⊗[A] M` is injective if
  `P` is an `A`-direct summand or `M ⧸ P` is flat over `A`.
* `TauCeti.CentralBaseChange.isCompl_submodule`: direct summands.
* `TauCeti.CentralBaseChange.subquotientEquiv`: the subquotients.
-/

public section

open scoped TensorProduct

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
  rw [submodule_def, ← Submodule.subtype_comp_inclusion P Q h, map_comp]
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

variable {S} in
/-- Membership in `P_S` is membership in the `S`-submodule `Submodule.baseChange` of `P`. -/
theorem mem_submodule_iff {P : Submodule Λ M} {x : S ⊗[A] M} :
    x ∈ submodule S P ↔ x ∈ (P.restrictScalars A).baseChange S := by
  rw [← restrictScalars_submodule, Submodule.restrictScalars_mem]

variable {S}

/-- If `P` is a direct summand of `M` over `A`, then `S ⊗[A] P → S ⊗[A] M` is injective. -/
theorem map_subtype_injective {P : Submodule Λ M} (h : IsComplemented (P.restrictScalars A)) :
    Function.Injective (map S P.subtype : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
  rw [coe_map]
  refine LinearMap.lTensor_injective_of_isComplemented _ Subtype.val_injective ?_
  rwa [LinearMap.range_restrictScalars, Submodule.range_subtype]

/-- If `M ⧸ P` is flat over `A`, then `S ⊗[A] P → S ⊗[A] M` is injective. -/
theorem map_subtype_injective_of_flat {P : Submodule Λ M}
    [Module.Flat A (M ⧸ P.restrictScalars A)] :
    Function.Injective (map S P.subtype : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
  rw [coe_map]
  exact LinearMap.lTensor_injective_of_exact_of_flat (P.restrictScalars A).mkQ
    (Submodule.mkQ_surjective _) (P.restrictScalars A).subtype Subtype.val_injective
    (LinearMap.exact_subtype_mkQ _) S

variable (S) in
/-- If `P` is a direct summand of `M` over `A`, then `P_S` is one of `S ⊗[A] M` over `S`. -/
theorem isCompl_submodule {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) :
    IsCompl ((submodule (A := A) S P).restrictScalars S) (C.baseChange S) := by
  rw [restrictScalars_submodule]
  exact h.baseChange S

/-! ### Submodules and subquotients for which `S ⊗[A] P → S ⊗[A] M` is injective -/

section Injective

variable {P : Submodule Λ M}
  (hP : Function.Injective (map S P.subtype : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] M))

/-- If `S ⊗[A] P → S ⊗[A] M` is injective, then `S ⊗[A] P ≃ P_S`. This applies to a direct summand
`P` of `M` over `A` by `map_subtype_injective`, to `P` with `M ⧸ P` flat over `A` by
`map_subtype_injective_of_flat`, and to every `P` if `S` is flat by `map_injective`. -/
noncomputable def submoduleEquiv : S ⊗[A] P ≃ₗ[S ⊗[A] Λ] submodule (A := A) S P :=
  (LinearEquiv.ofInjective _ hP).trans (.ofEq _ _ (submodule_def S P).symm)

@[simp]
theorem coe_submoduleEquiv_apply (x : S ⊗[A] P) :
    (submoduleEquiv hP x : S ⊗[A] M) = map S P.subtype x := by
  rw [submoduleEquiv, LinearEquiv.trans_apply, LinearEquiv.coe_ofEq_apply,
    LinearEquiv.ofInjective_apply]

@[simp]
theorem submoduleEquiv_tmul (s : S) (x : P) :
    submoduleEquiv hP (s ⊗ₜ[A] x) = ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩ :=
  Subtype.ext <| by rw [coe_submoduleEquiv_apply, map_tmul, Submodule.subtype_apply]

@[simp]
theorem submoduleEquiv_symm_mk_tmul (s : S) (x : P) :
    (submoduleEquiv hP).symm ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩ = s ⊗ₜ x := by
  rw [LinearEquiv.symm_apply_eq, submoduleEquiv_tmul]

variable {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q] [IsScalarTower A Λ Q]

/-- The map `P_S → S ⊗[A] Q` induced by `g : P → Q`. -/
private noncomputable def submoduleMap (g : P →ₗ[Λ] Q) :
    submodule (A := A) S P →ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  map S g ∘ₗ (submoduleEquiv hP).symm.toLinearMap

private theorem submoduleMap_submoduleEquiv (g : P →ₗ[Λ] Q) (x : S ⊗[A] P) :
    submoduleMap hP g (submoduleEquiv hP x) = map S g x :=
  congrArg (map S g) ((submoduleEquiv hP).symm_apply_apply x)

private theorem submoduleMap_surjective {g : P →ₗ[Λ] Q} (hg : Function.Surjective g) :
    Function.Surjective (submoduleMap hP g) :=
  (map_surjective S hg).comp (submoduleEquiv hP).symm.surjective

variable {N : Submodule Λ M} (hNP : N ≤ P) {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
  (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N)

include hNP hg hgN in
private theorem comap_submodule_eq_ker :
    (submodule (A := A) S N).comap (submodule (A := A) S P).subtype =
      LinearMap.ker (submoduleMap hP g) := by
  have hex : Function.Exact (Submodule.inclusion hNP) g := fun y ↦ (hgN y).trans
    ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  ext y
  obtain ⟨x, rfl⟩ := (submoduleEquiv hP).surjective y
  rw [LinearMap.mem_ker, submoduleMap_submoduleEquiv, map_exact S hex hg x, Submodule.mem_comap,
    Submodule.subtype_apply, coe_submoduleEquiv_apply, submodule_def,
    ← Submodule.subtype_comp_inclusion N P hNP, map_comp]
  exact ⟨fun ⟨y, hy⟩ ↦ ⟨y, hP hy⟩, fun ⟨y, hy⟩ ↦ ⟨y, congrArg _ hy⟩⟩

/-- **Subquotients under base change.** Let `N ≤ P` be submodules of `M` such that
`S ⊗[A] P → S ⊗[A] M` is injective, for example with `P` a direct summand of `M` over `A`. Let `Q`
be the quotient `P / N`, given by a surjective map `g : P → Q` with kernel `N`. Then
`P_S / N_S ≃ S ⊗[A] Q` over `S ⊗[A] Λ`. -/
noncomputable def subquotientEquiv :
    (submodule (A := A) S P).Subquotient (submodule S N) ≃ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  (Submodule.quotEquivOfEq _ _ (comap_submodule_eq_ker hP hNP hg hgN)).trans
    ((submoduleMap hP g).quotKerEquivOfSurjective (submoduleMap_surjective hP hg))

/-- `subquotientEquiv` sends the class of the image of `x ∈ S ⊗[A] P` to `map S g x`. -/
theorem subquotientEquiv_mk_submoduleEquiv (x : S ⊗[A] P) :
    subquotientEquiv hP hNP hg hgN (Submodule.Quotient.mk (submoduleEquiv hP x)) = map S g x := by
  rw [subquotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, submoduleMap_submoduleEquiv]

/-- `subquotientEquiv` sends the class of `s ⊗ x`, for `x ∈ P`, to `s ⊗ g x`. -/
@[simp]
theorem subquotientEquiv_mk_tmul (s : S) (x : P) :
    subquotientEquiv hP hNP hg hgN
      (Submodule.Quotient.mk ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩) = s ⊗ₜ g x := by
  have key := subquotientEquiv_mk_submoduleEquiv hP hNP hg hgN (s ⊗ₜ[A] x)
  rwa [submoduleEquiv_tmul, map_tmul] at key

/-- The inverse of `subquotientEquiv` sends `s ⊗ g x` to the class of `s ⊗ x`. -/
@[simp]
theorem subquotientEquiv_symm_tmul (s : S) (x : P) :
    (subquotientEquiv hP hNP hg hgN).symm (s ⊗ₜ[A] g x) =
      Submodule.Quotient.mk ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, subquotientEquiv_mk_tmul]

end Injective

end TauCeti.CentralBaseChange
