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

variable {S} in
theorem map_subtype_mem_submodule {P : Submodule Λ M} (x : S ⊗[A] P) :
    map S P.subtype x ∈ submodule S P := ⟨x, rfl⟩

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

/-- Over `S`, the submodule `P_S` is Mathlib's `Submodule.baseChange` of `P`. -/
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

/-! ### Submodules for which `S ⊗[A] P → S ⊗[A] M` is injective -/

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

end Injective

/-! ### Subquotients -/

section Subquotient

variable {P N : Submodule Λ M}
  {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q] [IsScalarTower A Λ Q]

/-- The map `S ⊗[A] P → P_S / N_S`. -/
private noncomputable def toSubquotient (P N : Submodule Λ M) :
    S ⊗[A] P →ₗ[S ⊗[A] Λ] (submodule (A := A) S P).Subquotient (submodule S N) :=
  Submodule.mkQ _ ∘ₗ (map S P.subtype).codRestrict _ map_subtype_mem_submodule

private theorem toSubquotient_apply (x : S ⊗[A] P) :
    toSubquotient P N x = Submodule.Quotient.mk ⟨map S P.subtype x, map_subtype_mem_submodule x⟩ :=
  rfl

private theorem toSubquotient_surjective :
    Function.Surjective (toSubquotient (A := A) (S := S) P N) := by
  refine (Submodule.mkQ_surjective _).comp ?_
  rintro ⟨_, x, rfl⟩
  exact ⟨x, rfl⟩

variable (hNP : N ≤ P) {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
  (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N)
  (hker : LinearMap.ker (map S P.subtype : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] M) ≤
    LinearMap.ker (map S g : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] Q))

include hNP hg hgN hker in
private theorem ker_toSubquotient :
    LinearMap.ker (toSubquotient (A := A) (S := S) P N) = LinearMap.ker (map S g) := by
  have hex : Function.Exact (Submodule.inclusion hNP) g := fun y ↦ (hgN y).trans
    ⟨fun hy ↦ ⟨⟨y, hy⟩, rfl⟩, by rintro ⟨z, rfl⟩; exact z.property⟩
  have hexS := map_exact (A := A) S hex hg
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_ker, toSubquotient_apply, Submodule.Quotient.mk_eq_zero,
    Submodule.mem_comap, Submodule.subtype_apply, submodule_def,
    ← Submodule.subtype_comp_inclusion N P hNP, map_comp]
  refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun hx ↦ ?_⟩
  · have h := hker (LinearMap.sub_mem_ker_iff.2 hy)
    rwa [LinearMap.sub_mem_ker_iff, hexS.apply_apply_eq_zero, eq_comm] at h
  · obtain ⟨y, rfl⟩ := (hexS x).1 hx
    exact ⟨y, rfl⟩

/-- `P_S / N_S` as the quotient of `S ⊗[A] P` by the kernel of `toSubquotient`. -/
private noncomputable def quotKerToSubquotientEquiv (P N : Submodule Λ M) :
    ((S ⊗[A] P) ⧸ LinearMap.ker (toSubquotient (A := A) (S := S) P N)) ≃ₗ[S ⊗[A] Λ]
      (submodule (A := A) S P).Subquotient (submodule S N) :=
  (toSubquotient (A := A) (S := S) P N).quotKerEquivOfSurjective toSubquotient_surjective

private theorem quotKerToSubquotientEquiv_symm_apply (x : S ⊗[A] P) :
    (quotKerToSubquotientEquiv P N).symm (toSubquotient P N x) = Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq]
  exact (LinearMap.quotKerEquivOfSurjective_apply_mk _ _ x).symm

/-- **Subquotients under base change.** Let `N ≤ P` be submodules of `M`, and let `Q` be the
quotient `P / N`, given by a surjective map `g : P → Q` with kernel `N`. Suppose that the kernel of
`S ⊗[A] P → S ⊗[A] M` is contained in that of `S ⊗[A] P → S ⊗[A] Q`. Then
`P_S / N_S ≃ S ⊗[A] Q` over `S ⊗[A] Λ`.

If `hP` says that the first map is injective, for example because `P` is a direct summand of `M`
over `A`, then `hker` is `(LinearMap.ker_eq_bot.2 hP).trans_le bot_le`. -/
noncomputable def subquotientEquiv :
    (submodule (A := A) S P).Subquotient (submodule S N) ≃ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  (quotKerToSubquotientEquiv (A := A) (S := S) P N).symm.trans <|
    (Submodule.quotEquivOfEq _ _ (ker_toSubquotient hNP hg hgN hker)).trans <|
      (map S g : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] Q).quotKerEquivOfSurjective (map_surjective S hg)

/-- `subquotientEquiv` sends the class of the image of `x ∈ S ⊗[A] P` to `map S g x`. -/
theorem subquotientEquiv_mk (x : S ⊗[A] P) :
    subquotientEquiv hNP hg hgN hker
      (Submodule.Quotient.mk ⟨map S P.subtype x, map_subtype_mem_submodule x⟩) = map S g x := by
  rw [subquotientEquiv, LinearEquiv.trans_apply, LinearEquiv.trans_apply, ← toSubquotient_apply,
    quotKerToSubquotientEquiv_symm_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

/-- `subquotientEquiv` sends the class of `s ⊗ x`, for `x ∈ P`, to `s ⊗ g x`. -/
@[simp]
theorem subquotientEquiv_mk_tmul (s : S) (x : P) :
    subquotientEquiv hNP hg hgN hker
      (Submodule.Quotient.mk ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩) = s ⊗ₜ g x := by
  simpa only [map_tmul, Submodule.subtype_apply] using
    subquotientEquiv_mk hNP hg hgN hker (s ⊗ₜ[A] x)

/-- The inverse of `subquotientEquiv` sends `s ⊗ g x` to the class of `s ⊗ x`. -/
@[simp]
theorem subquotientEquiv_symm_tmul (s : S) (x : P) :
    (subquotientEquiv hNP hg hgN hker).symm (s ⊗ₜ[A] g x) =
      Submodule.Quotient.mk ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩ := by
  rw [LinearEquiv.symm_apply_eq, subquotientEquiv_mk_tmul]

end Subquotient

end TauCeti.CentralBaseChange
