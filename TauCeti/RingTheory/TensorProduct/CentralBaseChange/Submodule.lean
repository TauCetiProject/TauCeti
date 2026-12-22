/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.DirectSum.Finsupp
public import TauCeti.LinearAlgebra.Quotient.Subquotient
public import TauCeti.RingTheory.TensorProduct.CentralBaseChange
import Mathlib.LinearAlgebra.TensorProduct.RightExactness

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
* `TauCeti.CentralBaseChange.finsuppRight`: `S ⊗[A] (ι →₀ M) ≃ (ι →₀ S ⊗[A] M)` over `S ⊗[A] Λ`.

## Main results

* `IsCompl.baseChange`, `TauCeti.CentralBaseChange.isCompl_submodule`: direct summands.
* `TauCeti.CentralBaseChange.subquotientEquiv`: the subquotients.
-/

public section

open scoped TensorProduct

/-- Base change preserves complementary submodules. -/
theorem IsCompl.baseChange {A M : Type*} [CommRing A] [AddCommGroup M] [Module A M]
    {P C : Submodule A M} (h : IsCompl P C) (S : Type*) [CommRing S] [Algebra A S] :
    IsCompl (P.baseChange S) (C.baseChange S) := by
  let r : M →ₗ[A] M := P.subtype ∘ₗ P.projectionOnto C h
  have hP : P.baseChange S ≤
      LinearMap.eqLocus (LinearMap.id : S ⊗[A] M →ₗ[S] S ⊗[A] M) (r.baseChange S) := by
    refine Submodule.baseChange_le_iff_le_comap.2 fun m hm ↦ ?_
    have hr : r m = m := congrArg Subtype.val (Submodule.projectionOnto_apply_left h ⟨m, hm⟩)
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_eqLocus,
      LinearMap.id_apply, TensorProduct.mk_apply, LinearMap.baseChange_tmul, hr]
  have hC : C.baseChange S ≤ LinearMap.ker (r.baseChange S) := by
    refine Submodule.baseChange_le_iff_le_comap.2 fun m hm ↦ ?_
    have hr : r m = 0 := by
      rw [LinearMap.comp_apply, (Submodule.projectionOnto_apply_eq_zero_iff h).2 hm, map_zero]
    rw [Submodule.mem_comap, Submodule.restrictScalars_mem, LinearMap.mem_ker,
      TensorProduct.mk_apply, LinearMap.baseChange_tmul, hr, TensorProduct.tmul_zero]
  refine ⟨Submodule.disjoint_def.2 fun x hx hx' ↦ ?_, codisjoint_iff.2 ?_⟩
  · exact (LinearMap.mem_eqLocus.1 (hP hx)).trans (LinearMap.mem_ker.1 (hC hx'))
  · rw [← Submodule.baseChange_sup, h.sup_eq_top, Submodule.baseChange_top]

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
theorem map_subtype_injective {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) :
    Function.Injective (map S P.subtype : S ⊗[A] P →ₗ[S ⊗[A] Λ] S ⊗[A] M) := by
  let r : M →ₗ[A] P := (P.restrictScalars A).projectionOnto C h
  have hr : r ∘ₗ P.subtype.restrictScalars A = LinearMap.id :=
    LinearMap.ext fun x ↦ Submodule.projectionOnto_apply_left h x
  refine Function.LeftInverse.injective (g := r.lTensor S) fun x ↦ ?_
  rw [coe_map, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp, hr, LinearMap.lTensor_id,
    LinearMap.id_apply]

/-- If `P` is a direct summand of `M` over `A`, then `S ⊗[A] P ≃ P_S`. -/
noncomputable def submoduleEquiv {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) :
    S ⊗[A] P ≃ₗ[S ⊗[A] Λ] submodule (A := A) S P :=
  (LinearEquiv.ofInjective _ (map_subtype_injective h)).trans (.ofEq _ _ (submodule_def S P).symm)

@[simp]
theorem coe_submoduleEquiv_apply {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) (x : S ⊗[A] P) :
    (submoduleEquiv h x : S ⊗[A] M) = map S P.subtype x := (rfl)

variable (S) in
/-- If `P` is a direct summand of `M` over `A`, then `P_S` is one of `S ⊗[A] M` over `S`. -/
theorem isCompl_submodule {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) :
    IsCompl ((submodule (A := A) S P).restrictScalars S) (C.baseChange S) := by
  rw [restrictScalars_submodule]
  exact h.baseChange S

variable (S) in
/-- `map` preserves right exact sequences `M' → M → M'' → 0`. -/
theorem map_exact {M' M'' : Type*} [AddCommGroup M'] [Module A M'] [Module Λ M']
    [IsScalarTower A Λ M'] [AddCommGroup M''] [Module A M''] [Module Λ M'']
    [IsScalarTower A Λ M''] {f : M' →ₗ[Λ] M} {g : M →ₗ[Λ] M''} (h : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Exact (map S f : S ⊗[A] M' →ₗ[S ⊗[A] Λ] S ⊗[A] M)
      (map S g : S ⊗[A] M →ₗ[S ⊗[A] Λ] S ⊗[A] M'') := by
  rw [coe_map, coe_map]
  exact lTensor_exact S (f := f.restrictScalars A) (g := g.restrictScalars A) h hg

/-- The map `P_S → S ⊗[A] Q` induced by `g : P → Q`, if `P` is a direct summand over `A`. -/
private noncomputable def submoduleMap {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] (g : P →ₗ[Λ] Q) : submodule (A := A) S P →ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  map S g ∘ₗ (submoduleEquiv h).symm.toLinearMap

private theorem submoduleMap_submoduleEquiv {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] (g : P →ₗ[Λ] Q) (x : S ⊗[A] P) :
    submoduleMap h g (submoduleEquiv h x) = map S g x :=
  congrArg (map S g) ((submoduleEquiv h).symm_apply_apply x)

private theorem submoduleMap_surjective {P : Submodule Λ M} {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g) :
    Function.Surjective (submoduleMap (S := S) h g) :=
  (map_surjective S hg).comp (submoduleEquiv h).symm.surjective

private theorem comap_submodule_eq_ker {P N : Submodule Λ M} (hNP : N ≤ P) {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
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
noncomputable def subquotientEquiv {P N : Submodule Λ M} (hNP : N ≤ P) {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) :
    (submodule (A := A) S P).Subquotient (submodule S N) ≃ₗ[S ⊗[A] Λ] S ⊗[A] Q :=
  (Submodule.quotEquivOfEq _ _ (comap_submodule_eq_ker hNP h hg hgN)).trans
    ((submoduleMap h g).quotKerEquivOfSurjective (submoduleMap_surjective h hg))

/-- `subquotientEquiv` sends the class of the image of `x ∈ S ⊗[A] P` to `map S g x`. -/
theorem subquotientEquiv_mk_submoduleEquiv {P N : Submodule Λ M} (hNP : N ≤ P) {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) (x : S ⊗[A] P) :
    subquotientEquiv hNP h hg hgN (Submodule.Quotient.mk (submoduleEquiv h x)) = map S g x := by
  rw [subquotientEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, submoduleMap_submoduleEquiv]

/-- `subquotientEquiv` sends the class of `s ⊗ x`, for `x ∈ P`, to `s ⊗ g x`. -/
@[simp]
theorem subquotientEquiv_mk_tmul {P N : Submodule Λ M} (hNP : N ≤ P) {C : Submodule A M}
    (h : IsCompl (P.restrictScalars A) C) {Q : Type*} [AddCommGroup Q] [Module A Q] [Module Λ Q]
    [IsScalarTower A Λ Q] {g : P →ₗ[Λ] Q} (hg : Function.Surjective g)
    (hgN : ∀ x : P, g x = 0 ↔ (x : M) ∈ N) (s : S) (x : P) :
    subquotientEquiv hNP h hg hgN
      (Submodule.Quotient.mk ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩) = s ⊗ₜ g x := by
  have he : submoduleEquiv h (s ⊗ₜ[A] x) = ⟨s ⊗ₜ[A] (x : M), tmul_mem_submodule s x.property⟩ :=
    Subtype.ext (map_tmul P.subtype s x)
  have key := subquotientEquiv_mk_submoduleEquiv hNP h hg hgN (s ⊗ₜ[A] x)
  rw [he, map_tmul] at key
  exact key

/-! ### Finitely supported functions -/

private theorem finsuppRight_smul {ι : Type*} [DecidableEq ι] (t : S ⊗[A] Λ) (x : S ⊗[A] (ι →₀ M)) :
    TensorProduct.finsuppRight A S S M ι (t • x) = t • TensorProduct.finsuppRight A S S M ι x := by
  induction t using TensorProduct.inductionOn with
  | tmul s l =>
    induction x using TensorProduct.inductionOn with
    | tmul s' m =>
      refine Finsupp.ext fun i ↦ ?_
      rw [tmul_smul_tmul, TensorProduct.finsuppRight_apply_tmul_apply, _root_.smul_apply,
        _root_.smul_apply, TensorProduct.finsuppRight_apply_tmul_apply, tmul_smul_tmul]
    | add x y hx hy => simp only [smul_add, map_add, hx, hy]
  | add t t' ht ht' => simp only [add_smul, map_add, ht, ht']

variable (A S Λ M) in
/-- Central base change commutes with direct sums of copies of a module: the `S ⊗[A] Λ`-linear
equivalence `S ⊗[A] (ι →₀ M) ≃ (ι →₀ S ⊗[A] M)` of `TensorProduct.finsuppRight`. -/
noncomputable def finsuppRight (ι : Type*) [DecidableEq ι] :
    S ⊗[A] (ι →₀ M) ≃ₗ[S ⊗[A] Λ] ι →₀ S ⊗[A] M :=
  (TensorProduct.finsuppRight A S S M ι).toAddEquiv.toLinearEquiv finsuppRight_smul

private theorem finsuppRight_apply {ι : Type*} [DecidableEq ι] (x : S ⊗[A] (ι →₀ M)) :
    finsuppRight A S Λ M ι x = TensorProduct.finsuppRight A S S M ι x := (rfl)

@[simp]
theorem finsuppRight_tmul_single {ι : Type*} [DecidableEq ι] (s : S) (i : ι) (m : M) :
    finsuppRight A S Λ M ι (s ⊗ₜ[A] Finsupp.single i m) = Finsupp.single i (s ⊗ₜ m) :=
  (finsuppRight_apply _).trans (TensorProduct.finsuppRight_tmul_single ..)

end TauCeti.CentralBaseChange
