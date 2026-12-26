/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Regular.RegularSequence
public import TauCeti.RingTheory.Patching.BeauvilleLaszlo
public import TauCeti.RingTheory.Patching.FiniteProjective.Equivalence
import Mathlib.Algebra.Module.LocalizedModule.Away
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Regular.Pair

/-!
# Gluing modules on two basic opens

Let `f` and `g` be elements of a commutative ring `R`, and let `U = D(f) ∪ D(g) ⊆ Spec R`, with
charts `R₁ = R[1/f]` and `R₂ = R[1/g]` and overlap `L = R[1/(f g)]`. A quasi-coherent module on `U`
is a gluing datum `D : PatchingData R R₁ R₂ L`, and its module of global sections is `D.sections`.
The elements `f` and `g` need not generate the unit ideal.

* Restricting the sheaf defined by `D.sections` to `U` gives back `D`
  (`TauCeti.PatchingData.isIso_compareHom_of_away`), for every `f` and `g`.
* If `f, g` is weakly regular on an `R`-module `N`, then `N` is the module of global sections over
  `U` of the sheaf it defines (`TauCeti.PatchingData.bijective_canUnit_of_isWeaklyRegular`). For
  `N = R` this says `H⁰(U, 𝒪) = R`.
* Conversely `f, g` is weakly regular on `D.sections` as soon as `f` is regular on the second chart
  (`TauCeti.PatchingData.isWeaklyRegular_sections`).

So if `f, g` is weakly regular on `R`, then finite projective `R`-modules embed fully faithfully in
vector bundles on `U`. This is an equivalence exactly when global sections of vector bundles are
finite projective, and `TauCeti.PatchingData.twoChartEquiv` takes that condition as its hypothesis.
It is a genuine condition on `R`.

## Main definitions

* `TauCeti.PatchingData.swap`: the gluing datum with the two charts exchanged.
* `TauCeti.PatchingData.twoChartEquiv`: the equivalence between finite projective `R`-modules and
  vector bundles on `U`, given that global sections of the latter are finite projective.

## References

* B. Bhatt, M. Morrow and P. Scholze, *Integral p-adic Hodge theory*, arXiv:1602.03148v3,
  proof of Lemma 4.6.
* [Stacks Project, Lemma 31.5.11](https://stacks.math.columbia.edu/tag/0E9I) for the extension of
  sections in depth two.
-/

public section

universe u

open CategoryTheory TensorProduct RingTheory.Sequence
open scoped Pointwise

namespace TauCeti

namespace PatchingData

variable {R R₁ R₂ L : Type u} [CommRing R] [CommRing R₁] [CommRing R₂] [CommRing L]
  [Algebra R R₁] [Algebra R R₂] [Algebra R₁ L] [Algebra R₂ L]

section Swap

/-- The gluing datum with the two charts exchanged and the transition isomorphism inverted. -/
abbrev swap (D : PatchingData R R₁ R₂ L) : PatchingData R R₂ R₁ L where
  left := D.right
  right := D.left
  transition := D.transition.symm

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L]
  (D : PatchingData R R₁ R₂ L)

/-- A pair is a section of `D` if and only if the exchanged pair is a section of `D.swap`. -/
theorem swap_mem_sections_swap_iff {x : D.left × D.right} :
    x.swap ∈ D.swap.sections ↔ x ∈ D.sections := by
  rw [mem_sections_iff, mem_sections_iff]
  exact (LinearEquiv.symm_apply_eq _).trans eq_comm

/-- Exchanging the two components identifies the sections of `D` with those of `D.swap`. -/
def sectionsSwap : D.sections ≃ₗ[R] D.swap.sections :=
  (LinearEquiv.prodComm R D.left D.right).submoduleMap D.sections |>.trans <|
    LinearEquiv.ofEq _ _ <| by
      ext x
      rw [Submodule.mem_map_equiv, ← swap_mem_sections_swap_iff]
      rfl

/-- The underlying pair of `D.sectionsSwap x` is that of `x` with its components exchanged. -/
@[simp]
theorem coe_sectionsSwap_apply (x : D.sections) :
    (D.sectionsSwap x : D.swap.left × D.swap.right) = (x : D.left × D.right).swap :=
  (rfl)

/-- The comparison map on the first chart of `D` is the comparison map on the second chart of
`D.swap`, up to the identification of sections. -/
theorem compareLeft_eq_compareRight_swap_comp :
    D.compareLeft = D.swap.compareRight ∘ₗ (D.sectionsSwap.baseChange R R₁ _ _).toLinearMap := by
  ext x
  exact (D.compareLeft_tmul 1 x).trans (D.swap.compareRight_tmul 1 (D.sectionsSwap x)).symm

end Swap

section TwoCharts

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] {f g : R}
  [IsLocalization.Away f R₁] [IsLocalization.Away g R₂]
  [IsLocalization.Away (algebraMap R R₁ g) L] [IsLocalization.Away (algebraMap R R₂ f) L]
  (D : PatchingData R R₁ R₂ L)

omit [IsLocalization.Away g R₂] [IsLocalization.Away (algebraMap R R₁ g) L] in
variable (f) in
include f in
/-- On the chart `R₁ = R[1/f]`, the comparison `R₁ ⊗ D.sections → D.left` is bijective. -/
theorem bijective_compareLeft_of_away : Function.Bijective D.compareLeft := by
  rw [compareLeft_eq_compareRight_swap_comp, LinearMap.coe_comp]
  exact (D.swap.bijective_compareRight f).comp (D.sectionsSwap.baseChange R R₁ _ _).bijective

variable (f g) in
include f g in
/-- For the two charts `R[1/f]` and `R[1/g]`, a gluing datum is recovered from its module of
sections: the comparison morphism from the canonical datum of `D.sections` to `D` is an isomorphism.
-/
theorem isIso_compareHom_of_away : IsIso D.compareHom :=
  isIso_of_bijective _ (D.compareHom_left ▸ D.bijective_compareLeft_of_away f)
    (D.compareHom_right ▸ D.bijective_compareRight g)

omit [IsLocalization.Away f R₁] [IsLocalization.Away (algebraMap R R₁ g) L] in
/-- Elements of `N` that give a section of the canonical datum agree after multiplication by a
power of `f` and a power of `g`. -/
private theorem exists_pow_smul_eq_of_mem_sections {N : Type u} [AddCommGroup N] [Module R N]
    {a b : N} (h : ((1 : R₁) ⊗ₜ[R] a, (1 : R₂) ⊗ₜ[R] b) ∈ (can R R₁ R₂ L N).sections) :
    ∃ e e' : ℕ, f ^ e • g ^ e' • a = f ^ e • g ^ e' • b := by
  rw [mem_sections_iff, can_transition_tmul, one_smul] at h
  obtain ⟨e, he⟩ := IsLocalizedModule.Away.exists_of_eq (f := TensorProduct.mk R₂ L (R₂ ⊗[R] N) 1)
    (algebraMap R R₂ f) h
  rw [← map_pow, algebraMap_smul, algebraMap_smul, ← tmul_smul, ← tmul_smul] at he
  obtain ⟨e', he'⟩ := IsLocalizedModule.Away.exists_of_eq (f := TensorProduct.mk R R₂ N 1) g he
  exact ⟨e, e', by simpa only [smul_comm (g ^ e')] using he'⟩

omit [IsLocalization.Away (algebraMap R R₁ g) L] in
variable (R₁ R₂ L) in
/-- If `f, g` is weakly regular on `N`, then `N` is the module of global sections over `D(f) ∪ D(g)`
of the quasi-coherent sheaf that it defines. -/
theorem bijective_canUnit_of_isWeaklyRegular {N : Type u} [AddCommGroup N] [Module R N]
    (h : IsWeaklyRegular N [f, g]) : Function.Bijective (canUnit R R₁ R₂ L N) := by
  have hreg := ((isWeaklyRegular_cons_iff N f [g]).mp h).1
  refine ⟨fun y z hyz ↦ ?_, fun s ↦ ?_⟩
  · have hyz' := congr(($hyz : (R₁ ⊗[R] N) × (R₂ ⊗[R] N)).1)
    rw [coe_canUnit_apply, coe_canUnit_apply] at hyz'
    obtain ⟨e, he⟩ := IsLocalizedModule.Away.exists_of_eq (f := TensorProduct.mk R R₁ N 1) f hyz'
    exact hreg.pow e he
  -- Clear denominators: `fᵏ s₁` and `gˡ s₂` come from `n` and `n'` in `N`.
  obtain ⟨⟨y₁, y₂⟩, hs⟩ := s
  obtain ⟨k, n, hn⟩ := IsLocalizedModule.Away.surj (TensorProduct.mk R R₁ N 1) f y₁
  obtain ⟨l, n', hn'⟩ := IsLocalizedModule.Away.surj (TensorProduct.mk R R₂ N 1) g y₂
  rw [TensorProduct.mk_apply] at hn hn'
  have hmem : ((1 : R₁) ⊗ₜ[R] (g ^ l • n), (1 : R₂) ⊗ₜ[R] (f ^ k • n')) ∈
      (can R R₁ R₂ L N).sections := by
    have := Submodule.smul_mem _ (f ^ k * g ^ l) hs
    rwa [Prod.smul_mk, mul_smul, mul_smul, smul_comm (f ^ k) (g ^ l) y₁, hn, hn', ← tmul_smul,
      ← tmul_smul] at this
  obtain ⟨e, e', he⟩ := exists_pow_smul_eq_of_mem_sections (f := f) (g := g) hmem
  have hnn' : f ^ k • g ^ e' • n' = g ^ (e' + l) • n := by
    rw [pow_add, mul_smul, smul_comm (f ^ k)]
    exact (hreg.pow e he).symm
  -- Powers of `g` are regular modulo `fᵏ`, so `n = fᵏ c`, and `s` is the image of `c`.
  obtain ⟨c, -, rfl⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp
    (isSMulRegular_quotSMulTop_iff.mp (h.isSMulRegular_quotSMulTop_pow k (e' + l)) n _ hnn')
  have hu₁ := ((IsLocalization.Away.algebraMap_isUnit (S := R₁) f).pow k)
  have hu₂ := ((IsLocalization.Away.algebraMap_isUnit (S := R₂) g).pow (e' + l))
  refine ⟨c, Subtype.ext ?_⟩
  rw [coe_canUnit_apply]
  refine Prod.ext (hu₁.smul_left_cancel.mp ?_) (hu₂.smul_left_cancel.mp ?_)
  · rw [← map_pow, algebraMap_smul, algebraMap_smul, hn, tmul_smul]
  · have hc : g ^ e' • n' = g ^ (e' + l) • c := hreg.pow k (by
      simpa only [smul_comm (f ^ k)] using hnn')
    rw [← map_pow, algebraMap_smul, algebraMap_smul, ← tmul_smul, ← hc, pow_add, mul_smul, hn',
      tmul_smul]

omit [IsLocalization.Away (algebraMap R R₁ g) L] in
variable (R₁ R₂ L) in
/-- If `f, g` is weakly regular on `R`, then a flat `R`-module `N` is the module of global sections
over `D(f) ∪ D(g)` of the quasi-coherent sheaf that it defines. -/
theorem bijective_canUnit_of_flat {N : Type u} [AddCommGroup N] [Module R N] [Module.Flat R N]
    (h : IsWeaklyRegular R [f, g]) : Function.Bijective (canUnit R R₁ R₂ L N) :=
  bijective_canUnit_of_isWeaklyRegular R₁ R₂ L <|
    ((TensorProduct.rid R N).isWeaklyRegular_congr _).mp h.isWeaklyRegular_lTensor

omit [IsLocalization.Away (algebraMap R R₁ g) L] in
/-- The sequence `f, g` is weakly regular on the sections of a gluing datum over `D(f) ∪ D(g)`, as
soon as `f` is regular on the chart `D(g)`. -/
theorem isWeaklyRegular_sections (hf : IsSMulRegular D.right f) :
    IsWeaklyRegular D.sections [f, g] := by
  have hu₁ := IsLocalization.Away.algebraMap_isUnit (S := R₁) f
  have hu₂ := IsLocalization.Away.algebraMap_isUnit (S := R₂) g
  have huL := IsLocalization.Away.algebraMap_isUnit (S := L) (algebraMap R R₂ f)
  rw [← IsScalarTower.algebraMap_apply] at huL
  rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff, isSMulRegular_quotSMulTop_iff]
  refine ⟨fun s t hst ↦ D.sections_ext ?_ (hf congr(($hst : D.left × D.right).2)), ?_⟩
  · refine hu₁.smul_left_cancel.mp ?_
    rw [algebraMap_smul, algebraMap_smul]
    exact congr(($hst : D.left × D.right).1)
  rintro ⟨⟨m₁, m₂⟩, hm⟩ ⟨⟨c₁, c₂⟩, hc⟩ h
  -- If `f c = g m`, then `m = f n` for `n = (f⁻¹ m₁, g⁻¹ c₂)`.
  have h₂ : f • c₂ = g • m₂ := congr(($h : D.left × D.right).2)
  obtain ⟨n₁, rfl⟩ : ∃ n₁, f • n₁ = m₁ :=
    ⟨(↑hu₁.unit⁻¹ : R₁) • m₁, by rw [← algebraMap_smul R₁ f, smul_smul]; simp⟩
  obtain ⟨n₂, rfl⟩ : ∃ n₂, g • n₂ = c₂ :=
    ⟨(↑hu₂.unit⁻¹ : R₂) • c₂, by rw [← algebraMap_smul R₂ g, smul_smul]; simp⟩
  obtain rfl : f • n₂ = m₂ := hu₂.smul_left_cancel.mp <| by
    rw [algebraMap_smul, algebraMap_smul, ← h₂, smul_comm]
  refine (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    ⟨⟨(n₁, n₂), (D.mem_sections_iff _).mpr <| huL.smul_left_cancel.mp ?_⟩, trivial, rfl⟩
  have hm' := (D.mem_sections_iff _).mp hm
  rwa [← map_smul, algebraMap_smul, algebraMap_smul, ← tmul_smul, ← tmul_smul]

end TwoCharts

section Equivalence

variable [Algebra R L] [IsScalarTower R R₁ L] [IsScalarTower R R₂ L] {f g : R}
  [IsLocalization.Away f R₁] [IsLocalization.Away g R₂]
  [IsLocalization.Away (algebraMap R R₁ g) L] [IsLocalization.Away (algebraMap R R₂ f) L]

variable (R₁ R₂ L) in
/-- The functor of global sections, from vector bundles on `D(f) ∪ D(g)` to finite projective
`R`-modules, when it takes finite projective values. -/
@[expose, simps! obj_obj map_hom]
def twoChartSectionsFunctor
    (hs : finiteProjective R R₁ R₂ L ≤
      (finiteProjectiveModules R).inverseImage (sectionsFunctor R R₁ R₂ L)) :
    (finiteProjective R R₁ R₂ L).FullSubcategory ⥤ (finiteProjectiveModules R).FullSubcategory :=
  (finiteProjectiveModules R).lift ((finiteProjective R R₁ R₂ L).ι ⋙ sectionsFunctor R R₁ R₂ L)
    fun D ↦ hs D.obj D.property

variable (R₁ R₂ L) in
/-- Suppose that `f, g` is weakly regular on `R` and that the global sections of every vector bundle
on `D(f) ∪ D(g)` form a finite projective `R`-module. Then finite projective `R`-modules are
equivalent to vector bundles on `D(f) ∪ D(g)`, given by gluing data on the two charts. The inverse
takes global sections. -/
@[expose, simps! functor inverse]
noncomputable def twoChartEquiv (hfg : IsWeaklyRegular R [f, g])
    (hs : finiteProjective R R₁ R₂ L ≤
      (finiteProjectiveModules R).inverseImage (sectionsFunctor R R₁ R₂ L)) :
    (finiteProjectiveModules R).FullSubcategory ≌ (finiteProjective R R₁ R₂ L).FullSubcategory :=
  have hu (M : (finiteProjectiveModules R).FullSubcategory) :
      IsIso ((canAdjunction R R₁ R₂ L).unit.app M.obj) := by
    have := (finiteProjectiveModules_iff.mp M.property).2
    rw [canAdjunction_unit_app]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (bijective_canUnit_of_flat (N := M.obj) R₁ R₂ L hfg)
  .mk (finiteProjectiveCanFunctor R R₁ R₂ L) (twoChartSectionsFunctor R₁ R₂ L hs)
    (NatIso.ofComponents
      (fun M ↦ (finiteProjectiveModules R).isoMk
        (@asIso _ _ _ _ ((canAdjunction R R₁ R₂ L).unit.app M.obj) (hu M)))
      fun φ ↦ ObjectProperty.hom_ext _ ((canAdjunction R R₁ R₂ L).unit.naturality φ.hom))
    (NatIso.ofComponents
      (fun D ↦ (finiteProjective R R₁ R₂ L).isoMk
        (@asIso _ _ _ _ D.obj.compareHom (D.obj.isIso_compareHom_of_away f g)))
      fun φ ↦ ObjectProperty.hom_ext _ (canMap_sectionsMap_comp_compareHom _ φ.hom))

section

variable (hfg : IsWeaklyRegular R [f, g]) (hs : finiteProjective R R₁ R₂ L ≤
  (finiteProjectiveModules R).inverseImage (sectionsFunctor R R₁ R₂ L))

/-- The counit of `twoChartEquiv` is the comparison morphism. -/
@[simp]
theorem twoChartEquiv_counitIso_hom_app_hom (D : (finiteProjective R R₁ R₂ L).FullSubcategory) :
    ((twoChartEquiv R₁ R₂ L hfg hs).counitIso.hom.app D).hom = D.obj.compareHom :=
  rfl

end

end Equivalence

end PatchingData

end TauCeti
