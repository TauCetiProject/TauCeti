/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Ideals

import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Exact
import TauCeti.LinearAlgebra.TensorProduct.Quotient

/-!
# Short exactness is detected on a cover of the maximal ideals

Let `R → R₁, R₂` be two algebras such that each maximal ideal of `R` comes from a prime of `R₁` or
of `R₂`, as for the two corner rings of a glueing pair. Let `M₁ → M → M₂` be a sequence of finite
`R`-modules with zero composite, where `M` and `M₂` are projective. It is short exact if and only if
its base changes to `R₁` and to `R₂` are short exact. So the extension of scalars to the two pieces
preserves and reflects short exact sequences of finite projective modules.

## Main results

* `TauCeti.ExactSquare.CoversMaximal.surjective_of_surjective_baseChange`: a linear map into a
  finite module is surjective if both of its base changes are.
* `TauCeti.ExactSquare.CoversMaximal.injective_of_surjective_of_injective_baseChange`: a surjection
  from a finite module onto a projective one is injective if both of its base changes are.
* `TauCeti.ExactSquare.CoversMaximal.injective_exact_surjective_iff_baseChange`: under the
  hypotheses above, short exactness is equivalent to short exactness of both base changes.

## References

* The Stacks Project, Section 15.92, <https://stacks.math.columbia.edu/tag/0BNI>.
-/

public section

open scoped TensorProduct

namespace LinearMap

variable {R : Type*} [CommRing R] (S : Type*) [CommRing S] [Algebra R S]
variable {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M] [Module R M]
  [AddCommGroup M₂] [Module R M₂]

/-- If `g` is a surjection onto a flat module and its base change to `S` is injective, then
the kernel of `g` vanishes over `S`. -/
theorem subsingleton_tensorProduct_ker [Module.Flat R M₂] {g : M →ₗ[R] M₂}
    (hg : Function.Surjective g) (hS : Function.Injective (g.baseChange S)) :
    Subsingleton (S ⊗[R] g.ker) := by
  have hinj : Function.Injective (g.ker.subtype.baseChange S) := by
    rw [baseChange_eq_lTensor]
    exact lTensor_injective_of_exact_of_flat g hg _ g.ker.injective_subtype
      g.exact_subtype_ker_map S
  refine subsingleton_of_forall_eq 0 fun y => hinj (hS ?_)
  simp only [map_zero, ← comp_apply, ← baseChange_comp, g.comp_ker_subtype, baseChange_zero,
    LinearMap.zero_apply]

/-- If `g ∘ₗ f = 0`, `g` is a surjection onto a flat module and the base change of the
sequence to `S` is exact, then the base change of `f` maps onto that of the kernel of `g`. -/
theorem surjective_baseChange_codRestrict_ker [Module.Flat R M₂] {f : M₁ →ₗ[R] M}
    {g : M →ₗ[R] M₂} (hgf : ∀ x, f x ∈ g.ker) (hg : Function.Surjective g)
    (hS : Function.Exact (f.baseChange S) (g.baseChange S)) :
    Function.Surjective ((f.codRestrict g.ker hgf).baseChange S) := by
  intro y
  have hinj : Function.Injective (g.ker.subtype.baseChange S) := by
    rw [baseChange_eq_lTensor]
    exact lTensor_injective_of_exact_of_flat g hg _ g.ker.injective_subtype
      g.exact_subtype_ker_map S
  have hy : g.baseChange S (g.ker.subtype.baseChange S y) = 0 := by
    rw [← comp_apply, ← baseChange_comp, g.comp_ker_subtype, baseChange_zero, LinearMap.zero_apply]
  obtain ⟨x, hx⟩ := (hS _).mp hy
  refine ⟨x, hinj ?_⟩
  rwa [← comp_apply, ← baseChange_comp, subtype_comp_codRestrict]

end LinearMap

namespace TauCeti
namespace ExactSquare

variable {R R₁ R₂ : Type*} [CommRing R] [CommRing R₁] [CommRing R₂]
  [Algebra R R₁] [Algebra R R₂]
variable {M₁ M M₂ : Type*} [AddCommGroup M₁] [Module R M₁] [AddCommGroup M] [Module R M]
  [AddCommGroup M₂] [Module R M₂]

/-- If every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`, a linear map into a finite
`R`-module is surjective as soon as its base changes to `R₁` and to `R₂` are surjective. -/
theorem CoversMaximal.surjective_of_surjective_baseChange (hcover : CoversMaximal R R₁ R₂)
    [Module.Finite R M₂] {g : M →ₗ[R] M₂} (h₁ : Function.Surjective (g.baseChange R₁))
    (h₂ : Function.Surjective (g.baseChange R₂)) : Function.Surjective g := by
  have := (Submodule.baseChange_eq_top_iff_subsingleton R₁ g.range).mp
    (by rw [← LinearMap.range_baseChange, LinearMap.range_eq_top.mpr h₁])
  have := (Submodule.baseChange_eq_top_iff_subsingleton R₂ g.range).mp
    (by rw [← LinearMap.range_baseChange, LinearMap.range_eq_top.mpr h₂])
  have := hcover.subsingleton_of_tensorProduct (M₂ ⧸ g.range)
  rwa [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at this

/-- If every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`, a surjection from a finite
`R`-module onto a projective one is injective as soon as its base changes to `R₁` and to `R₂` are
injective. -/
theorem CoversMaximal.injective_of_surjective_of_injective_baseChange
    (hcover : CoversMaximal R R₁ R₂) [Module.Finite R M] [Module.Projective R M₂]
    {g : M →ₗ[R] M₂} (hg : Function.Surjective g) (h₁ : Function.Injective (g.baseChange R₁))
    (h₂ : Function.Injective (g.baseChange R₂)) : Function.Injective g := by
  have : Module.Projective R g.range :=
    .of_equiv (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg)).symm
  obtain ⟨p, hp⟩ := g.exists_leftInverse_subtype_ker_of_projective_range
  have : Module.Finite R g.ker := .of_surjective p fun x => ⟨x, LinearMap.congr_fun hp x⟩
  have := LinearMap.subsingleton_tensorProduct_ker R₁ hg h₁
  have := LinearMap.subsingleton_tensorProduct_ker R₂ hg h₂
  have := hcover.subsingleton_of_tensorProduct g.ker
  exact LinearMap.ker_eq_bot.mp (Submodule.subsingleton_iff_eq_bot.mp this)

/-- If every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`, a sequence
`M₁ → M → M₂` of finite `R`-modules with zero composite, where `M` and `M₂` are projective, is short
exact if and only if its base changes to `R₁` and to `R₂` are short exact. -/
theorem CoversMaximal.injective_exact_surjective_iff_baseChange (hcover : CoversMaximal R R₁ R₂)
    [Module.Finite R M₁] [Module.Finite R M] [Module.Projective R M]
    [Module.Finite R M₂] [Module.Projective R M₂] {f : M₁ →ₗ[R] M} {g : M →ₗ[R] M₂}
    (hgf : g ∘ₗ f = 0) :
    (Function.Injective f ∧ Function.Exact f g ∧ Function.Surjective g) ↔
      (Function.Injective (f.baseChange R₁) ∧
          Function.Exact (f.baseChange R₁) (g.baseChange R₁) ∧
          Function.Surjective (g.baseChange R₁)) ∧
        Function.Injective (f.baseChange R₂) ∧
          Function.Exact (f.baseChange R₂) (g.baseChange R₂) ∧
          Function.Surjective (g.baseChange R₂) := by
  constructor
  · rintro ⟨hf, hfg, hg⟩
    simp only [LinearMap.baseChange_eq_lTensor]
    exact ⟨⟨LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg R₁,
        lTensor_exact R₁ hfg hg, LinearMap.lTensor_surjective R₁ hg⟩,
      LinearMap.lTensor_injective_of_exact_of_flat g hg f hf hfg R₂,
      lTensor_exact R₂ hfg hg, LinearMap.lTensor_surjective R₂ hg⟩
  · rintro ⟨⟨hf₁, hfg₁, hg₁⟩, hf₂, hfg₂, hg₂⟩
    have hg := hcover.surjective_of_surjective_baseChange hg₁ hg₂
    have : Module.Projective R g.range :=
      .of_equiv (LinearEquiv.ofTop _ (LinearMap.range_eq_top.mpr hg)).symm
    obtain ⟨p, hp⟩ := g.exists_leftInverse_subtype_ker_of_projective_range
    have : Module.Projective R g.ker := .of_split g.ker.subtype p hp
    have : Module.Finite R g.ker := .of_surjective p fun x => ⟨x, LinearMap.congr_fun hp x⟩
    have hmem : ∀ x, f x ∈ g.ker := fun x => LinearMap.congr_fun hgf x
    -- `f` corestricted to the kernel of `g` is surjective, hence split, hence injective.
    have hf' := hcover.surjective_of_surjective_baseChange
      (LinearMap.surjective_baseChange_codRestrict_ker R₁ hmem hg hfg₁)
      (LinearMap.surjective_baseChange_codRestrict_ker R₂ hmem hg hfg₂)
    have hf'_inj : Function.Injective (f.codRestrict g.ker hmem) := by
      refine hcover.injective_of_surjective_of_injective_baseChange hf' ?_ ?_
      · refine Function.Injective.of_comp (f := g.ker.subtype.baseChange R₁) ?_
        rwa [← LinearMap.coe_comp, ← LinearMap.baseChange_comp, LinearMap.subtype_comp_codRestrict]
      · refine Function.Injective.of_comp (f := g.ker.subtype.baseChange R₂) ?_
        rwa [← LinearMap.coe_comp, ← LinearMap.baseChange_comp, LinearMap.subtype_comp_codRestrict]
    refine ⟨fun x y h => hf'_inj (Subtype.ext h), fun x => ⟨fun hx => ?_, ?_⟩, hg⟩
    · obtain ⟨y, hy⟩ := hf' ⟨x, hx⟩
      exact ⟨y, congrArg Subtype.val hy⟩
    · rintro ⟨y, rfl⟩
      exact hmem y

end ExactSquare
end TauCeti
