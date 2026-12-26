/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Patching.Ideals

/-!
# Short exactness is detected on a cover of the maximal ideals

Let `R → R₁, R₂` be two algebras such that each maximal ideal of `R` comes from a prime of `R₁` or
of `R₂`, as for the two corner rings of a glueing pair. Let `M₁ → M → M₂` be a sequence of finite
`R`-modules with zero composite, where `M` and `M₂` are projective. It is short exact if and only if
its base changes to `R₁` and to `R₂` are short exact. So the extension of scalars to the two pieces
preserves and reflects short exact sequences of finite projective modules.

## Main results

* `LinearMap.injective_baseChange_of_comp_eq_id`: the base change of a split injection is injective.
* `LinearMap.exists_comp_subtype_ker_eq_id`: the kernel of a surjection onto a projective module is
  a direct summand.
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

/-- A surjection onto a projective module splits, so the inclusion of its kernel has a left
inverse. -/
theorem exists_comp_subtype_ker_eq_id [Module.Projective R M₂] {g : M →ₗ[R] M₂}
    (hg : Function.Surjective g) : ∃ p : M →ₗ[R] g.ker, p ∘ₗ g.ker.subtype = id :=
  (((g.exact_subtype_ker_map).split_tfae g.ker.injective_subtype hg).out 1 2).mp
    (Module.projective_lifting_property g id hg)

/-- The base change of a linear map with a left inverse is injective. -/
theorem injective_baseChange_of_comp_eq_id {f : M₁ →ₗ[R] M} {r : M →ₗ[R] M₁}
    (h : r ∘ₗ f = id) : Function.Injective (f.baseChange S) :=
  Function.LeftInverse.injective (g := r.baseChange S) fun x => by
    rw [← comp_apply, ← baseChange_comp, h, baseChange_id, id_apply]

/-- If the base change of `g` to `S` is surjective, then the cokernel of `g` vanishes over `S`. -/
theorem subsingleton_tensorProduct_quotient_range {g : M →ₗ[R] M₂}
    (hS : Function.Surjective (g.baseChange S)) : Subsingleton (S ⊗[R] (M₂ ⧸ g.range)) := by
  have hzero : g.range.mkQ.baseChange S ∘ₗ g.baseChange S = 0 := by
    rw [← baseChange_comp, g.range_mkQ_comp, baseChange_zero]
  have hq : Function.Surjective (g.range.mkQ.baseChange S) := by
    simpa only [baseChange_eq_lTensor] using lTensor_surjective S g.range.mkQ_surjective
  refine subsingleton_of_forall_eq 0 fun y => ?_
  obtain ⟨x, rfl⟩ := hq y
  obtain ⟨z, rfl⟩ := hS x
  exact DFunLike.congr_fun hzero z

/-- If `g` is a surjection onto a projective module and its base change to `S` is injective, then
the kernel of `g` vanishes over `S`. -/
theorem subsingleton_tensorProduct_ker [Module.Projective R M₂] {g : M →ₗ[R] M₂}
    (hg : Function.Surjective g) (hS : Function.Injective (g.baseChange S)) :
    Subsingleton (S ⊗[R] g.ker) := by
  obtain ⟨p, hp⟩ := exists_comp_subtype_ker_eq_id hg
  refine subsingleton_of_forall_eq 0 fun y => injective_baseChange_of_comp_eq_id S hp (hS ?_)
  simp only [map_zero, ← comp_apply, ← baseChange_comp, g.comp_ker_subtype, baseChange_zero,
    LinearMap.zero_apply]

/-- A short exact sequence with projective quotient stays short exact after base change. -/
theorem injective_exact_surjective_baseChange [Module.Projective R M₂] {f : M₁ →ₗ[R] M}
    {g : M →ₗ[R] M₂} (hf : Function.Injective f) (hfg : Function.Exact f g)
    (hg : Function.Surjective g) :
    Function.Injective (f.baseChange S) ∧ Function.Exact (f.baseChange S) (g.baseChange S) ∧
      Function.Surjective (g.baseChange S) := by
  obtain ⟨s, hs⟩ := Module.projective_lifting_property g LinearMap.id hg
  obtain ⟨r, hr⟩ := ((hfg.split_tfae hf hg).out 1 2).mp
    (⟨s, hs⟩ : ∃ l, g ∘ₗ l = LinearMap.id)
  refine ⟨injective_baseChange_of_comp_eq_id S hr, ?_, ?_⟩
  · simpa only [baseChange_eq_lTensor] using lTensor_exact S hfg hg
  · simpa only [baseChange_eq_lTensor] using lTensor_surjective S hg

/-- If `g ∘ₗ f = 0`, `g` is a surjection onto a projective module and the base change of the
sequence to `S` is exact, then the base change of `f` maps onto that of the kernel of `g`. -/
theorem surjective_baseChange_codRestrict_ker [Module.Projective R M₂] {f : M₁ →ₗ[R] M}
    {g : M →ₗ[R] M₂} (hgf : ∀ x, f x ∈ g.ker) (hg : Function.Surjective g)
    (hS : Function.Exact (f.baseChange S) (g.baseChange S)) :
    Function.Surjective ((f.codRestrict g.ker hgf).baseChange S) := by
  intro y
  obtain ⟨p, hp⟩ := exists_comp_subtype_ker_eq_id hg
  have hy : g.baseChange S (g.ker.subtype.baseChange S y) = 0 := by
    rw [← comp_apply, ← baseChange_comp, g.comp_ker_subtype, baseChange_zero, LinearMap.zero_apply]
  obtain ⟨x, hx⟩ := (hS _).mp hy
  refine ⟨x, injective_baseChange_of_comp_eq_id S hp ?_⟩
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
  have := LinearMap.subsingleton_tensorProduct_quotient_range R₁ h₁
  have := LinearMap.subsingleton_tensorProduct_quotient_range R₂ h₂
  have := hcover.subsingleton_of_tensorProduct (M₂ ⧸ g.range)
  rwa [Submodule.Quotient.subsingleton_iff, LinearMap.range_eq_top] at this

/-- If every maximal ideal of `R` comes from a prime of `R₁` or of `R₂`, a surjection from a finite
`R`-module onto a projective one is injective as soon as its base changes to `R₁` and to `R₂` are
injective. -/
theorem CoversMaximal.injective_of_surjective_of_injective_baseChange
    (hcover : CoversMaximal R R₁ R₂) [Module.Finite R M] [Module.Projective R M₂]
    {g : M →ₗ[R] M₂} (hg : Function.Surjective g) (h₁ : Function.Injective (g.baseChange R₁))
    (h₂ : Function.Injective (g.baseChange R₂)) : Function.Injective g := by
  obtain ⟨p, hp⟩ := LinearMap.exists_comp_subtype_ker_eq_id hg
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
  refine ⟨fun ⟨hf, hfg, hg⟩ => ⟨LinearMap.injective_exact_surjective_baseChange R₁ hf hfg hg,
    LinearMap.injective_exact_surjective_baseChange R₂ hf hfg hg⟩, ?_⟩
  rintro ⟨⟨hf₁, hfg₁, hg₁⟩, hf₂, hfg₂, hg₂⟩
  have hg := hcover.surjective_of_surjective_baseChange hg₁ hg₂
  obtain ⟨p, hp⟩ := LinearMap.exists_comp_subtype_ker_eq_id hg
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
