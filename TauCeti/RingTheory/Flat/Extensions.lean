/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.Algebra.FiveLemma
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.LocalRing.Module

/-!
# Extensions of flat modules

In a short exact sequence `0 → M → N → P → 0` of modules over a commutative ring, if `M` and
`P` are flat, then `N` is flat. This allows flatness of a quotient to be established from
simpler subquotients without requiring the ambient module to be flat. Likewise, if `N` and `P`
are flat, then so is `M`: a submodule of a flat module with flat quotient is flat.

## Main results

* `Function.Exact.flat_of_injective_of_surjective`: the middle term of a short exact sequence
  with flat outer terms is flat.
* `Module.Flat.of_exact_of_lTensor_quotient_injective`: for an exact pair `M → N → P → 0` with
  `N` flat, the cokernel `P` is flat when `M → N` stays injective after tensoring with every
  `R ⧸ I`.
* `LinearMap.lTensor_quotient_subtype_ker_injective`: if `ker f ∩ I M ⊆ I (ker f)`, the inclusion
  of `ker f` into the source `M` of `f` stays injective modulo `I`.
* `Module.Flat.of_surjective_of_ker_inf_smul_top_le`: the target of a surjection `f` from a flat
  module is flat when `ker f ∩ I M ⊆ I (ker f)` for every finitely generated ideal `I`.
* `Function.Exact.flat_left_of_injective_of_surjective`: the first term of a short exact
  sequence whose other two terms are flat is flat.
* `Submodule.flat_of_flat_quotient`: a submodule of a flat module with flat quotient is flat.
-/

public section

open TensorProduct

universe u v w x

variable {R : Type u} {M : Type v} {N : Type w} {P : Type x} [CommRing R]
  [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
  [Module R M] [Module R N] [Module R P]

/-- The middle term of a short exact sequence with flat outer terms is flat. -/
theorem Function.Exact.flat_of_injective_of_surjective
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    [Module.Flat R M] [Module.Flat R P] : Module.Flat R N := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ i hi
  -- Tensor the short exact sequence with `A` and `B`, and apply the injective four lemma.
  exact LinearMap.injective_of_surjective_of_injective_of_injective
    (0 : Unit →ₗ[R] A ⊗[R] M) (f.lTensor A) (g.lTensor A)
    (0 : Unit →ₗ[R] B ⊗[R] M) (f.lTensor B) (g.lTensor B)
    (0 : Unit →ₗ[R] Unit) (i.rTensor M) (i.rTensor N) (i.rTensor P)
    (by simp) (by simp) (by simp)
    ((LinearMap.exact_zero_iff_injective Unit _).mpr
      (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h A))
    (lTensor_exact A h hg)
    ((LinearMap.exact_zero_iff_injective Unit _).mpr
      (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h B))
    (Function.surjective_to_subsingleton _)
    (Module.Flat.rTensor_preserves_injective_linearMap i hi)
    (Module.Flat.rTensor_preserves_injective_linearMap i hi)

/-- **A cokernel is flat when the presentation stays injective modulo ideals.** Let
`f : M → N` and `g : N → P` be exact with `g` surjective and `N` flat over `R`. If
`id ⊗ f : (R ⧸ I) ⊗[R] M → (R ⧸ I) ⊗[R] N` is injective for every finitely generated ideal `I`,
then `P` is flat over `R`. In terms of `Tor`, the hypothesis kills the image of
`Tor₁(R ⧸ I, P)` in `(R ⧸ I) ⊗[R] M`, and flatness of `N` makes `Tor₁(R ⧸ I, P) → (R ⧸ I) ⊗[R] M`
injective. No flatness of `M` and no injectivity of `f` is needed. -/
theorem Module.Flat.of_exact_of_lTensor_quotient_injective [Module.Flat R N]
    (f : M →ₗ[R] N) (g : N →ₗ[R] P) (hexact : Function.Exact f g)
    (hg : Function.Surjective g)
    (hf : ∀ ⦃I : Ideal R⦄, I.FG → Function.Injective (LinearMap.lTensor (R ⧸ I) f)) :
    Module.Flat R P := by
  rw [Module.Flat.iff_rTensor_injective]
  intro I hI
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  -- Chase the diagram formed by tensoring `M → N → P` with `I → R → R ⧸ I`.
  exact lTensor_injective_of_exact_of_exact_of_rTensor_injective hexact hg
    (LinearMap.exact_subtype_mkQ I) I.mkQ_surjective
    ((LinearMap.lTensor_inj_iff_rTensor_inj _ _).mp (hf hI))
    (Module.Flat.lTensor_preserves_injective_linearMap _ I.injective_subtype)

/-- Let `f : M → N` be a linear map with `ker f ∩ I M ⊆ I (ker f)`. Then the inclusion of `ker f`
stays injective modulo `I`. -/
theorem LinearMap.lTensor_quotient_subtype_ker_injective (f : M →ₗ[R] N) {I : Ideal R}
    (h : LinearMap.ker f ⊓ I • ⊤ ≤ I • LinearMap.ker f) :
    Function.Injective ((LinearMap.ker f).subtype.lTensor (R ⧸ I)) := by
  let K := LinearMap.ker f
  let q := (I • (⊤ : Submodule R K)).mapQ (I • (⊤ : Submodule R M)) K.subtype
    (Submodule.smul_top_le_comap_smul_top I K.subtype)
  have hq : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_mapQ]
    apply le_antisymm _ bot_le
    rw [Submodule.map_le_iff_le_comap, Submodule.comap_bot, Submodule.ker_mkQ]
    intro z hz
    exact (Submodule.mem_smul_top_iff I K z).mpr (h ⟨z.property, hz⟩)
  have he : (quotTensorEquivQuotSMul M I).toLinearMap ∘ₗ K.subtype.lTensor (R ⧸ I) =
      q ∘ₗ (quotTensorEquivQuotSMul K I).toLinearMap := by
    refine TensorProduct.ext' fun r z ↦ ?_
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    simp [q]
  intro x y hxy
  apply (quotTensorEquivQuotSMul K I).injective
  apply hq
  exact (LinearMap.congr_fun he x).symm.trans
    ((congrArg (quotTensorEquivQuotSMul M I) hxy).trans (LinearMap.congr_fun he y))

/-- **Flatness of a quotient by the intersection criterion.** Let `f : M → N` be surjective with
`M` flat over `R`. If `ker f ∩ I M ⊆ I (ker f)` for every finitely generated ideal `I`, then `N`
is flat over `R`. This is the converse of `LinearMap.ker_inf_smul_top_eq_smul_of_flat`: the
quotient `(ker f ∩ I M) ⧸ I (ker f)` is `Tor₁(R ⧸ I, N)`. -/
theorem Module.Flat.of_surjective_of_ker_inf_smul_top_le [Module.Flat R M] (f : M →ₗ[R] N)
    (hf : Function.Surjective f)
    (h : ∀ ⦃I : Ideal R⦄, I.FG → LinearMap.ker f ⊓ I • ⊤ ≤ I • LinearMap.ker f) :
    Module.Flat R N :=
  .of_exact_of_lTensor_quotient_injective (LinearMap.ker f).subtype f
    (LinearMap.exact_subtype_ker_map f) hf fun _ hI ↦
      f.lTensor_quotient_subtype_ker_injective (h hI)

/-- The first term of a short exact sequence whose middle and last terms are flat is flat. -/
theorem Function.Exact.flat_left_of_injective_of_surjective
    {f : M →ₗ[R] N} {g : N →ₗ[R] P} (h : Function.Exact f g)
    (hf : Function.Injective f) (hg : Function.Surjective g)
    [Module.Flat R N] [Module.Flat R P] : Module.Flat R M := by
  rw [Module.Flat.iff_rTensor_preserves_injective_linearMap]
  intro A B _ _ _ _ i hi
  -- `f ⊗ B ∘ i ⊗ M = i ⊗ N ∘ f ⊗ A`, and the right-hand side is injective since `P` and `N`
  -- are flat.
  refine Function.Injective.of_comp (f := f.lTensor B) ?_
  rw [← LinearMap.coe_comp, LinearMap.lTensor_comp_rTensor, ← LinearMap.rTensor_comp_lTensor,
    LinearMap.coe_comp]
  exact (Module.Flat.rTensor_preserves_injective_linearMap i hi).comp
    (LinearMap.lTensor_injective_of_exact_of_flat g hg f hf h A)

/-- A submodule of a flat module with flat quotient is flat. -/
theorem Submodule.flat_of_flat_quotient (p : Submodule R M) [Module.Flat R M]
    [Module.Flat R (M ⧸ p)] : Module.Flat R p :=
  (LinearMap.exact_subtype_mkQ p).flat_left_of_injective_of_surjective p.injective_subtype
    p.mkQ_surjective
