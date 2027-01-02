/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Submodule.Superfluous

import TauCeti.LinearAlgebra.Pi.Map

/-!
# Surjections onto products of distinct simple modules

Given finitely many maps with common source onto pairwise nonisomorphic simple modules,
one can prescribe all their values at once (`TauCeti.surjective_pi_of_isSimpleModule`).
More generally, suppose each target has a simple quotient with superfluous kernel.
If these quotients are pairwise nonisomorphic and the composites onto them are surjective,
the original maps are jointly surjective (`TauCeti.surjective_pi_of_isSuperfluous_ker`).
This applies in particular to projective covers of distinct simples.
-/

public section

namespace TauCeti

variable {R : Type*} [Ring R] {I : Type*} [Finite I]
  {L : I → Type*} [∀ i, AddCommGroup (L i)] [∀ i, Module R (L i)]
  [∀ i, IsSimpleModule R (L i)]
  {M : Type*} [AddCommMonoid M] [Module R M]

/-- Surjections onto a finite family of pairwise nonisomorphic simple modules are
jointly surjective. A simple quotient of the product can see only one coordinate. -/
theorem surjective_pi_of_isSimpleModule (hL : ∀ i j, Nonempty (L i ≃ₗ[R] L j) → i = j)
    {p : ∀ i, M →ₗ[R] L i} (hp : ∀ i, Function.Surjective (p i)) :
    Function.Surjective (LinearMap.pi p) := by
  classical
  rw [← LinearMap.range_eq_top]
  refine (eq_top_or_exists_le_coatom _).resolve_right ?_
  rintro ⟨K, hK, hle⟩
  have := isSimpleModule_iff_isCoatom.mpr hK
  have := IsSimpleModule.nontrivial R ((∀ i, L i) ⧸ K)
  let g := fun i ↦ K.mkQ ∘ₗ LinearMap.single R L i
  let iso (i : I) (hi : g i ≠ 0) : L i ≃ₗ[R] ((∀ j, L j) ⧸ K) :=
    LinearEquiv.ofBijective (g i) (LinearMap.bijective_of_ne_zero hi)
  apply LinearMap.ne_zero_of_surjective K.mkQ_surjective
  refine LinearMap.pi_ext' fun i ↦ ?_
  rw [LinearMap.zero_comp]
  by_contra hi
  -- The simple quotient sees only this coordinate, so it cannot kill the joint image.
  have hfactor : K.mkQ = g i ∘ₗ LinearMap.proj i := by
    refine LinearMap.pi_ext' fun j ↦ ?_
    rw [LinearMap.comp_assoc]
    by_cases hij : i = j
    · subst j
      rw [LinearMap.proj_comp_single_same, LinearMap.comp_id]
    rw [LinearMap.proj_comp_single_ne _ _ _ _ hij, LinearMap.comp_zero]
    by_contra hj
    exact hij (hL i j ⟨(iso i hi).trans (iso j hj).symm⟩)
  have hz : K.mkQ ∘ₗ LinearMap.pi p = 0 := LinearMap.range_le_ker_iff.mp (by
    rw [Submodule.ker_mkQ]
    exact hle)
  rw [hfactor, LinearMap.comp_assoc, LinearMap.proj_pi] at hz
  exact hi ((LinearMap.cancel_right (hp i)).mp (hz.trans (LinearMap.zero_comp _).symm))

/-- Maps to a finite family of modules are jointly surjective if they surject onto
pairwise nonisomorphic simple quotients with superfluous kernels. In particular this
applies to the sources of projective covers of distinct simples. -/
theorem surjective_pi_of_isSuperfluous_ker (hL : ∀ i j, Nonempty (L i ≃ₗ[R] L j) → i = j)
    {P : I → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    {f : ∀ i, P i →ₗ[R] L i} (hf : ∀ i, IsSuperfluous (LinearMap.ker (f i)))
    {p : ∀ i, M →ₗ[R] P i} (hp : ∀ i, Function.Surjective (f i ∘ₗ p i)) :
    Function.Surjective (LinearMap.pi p) := by
  let (i : I) := Module.addCommMonoidToAddCommGroup R (M := P i)
  have hker : IsSuperfluous (LinearMap.ker (LinearMap.piMap f)) := by
    rw [LinearMap.ker_piMap]
    exact isSuperfluous_pi_univ hf
  apply hker.surjective_of_surjective_comp
  simp only [LinearMap.piMap, LinearMap.pi_comp, LinearMap.comp_assoc, LinearMap.proj_pi]
  exact surjective_pi_of_isSimpleModule hL hp

end TauCeti
