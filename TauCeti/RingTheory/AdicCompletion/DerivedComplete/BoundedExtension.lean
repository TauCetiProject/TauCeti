/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Extension
public import TauCeti.RingTheory.AdicCompletion.BoundedPowerTorsion
public import TauCeti.RingTheory.Regular.IsSMulRegular

/-!
# Maps from a principal completion into a derived complete module

For a module with bounded power torsion, precomposition with the canonical map to its
principal completion is an equivalence on linear maps into a derived complete module.
In particular the target does not have to be separated.
-/

public section

open TauCeti

namespace AdicCompletion

variable {R M N : Type*} [CommRing R] [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N] {r : R} {k : ℕ}

/-- Restriction along `of` for sources of bounded power torsion and derived complete targets. -/
@[expose] noncomputable def linearMapEquivOfBoundedTorsion
    (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0)
    (hN : IsDerivedComplete (Ideal.span {r}) N) :
    (AdicCompletion (Ideal.span {r}) M →ₗ[R] N) ≃ₗ[R] (M →ₗ[R] N) := by
  let ι := of (Ideal.span {r}) M
  refine LinearEquiv.ofBijective (LinearMap.lcomp R N ι) ⟨?_, fun f ↦ ?_⟩
  · intro g g' h
    exact semilinearMap_ext_of_isDerivedComplete (Submodule.fg_span_singleton r)
      (by simpa using hN) (LinearMap.congr_fun h)
  have hk : LinearMap.ker ι ≤ LinearMap.ker f := fun _ hx ↦
    hN.apply_eq_zero_of_le_pointwise_smul (Ideal.mem_span_singleton_self r) f
      (K := LinearMap.ker ι) (by
        rw [ker_of_span_singleton]
        exact Submodule.iInf_pow_smul_top_le_smul_of_bounded_torsion ht) hx
  obtain ⟨g, hg⟩ := hN.exists_comp_subtype_eq
    (bijective_smul_quotient_range_of_bounded_torsion ht)
    ((LinearMap.ker ι).liftQ f hk ∘ₗ ι.quotKerEquivRange.symm.toLinearMap)
  refine ⟨g, LinearMap.ext fun m ↦ (LinearMap.congr_fun hg ⟨ι m, m, rfl⟩).trans ?_⟩
  have hm : ι.quotKerEquivRange.symm ⟨ι m, m, rfl⟩ = Submodule.Quotient.mk m :=
    ι.quotKerEquivRange_symm_apply_image m _
  rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hm, Submodule.liftQ_apply]

variable (ht : ∀ x : M, r ^ (k + 1) • x = 0 → r ^ k • x = 0)
  (hN : IsDerivedComplete (Ideal.span {r}) N)

@[simp]
theorem linearMapEquivOfBoundedTorsion_apply
    (f : AdicCompletion (Ideal.span {r}) M →ₗ[R] N) :
    linearMapEquivOfBoundedTorsion ht hN f = f ∘ₗ of (Ideal.span {r}) M := rfl

@[simp]
theorem linearMapEquivOfBoundedTorsion_symm_of (f : M →ₗ[R] N) (m : M) :
    (linearMapEquivOfBoundedTorsion ht hN).symm f (of (Ideal.span {r}) M m) = f m :=
  LinearMap.congr_fun ((linearMapEquivOfBoundedTorsion ht hN).apply_symm_apply f) m

/-- A commuting square of linear maps stays commutative after extending both horizontal
maps to the completions of their sources. -/
theorem linearMapEquivOfBoundedTorsion_naturality
    {M' N' : Type*} [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']
    {k' : ℕ} (ht' : ∀ x : M', r ^ (k' + 1) • x = 0 → r ^ k' • x = 0)
    (hN' : IsDerivedComplete (Ideal.span {r}) N')
    (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (a : M →ₗ[R] M') (b : N →ₗ[R] N')
    (h : b ∘ₗ f = g ∘ₗ a) :
    b ∘ₗ (linearMapEquivOfBoundedTorsion ht hN).symm f =
      (linearMapEquivOfBoundedTorsion ht' hN').symm g ∘ₗ map (Ideal.span {r}) a := by
  apply (linearMapEquivOfBoundedTorsion ht hN').injective
  refine LinearMap.ext fun x ↦ ?_
  simp only [linearMapEquivOfBoundedTorsion_apply, LinearMap.comp_apply,
    linearMapEquivOfBoundedTorsion_symm_of, LinearMap.restrictScalars_apply, map_of]
  exact LinearMap.congr_fun h x

end AdicCompletion
