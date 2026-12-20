/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.Algebra.Module.LocalizedModule.Submodule
import TauCeti.Algebra.Module.Submodule.Pointwise.SMulTop
import TauCeti.Algebra.Module.Torsion.Basic

/-!
# Exactness after the inversion of a scalar and modulo the scalar

Let `M₃ → M₂ → M₁ → M₀` be a complex of modules over a commutative ring `R`, and let `r` be an
element of `R` that acts injectively on `M₁`. This file proves that the complex is exact at `M₁` if
it is exact at `M₁` after the inversion of `r`, and exact at `M₂` modulo `r`. There is a shift of
the degree: the test modulo `r` is in the degree before the degree of the conclusion.

Conversely, if `r` acts injectively on `M₀`, then exactness at `M₂` and `M₁` implies the two tests,
by `IsLocalizedModule.map_exact` and
`QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last`. For a complex with two
nonzero terms `M₂ → M₁`, the theorem gives only the surjectivity of this map. The theorem
`TauCeti.bijective_iff_injective_quotSMulTop_map` is a related criterion for bijectivity. It
assumes that `r` is regular on both modules and that the map is bijective after the localization.

Over the ring `ℤ_ℓ` and for `r = ℓ`, these are the tests on the generic fibre and on the special
fibre.

## Main results

* `Function.Exact.of_exists_pow_smul_mem_of_forall_mem`: the criterion in terms of elements.
* `Function.Exact.of_isLocalizedModule_of_quotSMulTop`: the criterion in terms of the localization
  and of the reduction.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.5 and Theorem VIII.5.1](https://arxiv.org/abs/2102.13459)
-/

public section

section Elements

variable {R M₀ M₁ M₂ M₃ : Type*} [Semiring R] [AddCommMonoid M₀] [Module R M₀] [AddCommMonoid M₁]
  [Module R M₁] [AddCommMonoid M₂] [Module R M₂] [AddCommMonoid M₃] [Module R M₃]
  {e : M₃ →ₗ[R] M₂} {f : M₂ →ₗ[R] M₁} {g : M₁ →ₗ[R] M₀} {r : R}

/-- **Exactness from the two fibres, in terms of elements.** Let `r` act injectively on `M₁`.
Suppose that for each `x` in the kernel of `g` a multiple `r ^ n • x` is in the range of `f`, and
that each `y` with `f y ∈ r • M₁` is in the range of `e` up to `r • M₂`. Then the complex is exact
at `M₁`. -/
theorem Function.Exact.of_exists_pow_smul_mem_of_forall_mem (hef : f ∘ₗ e = 0) (hfg : g ∘ₗ f = 0)
    (hr : IsSMulRegular M₁ r) (hgen : ∀ x, g x = 0 → ∃ n : ℕ, r ^ n • x ∈ LinearMap.range f)
    (hspec : ∀ y x, f y = r • x → ∃ z w, y = e z + r • w) : Function.Exact f g := by
  refine fun x ↦ ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨n, hn⟩ := hgen x hx
    refine (Submodule.forall_pow_smul_mem_iff_forall_smul_mem (LinearMap.range f) r).mpr ?_ n x hn
    rintro x ⟨y, hy⟩
    obtain ⟨z, w, rfl⟩ := hspec y x hy
    refine ⟨w, hr ?_⟩
    simpa [← LinearMap.comp_apply, hef] using hy
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun hfg y

end Elements

section Localization

variable {R M₀ M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁]
  [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
  {e : M₃ →ₗ[R] M₂} {f : M₂ →ₗ[R] M₁} {g : M₁ →ₗ[R] M₀} {r : R}

/-- **Exactness from the two fibres.** Let `r` act injectively on `M₁`. If the complex is exact at
`M₁` after the inversion of `r`, and exact at `M₂` modulo `r`, then it is exact at `M₁`. -/
theorem Function.Exact.of_isLocalizedModule_of_quotSMulTop {N₀ N₁ N₂ : Type*} [AddCommGroup N₀]
    [Module R N₀] [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₂] [Module R N₂]
    (p₀ : M₀ →ₗ[R] N₀) (p₁ : M₁ →ₗ[R] N₁) (p₂ : M₂ →ₗ[R] N₂)
    [IsLocalizedModule (Submonoid.powers r) p₀] [IsLocalizedModule (Submonoid.powers r) p₁]
    [IsLocalizedModule (Submonoid.powers r) p₂] (hef : f ∘ₗ e = 0) (hfg : g ∘ₗ f = 0)
    (hr : IsSMulRegular M₁ r)
    (hgen : Function.Exact (IsLocalizedModule.map (Submonoid.powers r) p₂ p₁ f)
      (IsLocalizedModule.map (Submonoid.powers r) p₁ p₀ g))
    (hspec : Function.Exact (QuotSMulTop.map r e) (QuotSMulTop.map r f)) :
    Function.Exact f g := by
  refine .of_exists_pow_smul_mem_of_forall_mem hef hfg hr (fun x hx ↦ ?_) fun y x hy ↦ ?_
  · have h : p₁ x ∈ LinearMap.range (IsLocalizedModule.map (Submonoid.powers r) p₂ p₁ f) :=
      LinearMap.mem_range.mpr ((hgen _).mp (by rw [IsLocalizedModule.map_apply, hx, map_zero]))
    rw [LinearMap.range_localizedMap_eq_localized₀_range,
      ← IsLocalizedModule.mk'_one (Submonoid.powers r) p₁ x, Submodule.mk'_mem_localized₀_iff] at h
    obtain ⟨⟨_, n, rfl⟩, h⟩ := h
    exact ⟨n, h⟩
  · obtain ⟨z, hz⟩ := (hspec (Submodule.Quotient.mk y)).mp (by
      rw [QuotSMulTop.map_apply_mk, hy, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_top_iff_exists]
      exact ⟨x, rfl⟩)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    rw [QuotSMulTop.map_apply_mk, Submodule.Quotient.eq, Submodule.mem_smul_top_iff_exists] at hz
    obtain ⟨w, hw⟩ := hz
    exact ⟨z, -w, by rw [smul_neg, hw]; abel⟩

end Localization
