/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.Regular.IsSMulRegular

/-!
# Exactness after the inversion of a scalar and modulo the scalar

Let `M₃ → M₂ → M₁ → M₀` be a complex of modules over a commutative ring `R`, and let `r` be an
element of `R` that acts injectively on `M₁`. This file proves that the complex is exact at `M₁` if
it is exact at `M₁` after the inversion of `r`, and exact at `M₂` modulo `r`. There is a shift of
the degree: the test modulo `r` is in the degree before the degree of the conclusion. If `r` acts
injectively on `M₁` and `M₀`, then exactness at `M₂` and `M₁` implies the two tests.

For a short complex with two terms, this gives a criterion for isomorphisms. A linear map between
modules on which `r` acts injectively is bijective if and only if it is bijective after the
inversion of `r` and injective modulo `r`.

Over the ring `ℤ_ℓ` and for `r = ℓ`, these are the tests on the generic fibre and on the special
fibre.

## Main results

* `Function.Exact.of_exists_pow_smul_mem_of_forall_mem`: the criterion in terms of elements.
* `Function.Exact.of_isLocalizedModule_of_quotSMulTop`: the criterion in terms of the localization
  and of the reduction.
* `Function.Exact.quotSMulTop_map_of_isSMulRegular`: the converse for the reduction.
* `LinearMap.bijective_iff_isLocalizedModule_map_and_quotSMulTop_map`: the criterion for
  isomorphisms.

## References

* [L. Fargues, P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition VIII.3.5 and Theorem VIII.5.1](https://arxiv.org/abs/2102.13459)
-/

public section

variable {R M₀ M₁ M₂ M₃ : Type*} [CommRing R] [AddCommGroup M₀] [Module R M₀] [AddCommGroup M₁]
  [Module R M₁] [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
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
    clear hx
    induction n with
    | zero => simpa using hn
    | succ n ih =>
      obtain ⟨y, hy⟩ := hn
      rw [pow_succ', mul_smul] at hy
      obtain ⟨z, w, rfl⟩ := hspec y _ hy
      refine ih ⟨w, hr ?_⟩
      simpa [← LinearMap.comp_apply, hef] using hy
  · rintro ⟨y, rfl⟩
    exact LinearMap.congr_fun hfg y

section Localization

variable {N₀ N₁ N₂ : Type*} [AddCommGroup N₀] [Module R N₀] [AddCommGroup N₁] [Module R N₁]
  [AddCommGroup N₂] [Module R N₂] (p₀ : M₀ →ₗ[R] N₀) (p₁ : M₁ →ₗ[R] N₁) (p₂ : M₂ →ₗ[R] N₂)
  [IsLocalizedModule (Submonoid.powers r) p₁] [IsLocalizedModule (Submonoid.powers r) p₂]

private theorem exists_pow_smul_mem_range {x : M₁}
    (hx : p₁ x ∈ LinearMap.range (IsLocalizedModule.map (Submonoid.powers r) p₂ p₁ f)) :
    ∃ n : ℕ, r ^ n • x ∈ LinearMap.range f := by
  obtain ⟨y, hy⟩ := hx
  obtain ⟨⟨y, s⟩, rfl⟩ := IsLocalizedModule.mk'_surjective (Submonoid.powers r) p₂ y
  rw [Function.uncurry_apply_pair, IsLocalizedModule.map_mk', IsLocalizedModule.mk'_eq_iff,
    Submonoid.smul_def, ← map_smul, IsLocalizedModule.eq_iff_exists (Submonoid.powers r)] at hy
  obtain ⟨u, hu⟩ := hy
  obtain ⟨n, hn⟩ := (Submonoid.mem_powers_iff _ _).mp (u * s).property
  refine ⟨n, (u : R) • y, ?_⟩
  rw [hn, Submonoid.coe_mul, mul_smul, map_smul]
  exact hu

private theorem exists_eq_smul_of_mk_eq_zero {M : Type*} [AddCommGroup M] [Module R M] {y : M}
    (hy : (Submodule.Quotient.mk y : QuotSMulTop r M) = 0) : ∃ w, y = r • w := by
  rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists] at hy
  obtain ⟨w, -, hw⟩ := hy
  exact ⟨w, hw.symm⟩

private theorem quotSMulTop_map_mk_eq_zero {y : M₂} {x : M₁} (hy : f y = r • x) :
    QuotSMulTop.map r f (Submodule.Quotient.mk y) = 0 := by
  rw [QuotSMulTop.map_apply_mk, hy, Submodule.Quotient.mk_eq_zero]
  exact Submodule.smul_mem_pointwise_smul x r ⊤ trivial

/-- **Exactness from the two fibres.** Let `r` act injectively on `M₁`. If the complex is exact at
`M₁` after the inversion of `r`, and exact at `M₂` modulo `r`, then it is exact at `M₁`. -/
theorem Function.Exact.of_isLocalizedModule_of_quotSMulTop (hef : f ∘ₗ e = 0) (hfg : g ∘ₗ f = 0)
    (hr : IsSMulRegular M₁ r)
    [IsLocalizedModule (Submonoid.powers r) p₀]
    (hgen : Function.Exact (IsLocalizedModule.map (Submonoid.powers r) p₂ p₁ f)
      (IsLocalizedModule.map (Submonoid.powers r) p₁ p₀ g))
    (hspec : Function.Exact (QuotSMulTop.map r e) (QuotSMulTop.map r f)) :
    Function.Exact f g := by
  refine .of_exists_pow_smul_mem_of_forall_mem hef hfg hr (fun x hx ↦ ?_) fun y x hy ↦ ?_
  · refine exists_pow_smul_mem_range p₁ p₂ ((hgen (p₁ x)).mp ?_)
    rw [IsLocalizedModule.map_apply, hx, map_zero]
  · obtain ⟨z, hz⟩ := (hspec _).mp (quotSMulTop_map_mk_eq_zero hy)
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ z
    obtain ⟨w, hw⟩ := exists_eq_smul_of_mk_eq_zero (r := r) (y := y - e z) (by
      rw [Submodule.Quotient.mk_sub, ← hz, QuotSMulTop.map_apply_mk, sub_self])
    exact ⟨z, w, by rw [← hw, add_sub_cancel]⟩

/-- **Exactness modulo a regular element.** If the complex is exact at `M₂` and at `M₁`, and `r`
acts injectively on `M₀`, then the complex is exact at `M₂` modulo `r`. -/
theorem Function.Exact.quotSMulTop_map_of_isSMulRegular (hef : Function.Exact e f)
    (hfg : Function.Exact f g) (hr : IsSMulRegular M₀ r) :
    Function.Exact (QuotSMulTop.map r e) (QuotSMulTop.map r f) :=
  QuotSMulTop.map_first_exact_on_four_term_exact_of_isSMulRegular_last hef hfg hr

/-- **Isomorphisms from the two fibres.** Let `r` act injectively on the two modules. Then a linear
map is bijective if and only if it is bijective after the inversion of `r` and injective
modulo `r`. -/
theorem LinearMap.bijective_iff_isLocalizedModule_map_and_quotSMulTop_map
    (h₂ : IsSMulRegular M₂ r) (h₁ : IsSMulRegular M₁ r) : Function.Bijective f ↔
      Function.Bijective (IsLocalizedModule.map (Submonoid.powers r) p₂ p₁ f) ∧
        Function.Injective (QuotSMulTop.map r f) := by
  refine ⟨fun hf ↦ ⟨⟨IsLocalizedModule.map_injective _ _ _ _ hf.1,
    IsLocalizedModule.map_surjective _ _ _ _ hf.2⟩, ?_⟩, fun ⟨hgen, hspec⟩ ↦ ⟨?_, ?_⟩⟩
  · rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    obtain ⟨x, hx⟩ := exists_eq_smul_of_mk_eq_zero hy
    obtain ⟨w, rfl⟩ := hf.2 x
    rw [← map_smul] at hx
    rw [hf.1 hx, Submodule.Quotient.mk_eq_zero]
    exact Submodule.smul_mem_pointwise_smul w r ⊤ trivial
  · rw [injective_iff_map_eq_zero]
    intro y hy
    have h : p₂ y = 0 := hgen.1 (by rw [IsLocalizedModule.map_apply, hy, map_zero, map_zero])
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalizedModule.eq_zero_iff (Submonoid.powers r) p₂).mp h
    exact (h₂.pow n).right_eq_zero_of_smul hn
  · have hex : Function.Exact f (0 : M₁ →ₗ[R] M₁) := by
      refine .of_exists_pow_smul_mem_of_forall_mem (e := (0 : M₂ →ₗ[R] M₂)) (by simp) (by simp) h₁
        (fun x _ ↦ exists_pow_smul_mem_range p₁ p₂ (hgen.2 _)) fun y x hy ↦ ?_
      obtain ⟨w, hw⟩ := exists_eq_smul_of_mk_eq_zero
        (hspec ((quotSMulTop_map_mk_eq_zero hy).trans (map_zero _).symm))
      exact ⟨0, w, by simpa using hw⟩
    exact fun x ↦ (hex x).mp rfl

end Localization
