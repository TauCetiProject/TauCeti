/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree

/-!
# Semilinear scalar extensions of finite flat modules

Let `σ : R →+* R'` be a ring homomorphism, `M` a finite flat `R`-module and `N` a finite flat
`R'`-module, and let `g : M → N` be a `σ`-semilinear map whose image generates `N`. If the rank of
`M` at the prime `σ⁻¹ 𝔪` equals the rank of `N` at `𝔪` for every maximal ideal `𝔪` of `R'`, then
`g` is a scalar extension of `M` along `σ`: every `σ`-semilinear map `h : M → N'` factors uniquely
as `k ∘ g` with `k : N → N'` linear (`LinearMap.existsUnique_comp_eq_of_rankAtStalk_eq`).

Indeed the linear map `R' ⊗[R] M → N` induced by `g` is onto, and its source has the same rank as
`N` at every maximal ideal (Mathlib's `Module.rankAtStalk_baseChange`), so it is bijective by
Mathlib's `Module.bijective_of_surjective_of_rankAtStalk_eq`. The statement involves no algebra
structure on `R'`, so it applies to a ring endomorphism `σ : R →+* R`, such as the Frobenius lift
of a frame, where `R ⊗[R] M` along `σ` cannot be formed with the instance `Algebra R R`.
-/

public section

namespace LinearMap

variable {R R' : Type*} [CommRing R] [CommRing R'] {σ : R →+* R'}
  {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M] [Module.Flat R M]
  [AddCommGroup N] [Module R' N] [Module.Finite R' N] [Module.Flat R' N]

/-- A `σ`-semilinear map `g : M → N` of finite flat modules whose image generates `N`, such that
the rank of `M` at `σ⁻¹ 𝔪` is the rank of `N` at `𝔪` for every maximal ideal `𝔪`, is a scalar
extension along `σ`: every `σ`-semilinear map out of `M` factors uniquely through `g`. -/
theorem existsUnique_comp_eq_of_rankAtStalk_eq {g : M →ₛₗ[σ] N}
    (hg : Submodule.span R' (Set.range g) = ⊤)
    (hrank : ∀ (𝔪 : Ideal R') [𝔪.IsMaximal],
      Module.rankAtStalk M (PrimeSpectrum.comap σ ⟨𝔪, inferInstance⟩) =
        Module.rankAtStalk N ⟨𝔪, inferInstance⟩)
    {N' : Type*} [AddCommGroup N'] [Module R' N'] (h : M →ₛₗ[σ] N') :
    ∃! k : N →ₗ[R'] N', k ∘ₛₗ g = h := by
  let := σ.toAlgebra
  let : Module R N := Module.compHom N σ
  let : Module R N' := Module.compHom N' σ
  have : IsScalarTower R R' N := ⟨fun r s n ↦ mul_smul (σ r) s n⟩
  have : IsScalarTower R R' N' := ⟨fun r s n ↦ mul_smul (σ r) s n⟩
  let g' : M →ₗ[R] N := { toFun := g, map_add' := g.map_add, map_smul' := g.map_smulₛₗ }
  let h' : M →ₗ[R] N' := { toFun := h, map_add' := h.map_add, map_smul' := h.map_smulₛₗ }
  let G := g'.liftBaseChange R'
  have hG : Function.Bijective G := by
    refine Module.bijective_of_surjective_of_rankAtStalk_eq ?_ fun 𝔪 _ ↦ ?_
    · have : Set.range g ⊆ LinearMap.range G := by
        rintro _ ⟨m, rfl⟩
        exact ⟨1 ⊗ₜ m, by simp [G, g']⟩
      exact LinearMap.range_eq_top.mp (top_le_iff.mp (hg ▸ Submodule.span_le.mpr this))
    · rw [Module.rankAtStalk_baseChange]
      exact hrank 𝔪
  let e := LinearEquiv.ofBijective G hG
  refine ⟨h'.liftBaseChange R' ∘ₗ e.symm.toLinearMap, ?_, fun k hk ↦ ?_⟩
  · ext m
    have : e.symm (g m) = 1 ⊗ₜ m := e.symm_apply_eq.mpr (by simp [e, G, g'])
    simp [this, h']
  · refine LinearMap.ext_on_range hg fun m ↦ ?_
    have : e.symm (g m) = 1 ⊗ₜ m := e.symm_apply_eq.mpr (by simp [e, G, g'])
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap, this,
      LinearMap.liftBaseChange_tmul, one_smul, h', LinearMap.coe_mk, AddHom.coe_mk]
    exact LinearMap.congr_fun hk m

end LinearMap
