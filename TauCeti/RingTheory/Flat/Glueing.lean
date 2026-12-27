/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.QuotSMulTop

import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.Algebra.Module.LocalizedModule.Away.Basic
import TauCeti.RingTheory.Flat.TensorProduct
import TauCeti.RingTheory.Ideal.Operations
import TauCeti.RingTheory.Regular.TensorProduct

/-!
# Glueing flatness along a nonzerodivisor

Let `R` be a commutative ring, `x ∈ R` and `M` an `R`-module, with `x` a nonzerodivisor on both
`R` and `M`. If `M[1/x]` is flat over `R[1/x]` and `M ⧸ x M` is flat over `R ⧸ (x)`, then `M` is
flat over `R`; the same holds with flat replaced by faithfully flat. No noetherian or finiteness
hypothesis is made, and `x` need not lie in the Jacobson radical. Geometrically, flatness over
`Spec R` is checked separately over the open subscheme `D(x)` and over the closed subscheme
`V(x)`.

This is how flatness is established for algebras over a perfectoid ring `A` built by adjoining
roots of polynomials: flatness modulo a pseudouniformizer `ϖ` and flatness after inverting `ϖ`
are each easier to see, and glueing them gives flatness over `A`.

Both regularity hypotheses are needed. For `R = ℤ`, `x = p` and `M = ℤ ⧸ p` one has `M[1/p] = 0`
and `M ⧸ p M = 𝔽_p`, both flat, but `M` is not flat. For the square-zero extension
`R = ℤ ⊕ ℤ[1/p]/ℤ`, `x = p` and `M = ℤ`, on which `p` is regular, both reductions are isomorphic
to those of `R`, but `M` is not flat over `R`.

## Main results

* `Module.Flat.of_isLocalizedModule_of_flat_quotSMulTop`: the glueing of flatness.
* `Module.FaithfullyFlat.of_isLocalizedModule_of_faithfullyFlat_quotSMulTop`: the glueing of
  faithful flatness.

## Implementation notes

Flatness is tested on ideals (`Module.Flat.iff_lTensor_injective'`). Let `J` be an ideal of `R`
and `t ∈ M ⊗[R] J` an element dying in `M`. As `M[1/x]` is flat over `R`, the image of `t` in
`M[1/x] ⊗[R] J = (M ⊗[R] J)[1/x]` vanishes. Flatness of `M ⧸ x M` makes `x` regular on
`J ⊗[R] M` (`IsSMulRegular.tensorProduct_of_flat_quotSMulTop`; in terms of `Tor`, `x` is a
nonzerodivisor on `Tor₁ ^ R (R ⧸ J, M)`), so the localization map is injective and `t = 0`.

For faithful flatness, a maximal ideal of `R` either contains `x`, and then comes from a maximal
ideal of `R ⧸ (x)`, or does not, and then extends to a proper ideal of `R[1/x]`.

## References

* [Stacks Project, Lemma 10.99.16](https://stacks.math.columbia.edu/tag/0H7N)
* K. Česnavičius, P. Scholze, *Purity for flat cohomology*, §2.3.6
-/

public section

open Pointwise TensorProduct

namespace Module

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {x : R}
  {Rₓ Mₓ : Type*} [CommRing Rₓ] [Algebra R Rₓ] [IsLocalization.Away x Rₓ] [AddCommGroup Mₓ]
  [Module R Mₓ] [Module Rₓ Mₓ] [IsScalarTower R Rₓ Mₓ]

namespace Flat

variable (Rₓ) in
/-- **Glueing flatness along a nonzerodivisor.** Let `x` be a nonzerodivisor on `R` and on `M`.
If the localization `M[1/x]` is flat over `R[1/x]` and `M ⧸ x M` is flat over `R ⧸ (x)`, then
`M` is flat over `R` (Stacks, Lemma 10.99.16). -/
theorem of_isLocalizedModule_of_flat_quotSMulTop (g : M →ₗ[R] Mₓ)
    [IsLocalizedModule (.powers x) g] [Flat Rₓ Mₓ]
    [Flat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) : Flat R M := by
  have : Flat R Mₓ := (flat_iff_of_isLocalization Rₓ (.powers x) Mₓ).mp ‹_›
  -- Flatness is tested on ideals: an element `t` of `M ⊗[R] J` dying in `M ⊗[R] R` must vanish.
  refine iff_lTensor_injective'.mpr fun J ↦ (injective_iff_map_eq_zero _).mpr fun t ht ↦ ?_
  -- As `M[1/x]` is flat over `R`, the image of `t` in `M[1/x] ⊗[R] J` vanishes.
  have ht' : g.rTensor J t = 0 := rTensor_apply_eq_zero_of_lTensor_apply_eq_zero g
    J.injective_subtype ht
  -- The map `M ⊗[R] J → M[1/x] ⊗[R] J` inverts `x`, which is regular on `M ⊗[R] J` by flatness
  -- of `M ⧸ x M`, so it is injective.
  have : IsLocalizedModule (.powers x) (g.rTensor J) := IsLocalizedModule.rTensor (A := R) _ g
  have hreg : IsSMulRegular (M ⊗[R] J) x := ((TensorProduct.comm R J M).isSMulRegular_congr x).mp
    (hxM.tensorProduct_of_flat_quotSMulTop (hxR.submodule J x))
  exact IsLocalizedModule.injective_of_isSMulRegular_powers _ hreg (ht'.trans (map_zero _).symm)

end Flat

namespace FaithfullyFlat

variable (Rₓ) in
/-- **Glueing faithful flatness along a nonzerodivisor.** Let `x` be a nonzerodivisor on `R` and
on `M`. If the localization `M[1/x]` is faithfully flat over `R[1/x]` and `M ⧸ x M` is faithfully
flat over `R ⧸ (x)`, then `M` is faithfully flat over `R` (Stacks, Lemma 10.99.16). -/
theorem of_isLocalizedModule_of_faithfullyFlat_quotSMulTop (g : M →ₗ[R] Mₓ)
    [IsLocalizedModule (.powers x) g] [FaithfullyFlat Rₓ Mₓ]
    [FaithfullyFlat (R ⧸ Ideal.span {x}) (QuotSMulTop x M)] (hxR : IsSMulRegular R x)
    (hxM : IsSMulRegular M x) : FaithfullyFlat R M := by
  have := Flat.of_isLocalizedModule_of_flat_quotSMulTop Rₓ g hxR hxM
  refine ⟨fun 𝔪 h𝔪 h ↦ ?_⟩
  by_cases hx : x ∈ 𝔪
  · -- The maximal ideal `𝔪` extends to a proper ideal of `R ⧸ (x)`, whose extension to
    -- `M ⧸ x M` would be everything.
    have hne := (Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective
      (f := Ideal.Quotient.mk (Ideal.span {x})) (m := 𝔪)
      (by rwa [Ideal.mk_ker, Ideal.span_singleton_le_iff_mem])).ne_top
    refine (iff_flat_and_proper_ideal _ (QuotSMulTop x M)).mp ‹_› |>.2
      (𝔪.map (algebraMap R _)) hne ?_
    rw [← Submodule.restrictScalars_inj R, Ideal.smul_restrictScalars,
      Submodule.restrictScalars_top]
    -- `M ⧸ x M` is the image of `M = 𝔪 • M`.
    exact 𝔪.smul_top_eq_top_of_surjective _ (Submodule.mkQ_surjective _) h
  · -- The maximal ideal `𝔪` avoids the powers of `x`, so it extends to a proper ideal of
    -- `R[1/x]`, whose extension to `M[1/x]` would be everything.
    have hne : 𝔪.map (algebraMap R Rₓ) ≠ ⊤ :=
      (IsLocalization.map_algebraMap_ne_top_iff_disjoint (.powers x) Rₓ 𝔪).mpr
        ((Ideal.disjoint_powers_iff_notMem_of_isPrime x).mpr hx)
    refine (iff_flat_and_proper_ideal Rₓ Mₓ).mp ‹_› |>.2 _ hne ?_
    -- Localizing `𝔪 • M = M` gives `𝔪 Rₓ • Mₓ = Mₓ`.
    have := Submodule.localized'_smul Rₓ (.powers x) g ⊤ 𝔪
    rw [h, Submodule.localized'_top, Ideal.localized'_eq_map] at this
    exact this.symm

end FaithfullyFlat

end Module
