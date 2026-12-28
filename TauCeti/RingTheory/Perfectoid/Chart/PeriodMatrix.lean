/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Perfectoid.AMax.Action
public import TauCeti.RingTheory.Perfectoid.Chart.BMaxPlus

import TauCeti.RingTheory.Perfectoid.FontaineTheta

/-!
# Period matrices over a chart

Let `c` be a chart in `A_inf = W(A♭)` (`TauCeti.Perfectoid.Chart`) with ring `S = c.S`, elements
`z = c.z` and `E = c.E`, and ring `S_B = c.SB ε ⊆ B⁺_max = BMaxPlus p ε`
(`TauCeti.Perfectoid.Chart.SB`). Write `μ = [ε] - 1` and `τ = φ⁻¹(μ)`. Suppose that `ξ = xi p ε`
is regular modulo `p` and that `E` is a unit multiple of `ξ`, so that every `S`-linear endomorphism
of `A_inf` extends to `B⁺_max` (`TauCeti.Perfectoid.Chart.extendToBMaxPlus`). Let a monoid `G` act
on `A` by ring endomorphisms; it acts on `B⁺_max` (`TauCeti.Perfectoid.BMaxPlus.mapMonoidHom`),
since `θ` is equivariant and `ξ` generates its kernel. An element `g` *fixes the chart* if it fixes
the constants `𝔽_{p^f} ⊆ A♭` pointwise and fixes `θ(z)`.

For a finite index type `d`, `h : ℕ` and a unit `v` of `A_inf`, a matrix `U` over `B⁺_max` is a
*period matrix of height `h` with Frobenius factor `v`* if
* `U W = (E τ) ^ h` for some matrix `W` over `B⁺_max`;
* `φ(U) = v U F` for a matrix `F` over `S_B` with a left inverse over `B⁺_max`;
* `U = R_g g(U)` for a matrix `R_g` over `A_inf`, for every `g` fixing the chart;
* if `E ^ h` divides `U y`, then it divides `U σ(y)`, where `σ` is the extension to `B⁺_max` of any
  `S`-linear endomorphism of `A_inf`, applied to each coordinate.

The factor `E τ` is a unit multiple of `μ`, as `μ = ξ τ`, and `E` is a unit multiple of `g E` for
every `g`: `E` divides `g E` because `θ` is equivariant and `E` generates its kernel, and the
quotient is a unit because `g E` is distinguished and the zeroth Witt coordinate of `E` lies in the
Jacobson radical of `A♭`.

## Main definitions

* `TauCeti.Perfectoid.Chart.IsPeriodMatrix`: period matrices of height `h` with Frobenius factor
  `v` over a chart.

## Main results

* `TauCeti.Perfectoid.Chart.ker_fontaineTheta_eq_span_xi_of_associated`: `ξ` generates the kernel
  of `θ` when `E` is a unit multiple of `ξ`.
* `TauCeti.Perfectoid.Chart.associated_E_mul_frobeniusEquiv_symm_mu_of_associated`: `E τ` is a unit
  multiple of `μ` when `E` is a unit multiple of `ξ`; for `A = O_C` this is
  `TauCeti.Perfectoid.Chart.associated_E_mul_frobeniusEquiv_symm_mu`.
* `TauCeti.Perfectoid.Chart.associated_E_smul_E`: `E` is a unit multiple of `g E` for every element
  `g` of a monoid acting on `A`.

## Provenance

Adapted from `src/Lib/PadicHodge/Kisin/PeriodMatrixBasis.lean` of grh-lean
(https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
Apache 2.0, Copyright 2026 Anthropic, PBC): `IsPeriodMatrix` follows
`New.Lift.Chart.IsPeriodMatrix`, and `associated_E_mul_frobeniusEquiv_symm_mu_of_associated` and
`associated_E_smul_E` follow `New.Lift.Chart.associated_E_mul_tau_mu` and
`New.Lift.Chart.associated_smul_E`. Here the chart is over any `p`-adically complete ring `A`, the
Galois group of `ℚ_p` is replaced by any monoid acting on `A`, and `associated_E_smul_E` uses
distinguishedness instead of inverting `g`.
-/

public section

open _root_.WittVector

namespace TauCeti.Perfectoid.Chart

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [Fact ¬IsUnit (p : A)]
  [IsAdicComplete (Ideal.span {(p : A)}) A] {f : ℕ} (c : Chart p A f) {ε : PreTilt A p}

/-- If `E` is a unit multiple of `ξ`, then `ξ` generates the kernel of Fontaine's map `θ`. -/
theorem ker_fontaineTheta_eq_span_xi_of_associated (hE : Associated c.E (xi p ε)) :
    RingHom.ker (fontaineTheta A p) = Ideal.span {xi p ε} := by
  obtain ⟨u, hu⟩ := hE
  rw [c.ker_fontaineTheta_eq_span_E, ← hu, Ideal.span_singleton_mul_right_unit u.isUnit]

/-- **`E τ` is a unit multiple of `μ`.** If `E` is a unit multiple of `ξ`, then `E φ⁻¹(μ)` is a unit
multiple of `μ = [ε] - 1`, since `μ = ξ φ⁻¹(μ)`. -/
theorem associated_E_mul_frobeniusEquiv_symm_mu_of_associated (hE : Associated c.E (xi p ε)) :
    Associated (c.E * (frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) (mu p ε) := by
  conv_rhs => rw [mu_eq_xi_mul_frobeniusEquiv_symm p ε]
  exact hE.mul_right _

/-- **`E` is a unit multiple of its translates.** For a monoid `G` acting on `A` by ring
endomorphisms and every `g : G`, the element `E` of a chart is a unit multiple of `g • E`. -/
theorem associated_E_smul_E {G : Type*} [Monoid G] [MulSemiringAction G A] (g : G) :
    Associated c.E (g • c.E) := by
  have hker : c.E ∈ RingHom.ker (fontaineTheta A p) :=
    c.ker_fontaineTheta_eq_span_E ▸ Ideal.mem_span_singleton_self c.E
  obtain ⟨a, ha⟩ : c.E ∣ g • c.E := by
    rw [← Ideal.mem_span_singleton, ← c.ker_fontaineTheta_eq_span_E, RingHom.mem_ker,
      WittVector.fontaineTheta_smul, c.fontaineTheta_E, smul_zero]
  have hd : (g • c.E).IsDistinguished := by
    rw [WittVector.smul_def]
    exact c.isDistinguished_E.map _
  rw [ha, mul_comm] at hd
  exact ⟨((isDistinguished_mul_iff_of_coeff_zero_mem_jacobson
    (coeff_zero_mem_jacobson_of_mem_ker_fontaineTheta hker) a).mp hd).1.unit, ha.symm⟩

variable {d : Type*} [Fintype d] [DecidableEq d] (hξ : IsSMulRegular
    (WittVector p (PreTilt A p) ⧸ Ideal.span {(p : WittVector p (PreTilt A p))}) (xi p ε))
  (hE : Associated c.E (xi p ε)) (G : Type*) [Monoid G] [MulSemiringAction G A]

open scoped Matrix in
/-- A matrix `U` over `B⁺_max` is a *period matrix of height `h` with Frobenius factor `v`* over the
chart `c`, for a monoid `G` acting on `A`, if it divides `(E τ) ^ h` with `τ = φ⁻¹(μ)`, satisfies
`φ(U) = v U F` for a matrix `F` over `S_B` with a left inverse, satisfies `U = R_g g(U)` with `R_g`
over `A_inf` for every `g` fixing the chart, and keeps divisibility of `U y` by `E ^ h` when the
extension to `B⁺_max` of an `S`-linear endomorphism of `A_inf` is applied to `y`. -/
structure IsPeriodMatrix (U : Matrix d d (BMaxPlus p ε)) (h : ℕ)
    (v : (WittVector p (PreTilt A p))ˣ) : Prop where
  /-- `U W = (E τ) ^ h` for some matrix `W` over `B⁺_max`. -/
  exists_mul_eq_smul_one : ∃ W : Matrix d d (BMaxPlus p ε),
    U * W = (c.E * (frobeniusEquiv p (PreTilt A p)).symm (mu p ε)) ^ h • (1 : Matrix d d _)
  /-- `φ(U) = v U F` for a matrix `F` over `S_B` with a left inverse `F'` over `B⁺_max`. -/
  exists_map_frobenius_eq : ∃ F F' : Matrix d d (BMaxPlus p ε), (∀ i j, F i j ∈ c.SB ε) ∧
    F' * F = 1 ∧ U.map (BMaxPlus.frobenius p ε) = (v : WittVector p (PreTilt A p)) • (U * F)
  /-- For every `g` fixing the constants of the chart and `θ(z)`, `U = R g(U)` for a matrix `R`
  over `A_inf`. -/
  exists_mul_map_smul_eq (g : G)
      (hconst : ∀ x : frobeniusFixedSubring (PreTilt A p) p f, g • (x : PreTilt A p) = x)
      (hz : g • fontaineTheta A p c.z = fontaineTheta A p c.z) :
    ∃ R : Matrix d d (WittVector p (PreTilt A p)),
      R.map (algebraMap _ (BMaxPlus p ε)) *
        U.map (BMaxPlus.mapMonoidHom (smul_xi_mem_span_pair
          (c.ker_fontaineTheta_eq_span_xi_of_associated hE)) g) = U
  /-- If `E ^ h` divides `U y`, then `E ^ h` divides `U σ(y)`, where `σ` is the extension of an
  `S`-linear endomorphism of `A_inf`. -/
  exists_mulVec_extendToBMaxPlus_eq (σ : Module.End c.S (WittVector p (PreTilt A p)))
      (y : d → BMaxPlus p ε) : (∃ w, U *ᵥ y = c.E ^ h • w) →
    ∃ w, U *ᵥ (c.extendToBMaxPlus hξ hE σ ∘ y) = c.E ^ h • w

end TauCeti.Perfectoid.Chart
