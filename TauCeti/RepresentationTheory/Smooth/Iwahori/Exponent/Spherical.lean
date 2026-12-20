/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Diagonal.Dominant
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Basic
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Exponent
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.Analysis.Normed.Field.NatCast
import TauCeti.RepresentationTheory.Iwahori.Parahoric.Descent
import TauCeti.RepresentationTheory.Iwahori.Parahoric.Shift
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Action
import TauCeti.RepresentationTheory.Smooth.Iwahori.ParahoricShift

/-!
# Sorted unramified exponents are seen by spherical vectors

Let `K` be a discretely valued field (`Valued K ℤᵐ⁰`) with valuation subring `𝒪`, uniformizer `ϖ`
and residue field of cardinality `q`, and let `I₁ ⊆ Iw ⊆ GL_m(𝒪)` be the pro-`p` Iwahori and
Iwahori subgroups. Let `ρ` be a smooth representation of `GL_m(K)` over a normed field `R` in which
`1 < ‖q‖`, and let `ℓ` be a pro-`p` Iwahori exponent for the modulus-normalized torus character
`TauCeti.normalizedTorusChar δ θ`, where `δ` and all `θ i` are trivial on units, `q · δ(ϖ) = 1`, and
`i ↦ ‖θ i ϖ‖` is non-increasing.

## Main results

* `TauCeti.apply_unitDiag_eq_one_of_eq_normalizedTorusChar`: a character agreeing with
  `normalizedTorusChar δ θ` for unramified `δ` and `θ i` is trivial on integral unit diagonals.
* `Representation.IsExponent.eq_zero_of_forall_mem_invariants_eq_zero`: if `ℓ` vanishes on the
  `GL_m(𝒪)`-fixed vectors, then `ℓ = 0`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups. I. The spherical function*,
  Compositio Math. **40** (1980), 387–406, Propositions 2.4, 2.5 and 3.6.
* T. J. Haines, R. E. Kottwitz, and A. Prasad, *Iwahori–Hecke algebras*, J. Ramanujan Math. Soc.
  **25** (2010), 113–145, §1.

## Provenance

Adapted from `New.IsExponent.eq_zero_of_eq_zero_on_spherical` in
`src/Lib/LocalGL/Iwahori/SphericalExponents.lean` of the community Riemann Hypothesis repository
(https://github.com/leanprover-community/riemann-hypothesis at commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC). The parahoric
descent of that proof is `Representation.map_eq_zero_of_iwahori_invariants_of_antitone_norm`, its
shift operators are `Representation.diagGL_mulSingle_inv_mem_invariants_parahoricSubgroupMinCol`,
and the uniformizer shift is
`Representation.IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv_normalizedTorusChar`;
this file supplies the Iwahori invariance and assembles these, over a normed field `R` in place of
`ℂ` and a finite linear order `m` in place of `Fin N`.
-/

public section

open Matrix WithZero
open scoped Finset

variable {R K V m : Type*} [Field K] [Fintype m] [LinearOrder m]

namespace TauCeti

variable [CommMonoid R] [Valued K ℤᵐ⁰] {δ : Kˣ →* Rˣ} {θ : m → Kˣ →* Rˣ}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}

/-- If `ξ` agrees on dominant diagonal matrices with `normalizedTorusChar δ θ`, where `δ` and
every `θ i` are trivial on units, then `ξ` is trivial on the integral unit diagonal matrices. -/
theorem apply_unitDiag_eq_one_of_eq_normalizedTorusChar
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ θ t)
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hθ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → ∀ i, θ i u = 1)
    (d : m → (Valued.v (R := K)).valuationSubringˣ) :
    ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) = 1 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hv_unit (i : m) : Valued.v ((Units.map (algebraMap 𝒪 K : 𝒪 →* K) (d i) : Kˣ) : K) = 1 :=
    (Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one.mpr
      (𝒪.valuation_unit (d i))
  have hd : 𝒪.unitDiag d = ⟨GeneralLinearGroup.diagonal fun i ↦ Units.map (algebraMap 𝒪 K : 𝒪 →*
      K) (d i),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩ :=
    Subtype.ext (𝒪.unitDiag_coe d)
  rw [hd, hξ _ fun _ _ _ ↦ by simp, TauCeti.normalizedTorusChar_apply]
  simp [hθ_one _ (hv_unit _), hδ_one _ (hv_unit _)]

end TauCeti

namespace Representation

variable {W : Type*} [NormedField R] [Valued K ℤᵐ⁰] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] {δ : Kˣ →* Rˣ} {θ : m → Kˣ →* Rˣ}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ϖ : Kˣ} {ℓ : V →ₗ[R] W}

/-- Let `ℓ` be a pro-`p` Iwahori exponent for `normalizedTorusChar δ θ` over a normed field `R` in
which the residue cardinality `q` has `1 < ‖q‖`, where `δ` and every `θ i` are trivial on units,
`q · δ ϖ = 1` for a uniformizer `ϖ`, and `‖θ i ϖ‖` is non-increasing in `i`. If `ℓ` vanishes on the
`GL_m(𝒪)`-fixed vectors, then `ℓ = 0`. -/
theorem IsExponent.eq_zero_of_forall_mem_invariants_eq_zero
    [CompactSpace ((TauCeti.iwahori m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ θ t)
    (hϖ : Valued.v (ϖ : K) = exp (-1))
    (hq : 1 < ‖(Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) : R)‖)
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (hθ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → ∀ i, θ i u = 1)
    (hθ_anti : Antitone fun i ↦ ‖(θ i ϖ : R)‖)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    (h_sph : ∀ y ∈ invariants (ρ.comp
      (GeneralLinearGroup.map (algebraMap (Valued.v (R := K)).valuationSubring K))), ℓ y = 0) :
    ℓ = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let ι := GeneralLinearGroup.map (n := m) (algebraMap 𝒪 K)
  let q := Nat.card (IsLocalRing.ResidueField 𝒪)
  have : CharZero R := NormedField.charZero_of_norm_natCast_ne_one hq.ne'
    fun h ↦ (zero_lt_one.trans hq).ne' (by rw [h, norm_zero])
  have hIw : TauCeti.HasUnitProOrder R ((TauCeti.iwahori m 𝒪).map ι) :=
    TauCeti.hasUnitProOrder_of_algebra ℚ
  have hξ_unit := TauCeti.apply_unitDiag_eq_one_of_eq_normalizedTorusChar hξ hδ_one hθ_one
  -- `ℓ` is unchanged by averaging over the Iwahori subgroup, so it suffices that `ℓ` vanishes on
  -- the Iwahori-fixed vectors.
  ext x
  rw [LinearMap.zero_apply, ← hℓ.map_smoothAverage_map_iwahori hIw hξ_unit x]
  have hx :=
    smoothAverage_apply_mem_invariants (ρ.comp ((TauCeti.iwahori m 𝒪).map ι).subtype) hIw x
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hϖ_lt : 𝒪.valuation (ϖ : K) < 1 :=
    heq.lt_one_iff_lt_one.mp (by rw [hϖ]; exact exp_lt_exp.mpr (by norm_num))
  have hϖ_max (y : K) (hy : 𝒪.valuation y < 1) : 𝒪.valuation y ≤ 𝒪.valuation (ϖ : K) :=
    heq.le_iff_le.mp <| by
      rw [hϖ]; exact TauCeti.lt_one_iff_le_exp_neg_one.mp (heq.lt_one_iff_lt_one.mpr hy)
  -- The shift operator at `a` is `GeneralLinearGroup.diagonal (Pi.mulSingle a ϖ⁻¹)`, with constants
  -- `θ i ϖ`.
  let T (a : m) : V → V := ρ (GeneralLinearGroup.diagonal (Pi.mulSingle a ϖ⁻¹))
  refine map_eq_zero_of_iwahori_invariants_of_antitone_norm (ρ.comp ι) ℓ (T := T)
    (c := fun i ↦ (θ i ϖ : R)) hq (fun _ _ _ ↦ Units.ne_zero _) hθ_anti
    (fun k hk z ↦ hℓ.map_apply_of_mem_map_iwahori_of_unit_diag_eq_one hξ_unit ⟨k, hk, rfl⟩ z)
    h_sph (fun a _ _ ↦ diagGL_mulSingle_inv_mem_invariants_parahoricSubgroupMinCol ρ a hϖ_lt hϖ_max)
    (fun a _ z hz i _ ↦ ?_) fun k ↦ hx ⟨ι k, k, k.property, rfl⟩
  -- On the `P'_a`-fixed vectors, `T a` scales `ℓ ∘ ρ (permutationGL (swap a i))` by
  -- `q ^ #{r | i < r}` divided by `θ i ϖ`.
  have hshift :=
    hℓ.map_apply_permutationGL_apply_diagGL_mulSingle_inv_normalizedTorusChar
      (τ := Function.update (fun j : m ↦ WithBot.some (OrderDual.toDual (min j a))) a ⊥)
      (fun g hg _ ↦ by
        obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
        exact hz ⟨g', hg'⟩)
      hϖ_lt.le hϖ_max δ θ hξ (Equiv.swap a i) a fun _ _ ↦ by simp
  simp only [Equiv.swap_apply_left] at hshift
  -- Unfold the restriction `ρ.comp ι` and the constants `c i = θ i ϖ`.
  change (θ i ϖ : R) • ℓ (ρ (ι (TauCeti.permutationGL (Equiv.swap a i))) (T a z)) =
    (q ^ #{r : m | i < r}) • ℓ (ρ (ι (TauCeti.permutationGL (Equiv.swap a i))) z)
  rw [TauCeti.map_permutationGL, hshift, smul_smul, ← Nat.cast_smul_eq_nsmul R]
  congr 1
  simp only [map_inv, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_inv_eq_inv_val,
    inv_eq_of_mul_eq_one_left hδ_unif]
  rw [mul_inv_cancel_left₀ (Units.ne_zero _), Nat.cast_pow]

end Representation
