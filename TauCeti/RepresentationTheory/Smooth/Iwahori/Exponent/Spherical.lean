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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.RepresentationTheory.Iwahori.Parahoric.Descent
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
* `Representation.diagGL_mulSingle_inv_mem_invariants_parahoricSubgroupMinCol`: the shift operator
  `ρ (diagGL (Pi.mulSingle a ϖ⁻¹))` carries the vectors fixed by the parahoric `P'_a` to vectors
  fixed by `Q_a`.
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
descent of that proof is `Representation.map_eq_zero_of_iwahori_invariants_of_antitone_norm`, and
the uniformizer shift is
`Representation.IsExponent.map_apply_permutationGL_apply_diagGL_mulSingle_inv_normalizedTorusChar`;
this file supplies the shift operators and the Iwahori invariance, over a normed field `R` in place
of `ℂ` and a finite linear order `m` in place of `Fin N`.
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
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ θ t)
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hθ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → ∀ i, θ i u = 1)
    (d : m → (Valued.v (R := K)).valuationSubringˣ) :
    ξ ((Valued.v (R := K)).valuationSubring.unitDiag d) = 1 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have hv_unit (i : m) : Valued.v ((Units.map (algebraMap 𝒪 K : 𝒪 →* K) (d i) : Kˣ) : K) = 1 :=
    (Valuation.isEquiv_valuation_valuationSubring _).eq_one_iff_eq_one.mpr
      (𝒪.valuation_unit (d i))
  have hd : 𝒪.unitDiag d = ⟨TauCeti.diagGL fun i ↦ Units.map (algebraMap 𝒪 K : 𝒪 →* K) (d i),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr fun _ _ _ ↦ by simp⟩ :=
    Subtype.ext (𝒪.unitDiag_coe d)
  rw [hd, hξ _ fun _ _ _ ↦ by simp, TauCeti.normalizedTorusChar_apply]
  simp [hθ_one _ (hv_unit _), hδ_one _ (hv_unit _)]

end TauCeti

namespace Representation

section Shift

variable [CommRing R] [AddCommGroup V] [Module R V]

/-- Let `ϖ` have the largest valuation below `1` in the valuation subring `A`. The shift operator
`ρ (diagGL (Pi.mulSingle a ϖ⁻¹))` carries the vectors fixed by the parahoric subgroup `P'_a`, in
which index `a` is moved to the bottom of the order, to vectors fixed by
`Q_a = parahoricSubgroupMinCol 𝔪 a`. -/
theorem diagGL_mulSingle_inv_mem_invariants_parahoricSubgroupMinCol
    (ρ : Representation R (GL m K) V) {A : ValuationSubring K} (a : m) {ϖ : Kˣ}
    (hϖ : A.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, A.valuation x < 1 → A.valuation x ≤ A.valuation (ϖ : K)) {z : V}
    (hz : z ∈ invariants ((ρ.comp (GeneralLinearGroup.map (algebraMap A K))).comp
      (TauCeti.parahoricSubgroup
        (Function.update (fun i : m ↦ WithBot.some (OrderDual.toDual (min i a))) a ⊥)
        (IsLocalRing.maximalIdeal A)).subtype)) :
    ρ (TauCeti.diagGL (Pi.mulSingle a ϖ⁻¹)) z ∈
      invariants ((ρ.comp (GeneralLinearGroup.map (algebraMap A K))).comp
        (TauCeti.parahoricSubgroupMinCol (IsLocalRing.maximalIdeal A) a).subtype) := by
  intro k
  obtain ⟨hk_min, hk_col⟩ := (TauCeti.mem_parahoricSubgroupMinCol _ _ _).mp k.property
  obtain ⟨k', hk', hk'_eq⟩ := Subgroup.mem_map.mp <|
    A.conj_diagGL_mulSingle_inv_mem_map_parahoricSubgroup a hϖ hϖ_max ⟨k, hk_min, rfl⟩
      fun r hr ↦ (A.valuation_lt_one_iff _).mp (hk_col r hr)
  have hk'_mem := TauCeti.parahoricSubgroup_le_of_lt_imp_lt
    (τ := Function.update (fun j : m ↦ WithBot.some (OrderDual.toDual (min j a))) a ⊥)
    (τ' := Function.update (fun j : m ↦ OrderDual.toDual ((min j a : m) : WithTop m)) a
      (OrderDual.toDual ⊤)) (fun b c hbc ↦ ?_) _ hk'
  · have hfix : ρ (GeneralLinearGroup.map (algebraMap A K) k') z = z := hz ⟨k', hk'_mem⟩
    rw [hk'_eq] at hfix
    conv_rhs => rw [← hfix]
    simp [map_mul, mul_assoc]
  · rcases eq_or_ne b a with rfl | hb <;> rcases eq_or_ne c b with rfl | hc
    · exact absurd hbc (lt_irrefl _)
    · rw [Function.update_self, Function.update_of_ne hc]
      exact WithTop.coe_lt_top _
    · simp [Function.update_of_ne hb] at hbc ⊢
    · rcases eq_or_ne c a with rfl | hca
      · simp [Function.update_of_ne hb] at hbc
      · simpa [Function.update_of_ne hb, Function.update_of_ne hca] using hbc

end Shift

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
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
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
  -- The shift operator at `a` is `diagGL (Pi.mulSingle a ϖ⁻¹)`, with constants `θ i ϖ`.
  let T (a : m) : V → V := ρ (TauCeti.diagGL (Pi.mulSingle a ϖ⁻¹))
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
