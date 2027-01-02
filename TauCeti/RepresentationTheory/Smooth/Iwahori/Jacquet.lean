/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.Jacquet
public import TauCeti.RepresentationTheory.Smooth.Iwahori.UOperatorBijective

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.DominantTorus.Localization
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.Uniformizer
import TauCeti.RepresentationTheory.Invariants
import TauCeti.RepresentationTheory.Smooth.Jacquet.Contraction
import TauCeti.RepresentationTheory.Stabilizer
import TauCeti.RingTheory.Valuation.ValuationSubring
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Iwahori

/-!
# Pro-`p` Iwahori invariants and the unnormalised Jacquet module

Let `K` be a valued field with valuation subring `𝒪 = (Valued.v (R := K)).valuationSubring` and
let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori subgroup `TauCeti.iwahoriOne m 𝒪`, assumed
compact with invertible pro-order over a commutative ring `R` (`TauCeti.HasUnitProOrder R I₁`).
Let `𝒩 = TauCeti.upperUnitriangularGroup m K` be the upper-unitriangular subgroup, `𝒯` the diagonal
torus `m → Kˣ` embedded via `Matrix.GeneralLinearGroup.diagonal`, and
`𝒯₁ := I₁.comap GeneralLinearGroup.diagonal` the subgroup of diagonal
matrices congruent to `1` modulo the maximal ideal of `𝒪`.

For any smooth `R`-linear representation `ρ` of `GL_m(K)` on an `R`-module `V`, the unnormalised
Jacquet module is the coinvariants module `V_𝒩 = Coinvariants (ρ.comp 𝒩.subtype)` with projection
`pr_𝒩 = Coinvariants.mk (ρ.comp 𝒩.subtype)`. Since `𝒯` normalises `𝒩`, `ρ` descends to a torus
representation `ρ_𝒩 = ρ.jacquetRep` on `V_𝒩`.

## Main definitions

* `Representation.iwahoriInvariantsToJacquetInvariants`: the restriction of `pr_𝒩` to a linear map
  from `V^{I₁}` into `(V_𝒩)^{𝒯₁}`.
* `Representation.iwahoriInvariantsEquivJacquetInvariants`: the `R`-linear equivalence
  `V^{I₁} ≃ₗ[R] (V_𝒩)^{𝒯₁}` for `m = Fin N` when `𝒪` has a uniformizer and multiplicatively
  Archimedean value group.

## Main results

* `Representation.coinvariantsMk_uOperator_iwahoriOne`: `pr_𝒩 (U_t x) = ρ_𝒩 t (pr_𝒩 x)` for
  `x ∈ V^{I₁}` and every dominant `t`.
* `Representation.coinvariantsMk_doubleCosetOperator_diagGL`: `pr_𝒩` intertwines the double-coset
  operator of `I₁ · GeneralLinearGroup.diagonal t · I₁` with `deg(t) • ρ_𝒩 t`.
* `Representation.coe_iwahoriInvariantsToJacquetInvariants_apply` and
  `Representation.coe_iwahoriInvariantsEquivJacquetInvariants_apply`: underlying value of the map
  and equivalence on `V^{I₁}`.
* `Representation.eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer`: for
  `y ∈ Coinvariants.ker (ρ.comp 𝒩.subtype)`,
  `e_{I₁} (ρ (GeneralLinearGroup.diagonal (t ^ k)) y) = 0` for large `k`.
* `Representation.iwahoriInvariantsToJacquetInvariants_injective`,
  `Representation.iwahoriInvariantsToJacquetInvariants_surjective`, and
  `Representation.iwahoriInvariantsToJacquetInvariants_bijective`: `pr_𝒩` maps `V^{I₁}`
  bijectively onto `(V_𝒩)^{𝒯₁}`.
* `Representation.bijOn_coinvariantsMk_invariants_iwahori`: `pr_𝒩` maps the vectors fixed by the
  full Iwahori subgroup `Iw` bijectively onto the vectors of `V_𝒩` fixed by `𝒯 ∩ Iw`;
  `Representation.bijOn_coinvariantsMk_invariants_iwahori_integer` is the case of a nonarchimedean
  local field.
* `Representation.forall_uOperator_eq_smul_iff_jacquetRep_eq_smul` and
  `Representation.ne_zero_and_forall_uOperator_eq_smul_iff`: a (nonzero) vector `x ∈ V^{I₁}` is a
  joint eigenvector of the dominant `U_t` operators for `ξ` if and only if `pr_𝒩 x` is a
  (nonzero) `ξ`-eigenvector of `ρ_𝒩` on the whole torus `𝒯`.

## References

* W. Casselman, *The unramified principal series of `p`-adic groups I*, Compositio Math. **40**
  (1980), Propositions 2.4–2.5.
* Adapted from `src/Lib/LocalGL/Iwahori/` in `grh-lean`
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic, PBC).
-/

public section

open Matrix

namespace Representation

section Intertwining

variable {R K Γ₀ m V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [Fintype m] [LinearOrder m] [AddCommGroup V] [Module R V]

/-- The factorization of `I₁` into upper unitriangular, diagonal and lower unitriangular factors. -/
private theorem exists_iwahoriOne_factor (c : GL m K)
    (hc : c ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) :
    ∃ u ∈ TauCeti.upperUnitriangularGroup m K,
      ∃ δ ∈ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := m)),
      ∃ l ∈ {l : GL m K | l ∈ (TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K)) ∧
        (l : Matrix m m K).IsLowerTriangular ∧ ∀ i, l i i = 1},
      c = u * GeneralLinearGroup.diagonal δ * l := by
  obtain ⟨u, δ, l, hu, _, hδ, hl, hlow, hdiag, h⟩ :=
    TauCeti.exists_iwahoriOne_factor_upper_diag_lower hc
  exact ⟨u, hu, δ, hδ, l, ⟨hl, hlow, hdiag⟩, h⟩

/-- On pro-`p` Iwahori invariants `V^{I₁}`, the projection `pr_𝒩` to the unnormalised Jacquet module
intertwines every dominant `U_t` operator with the torus action `ρ_𝒩(t)`. -/
theorem coinvariantsMk_uOperator_iwahoriOne (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x) =
      ρ.jacquetRep t
        (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x) := by
  simpa only [jacquetRepMk_apply] using ρ.jacquetRepMk.map_uOperator_apply (a := t)
    ρ.ker_jacquetRepMk.ge hI exists_iwahoriOne_factor
    (fun δ hδ ↦ by rwa [inv_mul_cancel_comm]) (fun l hl ↦
      TauCeti.diagGL_inv_mul_mul_mem_map_iwahoriOne_of_isLowerTriangular _ ht hl.1 hl.2.1) hx

/-- On `V^{I₁}`, the projection `pr_𝒩` intertwines the pro-`p` Iwahori double-coset operator of
`I₁ · GeneralLinearGroup.diagonal t · I₁` with `deg(t) • ρ_𝒩(t)`. -/
theorem coinvariantsMk_doubleCosetOperator_diagGL (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {x : V} (hx : x ∈ invariants (ρ.comp
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)
        (ρ.doubleCosetOperator
          ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
            (GeneralLinearGroup.map (algebraMap _ K)))
          (GeneralLinearGroup.diagonal t) x) =
      (∏ p : {p : m × m // p.1 < p.2},
        ((Valued.v (R := K)).valuationSubring.valuation.leAddSubgroup
          ((Valued.v (R := K)).valuationSubring.valuation
            ((t p.val.1 : K) / t p.val.2))).relIndex
          (Valued.v (R := K)).valuationSubring.toSubring.toAddSubgroup) •
        ρ.jacquetRep t
          (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x) := by
  rw [doubleCosetOperator_diagGL_apply_eq_prod_relIndex_smul_uOperator ρ hI ht hx,
    map_nsmul, coinvariantsMk_uOperator_iwahoriOne ρ hI ht hx]

/-- The restriction of `pr_𝒩 : V →ₗ[R] V_𝒩` to pro-`p` Iwahori invariants `V^{I₁}`, landing in the
`𝒯₁`-invariants `(V_𝒩)^{𝒯₁}` where `𝒯₁ = I₁.comap GeneralLinearGroup.diagonal`. -/
noncomputable def iwahoriInvariantsToJacquetInvariants (ρ : Representation R (GL m K) V) :
    invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) →ₗ[R]
    invariants (ρ.jacquetRep.comp
      (((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := m))).subtype) :=
  ρ.jacquetRepMk.invariantsComap _

/-- Underlying value of `iwahoriInvariantsToJacquetInvariants`. -/
@[simp]
theorem coe_iwahoriInvariantsToJacquetInvariants_apply (ρ : Representation R (GL m K) V)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriInvariantsToJacquetInvariants x :
        Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype) x.val := by
  rw [iwahoriInvariantsToJacquetInvariants, IntertwiningMap.coe_invariantsComap_apply,
    jacquetRepMk_apply]

end Intertwining

section Bijectivity

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V]

/-- Every element `y` of the coinvariant kernel `Coinvariants.ker (ρ.comp 𝒩.subtype)` is
eventually annihilated by `e_{I₁} ∘ ρ (GeneralLinearGroup.diagonal (t ^ k))` for any strictly
dominant `t`. -/
theorem eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer
    {m : Type*} [Fintype m] [LinearOrder m] [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL m K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {t : m → Kˣ} (ht : StrictMono fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K))
    {y : V} (hy : y ∈ Coinvariants.ker (ρ.comp (TauCeti.upperUnitriangularGroup m K).subtype)) :
    ∀ᶠ k : ℕ in Filter.atTop,
      Representation.smoothAverage (σ := ρ.comp
        ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
        (ρ (GeneralLinearGroup.diagonal (t ^ k)) y) = 0 := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have : MulArchimedean 𝒪.ValueGroupˣ :=
    (Valued.v (R := K)).mulArchimedean_valueGroup_units_valuationSubring
  have h := eventually_uOperator_apply_eq_zero_of_mem_coinvariantsKer (ρ := ρ) hI
    (t := GeneralLinearGroup.diagonal t) (fun u hu ↦ by
      have hu_ut := (Matrix.isUpperUnitriangular_iff _).mp
        (TauCeti.UpperUnitriangularGroup.mem_iff.mp hu)
      simpa only [map_pow] using 𝒪.eventually_diagGL_pow_mul_mul_inv_mem_map_iwahoriOne ht hu_ut.1
        fun i ↦ by rw [hu_ut.2 i, sub_self, map_zero]; exact zero_lt_one) hy
  simpa only [uOperator_apply, map_pow] using h

/-- **Injectivity of `pr_𝒩` on `V^{I₁}`.** For `GL_N(K)` over a valued field with a uniformizer
and multiplicatively Archimedean value group, `pr_𝒩 : V^{I₁} → (V_𝒩)^{𝒯₁}` is injective for every
smooth representation `ρ` over `R` such that `I₁` is compact with pro-order invertible in `R`. -/
theorem iwahoriInvariantsToJacquetInvariants_injective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Injective ρ.iwahoriInvariantsToJacquetInvariants := by
  obtain ⟨t, ht_strict, ht_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  rw [injective_iff_map_eq_zero]; intro x hx
  have hker : x.val ∈ Coinvariants.ker
      (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) := by
    rw [← Coinvariants.mk_eq_zero, ← coe_iwahoriInvariantsToJacquetInvariants_apply, hx,
      ZeroMemClass.coe_zero]
  obtain ⟨k, hk⟩ :=
    (eventually_smoothAverage_diagGL_pow_eq_zero_of_mem_coinvariantsKer ρ hI ht_strict hker).exists
  have hUk_zero : ((ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k) x = 0 := by
    apply Subtype.ext
    rw [← map_pow, coe_iwahoriUOperatorHom_apply, uOperator_apply, SubmonoidClass.coe_pow,
      ← map_pow]
    exact hk
  have hpow_inj : Function.Injective ((ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k) := by
    simpa only [FunLike.coe_pow_eq_iterate] using ht_bij.1.iterate k
  exact hpow_inj (hUk_zero.trans (map_zero _).symm)

/-- **Surjectivity of `pr_𝒩` onto `(V_𝒩)^{𝒯₁}`.** For `GL_N(K)` over a valued field with a
uniformizer and multiplicatively Archimedean value group, `pr_𝒩 : V^{I₁} → (V_𝒩)^{𝒯₁}` is
surjective for every smooth representation `ρ` over `R` such that `I₁` is compact with pro-order
invertible in `R`. -/
theorem iwahoriInvariantsToJacquetInvariants_surjective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Surjective ρ.iwahoriInvariantsToJacquetInvariants := by
  obtain ⟨t, ht_strict, ht_bij⟩ :=
    exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  intro w
  obtain ⟨k, y, hy, hy_pr⟩ := ρ.jacquetRepMk.exists_apply_eq_apply_pow_apply (a := t)
    ρ.jacquetRepMk_surjective ρ.ker_jacquetRepMk.ge hI exists_iwahoriOne_factor
    (fun δ hδ ↦ by rwa [inv_mul_cancel_comm])
    (fun U hU ↦ by
      obtain ⟨k, hk⟩ :=
        (TauCeti.eventually_diagGL_pow_inv_mul_mul_mem_of_mem_nhds_one ht_strict hU).exists
      exact ⟨k, fun l hl ↦ by simpa only [map_pow] using hk l hl.1 hl.2.1 hl.2.2⟩)
    w.property
  obtain ⟨x, hx⟩ := (by simpa only [FunLike.coe_pow_eq_iterate] using ht_bij.2.iterate k :
    Function.Surjective ((ρ.iwahoriUOperatorHom hI
      ⟨GeneralLinearGroup.diagonal t,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht_strict.monotone⟩) ^ k)) ⟨y, hy⟩
  have htk_mono : Monotone fun i ↦
      (Valued.v (R := K)).valuationSubring.valuation ((t ^ k) i : K) := fun i j hij ↦ by
    simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] using
      ht_strict.monotone.pow_const k hij
  have hxy : ρ.uOperator _ hI (GeneralLinearGroup.diagonal (t ^ k)) x.val = y := by
    have h := congrArg Subtype.val hx
    rw [← map_pow, coe_iwahoriUOperatorHom_apply] at h
    simpa only [SubmonoidClass.coe_pow, ← map_pow] using h
  have h := coinvariantsMk_uOperator_iwahoriOne ρ hI htk_mono x.prop
  rw [hxy, ← jacquetRepMk_apply ρ y, hy_pr] at h
  refine ⟨x, Subtype.ext ((ρ.jacquetRep.apply_bijective (t ^ k)).1 ?_)⟩
  rw [coe_iwahoriInvariantsToJacquetInvariants_apply]
  exact h.symm

/-- **Bijectivity of `pr_𝒩 : V^{I₁} → (V_𝒩)^{𝒯₁}`.** -/
theorem iwahoriInvariantsToJacquetInvariants_bijective {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Function.Bijective ρ.iwahoriInvariantsToJacquetInvariants :=
  ⟨iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max,
    iwahoriInvariantsToJacquetInvariants_surjective ρ hI hϖ hϖ_max⟩

/-- The canonical `R`-linear equivalence `V^{I₁} ≃ₗ[R] (V_𝒩)^{𝒯₁}` induced by `pr_𝒩`. -/
noncomputable def iwahoriInvariantsEquivJacquetInvariants {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) ≃ₗ[R]
    invariants (ρ.jacquetRep.comp
      (((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).comap
          (GeneralLinearGroup.diagonal (R := K) (n := Fin N))).subtype) :=
  LinearEquiv.ofBijective ρ.iwahoriInvariantsToJacquetInvariants
    (iwahoriInvariantsToJacquetInvariants_bijective ρ hI hϖ hϖ_max)

/-- Underlying value of `iwahoriInvariantsEquivJacquetInvariants`. -/
@[simp]
theorem coe_iwahoriInvariantsEquivJacquetInvariants_apply {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (ρ.iwahoriInvariantsEquivJacquetInvariants hI hϖ hϖ_max x :
        Coinvariants (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)) =
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val := by
  simp only [iwahoriInvariantsEquivJacquetInvariants, LinearEquiv.ofBijective_apply,
    coe_iwahoriInvariantsToJacquetInvariants_apply]

/-- **Iwahori invariants and the Jacquet module.** Let `K` be a valued field with multiplicatively
Archimedean value group and an element `ϖ` of largest valuation less than `1`, such that the
pro-`p` Iwahori subgroup `I₁` of `GL_N(K)` is compact and its pro-order is invertible in `R`. For a
smooth representation of `GL_N(K)` over `R`, the projection `pr_𝒩` maps the vectors of `V` fixed by
the full Iwahori subgroup `Iw` bijectively onto the vectors of the Jacquet module `V_𝒩` fixed by the
torus `𝒯 ∩ Iw` of integral unit diagonal matrices. The pro-order of `Iw` itself need not be
invertible. -/
theorem bijOn_coinvariantsMk_invariants_iwahori {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K)) :
    Set.BijOn (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype))
      (invariants (ρ.comp ((TauCeti.iwahori (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))).subtype))
      (invariants (ρ.jacquetRep.comp
        (((TauCeti.iwahori (Fin N) (Valued.v (R := K)).valuationSubring).map
          (GeneralLinearGroup.map (algebraMap _ K))).comap
            (GeneralLinearGroup.diagonal (R := K) (n := Fin N))).subtype)) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let φ := GeneralLinearGroup.map (n := Fin N) (algebraMap 𝒪 K)
  have hle : (TauCeti.iwahoriOne (Fin N) 𝒪).map φ ≤ (TauCeti.iwahori (Fin N) 𝒪).map φ :=
    Subgroup.map_mono TauCeti.iwahoriOne_le_iwahori
  have hbij := iwahoriInvariantsToJacquetInvariants_bijective ρ hI hϖ hϖ_max
  have hinj {x y : V} (hx : x ∈ invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map φ).subtype))
      (hy : y ∈ invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map φ).subtype))
      (h : Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x =
        Coinvariants.mk _ y) : x = y :=
    congrArg Subtype.val (hbij.1 (a₁ := ⟨x, hx⟩) (a₂ := ⟨y, hy⟩) (Subtype.ext (by simpa using h)))
  refine ⟨fun x hx ↦ mem_invariants_comp_subtype_iff.2 fun t ht ↦ mem_stabilizer.2 ?_,
    fun x hx y hy ↦ hinj (invariants_comp_subtype_antitone hle hx)
      (invariants_comp_subtype_antitone hle hy), fun w hw ↦ ?_⟩
  · rw [jacquetRep_apply_mk,
      mem_stabilizer.1 (mem_invariants_comp_subtype_iff.1 hx (Subgroup.mem_comap.1 ht))]
  · obtain ⟨⟨x, hx⟩, hxw⟩ :=
      hbij.2 ⟨w, invariants_comp_subtype_antitone (Subgroup.comap_mono hle) hw⟩
    replace hxw : Coinvariants.mk _ x = w := by simpa using congrArg Subtype.val hxw
    refine ⟨x, mem_invariants_comp_subtype_iff.2 fun g hgI ↦ mem_stabilizer.2 ?_, hxw⟩
    obtain ⟨d, -, u, hu, hg⟩ := TauCeti.exists_eq_unitDiag_mul_of_mem_map_iwahori hgI
    have hd : (𝒪.unitDiag d : GL (Fin N) K) ∈ (TauCeti.iwahori (Fin N) 𝒪).map φ := by
      simpa [hg] using mul_mem hgI (inv_mem (hle hu))
    have hN := 𝒪.unitDiag_mem_normalizer_map_iwahoriOne d
    -- `ρ(d) x` is fixed by `I₁` and has the same class as `x`
    have hdx : ρ (𝒪.unitDiag d : GL (Fin N) K) x = x := by
      refine hinj (apply_mem_invariants_of_mem_normalizer hN hx) hx ?_
      rw [ValuationSubring.unitDiag_coe, ← jacquetRep_apply_mk, hxw]
      exact mem_stabilizer.1 <| mem_invariants_comp_subtype_iff.1 hw <|
        Subgroup.mem_comap.2 (𝒪.unitDiag_coe d ▸ hd)
    have hux : ρ u x = x := mem_stabilizer.1 (mem_invariants_comp_subtype_iff.1 hx hu)
    rw [hg, map_mul, mul_apply_eq_comp, hux, hdx]

/-- **Iwahori eigenvectors and Jacquet eigenvectors.** A vector `x ∈ V^{I₁}` satisfies
`U_t x = ξ t • x` for all dominant `t` if and only if `pr_𝒩 x` satisfies
`ρ_𝒩 t (pr_𝒩 x) = ξ t • pr_𝒩 x` for all `t : Fin N → Kˣ`. -/
theorem forall_uOperator_eq_smul_iff_jacquetRep_eq_smul {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (ξ : (Fin N → Kˣ) →* Rˣ)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (∀ t : Fin N → Kˣ,
        (Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)) →
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x.val = (ξ t : R) • x.val) ↔
      (∀ t : Fin N → Kˣ,
        ρ.jacquetRep t
          (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val) =
          (ξ t : R) •
            Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
              x.val) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let pr := Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
  have hinj := iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max
  obtain ⟨s, hs_strict, _⟩ := exists_strictMono_iwahoriUOperatorHom_bijective ρ hI hϖ hϖ_max
  have hs_strict_v : StrictMono fun i ↦ Valued.v (s i : K) := fun i j hij ↦
    (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).lt_iff_lt.mpr (hs_strict hij)
  refine ⟨fun hU t ↦ ?_, fun hJ t ht ↦ ?_⟩
  · obtain ⟨k, hk⟩ :=
      (Valuation.eventually_pow_mul_mem_dominantTorus (Valued.v (R := K)) hs_strict_v t).exists
    have hsk_mono : Monotone fun i ↦ 𝒪.valuation ((s ^ k) i : K) := fun i j hij ↦ by
      simpa only [Pi.pow_apply, Units.val_pow_eq_pow_val, map_pow] using
        hs_strict.monotone.pow_const k hij
    have hskt_mono : Monotone fun i ↦ 𝒪.valuation ((s ^ k * t) i : K) := fun i j hij ↦
      (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).le_iff_le.mp
        ((TauCeti.mem_dominantTorus_iff (Fin N) (Valued.v (R := K))).mp hk hij)
    have h1 : ρ.jacquetRep (s ^ k) (pr x.val) = (ξ (s ^ k) : R) • pr x.val := by
      rw [← coinvariantsMk_uOperator_iwahoriOne ρ hI hsk_mono x.prop,
        hU (s ^ k) hsk_mono, map_smul]
    have h2 : ρ.jacquetRep (s ^ k * t) (pr x.val) =
        (ξ (s ^ k * t) : R) • pr x.val := by
      rw [← coinvariantsMk_uOperator_iwahoriOne ρ hI hskt_mono x.prop,
        hU (s ^ k * t) hskt_mono, map_smul]
    have hcancel : (ξ (s ^ k) : R) • ρ.jacquetRep t (pr x.val) =
        (ξ (s ^ k) : R) • ((ξ t : R) • pr x.val) := by
      rw [← map_smul, ← h1, ← mul_apply_eq_comp, ← map_mul, mul_comm t (s ^ k), h2,
        map_mul, Units.val_mul, mul_smul]
    have hinv := congrArg (((ξ (s ^ k))⁻¹ : Rˣ) • ·) hcancel
    simpa only [← Units.smul_def, inv_smul_smul] using hinv
  · let lhs : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) :=
      ⟨ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x.val,
          ρ.uOperator_apply_mem_invariants _ hI _ _⟩
    let rhs : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) 𝒪).map
        (GeneralLinearGroup.map (algebraMap 𝒪 K))).subtype) :=
      (ξ t : R) • x
    have heq : lhs = rhs := hinj (Subtype.ext (by
      rw [coe_iwahoriInvariantsToJacquetInvariants_apply,
        coe_iwahoriInvariantsToJacquetInvariants_apply]
      exact (coinvariantsMk_uOperator_iwahoriOne ρ hI ht x.prop).trans
        ((hJ t).trans (map_smul pr (ξ t : R) x.val).symm)))
    exact congrArg Subtype.val heq

/-- **Nonzero Iwahori eigenvectors and nonzero Jacquet eigenvectors.** A vector `x ∈ V^{I₁}` is
nonzero and satisfies `U_t x = ξ t • x` for all dominant `t` if and only if `pr_𝒩 x` is nonzero and
satisfies `ρ_𝒩 t (pr_𝒩 x) = ξ t • pr_𝒩 x` for all `t : Fin N → Kˣ`. -/
theorem ne_zero_and_forall_uOperator_eq_smul_iff {N : ℕ} [MulArchimedean Γ₀ˣ]
    (ρ : Representation R (GL (Fin N) K) V) [IsSmooth ρ]
    [CompactSpace ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K))))
    {ϖ : Kˣ} (hϖ : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
    (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
      (Valued.v (R := K)).valuationSubring.valuation x ≤
        (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
    (ξ : (Fin N → Kˣ) →* Rˣ)
    (x : invariants (ρ.comp ((TauCeti.iwahoriOne (Fin N) (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    (x.val ≠ 0 ∧ ∀ t : Fin N → Kˣ,
        (Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)) →
        ρ.uOperator _ hI (GeneralLinearGroup.diagonal t) x.val = (ξ t : R) • x.val) ↔
      (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val ≠ 0 ∧
        ∀ t : Fin N → Kˣ,
          ρ.jacquetRep t
            (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val) =
            (ξ t : R) •
              Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype)
                x.val) := by
  have hne : x.val ≠ 0 ↔
      Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin N) K).subtype) x.val ≠ 0 := by
    have hinj := iwahoriInvariantsToJacquetInvariants_injective ρ hI hϖ hϖ_max
    rw [not_iff_not]
    constructor
    · intro hx; rw [hx, map_zero]
    · intro hpr
      exact congrArg Subtype.val (hinj (a₁ := x) (a₂ := 0) (Subtype.ext (by simpa using hpr)))
  exact and_congr hne (forall_uOperator_eq_smul_iff_jacquetRep_eq_smul ρ hI hϖ hϖ_max ξ x)

end Bijectivity

section LocalField

open HeckeRing.GLn ValuativeRel

/-- **Iwahori invariants and the Jacquet module over a local field.** Let `F` be a nonarchimedean
local field such that the pro-order of the pro-`p` Iwahori subgroup of `GL_n(F)` is invertible in
`R`. For a smooth representation of `GL_n(F)` over `R`, the projection `pr_𝒩` maps the vectors fixed
by the Iwahori subgroup `Iw` bijectively onto the vectors of the Jacquet module `V_𝒩` fixed by the
group `𝒯 ∩ Iw` of integral points of the torus. The pro-order of `Iw` itself need not be
invertible. -/
theorem bijOn_coinvariantsMk_invariants_iwahori_integer {F R V : Type*} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CommRing R] [AddCommGroup V] [Module R V]
    {n : ℕ} (ρ : Representation R (GL (Fin n) F) V) [IsSmooth ρ]
    (hI : TauCeti.HasUnitProOrder R
      ((TauCeti.iwahoriOne (Fin n) 𝒪[F]).map (GeneralLinearGroup.map (algebraMap 𝒪[F] F)))) :
    Set.BijOn (Coinvariants.mk (ρ.comp (TauCeti.upperUnitriangularGroup (Fin n) F).subtype))
      (invariants (ρ.comp ((TauCeti.iwahori (Fin n) 𝒪[F]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).subtype))
      (invariants (ρ.jacquetRep.comp (((TauCeti.iwahori (Fin n) 𝒪[F]).map
        (GeneralLinearGroup.map (algebraMap 𝒪[F] F))).comap
          (GeneralLinearGroup.diagonal (R := F) (n := Fin n))).subtype)) := by
  -- For the uniform structure of `F` as a topological group, `Valued.v` is by definition the
  -- canonical valuation of `F`, and its valuation subring has the elements of `𝒪[F]`.
  let := IsTopologicalAddGroup.rightUniformSpace F
  have := isUniformAddGroup_of_addCommGroup (G := F)
  have : CompactSpace ((TauCeti.iwahoriOne (Fin n) (Valued.v (R := F)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ F))) := compactSpace_map_iwahoriOne_integer F (Fin n)
  obtain ⟨ϖ, hϖ⟩ := TauCeti.exists_isUniformizer (K := F)
  have heq := Valuation.isEquiv_valuation_valuationSubring (valuation F)
  exact ρ.bijOn_coinvariantsMk_invariants_iwahori hI (ϖ := ϖ)
    (heq.lt_one_iff_lt_one.1 (hϖ.valuation_eq.trans_lt uniformizer_lt_one))
    fun x hx ↦ heq.le_iff_le.1 (hϖ.valuation_eq ▸ le_uniformizer_iff.2 (heq.lt_one_iff_lt_one.2 hx))

end LocalField

end Representation
