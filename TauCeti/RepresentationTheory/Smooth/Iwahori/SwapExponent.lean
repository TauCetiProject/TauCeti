/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Transvection
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.Iwahori.MonomialTranslate
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.RepresentationTheory.Smooth.Iwahori.ExponentAction
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

/-!
# Adjacent-swap exponents on the kernel of a pro-`p` Iwahori exponent

Let `K` be a valued field with valuation subring `𝒪 := (Valued.v (R := K)).valuationSubring`, let
`m` be a finite linearly ordered index type, let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori
subgroup `TauCeti.iwahoriOne m 𝒪` (assumed compact with invertible pro-order over a commutative
ring `R`), and let `ρ` be a smooth `R`-linear representation of `GL_m(K)` on `V`.

Given adjacent indices `a ⋖ b`, the simple reflection `s = TauCeti.permutationGL (Equiv.swap a b)`,
and an exponent `ℓ : V →ₗ[R] W` for `I₁` and the dominant diagonal submonoid `T⁺` whose character
agrees on `T⁺` with `ξ' : (m → Kˣ) →* Rˣ`, this file establishes:

* `Representation.transvectionUnit_apply_diagGL_eq`: moving a transvection past `diagGL t` onto a
  vector fixed by the rescaled transvection.
* `Representation.IsExponent.map_apply_permutationGL_swap_uOperator_of_valuation_eq`: for any
  value group `Γ₀`, dominant `t : m → Kˣ` with `Valued.v (t a) = Valued.v (t b)`, and `z ∈ V^{I₁}`,
  `ℓ (ρ s (U_t z)) = ξ' (t ∘ swap a b) • ℓ (ρ s z)`.
* `Representation.IsExponent.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step`:
  when `Γ₀ = ℤᵐ⁰` and `Valued.v (ϖ : K) = exp (-1)`, the quadratic relation at the step cocharacter
  `w i = if i < b then ϖ else 1`.
* `Representation.IsExponent.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero` and
  `Representation.IsExponent.map_apply_permutationGL_swap_uOperator_of_map_eq_zero`: on
  `V^{I₁} ∩ ker ℓ`, `ℓ ∘ ρ s` is an eigenfunctional of `U_w` and hence of `U_t` for every
  dominant `t`, with swapped character `ξ_swap t = ξ' (t ∘ swap a b) * δ (t a / t b)`.
* `Representation.IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul` and
  `Representation.IsExponent.comp_permutationGL_swap_normalizedTorusChar_sub_smul`: composing
  `ℓ ∘ ρ s ∘ e_{I₁}` with `ρ (diagGL w₀) ∘ e_{I₁} - ξ' w₀ • id` yields a pro-`p` Iwahori exponent
  for `ξ_swap` (in particular for `TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b)`).

## References

* J. Bernstein and A. Zelevinsky, *Induced representations of reductive `p`-adic groups. I*,
  Ann. Sci. Éc. Norm. Supér. (4) **10** (1977), 441–472.
* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995).
* Adapted from grh-lean
  (https://github.com/lsernau/grh-lean at commit `72fead102f663d5c7a407964a13dc0cf9d977207`,
  Apache 2.0, Copyright 2026 Anthropic PBC), `src/Lib/LocalGL/Iwahori/SortedExponents.lean`
  (`New.transvectionGL_apply_diagGL_compactMean`, `New.IsExponent.quadratic_relation_stepTorus`,
  `New.IsExponent.swap_compactMean_apply_diagGL_of_apply_eq_zero`, and the swapped-exponent
  construction in `New.IsExponent.exists_sorted`), generalized from `GL (Fin N)` over `ℂ` to
  any finite linearly ordered index type `m`, any commutative ring `R`, and any `R`-module `W`.
-/

public section

open Matrix WithZero

namespace Representation

/-- A transvection `transvectionUnit hij r` moves past `diagGL t` with entry rescaled by
`(t i)⁻¹ * r * t j`; if that rescaled transvection fixes `z`, then `transvectionUnit hij r` fixes
`ρ (diagGL t) z`. -/
theorem transvectionUnit_apply_diagGL_eq {R K V m : Type*} [CommRing R] [CommRing K]
    [AddCommGroup V] [Module R V] [Fintype m] [DecidableEq m] (ρ : Representation R (GL m K) V)
    {i j : m} (hij : i ≠ j) (t : m → Kˣ) (r : K) {z : V}
    (hz : ρ (TauCeti.transvectionUnit hij ((((t i)⁻¹ : Kˣ) : K) * r * (t j : K))) z = z) :
    ρ (TauCeti.transvectionUnit hij r) (ρ (TauCeti.diagGL t) z) = ρ (TauCeti.diagGL t) z := by
  have h := TauCeti.diagGL_mul_transvectionUnit_mul_inv hij t
    ((((t i)⁻¹ : Kˣ) : K) * r * (t j : K))
  have harg : (t i : K) * ((((t i)⁻¹ : Kˣ) : K) * r * (t j : K)) * ((t j)⁻¹ : Kˣ) = r := by
    rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul, mul_assoc, Units.mul_inv, mul_one]
  rw [harg] at h
  rw [← mul_apply_eq_comp, ← map_mul, eq_mul_inv_iff_mul_eq.mp h.symm, map_mul, mul_apply_eq_comp,
    hz]

section EqualValuation

variable {R K Γ₀ V W m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W}

/-- For adjacent indices `a ⋖ b`, a dominant `t : m → Kˣ` with `Valued.v (t a) = Valued.v (t b)`,
and `z ∈ V^{I₁}`, the pro-`p` Iwahori average in `U_t` drops out under `ℓ ∘ ρ (swap a b)`,
giving `ℓ (ρ s (U_t z)) = ξ' (t ∘ swap a b) • ℓ (ρ s z)`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_of_valuation_eq
    {ξ' : (m → Kˣ) →* Rˣ}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {a b : m} (hab : a ⋖ b) {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K))
    (hval_eq : Valued.v (t a : K) = Valued.v (t b : K)) {z : V}
    (hz : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (TauCeti.diagGL t) z)) =
      (ξ' (t ∘ Equiv.swap a b) : R) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let σ : Equiv.Perm m := Equiv.swap a b
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hdrop : ℓ (ρ (TauCeti.permutationGL σ) (ρ.uOperator I₁ hI (TauCeti.diagGL t) z)) =
      ℓ (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL t) z)) := by
    rw [uOperator_apply]
    refine map_smoothAverage_of_forall_apply_eq _ hI (ℓ ∘ₗ ρ (TauCeti.permutationGL σ)) fun g ↦ ?_
    obtain ⟨r, hr⟩ := TauCeti.exists_conj_swap_mul_transvectionUnit_mem_map_iwahoriOne
      (A := 𝒪) hab g.prop
    have hmem :
        TauCeti.transvectionUnit hab.ne ((((t a)⁻¹ : Kˣ) : K) * (r : K) * (t b : K)) ∈ I₁ :=
      TauCeti.transvectionUnit_mem_map_iwahoriOne hab.ne (.inr ⟨heq.le_one_iff_le_one.mp (by
        rw [map_mul, map_mul, Units.val_inv_eq_inv_val, map_inv₀, hval_eq,
          mul_right_comm, inv_mul_cancel₀ (by simp), one_mul]; exact r.prop), hab.lt⟩)
    have hfix := transvectionUnit_apply_diagGL_eq ρ hab.ne t r (hz ⟨_, hmem⟩)
    calc (ℓ ∘ₗ ρ (TauCeti.permutationGL σ)) (ρ g.val (ρ (TauCeti.diagGL t) z))
        = ℓ (ρ (TauCeti.permutationGL σ * (g.val * TauCeti.transvectionUnit hab.ne (r : K)))
            (ρ (TauCeti.diagGL t) z)) := by
          simp only [LinearMap.comp_apply, map_mul, mul_apply_eq_comp, hfix]
      _ = ℓ (ρ (MulAut.conj (TauCeti.permutationGL σ)
            (g.val * TauCeti.transvectionUnit hab.ne (r : K)))
            (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL t) z))) := by
          rw [MulAut.conj_apply, ← mul_apply_eq_comp (ρ (_ * _ * _)), ← map_mul,
            inv_mul_cancel_right]
      _ = ℓ (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL t) z)) := hℓ.map_apply_of_mem hr _
  rw [hdrop, ← mul_apply_eq_comp, ← map_mul, TauCeti.permutationGL_mul_diagGL, Equiv.swap_inv]
  refine hℓ.map_apply_diagGL_mul_permutationGL (ξ' := (Units.coeHom R).comp ξ')
    (fun s hs ↦ hξ s hs) (τ := OrderDual.toDual) (fun g hg hdiag ↦ by
      obtain ⟨h1, h2, _⟩ := (TauCeti.mem_map_parahoricSubgroup_iff 𝒪).mp hg
      exact hz ⟨g, (TauCeti.mem_map_iwahoriOne_iff 𝒪).mpr
        ⟨h1, fun r s hrs ↦ h2 r s (OrderDual.toDual_lt_toDual.mpr hrs), hdiag⟩⟩)
    σ (t ∘ σ) fun i j hji ↦ Or.inl (heq.le_iff_le.mp <| by
      simp only [Function.comp_apply, σ, Equiv.swap_apply_self]
      by_cases h : j ≤ i
      · exact ht h
      · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by
          have := lt_of_not_ge h
          have : ∀ x, a < x → b ≤ x := fun x hx ↦ hab.ge_of_gt hx
          have : ∀ x, x < b → x ≤ a := fun x hx ↦ hab.le_of_lt hx
          grind [hab.lt]
        rw [hval_eq])

end EqualValuation

section DiscreteValuation

variable {R K V W m : Type*} [CommRing R] [Field K]
  [Valued K (WithZero (Multiplicative ℤ))] [AddCommGroup V] [Module R V]
  [AddCommGroup W] [Module R W] [Fintype m] [LinearOrder m]
  {ρ : Representation R (GL m K) V} [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  {hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K)))}
  {ξ : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R}
  {ℓ : V →ₗ[R] W}

/-- The Iwahori–Hecke quadratic relation for an exponent `ℓ` at the step cocharacter
`w i := if i < b then ϖ else 1` attached to `a ⋖ b`, on `z ∈ V^{I₁}`. -/
theorem IsExponent.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step
    {ξ' : (m → Kˣ) →* Rˣ}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b) {z : V}
    (hz : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (c : W)
    (hc : ∀ u : Kˣ, Valued.v (u : K) = 1 →
      ℓ (ρ (TauCeti.diagGL (Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u))
        (ρ (TauCeti.diagGL fun i ↦ if i < b then ϖ else 1) z)) = c) :
    let w : m → Kˣ := fun i ↦ if i < b then ϖ else 1
    Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) •
        ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (TauCeti.diagGL w) z)) =
      (ξ' (w ∘ Equiv.swap a b) : R) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) +
        (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1) • c := by
  intro w
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let σ : Equiv.Perm m := Equiv.swap a b
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hfix (r : 𝒪) :
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) (ρ (TauCeti.diagGL w) z) =
        ρ (TauCeti.diagGL w) z := by
    refine transvectionUnit_apply_diagGL_eq ρ hab.ne' w r (hz ⟨_,
      TauCeti.transvectionUnit_mem_map_iwahoriOne hab.ne' (.inl (heq.lt_one_iff_lt_one.mp ?_))⟩)
    simp only [w, map_mul, lt_irrefl, hab.lt, ↓reduceIte, inv_one, Units.val_one, one_mul, hϖ]
    exact (mul_le_of_le_one_left' r.prop).trans_lt (exp_lt_exp.mpr (by decide : (-1 : ℤ) < 0))
  have hquad := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage ρ hI hab ℓ c
    (fun g hg v ↦ hℓ.map_apply_of_mem hg v) hfix hc
  have hmon : ℓ (ρ (TauCeti.permutationGL σ) (ρ (TauCeti.diagGL w) z)) =
      (ξ' (w ∘ σ) : R) • ℓ (ρ (TauCeti.permutationGL σ) z) := by
    rw [← mul_apply_eq_comp, ← map_mul, TauCeti.permutationGL_mul_diagGL, Equiv.swap_inv]
    refine hℓ.map_apply_diagGL_mul_permutationGL (ξ' := (Units.coeHom R).comp ξ')
      (fun t ht ↦ hξ t ht) (τ := OrderDual.toDual) (fun g hg hdiag ↦ by
        obtain ⟨h1, h2, _⟩ := (TauCeti.mem_map_parahoricSubgroup_iff 𝒪).mp hg
        exact hz ⟨g, (TauCeti.mem_map_iwahoriOne_iff 𝒪).mpr
          ⟨h1, fun r s hrs ↦ h2 r s (OrderDual.toDual_lt_toDual.mpr hrs), hdiag⟩⟩)
      σ (w ∘ σ) fun i j hji ↦ ?_
    simp only [Function.comp_apply, σ, Equiv.swap_apply_self]
    by_cases hjb : j < b
    · refine Or.inl (heq.le_iff_le.mp ?_)
      by_cases hib : i < b <;> simp only [w, hjb, hib, ↓reduceIte, le_rfl, hϖ, Units.val_one,
        map_one, ← WithZero.exp_zero]
      exact exp_le_exp.mpr (by decide : (-1 : ℤ) ≤ 0)
    · by_cases hib : i < b
      · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by
          have : ∀ x, a < x → b ≤ x := fun x hx ↦ hab.ge_of_gt hx
          have : ∀ x, x < b → x ≤ a := fun x hx ↦ hab.le_of_lt hx
          grind [hab.lt]
        refine Or.inr ⟨OrderDual.toDual_le_toDual.mpr hab.le, fun x hx ↦ ?_⟩
        have hx' : Valued.v x < 1 := heq.lt_one_iff_lt_one.mpr hx
        rw [← map_mul]; refine heq.le_iff_le.mp ?_
        rw [map_mul]
        simp only [w, lt_irrefl, ↓reduceIte, hab.lt, Units.val_one, map_one, mul_one, hϖ]
        rcases eq_or_ne (Valued.v x) 0 with h0 | h0
        · rw [h0]; exact zero_le
        · rw [← WithZero.exp_log h0] at hx' ⊢
          exact exp_le_exp.mpr (Int.le_sub_one_of_lt (exp_lt_exp.mp (hx'.trans_eq exp_zero.symm)))
      · exact Or.inl (heq.le_iff_le.mp (by simp only [w, hjb, hib, ↓reduceIte, le_rfl]))
  rw [uOperator_apply, hquad, hmon]

/-- Single step-cocharacter eigenvalue on `V^{I₁} ∩ ker ℓ`: for `w i := if i < b then ϖ else 1`,
`ℓ (ρ s (U_w z)) = ξ_swap w • ℓ (ρ s z)`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* Rˣ} {δ : Kˣ →* Rˣ}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    {z : V} (hz_inv : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (hz : ℓ z = 0) :
    let w : m → Kˣ := fun i ↦ if i < b then ϖ else 1
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (TauCeti.diagGL w) z)) =
      (ξ_swap w : R) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  intro w
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hw_dom : Monotone fun i ↦ Valued.v (w i : K) := fun i j hij ↦ by
    by_cases hi : i < b <;> by_cases hj : j < b
    · simp only [w, hi, hj, ↓reduceIte, le_rfl]
    · simp only [w, hi, hj, ↓reduceIte, hϖ, Units.val_one, map_one, ← WithZero.exp_zero]
      exact exp_le_exp.mpr (by decide : (-1 : ℤ) ≤ 0)
    · exact absurd (hij.trans_lt hj) hi
    · simp only [w, hi, hj, ↓reduceIte, le_rfl]
  have hl_Uw : ℓ (ρ (TauCeti.diagGL w) z) = 0 := by
    have hw_mem : TauCeti.diagGL w ∈ 𝒪.valuation.dominantDiagSubmonoid m :=
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
        fun i j hij ↦ heq.le_iff_le.mp (hw_dom hij)
    have h := hℓ.apply ⟨TauCeti.diagGL w, hw_mem⟩ z
    rwa [smoothAverage_apply_of_mem_invariants _ hI hz_inv, hz, smul_zero] at h
  have hquad := hℓ.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step
    hξ hϖ hab hz_inv 0 fun u hu ↦ by
      let d0 : m → Kˣ := Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u
      let d : m → 𝒪ˣ := fun i ↦ Units.mk
        ⟨(d0 i : K), (Valuation.mem_valuationSubring_iff _ _).mpr (by
          simp only [d0, Pi.mul_apply, Pi.mulSingle_apply]; split_ifs <;> simp [hu])⟩
        ⟨((d0 i)⁻¹ : Kˣ), (Valuation.mem_valuationSubring_iff _ _).mpr (by
          simp only [Units.val_inv_eq_inv_val, map_inv₀, d0, Pi.mul_apply, Pi.mulSingle_apply]
          split_ifs <;> simp [hu])⟩
        (Subtype.ext (Units.mul_inv (d0 i))) (Subtype.ext (Units.inv_mul (d0 i)))
      have hmem : TauCeti.diagGL d0 ∈
          (TauCeti.iwahori m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K)) :=
        ⟨TauCeti.diagGL d, TauCeti.diagGL_mem_upperTriangularCongruenceSubgroup d,
          by rw [TauCeti.map_diagGL]; rfl⟩
      rw [hℓ.map_apply_of_mem_map_iwahori hmem (d := d) (fun i ↦ by simp [d]), hl_Uw, smul_zero]
  have hmul := congrArg ((δ ϖ : R) • ·) (by simpa only [smul_zero, add_zero] using hquad)
  rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm (δ ϖ : R), hδ_unif, one_smul,
    smul_smul, mul_comm (δ ϖ : R)] at hmul
  have hsw : (ξ_swap w : R) = (ξ' (w ∘ Equiv.swap a b) : R) * (δ ϖ : R) := by
    simpa only [w, hab.lt, lt_irrefl, ↓reduceIte, div_one, Units.val_mul] using
      congrArg Units.val (hswap w)
  rwa [← hsw] at hmul

/-- On `V^{I₁} ∩ ker ℓ`, `ℓ ∘ ρ (permutationGL (Equiv.swap a b))` is an eigenfunctional of `U_t`
for every dominant `t : m → Kˣ`, with eigenvalue `ξ_swap t = ξ' (t ∘ swap a b) * δ (t a / t b)`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* Rˣ} {δ : Kˣ →* Rˣ}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K)) {z : V}
    (hz_inv : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (hz : ℓ z = 0) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (TauCeti.diagGL t) z)) =
      (ξ_swap t : R) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let w : m → Kˣ := fun i ↦ if i < b then ϖ else 1
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hw_dom : Monotone fun i ↦ Valued.v (w i : K) := fun i j hij ↦ by
    by_cases hi : i < b <;> by_cases hj : j < b <;>
      simp only [w, hi, hj, ↓reduceIte, le_rfl, hϖ, Units.val_one, map_one, ← exp_zero]
    · exact exp_le_exp.mpr (by decide : (-1 : ℤ) ≤ 0)
    · exact absurd (hij.trans_lt hj) hi
  have hlog_div (s : m → Kˣ) : (Valued.v ((s b / s a : Kˣ) : K)).log =
      (Valued.v (s b : K)).log - (Valued.v (s a : K)).log := by simp [log_div]
  have hhw : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (w i : K) :=
    fun _ _ h ↦ heq.le_iff_le.mp (hw_dom h)
  induction hgap : (Valued.v ((t b / t a : Kˣ) : K)).log.toNat generalizing t z with
  | zero =>
    have hval_eq : Valued.v (t a : K) = Valued.v (t b : K) := by
      have := (log_le_log (by simp) (by simp)).mpr (ht hab.le); have := hlog_div t
      rw [← exp_log (by simp : Valued.v (t a : K) ≠ 0),
        ← exp_log (by simp : Valued.v (t b : K) ≠ 0)]; congr 1; dsimp at *; omega
    simpa only [hswap t, hδ_one (t a / t b) (by simp [hval_eq]), mul_one] using
      hℓ.map_apply_permutationGL_swap_uOperator_of_valuation_eq hξ hab ht hval_eq hz_inv
  | succ n ih =>
    have htw_dom : Monotone fun i ↦ Valued.v ((t / w) i : K) := fun i j hij ↦ by
      simp only [Pi.div_apply, Units.val_div_eq_div_val, map_div₀, w]
      by_cases hi : i < b <;> by_cases hj : j < b <;>
        simp only [hi, hj, ↓reduceIte, Units.val_one, map_one, div_one, hϖ, exp_neg, div_inv_eq_mul]
      · exact mul_le_mul_of_nonneg_right (ht hij) zero_le
      · refine (mul_le_mul_of_nonneg_right (ht (hab.le_of_lt hi)) zero_le).trans
          (le_trans ?_ (ht (le_of_not_gt hj)))
        dsimp only; rw [← exp_log (by simp : Valued.v (t a : K) ≠ 0),
          ← exp_log (by simp : Valued.v (t b : K) ≠ 0), ← exp_add]
        exact exp_le_exp.mpr (by have := hlog_div t; omega)
      · exact absurd (hij.trans_lt hj) hi
      · exact ht hij
    have hgap' : (Valued.v (((t / w) b / (t / w) a : Kˣ) : K)).log.toNat = n := by
      have hr : ((t / w) b / (t / w) a : Kˣ) = (t b / t a) * ϖ := by
        simp [w, hab.lt, div_eq_mul_inv, mul_left_comm, mul_comm]
      rw [hr, Units.val_mul, map_mul, hϖ, log_mul (by simp) (by simp), log_exp]; omega
    have hl_Uw : ℓ (ρ.uOperator _ hI (TauCeti.diagGL w) z) = 0 := by
      rw [uOperator_apply, hℓ.map_smoothAverage,
        ← smoothAverage_apply_of_mem_invariants _ hI hz_inv, hℓ.apply ⟨TauCeti.diagGL w,
          (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hhw⟩ z, hz, smul_zero]
    rw [← div_mul_cancel t w, ← uOperator_diagGL_uOperator_diagGL_apply ρ hI
      (fun _ _ h ↦ heq.le_iff_le.mp (htw_dom h)) hhw hz_inv,
      ih htw_dom (uOperator_apply_mem_invariants ρ _ hI _ _) hl_Uw hgap',
      hℓ.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero hξ hϖ hab hswap hδ_unif
        hz_inv hz, smul_smul, ← Units.val_mul, ← map_mul, div_mul_cancel]

/-- Composing `ℓ ∘ ρ (permutationGL (Equiv.swap a b)) ∘ e_{I₁}` with the kernel-projection
operator `ρ (diagGL w₀) ∘ e_{I₁} - ξ' w₀ • id` (for any dominant `w₀ : m → Kˣ`) produces a genuine
pro-`p` Iwahori exponent (`Representation.IsExponent`) for the swapped character `ξ_swap`. -/
theorem IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul
    {ξ' ξ_swap : (m → Kˣ) →* Rˣ} {δ : Kˣ →* Rˣ}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (ξ_swap_dom : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ_swap_dom ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        ξ_swap t)
    {w₀ : m → Kˣ} (hw₀ : Monotone fun i ↦ Valued.v (w₀ i : K)) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ_swap_dom
      (((ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI) ∘ₗ
        (ρ (TauCeti.diagGL w₀) ∘ₗ eI - (ξ' w₀ : R) • LinearMap.id)) := by
  intro eI
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  let K₀ : V →ₗ[R] V := ρ (TauCeti.diagGL w₀) ∘ₗ eI - (ξ' w₀ : R) • LinearMap.id
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hw₀' : Monotone fun i ↦ 𝒪.valuation (w₀ i : K) := fun i j hij ↦ heq.le_iff_le.mp (hw₀ hij)
  rw [isExponent_iff]
  intro d z
  obtain ⟨t, ht, hd⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp d.prop
  have hd_eq : d = ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ :=
    Subtype.ext hd.symm
  have hker : ℓ (eI (K₀ z)) = 0 := by
    rw [hℓ.map_smoothAverage]
    simp only [K₀, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul, sub_eq_zero]
    rw [← hξ w₀ hw₀']
    exact hℓ.apply
      ⟨TauCeti.diagGL w₀, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hw₀'⟩ z
  have hcomm_op :
      eI (K₀ (ρ d.val (eI z))) = ρ.uOperator I₁ hI (TauCeti.diagGL t) (eI (K₀ z)) := by
    simp only [K₀, hd_eq, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.smul_apply,
      LinearMap.id_apply, map_sub, map_smul]
    calc eI (ρ (TauCeti.diagGL w₀) (eI (ρ (TauCeti.diagGL t) (eI z)))) -
          (ξ' w₀ : R) • eI (ρ (TauCeti.diagGL t) (eI z))
        = ρ.uOperator I₁ hI (TauCeti.diagGL w₀) (ρ.uOperator I₁ hI (TauCeti.diagGL t) (eI z)) -
          (ξ' w₀ : R) • ρ.uOperator I₁ hI (TauCeti.diagGL t) (eI z) := by
            simp only [uOperator_apply, eI, I₁, 𝒪]
      _ = ρ.uOperator I₁ hI (TauCeti.diagGL t) (ρ.uOperator I₁ hI (TauCeti.diagGL w₀) (eI z)) -
          (ξ' w₀ : R) • ρ.uOperator I₁ hI (TauCeti.diagGL t) (eI z) := by
            rw [uOperator_diagGL_uOperator_diagGL_apply ρ hI hw₀' ht
              (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI z), mul_comm w₀ t,
              ← uOperator_diagGL_uOperator_diagGL_apply ρ hI ht hw₀'
                (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI z)]
      _ = ρ.uOperator I₁ hI (TauCeti.diagGL t) (eI (ρ (TauCeti.diagGL w₀) (eI z))) -
          (ξ' w₀ : R) • ρ.uOperator I₁ hI (TauCeti.diagGL t) (eI z) := by
            simp only [uOperator_apply, eI, I₁, 𝒪]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply, hcomm_op,
    hℓ.map_apply_permutationGL_swap_uOperator_of_map_eq_zero hξ hϖ hab hswap hδ_one hδ_unif
      (fun i j hij ↦ heq.le_iff_le.mpr (ht hij))
      (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI (K₀ z)) hker,
    hd_eq, hξ_swap t ht]
  rfl

/-- Specialization of `IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul` to the
modulus-normalized torus character `TauCeti.normalizedTorusChar δ θ`. -/
theorem IsExponent.comp_permutationGL_swap_normalizedTorusChar_sub_smul
    (δ : Kˣ →* Rˣ) (θ : m → Kˣ →* Rˣ)
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ θ t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hδ_one : ∀ u : Kˣ, Valued.v (u : K) = 1 → δ u = 1)
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * (δ ϖ : R) = 1)
    (ξ_swap_dom : (Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m →* R)
    (hξ_swap : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ_swap_dom ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ =
        TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b) t)
    {w₀ : m → Kˣ} (hw₀ : Monotone fun i ↦ Valued.v (w₀ i : K)) :
    let eI := smoothAverage (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype) hI
    IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ_swap_dom
      (((ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI) ∘ₗ
        (ρ (TauCeti.diagGL w₀) ∘ₗ eI -
          (TauCeti.normalizedTorusChar δ θ w₀ : R) • LinearMap.id)) :=
  hℓ.comp_permutationGL_swap_smoothAverage_sub_smul hξ hϖ hab
    (fun t ↦ by rw [TauCeti.normalizedTorusChar_comp_swap δ θ hab t, map_div])
    hδ_one hδ_unif ξ_swap_dom hξ_swap hw₀

end DiscreteValuation

end Representation
