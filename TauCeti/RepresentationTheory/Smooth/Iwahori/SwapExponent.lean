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

import TauCeti.Algebra.Order.GroupWithZero.WithZeroInt
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Parahoric.Conj
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Valuation
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.IwasawaBruhat
import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator
import TauCeti.RepresentationTheory.Smooth.Iwahori.Exponent.Action
import TauCeti.RepresentationTheory.Smooth.Iwahori.QuadraticRelation
import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
import TauCeti.RingTheory.Valuation.Basic
import TauCeti.RingTheory.Valuation.ValuationSubring

/-!
# Adjacent-swap exponents on the kernel of a pro-`p` Iwahori exponent

Let `K` be a valued field with valuation subring `𝒪 := (Valued.v (R := K)).valuationSubring`, let
`m` be a finite linearly ordered index type, let `I₁ ⊆ GL_m(K)` be the image of the pro-`p` Iwahori
subgroup `TauCeti.iwahoriOne m 𝒪` (assumed compact with invertible pro-order over a commutative
ring `R`), and let `ρ` be a smooth `R`-linear representation of `GL_m(K)` on `V`.

Given adjacent indices `a ⋖ b`, the simple reflection `s = TauCeti.permutationGL (Equiv.swap a b)`,
and an exponent `ℓ : V →ₗ[R] W` for `I₁` and the dominant diagonal submonoid `T⁺` whose character
agrees on `T⁺` with `ξ' : (m → Kˣ) →* Rˣ`, this file establishes:

* `Representation.IsExponent.map_apply_permutationGL_swap_diagGL`: moving a dominant diagonal
  matrix `diagGL t` past `permutationGL (Equiv.swap a b)` pulls out `ξ' (t ∘ swap a b)` on
  `V^{I₁}` whenever any element of valuation `< 1` absorbs the valuation drop from `t b` to `t a`.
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
  `ℓ ∘ ρ s ∘ e_{I₁}` with `ρ (diagGL w₀) ∘ e_{I₁} - ξ' w₀ • id` yields a functional satisfying
  `Representation.IsExponent` for `ξ_swap` (in particular for
  `TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b)`).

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

section TransvectionInvariants

/-- If `z` is fixed by a subgroup `H ≤ GL m A` and `diagGL t` conjugates `transvectionUnit h c`
into `H`, then `transvectionUnit h c` fixes `ρ (diagGL t) z`. -/
theorem apply_transvectionUnit_diagGL_of_mem_invariants {R A V m : Type*} [CommRing R] [Ring A]
    [AddCommGroup V] [Module R V] [Fintype m] [DecidableEq m] {ρ : Representation R (GL m A) V}
    {H : Subgroup (GL m A)} {i j : m} (h : i ≠ j) {c : A} {t : m → Aˣ} {z : V}
    (hz : z ∈ invariants (ρ.comp H.subtype))
    (hmem : TauCeti.transvectionUnit h ((((t i)⁻¹ : Aˣ) : A) * c * (t j : A)) ∈ H) :
    ρ (TauCeti.transvectionUnit h c) (ρ (TauCeti.diagGL t) z) = ρ (TauCeti.diagGL t) z := by
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.transvectionUnit_mul_diagGL, map_mul,
    mul_apply_eq_comp]
  exact congrArg (ρ (TauCeti.diagGL t)) (hz ⟨_, hmem⟩)

end TransvectionInvariants

private theorem monotone_valued_iff_valuationSubring {K Γ₀ m : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [Preorder m] (t : m → Kˣ) :
    (Monotone fun i ↦ Valued.v (t i : K)) ↔
      Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K) :=
  (Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))).monotone_iff
    (fun i ↦ (t i : K))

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

/-- For adjacent indices `a ⋖ b`, a dominant `t : m → Kˣ` whose valuation drop from `t b` to `t a`
is absorbed by any element of valuation `< 1`, and `z ∈ V^{I₁}`, moving `diagGL t` past
`permutationGL (Equiv.swap a b)` pulls out `ξ' (t ∘ Equiv.swap a b)`. -/
theorem IsExponent.map_apply_permutationGL_swap_diagGL
    {ξ' : (m → Kˣ) →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {a b : m} (hab : a ⋖ b) {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K))
    (hdrop : ∀ x : K, Valued.v x < 1 → Valued.v x * Valued.v (t b : K) ≤ Valued.v (t a : K))
    {z : V} (hz : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ (TauCeti.diagGL t) z)) =
      ξ' (t ∘ Equiv.swap a b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let σ : Equiv.Perm m := Equiv.swap a b
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  rw [← mul_apply_eq_comp, ← map_mul, TauCeti.permutationGL_mul_diagGL, Equiv.swap_inv]
  refine hℓ.map_apply_diagGL_mul_permutationGL (ξ' := ξ')
    (fun s hs ↦ hξ s hs) (τ := OrderDual.toDual) (fun g hg hdiag ↦ by
      obtain ⟨h1, h2, _⟩ := (TauCeti.mem_map_parahoricSubgroup_iff 𝒪).mp hg
      exact hz ⟨g, (TauCeti.mem_map_iwahoriOne_iff 𝒪).mpr
        ⟨h1, fun r s hrs ↦ h2 r s (OrderDual.toDual_lt_toDual.mpr hrs), hdiag⟩⟩)
    σ (t ∘ σ) fun i j hji ↦ ?_
  simp only [Function.comp_apply, σ, Equiv.swap_apply_self]
  by_cases h : j ≤ i
  · exact Or.inl (heq.le_iff_le.mp (ht h))
  · obtain ⟨rfl, rfl⟩ : i = a ∧ j = b := by
      have := lt_of_not_ge h
      have : ∀ x, a < x → b ≤ x := fun x hx ↦ hab.ge_of_gt hx
      have : ∀ x, x < b → x ≤ a := fun x hx ↦ hab.le_of_lt hx
      grind [hab.lt]
    refine Or.inr ⟨OrderDual.toDual_le_toDual.mpr hab.le, fun x hx ↦ ?_⟩
    rw [← map_mul]
    exact heq.le_iff_le.mp (by rw [map_mul]; exact hdrop x (heq.lt_one_iff_lt_one.mpr hx))

/-- For adjacent indices `a ⋖ b`, a dominant `t : m → Kˣ` with `Valued.v (t a) = Valued.v (t b)`,
and `z ∈ V^{I₁}`, the pro-`p` Iwahori average in `U_t` drops out under `ℓ ∘ ρ (swap a b)`,
giving `ℓ (ρ s (U_t z)) = ξ' (t ∘ swap a b) • ℓ (ρ s z)`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_of_valuation_eq
    {ξ' : (m → Kˣ) →* R}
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
      ξ' (t ∘ Equiv.swap a b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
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
        calc Valued.v ((((t a)⁻¹ : Kˣ) : K) * (r : K) * (t b : K))
            = (Valued.v (t b : K))⁻¹ * Valued.v (r : K) * Valued.v (t b : K) := by simp [hval_eq]
          _ = Valued.v (r : K) := by rw [mul_right_comm, inv_mul_cancel₀ (by simp), one_mul]
          _ ≤ 1 := r.prop), hab.lt⟩)
    have hfix : ρ (TauCeti.transvectionUnit hab.ne (r : K)) (ρ (TauCeti.diagGL t) z) =
        ρ (TauCeti.diagGL t) z :=
      apply_transvectionUnit_diagGL_of_mem_invariants hab.ne hz hmem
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
  rw [hdrop]
  exact hℓ.map_apply_permutationGL_swap_diagGL hξ hab ht
    (fun x hx ↦ by rw [hval_eq]; exact mul_le_of_le_one_left' hx.le) hz

end EqualValuation

section DiscreteValuation

/-- For a uniformizer `ϖ : Kˣ` (`Valued.v (ϖ : K) = exp (-1)`), the step cocharacter
`fun i ↦ if i < b then ϖ else 1` has monotone valuation. -/
theorem monotone_valuation_step {K m : Type*} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))] [LinearOrder m] {ϖ : Kˣ}
    (hϖ : Valued.v (ϖ : K) = exp (-1)) (b : m) :
    Monotone fun i : m ↦ Valued.v (((if i < b then ϖ else 1 : Kˣ)) : K) :=
  (Valued.v (R := K)).monotone_ite_lt_one_units (TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le).le b

/-- For two units `x y : Kˣ` with `v x ≤ v y` in a `ℤᵐ⁰`-valued field, vanishing of the log-gap
`(v (y / x)).log.toNat` forces `v x = v y`. -/
theorem valuation_eq_of_le_of_log_div_toNat_eq_zero {K : Type*} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))] {x y : Kˣ}
    (hle : Valued.v (x : K) ≤ Valued.v (y : K))
    (hgap : (Valued.v ((y / x : Kˣ) : K)).log.toNat = 0) :
    Valued.v (x : K) = Valued.v (y : K) := by
  have hle' : (Valued.v (x : K)).log ≤ (Valued.v (y : K)).log :=
    (log_le_log (by simp) (by simp)).mpr hle
  have hge : (Valued.v (y : K)).log - (Valued.v (x : K)).log ≤ 0 := by
    simpa [log_div] using Int.toNat_eq_zero.mp hgap
  rw [← exp_log (by simp : Valued.v (x : K) ≠ 0), ← exp_log (by simp : Valued.v (y : K) ≠ 0)]
  exact congrArg exp (le_antisymm hle' (sub_nonpos.mp hge))

/-- If `t : m → Kˣ` has monotone `ℤᵐ⁰`-valuation with positive log-gap across `a ⋖ b`, then
dividing `t` by the step cocharacter `w i := if i < b then ϖ else 1` (`v ϖ = exp (-1)`) preserves
monotonicity of valuations. -/
theorem monotone_valuation_div_step_of_log_div_toNat_eq_succ {K m : Type*} [Field K]
    [Valued K (WithZero (Multiplicative ℤ))] [LinearOrder m] {ϖ : Kˣ}
    (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b) {t : m → Kˣ}
    (ht : Monotone fun i ↦ Valued.v (t i : K)) {n : ℕ}
    (hgap : (Valued.v ((t b / t a : Kˣ) : K)).log.toNat = n + 1) :
    Monotone fun i ↦ Valued.v ((t / fun j ↦ if j < b then ϖ else 1) i : K) := by
  intro i j hij
  simp only [Pi.div_apply, Units.val_div_eq_div_val, map_div₀]
  by_cases hi : i < b <;> by_cases hj : j < b <;>
    simp only [hi, hj, ↓reduceIte, Units.val_one, map_one, div_one, hϖ, exp_neg, div_inv_eq_mul]
  · exact mul_le_mul_of_nonneg_right (ht hij) zero_le
  · have hlog_pos : 1 ≤ (Valued.v (t b : K)).log - (Valued.v (t a : K)).log := by
      have h1 : (Valued.v ((t b / t a : Kˣ) : K)).log =
          (Valued.v (t b : K)).log - (Valued.v (t a : K)).log := by simp [log_div]
      omega
    have hstep : Valued.v (t a : K) * exp 1 ≤ Valued.v (t b : K) := by
      rw [← exp_log (by simp : Valued.v (t a : K) ≠ 0),
        ← exp_log (by simp : Valued.v (t b : K) ≠ 0), ← exp_add]
      exact exp_le_exp.mpr (by omega)
    exact (mul_le_mul_of_nonneg_right (ht (hab.le_of_lt hi)) zero_le).trans
      (hstep.trans (ht (le_of_not_gt hj)))
  · exact absurd (hij.trans_lt hj) hi
  · exact ht hij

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
    {ξ' : (m → Kˣ) →* R}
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
      ξ' (w ∘ Equiv.swap a b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) +
        (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) - 1) • c := by
  intro w
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hϖ_lt : Valued.v (ϖ : K) < 1 := TauCeti.lt_one_iff_le_exp_neg_one.mpr hϖ.le
  have hfix (r : 𝒪) :
      ρ (TauCeti.transvectionUnit hab.ne' (r : K)) (ρ (TauCeti.diagGL w) z) =
        ρ (TauCeti.diagGL w) z :=
    apply_transvectionUnit_diagGL_of_mem_invariants hab.ne' hz <|
      TauCeti.transvectionUnit_mem_map_iwahoriOne hab.ne' (.inl (heq.lt_one_iff_lt_one.mp (by
        simp only [w, map_mul, lt_irrefl, hab.lt, ↓reduceIte, inv_one, Units.val_one, one_mul]
        exact (mul_le_of_le_one_left' r.prop).trans_lt hϖ_lt)))
  have hquad := card_residueField_nsmul_apply_permutationGL_swap_smoothAverage ρ hI hab ℓ c
    (fun g hg v ↦ hℓ.map_apply_of_mem hg v) hfix hc
  have hmon : ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ (TauCeti.diagGL w) z)) =
      ξ' (w ∘ Equiv.swap a b) • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
    refine hℓ.map_apply_permutationGL_swap_diagGL hξ hab
      (monotone_valuation_step hϖ b) (fun x hx ↦ ?_) hz
    simp only [lt_irrefl, ↓reduceIte, hab.lt, Units.val_one, map_one, mul_one, hϖ]
    exact TauCeti.lt_one_iff_le_exp_neg_one.mp hx
  rw [uOperator_apply, hquad, hmon]

/-- Single step-cocharacter eigenvalue on `V^{I₁} ∩ ker ℓ`: for `w i := if i < b then ϖ else 1`,
`ℓ (ρ s (U_w z)) = ξ_swap w • ℓ (ρ s z)`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
    (hξ : ∀ (t : m → Kˣ)
      (ht : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (t i : K)),
      ξ ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ = ξ' t)
    (hℓ : IsExponent ρ ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))) hI
      ((Valued.v (R := K)).valuationSubring.valuation.dominantDiagSubmonoid m) ξ ℓ)
    {ϖ : Kˣ} (hϖ : Valued.v (ϖ : K) = exp (-1)) {a b : m} (hab : a ⋖ b)
    (hswap : ∀ t : m → Kˣ, ξ_swap t = ξ' (t ∘ Equiv.swap a b) * δ (t a / t b))
    (hδ_unif : (Nat.card (IsLocalRing.ResidueField
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
    {z : V} (hz_inv : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (hz : ℓ z = 0) :
    let w : m → Kˣ := fun i ↦ if i < b then ϖ else 1
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (TauCeti.diagGL w) z)) =
      ξ_swap w • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  intro w
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  have heq := Valuation.isEquiv_valuation_valuationSubring (Valued.v (R := K))
  have hw_dom : Monotone fun i ↦ Valued.v (w i : K) := monotone_valuation_step hϖ b
  have hl_Uw : ℓ (ρ (TauCeti.diagGL w) z) = 0 := by
    have hw_mem : TauCeti.diagGL w ∈ 𝒪.valuation.dominantDiagSubmonoid m :=
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr
        ((monotone_valued_iff_valuationSubring w).mp hw_dom)
    have h := hℓ.apply ⟨TauCeti.diagGL w, hw_mem⟩ z
    rwa [smoothAverage_apply_of_mem_invariants _ hI hz_inv, hz, smul_zero] at h
  have hquad := hℓ.card_residueField_nsmul_apply_permutationGL_swap_uOperator_step
    hξ hϖ hab hz_inv 0 fun u hu ↦ by
      let d0 : m → Kˣ := Pi.mulSingle a (-u⁻¹) * Pi.mulSingle b u
      let d : m → 𝒪ˣ := fun i ↦ 𝒪.unitGroupMulEquiv
        ⟨d0 i, 𝒪.valuation_mulSingle_neg_inv_mul_mulSingle_eq_one a b
          (heq.eq_one_iff_eq_one.mp hu) i⟩
      have hd_eq : GeneralLinearGroup.map (algebraMap 𝒪 K) (TauCeti.diagGL d) =
          TauCeti.diagGL d0 := by
        rw [TauCeti.map_diagGL]
        exact congrArg TauCeti.diagGL (funext fun i ↦ Units.ext (by simp [d]))
      have hmem : TauCeti.diagGL d0 ∈
          (TauCeti.iwahori m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K)) :=
        ⟨TauCeti.diagGL d, TauCeti.diagGL_mem_upperTriangularCongruenceSubgroup d, hd_eq⟩
      rw [hℓ.map_apply_of_mem_map_iwahori hmem (d := d) (fun i ↦ by simp [d]), hl_Uw, smul_zero]
  have hcancel : ∀ x : W, δ ϖ • (Nat.card (IsLocalRing.ResidueField 𝒪) • x) = x := fun x ↦ by
    rw [← Nat.cast_smul_eq_nsmul R, smul_smul, mul_comm, hδ_unif, one_smul]
  have hmul := congrArg (δ ϖ • ·) (by simpa only [smul_zero, add_zero] using hquad)
  rw [hcancel] at hmul
  have hsw : ξ_swap w = ξ' (w ∘ Equiv.swap a b) * δ ϖ := by
    simpa only [w, hab.lt, lt_irrefl, ↓reduceIte, div_one] using hswap w
  rw [hsw, mul_comm, mul_smul]
  exact hmul

/-- On `V^{I₁} ∩ ker ℓ`, `ℓ ∘ ρ (permutationGL (Equiv.swap a b))` is an eigenfunctional of `U_t`
for every dominant `t : m → Kˣ`, with eigenvalue `ξ_swap t = ξ' (t ∘ swap a b) * δ (t a / t b)`. -/
theorem IsExponent.map_apply_permutationGL_swap_uOperator_of_map_eq_zero
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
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
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
    {t : m → Kˣ} (ht : Monotone fun i ↦ Valued.v (t i : K)) {z : V}
    (hz_inv : z ∈ invariants (ρ.comp ((TauCeti.iwahoriOne m
      (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype)) (hz : ℓ z = 0) :
    ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) (ρ.uOperator _ hI (TauCeti.diagGL t) z)) =
      ξ_swap t • ℓ (ρ (TauCeti.permutationGL (Equiv.swap a b)) z) := by
  let w : m → Kˣ := fun i ↦ if i < b then ϖ else 1
  have hhw : Monotone fun i ↦ (Valued.v (R := K)).valuationSubring.valuation (w i : K) :=
    (monotone_valued_iff_valuationSubring w).mp (monotone_valuation_step hϖ b)
  induction hgap : (Valued.v ((t b / t a : Kˣ) : K)).log.toNat generalizing t z with
  | zero =>
    have hval_eq := valuation_eq_of_le_of_log_div_toNat_eq_zero (ht hab.le) hgap
    simpa only [hswap t, hδ_one (t a / t b) (by simp [hval_eq]), mul_one] using
      hℓ.map_apply_permutationGL_swap_uOperator_of_valuation_eq hξ hab ht hval_eq hz_inv
  | succ n ih =>
    have htw_dom := monotone_valuation_div_step_of_log_div_toNat_eq_succ hϖ hab ht hgap
    have hgap' : (Valued.v (((t / w) b / (t / w) a : Kˣ) : K)).log.toNat = n := by
      have hr : ((t / w) b / (t / w) a : Kˣ) = (t b / t a) * ϖ := by
        simp [w, hab.lt, div_eq_mul_inv, mul_left_comm, mul_comm]
      rw [hr, Units.val_mul, map_mul, hϖ, log_mul (by simp) (by simp), log_exp]; omega
    have hl_Uw : ℓ (ρ.uOperator _ hI (TauCeti.diagGL w) z) = 0 := by
      rw [hℓ.map_uOperator_apply ⟨TauCeti.diagGL w,
        (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hhw⟩ hz_inv, hz, smul_zero]
    rw [← div_mul_cancel t w, ← uOperator_diagGL_uOperator_diagGL_apply ρ hI
      ((monotone_valued_iff_valuationSubring (t / w)).mp htw_dom) hhw hz_inv,
      ih htw_dom (uOperator_apply_mem_invariants ρ _ hI _ _) hl_Uw hgap',
      hℓ.map_apply_permutationGL_swap_uOperator_step_of_map_eq_zero hξ hϖ hab hswap hδ_unif
        hz_inv hz, smul_smul, ← map_mul, div_mul_cancel]

/-- Composing `ℓ ∘ ρ (permutationGL (Equiv.swap a b)) ∘ e_{I₁}` with the operator
`ρ (diagGL w₀) ∘ e_{I₁} - ξ' w₀ • id` (for any dominant `w₀ : m → Kˣ`), which `e_{I₁}` sends into
`ker ℓ`, produces a functional satisfying `Representation.IsExponent` for the swapped character
`ξ_swap` (the resulting functional may be zero; nonvanishing is proved separately). -/
theorem IsExponent.comp_permutationGL_swap_smoothAverage_sub_smul
    {ξ' ξ_swap : (m → Kˣ) →* R} {δ : Kˣ →* R}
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
      (Valued.v (R := K)).valuationSubring) : R) * δ ϖ = 1)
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
        (ρ (TauCeti.diagGL w₀) ∘ₗ eI - ξ' w₀ • LinearMap.id)) := by
  intro eI
  let 𝒪 := (Valued.v (R := K)).valuationSubring
  let I₁ := (TauCeti.iwahoriOne m 𝒪).map (GeneralLinearGroup.map (algebraMap 𝒪 K))
  have hw₀' : Monotone fun i ↦ 𝒪.valuation (w₀ i : K) :=
    (monotone_valued_iff_valuationSubring w₀).mp hw₀
  let w₀' : 𝒪.valuation.dominantDiagSubmonoid m :=
    ⟨TauCeti.diagGL w₀, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr hw₀'⟩
  rw [← hξ w₀ hw₀']
  refine hℓ.comp_sub_smul (S := (ℓ ∘ₗ ρ (TauCeti.permutationGL (Equiv.swap a b))) ∘ₗ eI)
    (fun d z hz ↦ ?_) w₀' (fun d v hv ↦ ?_)
  · obtain ⟨t, ht, hd⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp d.prop
    have hd_eq :
        d = ⟨TauCeti.diagGL t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).mpr ht⟩ :=
      Subtype.ext hd.symm
    have hker : ℓ (eI z) = 0 := by rw [hℓ.map_smoothAverage, hz]
    simpa only [hd_eq, hξ_swap t ht, LinearMap.comp_apply, uOperator_apply, eI, I₁, 𝒪] using
      hℓ.map_apply_permutationGL_swap_uOperator_of_map_eq_zero hξ hϖ hab hswap hδ_one hδ_unif
        ((monotone_valued_iff_valuationSubring t).mpr ht)
        (smoothAverage_apply_mem_invariants (ρ.comp I₁.subtype) hI z) hker
  · obtain ⟨t, ht, hd⟩ := (Valuation.mem_dominantDiagSubmonoid_iff _).mp d.prop
    rw [← hd, uOperator_diagGL_uOperator_diagGL_apply ρ hI hw₀' ht hv, mul_comm w₀ t,
      ← uOperator_diagGL_uOperator_diagGL_apply ρ hI ht hw₀' hv]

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
  hℓ.comp_permutationGL_swap_smoothAverage_sub_smul
    (ξ' := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ θ))
    (ξ_swap := (Units.coeHom R).comp (TauCeti.normalizedTorusChar δ (θ ∘ Equiv.swap a b)))
    (δ := (Units.coeHom R).comp δ)
    hξ hϖ hab
    (fun t ↦ by
      simp only [MonoidHom.comp_apply, Units.coeHom_apply,
        TauCeti.normalizedTorusChar_comp_swap δ θ hab t, Units.val_mul, map_div])
    (fun u hu ↦ by simp [hδ_one u hu])
    hδ_unif ξ_swap_dom hξ_swap hw₀

end DiscreteValuation

end Representation
