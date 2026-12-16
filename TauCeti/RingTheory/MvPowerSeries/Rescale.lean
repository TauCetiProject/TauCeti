/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Restricted
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Substitution
public import TauCeti.Analysis.Normed.Ring.MulUnit
import TauCeti.RingTheory.MvPowerSeries.NormCoeff
import TauCeti.Analysis.Normed.MulAction
import TauCeti.RingTheory.MvPowerSeries.Substitution
import TauCeti.Analysis.Normed.Ring.Basic

/-!
# Rescaling multivariate power series

This file records general facts about Mathlib's coefficientwise rescaling of multivariate
power series. Rescaling by scalars in the closed unit ball does not increase any coefficient
norm (`MvPowerSeries.nnNorm_coeff_rescale_le`). Over an ultrametric ring, a lower bound
on a coefficient norm of a nonempty product of such rescaled series gives a degree
decomposition and the same bound on the product of the original coefficient norms
(`TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_rescale`).
If scalars `uᵢ` scale norms by `rᵢ / sᵢ`, then
the monomial `uᵗ` turns weighted norms at `s` into weighted norms at `r`
(`TauCeti.norm_finsuppProd_pow_smul_mul_finsuppProd`).
Hence rescaling by elements `uᵢ` by which left multiplication scales every norm by `‖uᵢ‖`
(`uᵢ` need not be invertible; multiplicative units are the main instance) transports weighted
coefficient norms, and restrictedness, when the weights are changed by the corresponding scalar
norms. In particular, rescaling by the inverses of multiplicative units `uᵢ` turns the weighted
coefficient norms at the radii `‖uᵢ‖⁻¹` into plain coefficient norms. Rescaling by a family of
units and then by their inverses is the identity, and rescaling by non-zero-divisors is injective
(`MvPowerSeries.rescale_injective`). Rescaling multiplies each variable by its scalar
(`MvPowerSeries.rescale_X`). Rescaling by the indicator of the complement of a set of variables
sets these variables to zero (`MvPowerSeries.coeff_rescale_indicator_compl`), and keeps restricted
series restricted (`MvPowerSeries.IsRestricted.rescale_indicator_compl`). Substituting a
family into a rescaled power series is substituting the rescaled family: `f(a X)` at `X = v` is
`f(a v)`; in particular, `s • g = f(s X)` gives `s • g(v) = f(s v)`.

Rescaling preserves the constant term (`MvPowerSeries.constantCoeff_rescale`). If a product of
rescalings of `F` is the image of `U` under an injective coefficient map and the constant term of
`F` is the image of a unit, then the constant term of `U` is a unit
(`MvPowerSeries.isUnit_constantCoeff_of_prod_rescale_eq_map`). Differentiating a rescaled series
in variable `i` introduces the scalar at `i` (`MvPowerSeries.pderiv_rescale`). Over a commutative
semiring without zero divisors, suppose a rescaling kills `H` and has nonzero scalars on the
support of `α`. If the coefficient at `α` of `U * ∏ᵢ (∂ᵢ H)^βᵢ` is nonzero, then `α` and `β`
have disjoint supports
(`MvPowerSeries.apply_eq_zero_of_mem_support_of_coeff_mul_prod_pderiv_ne_zero`).
-/

public section

namespace MvPowerSeries

open Filter TauCeti

variable {σ R : Type*} {r s : σ → ℝ}

/-- Rescaling the variables by elements in the closed unit ball does not increase any
coefficient norm. -/
theorem nnNorm_coeff_rescale_le [SeminormedCommRing R] (f : MvPowerSeries σ R) (a : σ → R)
    (ha : ∀ i, ‖a i‖₊ ≤ 1) (α : σ →₀ ℕ) : ‖coeff α (rescale a f)‖₊ ≤ ‖coeff α f‖₊ := by
  classical
  have ha' (i : σ) : ‖a i‖ ≤ 1 := by exact_mod_cast ha i
  have hnorm : ‖coeff α (rescale a f)‖ ≤ ‖coeff α f‖ := by
    rw [coeff_rescale, Finsupp.prod, mul_comm]
    refine (Finset.norm_mul_prod_pow_le α.support a α (coeff α f)).trans ?_
    exact mul_le_of_le_one_right (norm_nonneg _)
      (Finset.prod_le_one₀ (fun _ _ ↦ by positivity)
        fun i _ ↦ pow_le_one₀ (norm_nonneg _) (ha' i))
  exact_mod_cast hnorm

open scoped NNReal in
open Finset in
/-- In an ultrametric ring, a lower bound on a coefficient norm of a nonempty finite product
of series rescaled by scalars in the closed unit ball gives a degree decomposition with the
same lower bound on the product of the original coefficient norms. -/
theorem _root_.TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_rescale
    [SeminormedCommRing R] [IsUltrametricDist R] {ι : Type*} {r : ℝ≥0}
    {ν : σ →₀ ℕ} (f : ι → MvPowerSeries σ R) {t : Finset ι} (ht : t.Nonempty)
    (a : ι → σ → R) (ha : ∀ i ∈ t, ∀ j, ‖a i j‖₊ ≤ 1)
    (h : r ≤ ‖coeff ν (∏ i ∈ t, rescale (a i) (f i))‖₊) :
    ∃ α : ι → σ →₀ ℕ, ∑ i ∈ t, α i = ν ∧ r ≤ ∏ i ∈ t, ‖coeff (α i) (f i)‖₊ := by
  obtain ⟨α, hα, hb⟩ := TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod
    (fun i ↦ rescale (a i) (f i)) ht h
  exact ⟨α, hα, hb.trans (prod_le_prod fun i hi ↦
    (f i).nnNorm_coeff_rescale_le (a i) (ha i hi) (α i))⟩

/-- Rescaling by elements `u i` by which left multiplication scales every norm by `‖u i‖` (for
instance multiplicative units, `TauCeti.IsNormMulUnit`) preserves weighted coefficient norms when
the weights are changed by the corresponding scalar norms: if `‖u i‖ * s i = r i`, then
`‖coeff n (rescale u f)‖ * sⁿ = ‖coeff n f‖ * rⁿ`. -/
theorem norm_coeff_rescale_mul_prod [CommSemiring R] [Norm R] (u : σ → R)
    (hu : ∀ i (x : R), ‖u i * x‖ = ‖u i‖ * ‖x‖) (hrs : ∀ i, ‖u i‖ * s i = r i)
    (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    ‖coeff n (rescale u f)‖ * n.prod (s · ^ ·) =
      ‖coeff n f‖ * n.prod (r · ^ ·) := by
  rw [coeff_rescale]
  exact norm_finsuppProd_pow_smul_mul_finsuppProd u
    (fun i ↦ norm_smul_mul_of_norm_mul (hu i) (hrs i)) n _

/-- Rescaling by elements `u i` by which left multiplication scales every norm by `‖u i‖`
converts restrictedness at `r` into restrictedness at `s` when `‖u i‖ * s i = r i`. -/
theorem isRestricted_rescale_iff [NormedCommRing R] (u : σ → R)
    (hu : ∀ i (x : R), ‖u i * x‖ = ‖u i‖ * ‖x‖) (hrs : ∀ i, ‖u i‖ * s i = r i)
    (f : MvPowerSeries σ R) :
    IsRestricted s (rescale u f) ↔ IsRestricted r f := by
  unfold IsRestricted
  apply tendsto_congr'
  exact .of_forall (norm_coeff_rescale_mul_prod u hu hrs f)

/-- **Weight bounds from multiplicative units.** If each `u i` is a multiplicative unit and
`‖u i‖ * r i = 1`, then rescaling by the inverse units turns the weighted coefficient norms at the
radii `r` into plain coefficient norms: the coefficient of `f(u⁻¹ X)` at `n` has norm
`‖coeff n f‖ * rⁿ`. -/
theorem norm_coeff_rescale_units_inv [CommSemiring R] [Norm R] (u : σ → Rˣ)
    (hu : ∀ i, IsNormMulUnit (u i : R))
    (hr : ∀ i, ‖(u i : R)‖ * r i = 1) (f : MvPowerSeries σ R) (n : σ →₀ ℕ) :
    ‖coeff n (rescale (fun i ↦ (((u i)⁻¹ : Rˣ) : R)) f)‖ = ‖coeff n f‖ * n.prod (r · ^ ·) := by
  have hinv (i : σ) : ‖(((u i)⁻¹ : Rˣ) : R)‖ * 1 = r i := by
    rw [mul_one, NormedRing.norm_units_inv_of_norm_mul (hu i).norm_mul,
      inv_eq_of_mul_eq_one_right (hr i)]
  simpa [Finsupp.prod] using
    norm_coeff_rescale_mul_prod _ (fun i ↦ (hu i).units_inv.norm_mul) hinv f n

/-- Rescaling the variables preserves the constant coefficient. -/
@[simp]
theorem constantCoeff_rescale [CommSemiring R] (a : σ → R) (f : MvPowerSeries σ R) :
    constantCoeff (rescale a f) = constantCoeff f := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_rescale, Finsupp.prod_zero_index, one_mul,
    coeff_zero_eq_constantCoeff_apply]

/-- Suppose a product of rescalings of `F` is the image of `U` under an injective coefficient
map. If the constant coefficient of `F` is the image of a unit, then the constant coefficient of
`U` is a unit. -/
theorem isUnit_constantCoeff_of_prod_rescale_eq_map {S I : Type*} [CommSemiring R]
    [CommSemiring S] [Fintype I] (f : R →+* S) (hf : Function.Injective f) {a : R}
    (U : MvPowerSeries σ R) (F : MvPowerSeries σ S) (δ : I → σ → S)
    (ha : IsUnit a) (hz : constantCoeff F = f a)
    (hU : ∏ i, rescale (δ i) F = U.map f) : IsUnit (constantCoeff U) := by
  have heq : a ^ Fintype.card I = constantCoeff U := by
    apply hf
    simpa only [map_prod, constantCoeff_map, constantCoeff_rescale, hz, Finset.prod_const,
      Finset.card_univ, map_pow] using congrArg constantCoeff hU
  exact heq ▸ ha.pow _

/-- Differentiating a rescaled series in the variable `i` contributes the factor `a i`. -/
@[simp]
theorem pderiv_rescale [CommSemiring R] (a : σ → R) (i : σ) (f : MvPowerSeries σ R) :
    pderiv i (rescale a f) = a i • rescale a (pderiv i f) := by
  ext t
  simp only [coeff_smul, coeff_rescale, coeff_pderiv, Finsupp.prod_add_index'
    (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _),
    Finsupp.prod_single_index (h := fun j n ↦ a j ^ n) (pow_zero _), pow_one]
  ac_rfl

/-- If rescaling kills `H` and preserves the variables in the support of `α` with nonzero
scalars, a nonzero coefficient at `α` in `U * ∏ᵢ (∂ᵢ H)^βᵢ` forces the supports of `α` and
`β` to be disjoint. -/
theorem apply_eq_zero_of_mem_support_of_coeff_mul_prod_pderiv_ne_zero
    [CommSemiring R] [NoZeroDivisors R]
    (U H : MvPowerSeries σ R) (α β : σ →₀ ℕ) (r : σ → R)
    (hr : ∀ i ∈ α.support, r i ≠ 0) (hrH : rescale r H = 0)
    (h : coeff α (U * β.prod fun i n ↦ pderiv i H ^ n) ≠ 0) :
    ∀ i ∈ β.support, α i = 0 := by
  classical
  intro i hi
  by_contra ha
  have hri := hr i (Finsupp.mem_support_iff.mpr ha)
  have := nontrivial_of_ne _ _ hri
  have hd : rescale r (pderiv i H) = 0 := by
    have h' := (pderiv_rescale r i H).symm
    rw [hrH, map_zero] at h'
    ext t
    have hc := congrArg (coeff t) h'
    rw [coeff_smul, map_zero, mul_eq_zero] at hc
    simpa using hc.resolve_left hri
  have hp : rescale r (β.prod fun k n ↦ pderiv k H ^ n) = 0 := by
    rw [map_finsuppProd]
    apply Finset.prod_eq_zero hi
    simp only [map_pow, hd, zero_pow (Finsupp.mem_support_iff.mp hi)]
  have hvan : rescale r (U * β.prod fun k n ↦ pderiv k H ^ n) = 0 := by
    rw [map_mul, hp, mul_zero]
  have hz := congrArg (coeff α) hvan
  rw [coeff_rescale, map_zero] at hz
  exact (mul_ne_zero (Finset.prod_ne_zero_iff.mpr (fun k hk ↦ pow_ne_zero _ (hr k hk))) h) hz

/-- Rescaling the variables fixes constant power series. -/
@[simp]
theorem rescale_C {A : Type*} [CommSemiring A] (a : σ → A) (b : A) :
    rescale a (C b) = C b := by
  classical
  ext d
  by_cases hd : d = 0 <;> simp [coeff_rescale, coeff_C, hd]

/-- Rescaling multiplies each variable by its scalar: `rescale a (X i) = a i * X i`. -/
@[simp]
theorem rescale_X {A : Type*} [CommSemiring A] (a : σ → A) (i : σ) :
    rescale a (X i) = C (a i) * X i := by
  classical
  ext n
  rw [coeff_rescale, coeff_X, coeff_C_mul, coeff_X]
  split_ifs with h
  · simp [h]
  · simp

/-- The algebra-map form of `MvPowerSeries.rescale_X`. -/
@[simp]
theorem rescaleAlgHom_X {A : Type*} [CommRing A] (a : σ → A) (i : σ) :
    rescaleAlgHom a (X i) = C (a i) * X i := by
  rw [rescaleAlgHom_apply, rescale_X]

/-- **Rescaling by non-zero-divisors is injective**: rescaling multiplies the coefficient of `Xᵐ`
by the non-zero-divisor `aᵐ`. The scalars need not be units. -/
theorem rescale_injective {A : Type*} [CommRing A] {a : σ → A}
    (ha : ∀ i, a i ∈ nonZeroDivisors A) : Function.Injective (rescale a) := by
  refine (injective_iff_map_eq_zero _).2 fun f hf ↦ ext fun m ↦ ?_
  have hm := congrArg (coeff m) hf
  rw [coeff_rescale, map_zero] at hm
  exact (mul_left_mem_nonZeroDivisors_eq_zero_iff (prod_mem fun i _ ↦ pow_mem (ha i) _)).1 hm

/-- Rescaling by a family of units and then by their inverses is the identity. -/
theorem rescale_inv_rescale {A : Type*} [CommSemiring A] (u : σ → Aˣ) (f : MvPowerSeries σ A) :
    rescale (fun i ↦ (((u i)⁻¹ : Aˣ) : A)) (rescale (fun i ↦ (u i : A)) f) = f := by
  have h : ((fun i ↦ (u i : A)) * fun i ↦ (((u i)⁻¹ : Aˣ) : A)) = 1 := by
    funext i
    simp
  rw [rescale_rescale, h, rescale_one, RingHom.id_apply]

open Classical in
/-- Rescaling by the indicator of the complement of `s` sets the variables of `s` to zero. -/
theorem coeff_rescale_indicator_compl {A : Type*} [CommSemiring A] (s : Set σ)
    (f : MvPowerSeries σ A) (t : σ →₀ ℕ) :
    coeff t (rescale (sᶜ.indicator 1) f) = if ∀ j ∈ s, t j = 0 then coeff t f else 0 := by
  rw [coeff_rescale, Finsupp.prod,
    Finset.prod_congr rfl fun j hj ↦ (?_ : _ = if j ∈ sᶜ then (1 : A) else 0),
    Finset.prod_boole]
  · have : (∀ j ∈ t.support, j ∈ sᶜ) ↔ ∀ j ∈ s, t j = 0 := by
      simp only [Finsupp.mem_support_iff, Set.mem_compl_iff]
      exact ⟨fun h j hj ↦ by_contra fun h' ↦ h j h' hj, fun h j hj hjs ↦ hj (h j hjs)⟩
    by_cases h : ∀ j ∈ s, t j = 0
    · simp only [this, eq_true h, ↓reduceIte, one_mul]
    · simp only [this, eq_false h, ↓reduceIte, zero_mul]
  · rw [Set.indicator_apply]
    split_ifs
    · exact one_pow _
    · exact zero_pow (Finsupp.mem_support_iff.mp hj)

/-- Setting the variables of `s` to zero, by rescaling with the indicator of the complement of
`s`, keeps a restricted series restricted. -/
theorem IsRestricted.rescale_indicator_compl [NormedCommRing R] {c : σ → ℝ} (s : Set σ)
    {f : MvPowerSeries σ R} (hf : IsRestricted c f) :
    IsRestricted c (rescale (sᶜ.indicator 1) f) := by
  classical
  refine squeeze_zero_norm (fun t ↦ ?_) (tendsto_zero_iff_norm_tendsto_zero.mp hf)
  rw [coeff_rescale_indicator_compl]
  split_ifs
  · exact le_rfl
  · rw [norm_zero, zero_mul, norm_zero]
    exact norm_nonneg _

/-- Substituting a family `v` into the rescaling `f(a X)` of `f` substitutes the rescaled family:
`f(a X)` at `X = v` is `f(a v)`. -/
theorem subst_rescale {τ A : Type*} [CommRing A] (a : σ → A) (f : MvPowerSeries σ A)
    {v : σ → MvPowerSeries τ A} (hv : HasSubst v) : (rescale a f).subst v = f.subst (a • v) := by
  rw [rescale_eq_subst, subst_comp_subst_apply (HasSubst.smul_X a) hv]
  congr 1
  funext i
  simp only [Pi.smul_apply', subst_smul hv, subst_X hv]

/-- If `s • g = f(s X)`, then `s • g(v) = f(s v)` at every substitutable family `v`. -/
theorem smul_subst_of_smul_eq_rescale {τ A : Type*} [CommRing A] {f g : MvPowerSeries σ A}
    {s : A} (h : s • g = rescale (fun _ ↦ s) f) {v : σ → MvPowerSeries τ A} (hv : HasSubst v) :
    s • g.subst v = f.subst (s • v) := by
  rw [← subst_smul hv, h, subst_rescale _ _ hv]
  -- The pointwise action of the constant family `fun _ ↦ s` is the action of `s`.
  rfl

/-- Rescaling `f(g)` in the variables of `g`, for a univariate `f`, gives `f` evaluated at the
rescaling of `g`. -/
theorem rescale_powerSeriesSubst {σ R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (f : PowerSeries R) (a : σ → S) {g : MvPowerSeries σ S} (hg : PowerSeries.HasSubst g) :
    rescale a (f.subst g) = f.subst (rescale a g) := by
  simp only [rescale_eq_subst, subst_powerSeriesSubst (HasSubst.smul_X a) hg]

end MvPowerSeries
