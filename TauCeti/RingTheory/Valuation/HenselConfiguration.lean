/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.HasseDeriv
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Valuation.Integers
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.RingTheory.Valuation.ValuationSubring
import Mathlib.Tactic.FieldSimp
import TauCeti.RingTheory.Jacobson.Polynomial
import TauCeti.RingTheory.Valuation.Integers
import TauCeti.RingTheory.Valuation.Polynomial.Basic

/-!
# Hensel configurations

Let `v` be a valuation on a field `K`, written multiplicatively, let `f` be a polynomial over `K`
and let `a : K`. Write `f (a + X) = f a + f' a * X + ∑ i ≥ 2, fᵢ a * X ^ i`, where `fᵢ` is the
`i`-th Hasse derivative of `f`. The pair `f, a` is in *Hensel configuration*
(`Valuation.IsHenselConfiguration`) when `f' a ≠ 0` and either `f a = 0`, or every term
`fᵢ a * X ^ i` with `i ≥ 2` has valuation below `v (f a)` as soon as `v X ≤ v (f a / f' a)`.

If the ring of integers of `v` is henselian, then `f` has exactly one root `b` with
`v (b - a) ≤ v (f a / f' a)`. The coefficients of `f` and the point `a` need not be integral, so
this is more general than Newton's lemma `ValuationSubring.exists_isRoot_of_valuation_eval_lt_sq`,
whose inequality `v (f a) < v (f' a) ^ 2` gives a Hensel configuration when `f` and `a` are
integral.

## Main results

* `Valuation.isHenselConfiguration_of_valuation_eval_lt_sq`: if `f` and `a` are integral and
  `v (f a) < v (f' a) ^ 2`, then `f, a` is in Hensel configuration.
* `Valuation.IsHenselConfiguration.existsUnique_isRoot`: over a henselian ring of integers, a
  polynomial in Hensel configuration at `a` has a unique root `b` with
  `v (b - a) ≤ v (f a / f' a)`.
* `Valuation.IsHenselConfiguration.eq_of_isRoot`: over any valued field, `f` has at most one root
  `b` with `v (b - a) ≤ v (f a / f' a)`.
* `Valuation.IsHenselConfiguration.valuation_sub_eq`: every such root satisfies
  `v (b - a) = v (f a / f' a)`, over any valued field.

## References

* L. van den Dries, *Lectures on the model theory of valued fields*, in *Model Theory in Algebra,
  Analysis and Arithmetic*, Lecture Notes in Math. 2111, Springer, 2014, Definition 4.19 (p. 108)
  and Lemma 4.20 (p. 109).
-/

public section

open IsLocalRing Polynomial

namespace Valuation

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀]

/-- A polynomial `f` and a point `a` of a valued field are in *Hensel configuration* when
`f' a ≠ 0` and either `f a = 0`, or `v (fᵢ a) * v (f a / f' a) ^ i < v (f a)` for all `i ≥ 2`,
where `fᵢ` is the `i`-th Hasse derivative of `f`. -/
def IsHenselConfiguration (v : Valuation K Γ₀) (f : K[X]) (a : K) : Prop :=
  f.derivative.eval a ≠ 0 ∧ (f.eval a = 0 ∨ ∀ i, 2 ≤ i →
    v ((hasseDeriv i f).eval a) * v (f.eval a / f.derivative.eval a) ^ i < v (f.eval a))

variable {v : Valuation K Γ₀} {f : K[X]} {a b c : K}

/-- Unfolding lemma for `Valuation.IsHenselConfiguration`. -/
theorem isHenselConfiguration_def :
    v.IsHenselConfiguration f a ↔ f.derivative.eval a ≠ 0 ∧ (f.eval a = 0 ∨ ∀ i, 2 ≤ i →
      v ((hasseDeriv i f).eval a) * v (f.eval a / f.derivative.eval a) ^ i < v (f.eval a)) :=
  .rfl

/-- At a root of `f`, a Hensel configuration is just a simple root. -/
theorem isHenselConfiguration_iff_of_isRoot (hf : f.IsRoot a) :
    v.IsHenselConfiguration f a ↔ f.derivative.eval a ≠ 0 := by
  simp [isHenselConfiguration_def, hf.eq_zero]

/-- At a point where `f` does not vanish, a Hensel configuration is given by `f' a ≠ 0` and the
inequalities `v (fᵢ a) * v (f a / f' a) ^ i < v (f a)` for `i ≥ 2`. -/
theorem isHenselConfiguration_iff_of_eval_ne_zero (hf : f.eval a ≠ 0) :
    v.IsHenselConfiguration f a ↔ f.derivative.eval a ≠ 0 ∧ ∀ i, 2 ≤ i →
      v ((hasseDeriv i f).eval a) * v (f.eval a / f.derivative.eval a) ^ i < v (f.eval a) := by
  simp only [isHenselConfiguration_def, hf, false_or]

/-- Equivalent valuations have the same Hensel configurations. -/
theorem IsEquiv.isHenselConfiguration_iff {Γ'₀ : Type*} [LinearOrderedCommGroupWithZero Γ'₀]
    {v' : Valuation K Γ'₀} (h : v.IsEquiv v') :
    v.IsHenselConfiguration f a ↔ v'.IsHenselConfiguration f a := by
  simp only [isHenselConfiguration_def, ← map_pow, ← map_mul, h.lt_iff_lt]

/-- Pulling a valuation back along a field homomorphism: a polynomial is in Hensel configuration
for the pulled-back valuation exactly when its image is in Hensel configuration. In particular
Hensel configurations are preserved by extensions of valued fields. -/
@[simp]
theorem isHenselConfiguration_comap_iff {F : Type*} [Field F] (σ : F →+* K) {g : F[X]} {c : F} :
    (v.comap σ).IsHenselConfiguration g c ↔ v.IsHenselConfiguration (g.map σ) (σ c) := by
  simp [isHenselConfiguration_def, hasseDeriv_map, derivative_map, eval_map_apply]

/-- **The classical Hensel inequality is a Hensel configuration.** If the coefficients of `f` and
the point `a` are integral and `v (f a) < v (f' a) ^ 2`, then `f, a` is in Hensel configuration. -/
theorem isHenselConfiguration_of_valuation_eval_lt_sq (hf : ∀ i, v (f.coeff i) ≤ 1) (ha : v a ≤ 1)
    (h : v (f.eval a) < v (f.derivative.eval a) ^ 2) : v.IsHenselConfiguration f a := by
  obtain ⟨g, rfl⟩ : ∃ g : v.integer[X], g.map (algebraMap v.integer K) = f :=
    (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun i ↦ ⟨⟨_, hf i⟩, rfl⟩
  have hint (p : v.integer[X]) : v ((p.map (algebraMap v.integer K)).eval a) ≤ 1 := by
    simpa using aeval_le_one v (fun r : v.integer ↦ r.property) ha p
  set F := (g.map (algebraMap v.integer K)).eval a
  set D := (g.map (algebraMap v.integer K)).derivative.eval a with hD
  have hD0 : D ≠ 0 := by
    intro h0
    simp [h0] at h
  refine ⟨hD0, or_iff_not_imp_left.2 fun hF i hi ↦ ?_⟩
  have hvD : 0 < v D := v.pos_iff.2 hD0
  have hvF : 0 < v F := v.pos_iff.2 hF
  have hD1 : v D ≤ 1 := by simpa [hD, derivative_map] using hint (derivative g)
  have hγ : v (F / D) ≤ 1 := by
    rw [map_div₀, div_le_one₀ hvD]
    exact h.le.trans (pow_le_of_le_one zero_le hD1 two_ne_zero)
  calc v ((hasseDeriv i (g.map (algebraMap v.integer K))).eval a) * v (F / D) ^ i
      ≤ 1 * v (F / D) ^ 2 := by
        rw [hasseDeriv_map]
        exact mul_le_mul' (hint _) (pow_le_pow_right_of_le_one hγ hi)
    _ < v F := by
        rw [one_mul, map_div₀, div_pow, div_lt_iff₀ (pow_pos hvD 2), pow_two (v F)]
        exact mul_lt_mul_of_pos_left h hvF

namespace IsHenselConfiguration

/-- The derivative does not vanish at the point of a Hensel configuration. -/
theorem eval_derivative_ne_zero (h : v.IsHenselConfiguration f a) : f.derivative.eval a ≠ 0 :=
  h.1

variable {O : Type*} [CommRing O] [Algebra O K]

/-- The rescaled polynomial `f (a + (f a / f' a) * Y) / f a` of a Hensel configuration with
`f a ≠ 0` is integral and reduces to `1 + Y`. -/
private theorem exists_rescaled [IsLocalRing O] (hv : v.Integers O)
    (h : v.IsHenselConfiguration f a) (hfa : f.eval a ≠ 0) :
    ∃ g : O[X], g.map (residue O) = 1 + X ∧ ∀ z : O, g.IsRoot z ↔
      f.IsRoot (f.eval a / f.derivative.eval a * algebraMap O K z + a) := by
  have hD := h.eval_derivative_ne_zero
  set u := f.eval a / f.derivative.eval a with hu
  have hG0 : (f.eval a)⁻¹ * (taylor a f).coeff 0 * u ^ 0 = 1 := by simp [hfa]
  have hG1 : (f.eval a)⁻¹ * (taylor a f).coeff 1 * u ^ 1 = 1 := by
    rw [taylor_coeff_one, hu]
    field_simp
  have hG2 (i : ℕ) (hi : 2 ≤ i) : v ((f.eval a)⁻¹ * (taylor a f).coeff i * u ^ i) < 1 := by
    simp only [taylor_coeff, mul_assoc, map_mul, map_inv₀, map_pow,
      inv_mul_lt_one₀ (v.pos_iff.2 hfa)]
    exact ((isHenselConfiguration_iff_of_eval_ne_zero hfa).1 h).2 i hi
  have hle (i : ℕ) : v ((f.eval a)⁻¹ * (taylor a f).coeff i * u ^ i) ≤ 1 := by
    match i with
    | 0 => rw [hG0, map_one]
    | 1 => rw [hG1, map_one]
    | i + 2 => exact (hG2 _ (by lia)).le
  obtain ⟨g, hg⟩ : ∃ g : O[X],
      g.map (algebraMap O K) = C (f.eval a)⁻¹ * (taylor a f).comp (C u * X) :=
    (mem_lifts _).1 <| (lifts_iff_coeff_lifts _).2 fun i ↦ by
      rw [coeff_C_mul, comp_C_mul_X_coeff, ← mul_assoc]
      exact hv.exists_of_le_one (hle i)
  have hgc (i : ℕ) :
      algebraMap O K (g.coeff i) = (f.eval a)⁻¹ * (taylor a f).coeff i * u ^ i := by
    rw [← coeff_map, hg, coeff_C_mul, comp_C_mul_X_coeff, mul_assoc]
  refine ⟨g, ?_, fun z ↦ ?_⟩
  · ext i
    rw [coeff_map]
    match i with
    | 0 => simp [hv.hom_inj ((hgc 0).trans (hG0.trans (map_one _).symm))]
    | 1 => simp [hv.hom_inj ((hgc 1).trans (hG1.trans (map_one _).symm)), coeff_one]
    | i + 2 =>
      have : residue O (g.coeff (i + 2)) = 0 := by
        rw [residue_eq_zero_iff, mem_maximalIdeal, mem_nonunits_iff,
          hv.isUnit_iff_valuation_eq_one, hgc]
        exact (hG2 _ (by lia)).ne
      simp [this, coeff_one, coeff_X]
  · rw [IsRoot.def, ← map_eq_zero_iff _ hv.hom_inj, ← eval_map_apply, hg]
    simp [eval_comp, taylor_eval, hfa]

/-- If `f, a` is in Hensel configuration, then every root `b` of `f` with
`v (b - a) ≤ v (f a / f' a)` satisfies `v (b - a) = v (f a / f' a)`. -/
theorem valuation_sub_eq (h : v.IsHenselConfiguration f a) (hb : f.IsRoot b)
    (hba : v (b - a) ≤ v (f.eval a / f.derivative.eval a)) :
    v (b - a) = v (f.eval a / f.derivative.eval a) := by
  by_cases hfa : f.eval a = 0
  · simpa [hfa] using hba
  have hv := valuationSubring.integers v
  obtain ⟨g, hg, hgf⟩ := h.exists_rescaled hv hfa
  obtain ⟨z, hbz⟩ := hv.exists_eq_mul_of_le hba
  obtain rfl := sub_eq_iff_eq_add.1 hbz
  -- The residue of `z` is the root `-1` of `1 + Y`, so `z` is a unit.
  have hz : 1 + residue _ z = 0 := by
    simpa [hg, ((hgf z).2 hb).eq_zero] using eval_map_apply (residue _) z (p := g)
  have hzu : IsUnit z := (residue_ne_zero_iff_isUnit z).1 fun h0 ↦ by simp [h0] at hz
  rw [add_sub_cancel_right, map_mul, hv.one_of_isUnit hzu, mul_one]

/-- **Uniqueness of the nearby root.** If `f, a` is in Hensel configuration, then `f` has at most
one root `b` with `v (b - a) ≤ v (f a / f' a)`. The ring of integers of `v` need not be henselian;
when it is, such a root exists by `Valuation.IsHenselConfiguration.existsUnique_isRoot`. -/
theorem eq_of_isRoot (h : v.IsHenselConfiguration f a) (hb : f.IsRoot b) (hc : f.IsRoot c)
    (hba : v (b - a) ≤ v (f.eval a / f.derivative.eval a))
    (hca : v (c - a) ≤ v (f.eval a / f.derivative.eval a)) : b = c := by
  by_cases hfa : f.eval a = 0
  · have hba' : b = a := by simpa [hfa, sub_eq_zero] using hba
    have hca' : c = a := by simpa [hfa, sub_eq_zero] using hca
    rw [hba', hca']
  have hv := valuationSubring.integers v
  obtain ⟨g, hg, hgf⟩ := h.exists_rescaled hv hfa
  obtain ⟨z, hbz⟩ := hv.exists_eq_mul_of_le hba
  obtain ⟨w, hcw⟩ := hv.exists_eq_mul_of_le hca
  obtain rfl := sub_eq_iff_eq_add.1 hbz
  obtain rfl := sub_eq_iff_eq_add.1 hcw
  have hz := (hgf z).2 hb
  have hw := (hgf w).2 hc
  -- Both `z` and `w` reduce to the simple root `-1` of `1 + Y`, so they coincide.
  have hres {y} (hy : g.IsRoot y) : 1 + residue _ y = 0 := by
    simpa [hg, hy.eq_zero] using eval_map_apply (residue _) y (p := g)
  have hzw : z - w ∈ maximalIdeal v.valuationSubring := by
    rw [← residue_eq_zero_iff, _root_.map_sub, sub_eq_zero]
    exact add_left_cancel ((hres hz).trans (hres hw).symm)
  have hder : IsUnit (g.derivative.eval w) := by
    rw [← residue_ne_zero_iff_isUnit]
    simp [← eval_map_apply, ← derivative_map, hg]
  have hzw' : z - w = 0 := by
    simpa [hz.eq_zero, hw.eq_zero] using g.eval_sub_eval_mem_iff_sub_mem (K := ⊥)
      ((ringJacobson_eq_maximalIdeal v.valuationSubring).ge hzw) hder
  rw [sub_eq_zero.1 hzw']

/-- **Hensel configurations have roots in henselian fields.** Suppose that the ring of integers of
`v` is henselian. If `f, a` is in Hensel configuration, then `f` has a unique root `b` with
`v (b - a) ≤ v (f a / f' a)`. In fact `v (b - a) = v (f a / f' a)`, by
`Valuation.IsHenselConfiguration.valuation_sub_eq`. Uniqueness holds over any valued field, by
`Valuation.IsHenselConfiguration.eq_of_isRoot`. -/
theorem existsUnique_isRoot [HenselianLocalRing O] (hv : v.Integers O)
    (h : v.IsHenselConfiguration f a) :
    ∃! b, f.IsRoot b ∧ v (b - a) ≤ v (f.eval a / f.derivative.eval a) := by
  refine existsUnique_of_exists_of_unique ?_ fun b c hb hc ↦ h.eq_of_isRoot hb.1 hc.1 hb.2 hc.2
  by_cases hfa : f.eval a = 0
  · exact ⟨a, by simp [hfa]⟩
  obtain ⟨g, hg, hgf⟩ := h.exists_rescaled hv hfa
  -- Lift the simple residue root `-1` of `1 + Y` to an integral root of `g`.
  obtain ⟨z, hz, -⟩ := HenselianLocalRing.exists_isRoot (f := g) (a₀ := -1)
    (by rw [← residue_eq_zero_iff]; simp [← eval_map_apply, hg])
    (by rw [← residue_ne_zero_iff_isUnit]; simp [← eval_map_apply, ← derivative_map, hg])
  refine ⟨_, (hgf z).1 hz, ?_⟩
  rw [add_sub_cancel_right, map_mul]
  exact mul_le_of_le_one_right' (hv.map_le_one z)

end IsHenselConfiguration

end Valuation
