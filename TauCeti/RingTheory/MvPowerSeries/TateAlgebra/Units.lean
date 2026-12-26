/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.Normed.Ring.MulUnit
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Eval
import Mathlib.Analysis.Normed.Module.Completion
import Mathlib.RingTheory.MvPowerSeries.Inverse
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Units of restricted power series

Let `R` be an ultrametric normed ring, and let `c` be positive polyradii. If `R` is complete,
a restricted series `f ∈ R{X/c}` close to a constant `a` that is a multiplicative unit of `R`
(`TauCeti.IsNormMulUnit`), in the sense that `‖f - a‖ < ‖a‖` for the Gauss norm, factors as

```text
f = a * (1 - x),    x = a⁻¹ * (a - f),    ‖x‖ = ‖f - a‖ / ‖a‖ < 1,
```

so it is invertible with inverse given by the Neumann series `∑ₙ xⁿ a⁻¹`, and it is again a
multiplicative unit, of norm `‖a‖`. This is the Neumann series criterion
`TauCeti.IsNormMulUnit.of_norm_sub_lt` applied to the constant series `a`. No commutativity of
`R` and no multiplicativity of its norm is needed; in particular `R` may have nilpotents. Over
the dual numbers `K[ε]` the series `1 + εX` is a unit although its coefficient `ε` may have norm
one, so the converse below does not extend to such rings.

When the norm of `R` is multiplicative and `R` is nontrivial, the converse holds: a restricted
series is a unit exactly when its constant coefficient is a unit and strictly dominates the
weighted norm `‖aₜ‖ cᵗ` of every other coefficient. Restrictedness turns these pointwise strict
inequalities into a uniform one, which is what the Neumann series needs. Over a field, or any
division ring, the constant coefficient need only be nonzero. These criteria hold at arbitrary
positive polyradii.

Unlike the Neumann series criterion, which must invert the perturbation `f(0)` of `a` in `R`,
the dominant-coefficient criterion needs no completeness of `R`. The formal inverse of `f` has its
coefficients in `R`, and over the completion of `R`, where the Neumann series converges, it is the
inverse of `f` in the restricted series. Since `R` sits isometrically in its completion, the
formal inverse is restricted, of norm `‖f‖⁻¹`.

Evaluation at a point `b` of the polydisc of radii `c`, along a contractive homomorphism
`φ : R → S` into a complete ring, is contractive for the Gauss norm. So if `‖f - a‖ < ‖a‖`, then
`f(b)` is within less than `‖a‖` of `φ(a)`. The Neumann series criterion in `S` then shows that
`f(b)` is a multiplicative unit, of norm `‖φ(a)‖ = ‖a‖` when `S` is nontrivial. This needs no
completeness of `R`. When `R` is complete, `f` itself is invertible and `f⁻¹(b) = f(b)⁻¹`.

## Main results

* `MvPowerSeries.isNormMulUnit_C`: constants preserve multiplicative units.
* `MvPowerSeries.isNormMulUnit_of_norm_sub_C_lt`: a series within less than `‖a‖` of a constant
  multiplicative unit `a` is a multiplicative unit;
  `MvPowerSeries.hasSum_inverse_of_norm_sub_C_lt` gives its inverse as a Neumann series and
  `MvPowerSeries.norm_inverse_of_norm_sub_C_lt` computes its norm as `‖a‖⁻¹`.
* `MvPowerSeries.isNormMulUnit_of_norm_coeff_mul_prod_lt`: a series whose constant coefficient is
  a multiplicative unit strictly dominating every other weighted coefficient is a multiplicative
  unit, with no completeness assumption.
* `MvPowerSeries.norm_coeff_mul_prod_lt_of_isUnit`: for a multiplicative coefficient norm, the
  constant coefficient of a unit strictly dominates every other weighted coefficient.
* `MvPowerSeries.isUnit_iff_isUnit_constantCoeff_and_norm_coeff_mul_prod_lt` and, over a division
  ring, `MvPowerSeries.isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt`: the units of
  `R{X/c}`.
* `MvPowerSeries.isUnit_of_norm_sub_C_lt`: over a division ring, a series within less than `‖a‖`
  of a constant `a` is a unit, without completeness.
* `MvPowerSeries.forall_norm_coeff_sub_C_lt_iff`: the constant coefficient strictly dominates
  every coefficient of `f - C (constantCoeff f)` iff it is nonzero and strictly dominates every
  other coefficient of `f`.
* `MvPowerSeries.isNormMulUnit_restrictedEval₂_of_norm_sub_C_lt`,
  `MvPowerSeries.norm_restrictedEval₂_of_norm_sub_C_lt` and
  `MvPowerSeries.restrictedEval₂_ringInverse_of_norm_sub_C_lt`: under the Neumann series
  criterion, the values `f(b)` are multiplicative units (of norm `‖a‖` when `S` is nontrivial), and
  `f⁻¹(b) = f(b)⁻¹`.

## References

* F. Martin, *Overconvergent subanalytic subsets in the framework of Berkovich spaces*,
  J. Eur. Math. Soc. 18 (2016), Lemma 1.21 and Remark 1.22.
* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.1.3, Proposition 1.
-/

public section

namespace MvPowerSeries

open TauCeti

section NormedRing

variable {σ R : Type*} [NormedRing R] [IsUltrametricDist R] {c : σ → ℝ}

/-- The constant-series embedding into the restricted series sends `a` to the constant `C a`. -/
private theorem codRestrict_C_eq (a : R) :
    C.codRestrict (IsRestricted.subring (R := R) c) (isRestricted_C c) a =
      ⟨C a, isRestricted_C c a⟩ :=
  Subtype.ext (RingHom.codRestrict_apply _ _ _ a)

variable [∀ i, Fact (0 < c i)]

section Complete

/-- Constant series preserve multiplicative units, since taking constant series is a
norm-preserving ring homomorphism. -/
theorem isNormMulUnit_C {u : R} (hu : IsNormMulUnit u) :
    IsNormMulUnit (⟨C u, isRestricted_C c u⟩ : IsRestricted.subring (R := R) c) := by
  rw [← codRestrict_C_eq]
  exact hu.map _ fun a ↦ (norm_C a).le

variable [CompleteSpace R]

/-- **Neumann series criterion.** Over a complete ultrametric ring, a restricted series
whose distance from a constant multiplicative unit `a` is less than `‖a‖` is a multiplicative
unit. -/
theorem isNormMulUnit_of_norm_sub_C_lt {a : R} (ha : IsNormMulUnit a)
    {f : IsRestricted.subring (R := R) c} (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) :
    IsNormMulUnit f :=
  (isNormMulUnit_C ha).of_norm_sub_lt (by rwa [norm_C])

/-- **The Neumann series of the inverse.** If `‖f - a‖ < ‖a‖` for a constant multiplicative unit
`a`, then `x = a⁻¹ * (a - f)` has norm less than one and `f⁻¹ = ∑ₙ xⁿ * a⁻¹`. -/
theorem hasSum_inverse_of_norm_sub_C_lt {a : Rˣ} (ha : IsNormMulUnit (a : R))
    {f : IsRestricted.subring (R := R) c}
    (hf : ‖f - ⟨C (a : R), isRestricted_C c _⟩‖ < ‖(a : R)‖) :
    HasSum (fun n : ℕ ↦
      ((⟨C ((a⁻¹ : Rˣ) : R), isRestricted_C c _⟩ : IsRestricted.subring (R := R) c) *
        (⟨C (a : R), isRestricted_C c _⟩ - f)) ^ n * ⟨C ((a⁻¹ : Rˣ) : R), isRestricted_C c _⟩)
      (Ring.inverse f) := by
  set A := Units.map (C.codRestrict (IsRestricted.subring (R := R) c) (isRestricted_C c) :
    R →* IsRestricted.subring (R := R) c) a
  have hA : (A : IsRestricted.subring (R := R) c) = ⟨C (a : R), isRestricted_C c _⟩ := by
    rw [Units.coe_map, MonoidHom.coe_ofClass, codRestrict_C_eq]
  have hA' : ((A⁻¹ : (IsRestricted.subring (R := R) c)ˣ) : IsRestricted.subring (R := R) c) =
      ⟨C ((a⁻¹ : Rˣ) : R), isRestricted_C c _⟩ := by
    rw [← map_inv, Units.coe_map, MonoidHom.coe_ofClass, codRestrict_C_eq]
  have h := IsNormMulUnit.hasSum_inverse_of_norm_sub_lt (u := A) (hA ▸ isNormMulUnit_C ha)
    (by rwa [hA, norm_C])
  rwa [hA, hA'] at h

/-- If `‖f - a‖ < ‖a‖` for a constant multiplicative unit `a`, then the inverse of `f` has norm
`‖a‖⁻¹`. -/
theorem norm_inverse_of_norm_sub_C_lt {a : R} (ha : IsNormMulUnit a)
    {f : IsRestricted.subring (R := R) c} (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) :
    ‖Ring.inverse f‖ = ‖a‖⁻¹ := by
  rw [(isNormMulUnit_C ha).norm_inverse_of_norm_sub_lt (by rwa [norm_C]), norm_C]

/-- The dominant constant coefficient criterion over a complete ring: `f` is within less than
`‖f(0)‖` of its constant coefficient, so the Neumann series criterion applies. -/
private theorem isNormMulUnit_of_norm_coeff_mul_prod_lt_of_completeSpace
    {f : IsRestricted.subring (R := R) c}
    (h0 : IsNormMulUnit (constantCoeff (f : MvPowerSeries σ R)))
    (h : ∀ t ≠ 0, ‖coeff t (f : MvPowerSeries σ R)‖ * t.prod (c · ^ ·) <
      ‖constantCoeff (f : MvPowerSeries σ R)‖) :
    IsNormMulUnit f := by
  classical
  rcases subsingleton_or_nontrivial R with hR | hR
  · have : Subsingleton (IsRestricted.subring (R := R) c) :=
      ⟨fun x y ↦ Subtype.ext (MvPowerSeries.ext fun _ ↦ Subsingleton.elim _ _)⟩
    rw [isNormMulUnit_iff]
    exact ⟨isUnit_of_subsingleton f, fun x ↦ by
      rw [Subsingleton.elim x 0, mul_zero, norm_zero, mul_zero]⟩
  set a := constantCoeff (f : MvPowerSeries σ R)
  have hf0 : f ≠ 0 := by
    rintro rfl
    exact h0.isUnit.ne_zero (by simp [a])
  -- The Gauss norm of `f` is attained at the constant coefficient.
  have hfa : ‖f‖ = ‖a‖ := by
    obtain ⟨t, ht⟩ := f.property.exists_achievesGaussNorm
    rw [AchievesGaussNorm, ← norm_eq_gaussNorm] at ht
    rcases eq_or_ne t 0 with rfl | ht0
    · simpa [a, coeff_zero_eq_constantCoeff_apply] using ht.symm
    · refine absurd (h t ht0) (not_lt.mpr ?_)
      rw [ht]
      simpa [a, coeff_zero_eq_constantCoeff_apply] using norm_coeff_mul_prod_le f 0
  -- Restrictedness bounds the nonconstant weighted coefficients uniformly below `‖a‖`.
  obtain ⟨ε, hε0, hεf, hε⟩ := exists_norm_coeff_mul_prod_gap f hf0
  refine isNormMulUnit_of_norm_sub_C_lt h0 (lt_of_le_of_lt (norm_le_iff.mpr fun t ↦ ?_)
    (hfa ▸ hεf))
  rw [AddSubgroupClass.coe_sub, map_sub, coeff_C]
  split_ifs with ht
  · simp [ht, a, coeff_zero_eq_constantCoeff_apply, hε0]
  · rw [sub_zero]
    exact hε t (hfa ▸ h t ht)

end Complete

open UniformSpace in
/-- **Dominant constant coefficient.** Over an ultrametric ring, a restricted series whose
constant coefficient is a multiplicative unit strictly dominating the weighted norm of every other
coefficient is a multiplicative unit. Completeness of `R` is not needed. -/
theorem isNormMulUnit_of_norm_coeff_mul_prod_lt {f : IsRestricted.subring (R := R) c}
    (h0 : IsNormMulUnit (constantCoeff (f : MvPowerSeries σ R)))
    (h : ∀ t ≠ 0, ‖coeff t (f : MvPowerSeries σ R)‖ * t.prod (c · ^ ·) <
      ‖constantCoeff (f : MvPowerSeries σ R)‖) :
    IsNormMulUnit f := by
  -- The formal inverse of `f` has its coefficients in `R`. Over the completion of `R` it is the
  -- Neumann series inverse, which is restricted of norm `‖f‖⁻¹`, and `R` embeds isometrically.
  let ι : R →+* Completion R := Completion.coeRingHom
  have hι (r : R) : ‖ι r‖ = ‖r‖ := Completion.norm_coe r
  -- Over the completion, the image `F` of `f` is a multiplicative unit with inverse `U⁻¹`.
  let F : IsRestricted.subring (R := Completion R) c :=
    ⟨map ι f, f.property.of_norm_coeff_le (C := 1) fun t ↦ by rw [coeff_map, hι, one_mul]⟩
  have hFf (t : σ →₀ ℕ) : ‖coeff t (F : MvPowerSeries σ (Completion R))‖ =
      ‖coeff t (f : MvPowerSeries σ R)‖ := hι _
  have hF : IsNormMulUnit F := isNormMulUnit_of_norm_coeff_mul_prod_lt_of_completeSpace
    (by simpa [F, constantCoeff_map] using h0.map ι.toMonoidHom fun r ↦ (hι r).le)
    fun t ht ↦ by simpa only [hFf, ← coeff_zero_eq_constantCoeff_apply] using h t ht
  obtain ⟨U, hU⟩ := hF.isUnit
  -- The formal inverse `g` of `f` has coefficients in `R`, and its image is `U⁻¹`.
  obtain ⟨u, hu⟩ := h0.isUnit
  let g := invOfUnit (f : MvPowerSeries σ R) u
  have hfg : (f : MvPowerSeries σ R) * g = 1 := mul_invOfUnit _ _ hu.symm
  have hgf : g * (f : MvPowerSeries σ R) = 1 := invOfUnit_mul _ _ hu.symm
  have hUF : ((U⁻¹ : (IsRestricted.subring (R := Completion R) c)ˣ) :
      MvPowerSeries σ (Completion R)) * map ι f = 1 := by
    simpa [hU, F] using congrArg Subtype.val U.inv_mul
  have hgU : map ι g = ((U⁻¹ : (IsRestricted.subring (R := Completion R) c)ˣ) :
      MvPowerSeries σ (Completion R)) :=
    (left_inv_eq_right_inv hUF (by rw [← map_mul, hfg, map_one])).symm
  have hgU' (t : σ →₀ ℕ) : ‖coeff t g‖ = ‖coeff t ((U⁻¹ : (IsRestricted.subring
      (R := Completion R) c)ˣ) : MvPowerSeries σ (Completion R))‖ := by
    rw [← hgU, coeff_map, hι]
  let G : IsRestricted.subring (R := R) c :=
    ⟨g, (U⁻¹ : (IsRestricted.subring (R := Completion R) c)ˣ).val.property.of_norm_coeff_le
      (C := 1) fun t ↦ by rw [hgU', one_mul]⟩
  -- `f` is a unit with inverse `G`, of norm `‖U⁻¹‖ = ‖F‖⁻¹ = ‖f‖⁻¹`.
  let V : (IsRestricted.subring (R := R) c)ˣ :=
    ⟨f, G, Subtype.ext (by simpa [G] using hfg), Subtype.ext (by simpa [G] using hgf)⟩
  have hV : (V : IsRestricted.subring (R := R) c) = f := Units.val_mk ..
  have hV' : ((V⁻¹ : (IsRestricted.subring (R := R) c)ˣ) : IsRestricted.subring (R := R) c) =
      G := by
    simp only [V, Units.inv_mk, Units.val_mk]
  rw [← hV, Units.isNormMulUnit_iff_norm_inv, hV, hV']
  rw [← hU, Units.isNormMulUnit_iff_norm_inv] at hF
  rw [TauCeti.MvPowerSeries.norm_eq_of_norm_coeff_eq hgU', hF, hU,
    TauCeti.MvPowerSeries.norm_eq_of_norm_coeff_eq hFf]

section NormMulClass

variable [NormMulClass R] [Nontrivial R]

/-- **The constant coefficient of a unit dominates.** For a multiplicative coefficient norm, the
constant coefficient of a unit of the ring of restricted series strictly dominates the weighted
norm of every other coefficient. -/
theorem norm_coeff_mul_prod_lt_of_isUnit {f : IsRestricted.subring (R := R) c} (hf : IsUnit f)
    {t : σ →₀ ℕ} (ht : t ≠ 0) :
    ‖coeff t (f : MvPowerSeries σ R)‖ * t.prod (c · ^ ·) <
      ‖constantCoeff (f : MvPowerSeries σ R)‖ := by
  classical
  obtain ⟨g, hfg⟩ := hf.exists_right_inv
  have hfg' : (f : MvPowerSeries σ R) * g = 1 := congrArg Subtype.val hfg
  have hf0 : (f : MvPowerSeries σ R) ≠ 0 := fun h ↦ zero_ne_one (by rw [← hfg', h, zero_mul])
  have hg0 : (g : MvPowerSeries σ R) ≠ 0 := fun h ↦ zero_ne_one (by rw [← hfg', h, mul_zero])
  obtain ⟨i, j, hi, hj, himax, -, hdom'⟩ := f.property.exists_norm_coeff_mul_norm_coeff_lt
      g.property hf0 hg0
  -- The dominant summand of the coefficient of `f * g = 1` at `i + j` is nonzero, so `i = 0`.
  have hdom := antidiagonal_dominant norm (f : MvPowerSeries σ R) g i j
    IsUltrametricDist.isNonarchimedean_norm norm_mul (fun a ↦ (norm_neg a).symm)
    fun p hp hne ↦ by simpa only [norm_mul] using hdom' p hp hne
  have hij : i + j = 0 := by
    by_contra hne
    rw [hfg', coeff_one, ite_eq_right hne, norm_zero, norm_mul] at hdom
    exact mul_ne_zero (norm_ne_zero_iff.mpr (f.property.coeff_ne_zero_of_achievesGaussNorm hf0 hi))
      (norm_ne_zero_iff.mpr (g.property.coeff_ne_zero_of_achievesGaussNorm hg0 hj)) hdom.symm
  obtain rfl : i = 0 := (add_eq_zero.mp hij).1
  have hlt := himax t ht
  rwa [zero_add, ← hi, Finsupp.prod_zero_index, mul_one, coeff_zero_eq_constantCoeff_apply] at hlt

/-- **The units of the ring of restricted series.** Over an ultrametric normed ring with
multiplicative norm, a restricted series is a unit exactly when its constant coefficient is a unit
and strictly dominates the weighted norm of every other coefficient. -/
theorem isUnit_iff_isUnit_constantCoeff_and_norm_coeff_mul_prod_lt
    (f : IsRestricted.subring (R := R) c) :
    IsUnit f ↔ IsUnit (constantCoeff (f : MvPowerSeries σ R)) ∧
      ∀ t ≠ 0, ‖coeff t (f : MvPowerSeries σ R)‖ * t.prod (c · ^ ·) <
        ‖constantCoeff (f : MvPowerSeries σ R)‖ := by
  refine ⟨fun hf ↦ ⟨(hf.map (IsRestricted.subring (R := R) c).subtype).map _,
    fun t ht ↦ norm_coeff_mul_prod_lt_of_isUnit hf ht⟩, fun ⟨h0, h⟩ ↦ ?_⟩
  exact (isNormMulUnit_of_norm_coeff_mul_prod_lt ((isNormMulUnit_iff_isUnit _).mpr h0) h).isUnit

end NormMulClass

end NormedRing

section NormedDivisionRing

variable {σ K : Type*} [NormedDivisionRing K] [IsUltrametricDist K] {c : σ → ℝ}
  [∀ i, Fact (0 < c i)]

/-- **The units of a Tate algebra over a division ring.** Over an ultrametric normed division
ring, for instance a field, a restricted series is a unit exactly when its constant
coefficient is nonzero and strictly dominates the weighted norm of every other coefficient, that
is, when the constant coefficient is the only one attaining the Gauss norm. -/
theorem isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt
    (f : IsRestricted.subring (R := K) c) :
    IsUnit f ↔ constantCoeff (f : MvPowerSeries σ K) ≠ 0 ∧
      ∀ t ≠ 0, ‖coeff t (f : MvPowerSeries σ K)‖ * t.prod (c · ^ ·) <
        ‖constantCoeff (f : MvPowerSeries σ K)‖ := by
  rw [isUnit_iff_isUnit_constantCoeff_and_norm_coeff_mul_prod_lt, isUnit_iff_ne_zero]

/-- **Small perturbations of constants are units.** Over an ultrametric normed division ring, a
restricted series within less than `‖a‖` of a constant `a` is a unit. Unlike the Neumann series
criterion `MvPowerSeries.isNormMulUnit_of_norm_sub_C_lt`, this needs no completeness. -/
theorem isUnit_of_norm_sub_C_lt {a : K} {f : IsRestricted.subring (R := K) c}
    (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) : IsUnit f := by
  classical
  -- The constant coefficient of `f` has norm `‖a‖`, so it is nonzero and dominates.
  have hcoeff (t : σ →₀ ℕ) : ‖coeff t (f : MvPowerSeries σ K) - if t = 0 then a else 0‖ *
      t.prod (c · ^ ·) < ‖a‖ := by
    simpa [coeff_C] using (norm_coeff_mul_prod_le _ t).trans_lt hf
  have h0 : ‖constantCoeff (f : MvPowerSeries σ K)‖ = ‖a‖ := by
    have h : ‖constantCoeff (f : MvPowerSeries σ K) - a‖ < ‖a‖ := by simpa using hcoeff 0
    rw [← sub_add_cancel (constantCoeff (f : MvPowerSeries σ K)) a,
      IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne, max_eq_right h.le]
  refine (isUnit_iff_constantCoeff_ne_zero_and_norm_coeff_mul_prod_lt f).2 ⟨?_, fun t ht ↦ ?_⟩
  · rw [← norm_ne_zero_iff, h0]
    exact ((norm_nonneg _).trans_lt hf).ne'
  · simpa [ht, h0] using hcoeff t

end NormedDivisionRing

section Evaluation

/-! ### Values of units on the closed polydisc -/

variable {k : ℕ} {R S : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormedCommRing S]
  [IsUltrametricDist S] [CompleteSpace S] {c : Fin k → ℝ} [∀ i, Fact (0 < c i)]
  (φ : R →+* S) (b : Fin k → S) (hφ : ∀ r, ‖φ r‖ ≤ ‖r‖) (hb : ∀ i, ‖b i‖ ≤ c i)

/-- If `‖f - a‖ < ‖a‖` for a constant multiplicative unit `a`, then every value `f(b)` is within
less than `‖φ a‖` of `φ a`. -/
private theorem norm_restrictedEval₂_sub_lt_of_norm_sub_C_lt [Nontrivial S] {a : R}
    (ha : IsNormMulUnit a) {f : IsRestricted.subring (R := R) c}
    (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) :
    ‖restrictedEval₂ φ b hφ hb f - φ a‖ < ‖φ a‖ := by
  rw [← restrictedEval₂_algebraMap φ b hφ hb a, ← map_sub, restrictedEval₂_algebraMap,
    algebraMap_isRestrictedSubring_eq_mk_C]
  exact (norm_restrictedEval₂_le φ b hφ hb _).trans_lt
    (hf.trans_eq (ha.norm_map φ.toMonoidHom hφ).symm)

/-- **Values of a small perturbation of a constant are units.** If `‖f - a‖ < ‖a‖` for a constant
multiplicative unit `a`, then the value `f(b)` at every point `b` of the closed polydisc, along a
contractive homomorphism into a complete ring, is a multiplicative unit. The coefficient ring need
not be complete, so `f` itself need not be a unit. -/
theorem isNormMulUnit_restrictedEval₂_of_norm_sub_C_lt {a : R} (ha : IsNormMulUnit a)
    {f : IsRestricted.subring (R := R) c} (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) :
    IsNormMulUnit (restrictedEval₂ φ b hφ hb f) := by
  have hφa : IsNormMulUnit (φ a) := ha.map φ.toMonoidHom hφ
  rcases subsingleton_or_nontrivial S with hS | hS
  · rwa [Subsingleton.elim (restrictedEval₂ φ b hφ hb f) (φ a)]
  · exact hφa.of_norm_sub_lt (norm_restrictedEval₂_sub_lt_of_norm_sub_C_lt φ b hφ hb ha hf)

/-- If `‖f - a‖ < ‖a‖` for a constant multiplicative unit `a`, then every value `f(b)` on the closed
polydisc has norm `‖a‖`. -/
theorem norm_restrictedEval₂_of_norm_sub_C_lt [Nontrivial S] {a : R} (ha : IsNormMulUnit a)
    {f : IsRestricted.subring (R := R) c} (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) :
    ‖restrictedEval₂ φ b hφ hb f‖ = ‖a‖ :=
  (IsUltrametricDist.norm_eq_of_norm_sub_lt_left <| by
    rw [norm_sub_rev]
    exact norm_restrictedEval₂_sub_lt_of_norm_sub_C_lt φ b hφ hb ha hf).symm.trans
      (ha.norm_map φ.toMonoidHom hφ)

/-- **Evaluation commutes with the Neumann inverse**: over a complete ring, if `‖f - a‖ < ‖a‖` for a
constant multiplicative unit `a`, then `f⁻¹(b) = f(b)⁻¹` at every point `b` of the closed polydisc.
Here `f(b)` is a unit by `MvPowerSeries.isNormMulUnit_restrictedEval₂_of_norm_sub_C_lt`. -/
theorem restrictedEval₂_ringInverse_of_norm_sub_C_lt [CompleteSpace R] {a : R}
    (ha : IsNormMulUnit a) {f : IsRestricted.subring (R := R) c}
    (hf : ‖f - ⟨C a, isRestricted_C c a⟩‖ < ‖a‖) :
    restrictedEval₂ φ b hφ hb (Ring.inverse f) = Ring.inverse (restrictedEval₂ φ b hφ hb f) :=
  (isNormMulUnit_of_norm_sub_C_lt ha hf).isUnit.map_ringInverse _

end Evaluation

section Coefficients

variable {σ R : Type*} [NormedRing R]

/-- The constant coefficient `a` of a series dominates the coefficients of `f - a` strictly iff it
is nonzero and dominates all other coefficients of `f` strictly. -/
theorem forall_norm_coeff_sub_C_lt_iff (f : MvPowerSeries σ R) :
    (∀ t, ‖coeff t (f - C (constantCoeff f))‖ < ‖constantCoeff f‖) ↔
      constantCoeff f ≠ 0 ∧ ∀ t ≠ 0, ‖coeff t f‖ < ‖constantCoeff f‖ := by
  classical
  refine ⟨fun h ↦ ⟨norm_pos_iff.1 ((norm_nonneg _).trans_lt (h 0)), fun t ht ↦ ?_⟩,
    fun ⟨h0, h⟩ t ↦ ?_⟩
  · simpa [coeff_C, ht] using h t
  · rcases eq_or_ne t 0 with rfl | ht
    · simpa using norm_pos_iff.2 h0
    · simpa [coeff_C, ht] using h t ht

end Coefficients

end MvPowerSeries
