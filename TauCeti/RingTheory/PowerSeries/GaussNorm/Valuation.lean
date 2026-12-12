/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Order.Monoid.Prod
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.RingTheory.PowerSeries.GaussNorm
import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# The Gauss valuation and its lexicographic refinements

Multiplicativity and the ultrametric inequality together make the Gauss norm a valuation with
values in `ℝ≥0` on the ring of restricted series, `gaussValuation`, whose support is trivial.
Pulled back to the Tate algebra at radii at most one, these valuations give the Gauss points of the
closed unit disc.

At a positive radius, a nonzero restricted series has finitely many active degrees. Their maximum
is the distinguished degree (`IsDistinguished`) and their minimum the lowest dominant degree
(`IsLowestDominant`); both are additive on products. Adjoining the former or the negated latter to
`gaussValuation` gives `gaussValuationAbove` or `gaussValuationBelow`, valued in `ℝ≥0ˣ ×ₗ ℤ`. They
represent radii infinitesimally above or below `c`, giving refined Tate-algebra points next to the
Gauss points.

## Main definitions

* `TauCeti.PowerSeries.gaussValuation`: at a positive radius, the Gauss norm as a valuation with
  values in `ℝ≥0` on the ring of restricted series.
* `TauCeti.PowerSeries.gaussValuationAbove` and `TauCeti.PowerSeries.gaussValuationBelow`: the
  Gauss valuations just above and just below a positive radius, with values in `ℝ≥0ˣ ×ₗ ℤ`.

## Main results

* `TauCeti.PowerSeries.coe_gaussValuation`, `TauCeti.PowerSeries.gaussValuation_C`,
  `TauCeti.PowerSeries.gaussValuation_X`, and `TauCeti.PowerSeries.gaussValuation_eq_zero_iff`:
  values of `gaussValuation` on series, constants, and the variable, and triviality of its support.
* `TauCeti.PowerSeries.gaussValuationAbove_le_iff` and
  `TauCeti.PowerSeries.gaussValuationBelow_le_iff`: compare Gauss norms first, then distinguished
  degrees or negated lowest dominant degrees.
* `TauCeti.PowerSeries.gaussValuationAbove_monomial_coeff_le` and
  `TauCeti.PowerSeries.gaussValuationBelow_monomial_coeff_le`: bound monomials by the series.
-/

public section

namespace TauCeti.PowerSeries

open scoped NNReal

variable {R : Type*} [NormedRing R] [IsUltrametricDist R] {c : ℝ}

section

variable [NormMulClass R] [NormOneClass R]

/-- **The Gauss valuation** at a positive radius `c`: the Gauss norm `f ↦ sup ‖aₙ‖ cⁿ`, as a
valuation with values in `ℝ≥0` on the ring of power series restricted at `c`. -/
noncomputable def gaussValuation (hc : 0 < c) :
    Valuation (PowerSeries.IsRestricted.subring (R := R) c) ℝ≥0 where
  toFun f := ⟨(f : PowerSeries R).gaussNorm norm c,
    PowerSeries.gaussNorm_nonneg norm c _ norm_nonneg⟩
  map_zero' := NNReal.eq <| PowerSeries.gaussNorm_zero norm c norm_zero
  map_one' := NNReal.eq <| by
    -- The subring's one coerces to `PowerSeries.one`; `NNReal.eq` exposes the real Gauss norm.
    change (1 : PowerSeries R).gaussNorm norm c = 1
    rw [← map_one (PowerSeries.C : R →+* PowerSeries R)]
    exact (PowerSeries.gaussNorm_C
      (v := (NormMulClass.isAbsoluteValue_norm (α := R)).toAbsoluteValue)
      (hc := hc.le) (r := (1 : R))).trans norm_one
  map_mul' f g := NNReal.eq <| gaussNorm_mul_of_isRestricted hc f.property g.property
  map_add_le_max' f g :=
    PowerSeries.gaussNorm_add_le_max norm c _ _ hc.le norm_nonneg
      IsUltrametricDist.isNonarchimedean_norm
      (hasGaussNorm_of_isRestricted f.property) (hasGaussNorm_of_isRestricted g.property)

/-- The Gauss valuation is the Gauss norm, read in `ℝ`. -/
@[simp]
theorem coe_gaussValuation (hc : 0 < c) (f : PowerSeries.IsRestricted.subring (R := R) c) :
    (gaussValuation hc f : ℝ) = (f : PowerSeries R).gaussNorm norm c := (rfl)

/-- The Gauss valuation of a constant series is the norm of its coefficient. -/
@[simp]
theorem gaussValuation_C (hc : 0 < c) (a : R) :
    gaussValuation hc
      (⟨PowerSeries.C a, PowerSeries.isRestricted_C c a⟩ :
        PowerSeries.IsRestricted.subring (R := R) c) = ‖a‖₊ := by
  apply NNReal.eq
  rw [coe_gaussValuation]
  exact PowerSeries.gaussNorm_C
    (v := (NormMulClass.isAbsoluteValue_norm (α := R)).toAbsoluteValue)
    (hc := hc.le) (r := a)

/-- The Gauss valuation of the variable is the radius. -/
@[simp]
theorem gaussValuation_X (hc : 0 < c) :
    gaussValuation hc
      (⟨(PowerSeries.X : PowerSeries R), by
          rw [PowerSeries.X_eq]
          exact PowerSeries.isRestricted_monomial c 1 (1 : R)⟩ :
        PowerSeries.IsRestricted.subring (R := R) c) = ⟨c, hc.le⟩ := by
  apply NNReal.eq
  rw [coe_gaussValuation]
  -- The coercion to reals exposes the Gauss norm and the real radius.
  change (PowerSeries.X : PowerSeries R).gaussNorm norm c = c
  rw [PowerSeries.X_eq]
  have h := PowerSeries.gaussNorm_monomial
      (v := (NormMulClass.isAbsoluteValue_norm (α := R)).toAbsoluteValue)
      (hc := hc.le) (n := 1) (r := (1 : R))
  have hv : (⇑(NormMulClass.isAbsoluteValue_norm (α := R)).toAbsoluteValue : R → ℝ) =
      norm := rfl
  rw [hv] at h
  simpa only [norm_one, one_mul, pow_one] using h

/-- The Gauss valuation vanishes only at zero: its support is trivial. -/
@[simp]
theorem gaussValuation_eq_zero_iff (hc : 0 < c)
    {f : PowerSeries.IsRestricted.subring (R := R) c} :
    gaussValuation hc f = 0 ↔ f = 0 := by
  rw [← NNReal.coe_eq_zero, coe_gaussValuation, PowerSeries.gaussNorm_eq_zero_iff norm c _
    norm_zero norm_nonneg (fun _ ↦ norm_eq_zero.mp) hc (hasGaussNorm_of_isRestricted f.property),
    ZeroMemClass.coe_eq_zero]

end

/-! ### Gauss valuations just above and just below the radius -/

section LexValuation

section

variable {f g : PowerSeries.IsRestricted.subring (R := R) c}

/-- The distinguished degree of a nonzero restricted series, and `0` at zero. -/
private noncomputable def distinguishedDegree (hc : 0 < c)
    (f : PowerSeries.IsRestricted.subring (R := R) c) : ℕ :=
  open Classical in
  if hf : f = 0 then 0 else (exists_isDistinguished hc f.property (by simpa using hf)).choose

private theorem isDistinguished_distinguishedDegree (hc : 0 < c) (hf : f ≠ 0) :
    IsDistinguished c (distinguishedDegree hc f) (f : PowerSeries R) := by
  simp only [distinguishedDegree, hf, ↓reduceDIte]
  exact (exists_isDistinguished hc f.property (by simpa using hf)).choose_spec

private theorem distinguishedDegree_eq (hc : 0 < c) {s : ℕ}
    (hs : IsDistinguished c s (f : PowerSeries R)) : distinguishedDegree hc f = s :=
  (isDistinguished_distinguishedDegree hc
    (fun h ↦ hs.ne_zero (by rw [h, ZeroMemClass.coe_zero]))).unique hs

/-- The lowest dominant degree of a nonzero restricted series, and `0` at zero. -/
private noncomputable def lowestDominantDegree (hc : 0 < c)
    (f : PowerSeries.IsRestricted.subring (R := R) c) : ℕ :=
  open Classical in
  if hf : f = 0 then 0 else (exists_isLowestDominant hc f.property (by simpa using hf)).choose

private theorem isLowestDominant_lowestDominantDegree (hc : 0 < c) (hf : f ≠ 0) :
    IsLowestDominant c (lowestDominantDegree hc f) (f : PowerSeries R) := by
  simp only [lowestDominantDegree, hf, ↓reduceDIte]
  exact (exists_isLowestDominant hc f.property (by simpa using hf)).choose_spec

private theorem lowestDominantDegree_eq (hc : 0 < c) {s : ℕ}
    (hs : IsLowestDominant c s (f : PowerSeries R)) : lowestDominantDegree hc f = s :=
  (isLowestDominant_lowestDominantDegree hc
    (fun h ↦ hs.ne_zero (by rw [h, ZeroMemClass.coe_zero]))).unique hs

private theorem coe_one_eq_monomial :
    ((1 : PowerSeries.IsRestricted.subring (R := R) c) : PowerSeries R) =
      PowerSeries.monomial 0 1 := by
  rw [OneMemClass.coe_one, PowerSeries.monomial_zero_eq_C, map_one]

section

variable [NormOneClass R]

private theorem distinguishedDegree_one (hc : 0 < c) :
    distinguishedDegree hc (1 : PowerSeries.IsRestricted.subring (R := R) c) = 0 := by
  have := NormOneClass.nontrivial (G := R)
  have h := isDistinguished_monomial (R := R) hc one_ne_zero 0
  rw [← coe_one_eq_monomial (c := c)] at h
  exact distinguishedDegree_eq hc h

private theorem lowestDominantDegree_one (hc : 0 < c) :
    lowestDominantDegree hc (1 : PowerSeries.IsRestricted.subring (R := R) c) = 0 := by
  have := NormOneClass.nontrivial (G := R)
  have h := isLowestDominant_monomial (R := R) hc one_ne_zero 0
  rw [← coe_one_eq_monomial (c := c)] at h
  exact lowestDominantDegree_eq hc h

end

variable [NormMulClass R]

private theorem distinguishedDegree_mul (hc : 0 < c) (hf : f ≠ 0) (hg : g ≠ 0) :
    distinguishedDegree hc (f * g) = distinguishedDegree hc f + distinguishedDegree hc g := by
  have h := (isDistinguished_distinguishedDegree hc hf).mul
    (isDistinguished_distinguishedDegree hc hg) hc (norm_mul _ _)
  rw [← MulMemClass.coe_mul] at h
  exact distinguishedDegree_eq hc h

private theorem lowestDominantDegree_mul (hc : 0 < c) (hf : f ≠ 0) (hg : g ≠ 0) :
    lowestDominantDegree hc (f * g) = lowestDominantDegree hc f + lowestDominantDegree hc g := by
  have h := (isLowestDominant_lowestDominantDegree hc hf).mul
    (isLowestDominant_lowestDominantDegree hc hg) hc (norm_mul _ _)
  rw [← MulMemClass.coe_mul] at h
  exact lowestDominantDegree_eq hc h

end

variable [NormMulClass R] [NormOneClass R]
  {f g : PowerSeries.IsRestricted.subring (R := R) c}

/-- The value `(|f|_c, d f)` in the lexicographic group `ℝ≥0ˣ ×ₗ ℤ`, and `0` at `f = 0`. Both
Gauss valuations below are of this form, for two choices of the secondary degree `d`. -/
private noncomputable def lexValue (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ)
    (f : PowerSeries.IsRestricted.subring (R := R) c) : WithZero (ℝ≥0ˣ ×ₗ Multiplicative ℤ) :=
  open Classical in
  if hf : f = 0 then 0 else
    (toLex (Units.mk0 (gaussValuation hc f) ((gaussValuation_eq_zero_iff hc).not.mpr hf),
      Multiplicative.ofAdd (d f)) : ℝ≥0ˣ ×ₗ Multiplicative ℤ)

private theorem lexValue_zero (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ) : lexValue hc d 0 = 0 := by
  simp [lexValue]

private theorem lexValue_of_ne_zero (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ) (hf : f ≠ 0) :
    lexValue hc d f =
      (toLex (Units.mk0 (gaussValuation hc f) ((gaussValuation_eq_zero_iff hc).not.mpr hf),
        Multiplicative.ofAdd (d f)) : ℝ≥0ˣ ×ₗ Multiplicative ℤ) := by
  simp [lexValue, hf]

private theorem lexValue_eq_coe (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ) (hf : f ≠ 0) {u : ℝ≥0ˣ}
    (hu : (u : ℝ≥0) = gaussValuation hc f) :
    lexValue hc d f = (toLex (u, Multiplicative.ofAdd (d f)) : ℝ≥0ˣ ×ₗ Multiplicative ℤ) := by
  rw [lexValue_of_ne_zero hc d hf]
  congr
  exact Units.ext hu.symm

private theorem lexValue_le_lexValue_iff (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ) (hf : f ≠ 0) (hg : g ≠ 0) :
    lexValue hc d f ≤ lexValue hc d g ↔ gaussValuation hc f < gaussValuation hc g ∨
      gaussValuation hc f = gaussValuation hc g ∧ d f ≤ d g := by
  rw [lexValue_of_ne_zero hc d hf, lexValue_of_ne_zero hc d hg, WithZero.coe_le_coe,
    Prod.Lex.toLex_le_toLex]
  simp [← Units.val_lt_val, Units.ext_iff]

private theorem lexValue_lt_coe (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ) {u : ℝ≥0ˣ}
    (h : gaussValuation hc f < u) (n : Multiplicative ℤ) :
    lexValue hc d f < (toLex (u, n) : ℝ≥0ˣ ×ₗ Multiplicative ℤ) := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [lexValue_zero]
    exact WithZero.zero_lt_coe _
  rw [lexValue_of_ne_zero hc d hf, WithZero.coe_lt_coe, Prod.Lex.toLex_lt_toLex]
  exact Or.inl (Units.val_lt_val.mp h)

/-- The valuation `f ↦ (|f|_c, d f)` with values in `ℝ≥0ˣ ×ₗ ℤ`, for a secondary degree `d`
which is additive on nonzero products and satisfies the ultrametric comparison `hd_add` among
series of equal Gauss norm. -/
private noncomputable def lexValuation (hc : 0 < c)
    (d : PowerSeries.IsRestricted.subring (R := R) c → ℤ) (hd_one : d 1 = 0)
    (hd_mul : ∀ f g, f ≠ 0 → g ≠ 0 → d (f * g) = d f + d g)
    (hd_add : ∀ f g, f ≠ 0 → g ≠ 0 → f + g ≠ 0 →
      gaussValuation hc (f + g) = gaussValuation hc f →
      gaussValuation hc g ≤ gaussValuation hc f →
      (gaussValuation hc g = gaussValuation hc f → d g ≤ d f) → d (f + g) ≤ d f) :
    Valuation (PowerSeries.IsRestricted.subring (R := R) c)
      (WithZero (ℝ≥0ˣ ×ₗ Multiplicative ℤ)) where
  toFun := lexValue hc d
  map_zero' := lexValue_zero hc d
  map_one' := by
    have := NormOneClass.nontrivial (G := R)
    rw [lexValue_eq_coe hc d one_ne_zero (u := 1) (by rw [map_one, Units.val_one]), hd_one]
    rfl
  map_mul' f g := by
    rcases eq_or_ne f 0 with rfl | hf
    · simp [lexValue_zero]
    rcases eq_or_ne g 0 with rfl | hg
    · simp [lexValue_zero]
    have hf' := (gaussValuation_eq_zero_iff hc).not.mpr hf
    have hg' := (gaussValuation_eq_zero_iff hc).not.mpr hg
    have hfg : f * g ≠ 0 := by
      rw [Ne, ← gaussValuation_eq_zero_iff hc, map_mul]
      exact mul_ne_zero hf' hg'
    rw [lexValue_eq_coe hc d hfg (u := Units.mk0 _ hf' * Units.mk0 _ hg') (by simp),
      lexValue_of_ne_zero hc d hf, lexValue_of_ne_zero hc d hg, ← WithZero.coe_mul, ← toLex_mul,
      hd_mul f g hf hg]
    rfl
  map_add_le_max' f g := by
    wlog hgf : lexValue hc d g ≤ lexValue hc d f generalizing f g
    · rw [add_comm, max_comm]
      exact this g f (le_of_not_ge hgf)
    rw [max_eq_left hgf]
    rcases eq_or_ne (f + g) 0 with hfg | hfg
    · rw [hfg, lexValue_zero]
      exact zero_le
    rcases eq_or_ne g 0 with rfl | hg
    · rw [add_zero]
    rcases eq_or_ne f 0 with rfl | hf
    · rw [lexValue_zero] at hgf
      refine absurd (nonpos_iff_eq_zero.mp hgf) ?_
      rw [lexValue_of_ne_zero hc d hg]
      exact WithZero.coe_ne_zero
    have hgf' := (lexValue_le_lexValue_iff hc d hg hf).mp hgf
    have hle : gaussValuation hc g ≤ gaussValuation hc f := hgf'.elim le_of_lt fun h ↦ h.1.le
    rw [lexValue_le_lexValue_iff hc d hfg hf]
    rcases (((gaussValuation hc).map_add f g).trans (max_le le_rfl hle)).lt_or_eq with hlt | heq
    · exact Or.inl hlt
    · exact Or.inr ⟨heq, hd_add f g hf hg hfg heq hle fun h ↦
        (hgf'.resolve_left (by rw [h]; exact lt_irrefl _)).2⟩

/-- The weighted coefficients of a sum of two restricted series are bounded, in every degree past
the distinguished degree `s` of the first, by its Gauss norm, when the second has smaller Gauss
norm or equal Gauss norm and distinguished degree at most `s`. -/
private theorem norm_coeff_add_mul_pow_lt_of_isDistinguished (hc : 0 < c)
    {s t : ℕ} (hs : IsDistinguished c s (f : PowerSeries R))
    (ht : IsDistinguished c t (g : PowerSeries R))
    (hle : gaussValuation hc g ≤ gaussValuation hc f)
    (hdeg : gaussValuation hc g = gaussValuation hc f → t ≤ s) {m : ℕ} (hm : s < m) :
    ‖((f : PowerSeries R) + g).coeff m‖ * c ^ m < (f : PowerSeries R).gaussNorm norm c := by
  refine (norm_coeff_add_mul_pow_le_max _ _ hc.le m).trans_lt
    (max_lt (hs.norm_coeff_mul_pow_lt m hm) ?_)
  rcases hle.lt_or_eq with hlt | heq
  · exact (PowerSeries.le_gaussNorm norm c _ ht.hasGaussNorm m).trans_lt hlt
  · rw [← coe_gaussValuation hc, ← heq, coe_gaussValuation]
    exact ht.norm_coeff_mul_pow_lt m ((hdeg heq).trans_lt hm)

/-- The distinguished degree of a sum of Gauss norm equal to that of the first summand is at
most that of the first summand, once the second is no larger in the lexicographic order. -/
private theorem distinguishedDegree_add_le (hc : 0 < c) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) (heq : gaussValuation hc (f + g) = gaussValuation hc f)
    (hle : gaussValuation hc g ≤ gaussValuation hc f)
    (hdeg : gaussValuation hc g = gaussValuation hc f →
      distinguishedDegree hc g ≤ distinguishedDegree hc f) :
    distinguishedDegree hc (f + g) ≤ distinguishedDegree hc f :=
  (isDistinguished_distinguishedDegree hc hfg).le_of_forall_lt fun m hm ↦ by
    rw [← coe_gaussValuation hc, heq, coe_gaussValuation, AddMemClass.coe_add]
    exact norm_coeff_add_mul_pow_lt_of_isDistinguished hc
      (isDistinguished_distinguishedDegree hc hf) (isDistinguished_distinguishedDegree hc hg)
      hle hdeg hm

/-- The lowest-dominant-degree analogue of `norm_coeff_add_mul_pow_lt_of_isDistinguished`: below
the lowest dominant degree `s` of the first series. -/
private theorem norm_coeff_add_mul_pow_lt_of_isLowestDominant (hc : 0 < c)
    {s t : ℕ} (hs : IsLowestDominant c s (f : PowerSeries R))
    (ht : IsLowestDominant c t (g : PowerSeries R))
    (hle : gaussValuation hc g ≤ gaussValuation hc f)
    (hdeg : gaussValuation hc g = gaussValuation hc f → s ≤ t) {m : ℕ} (hm : m < s) :
    ‖((f : PowerSeries R) + g).coeff m‖ * c ^ m < (f : PowerSeries R).gaussNorm norm c := by
  refine (norm_coeff_add_mul_pow_le_max _ _ hc.le m).trans_lt
    (max_lt (hs.norm_coeff_mul_pow_lt m hm) ?_)
  rcases hle.lt_or_eq with hlt | heq
  · exact (PowerSeries.le_gaussNorm norm c _ (hasGaussNorm_of_isRestricted g.property) m).trans_lt
      hlt
  · rw [← coe_gaussValuation hc, ← heq, coe_gaussValuation]
    exact ht.norm_coeff_mul_pow_lt m (hm.trans_le (hdeg heq))

/-- The lowest dominant degree of a sum of Gauss norm equal to that of the first summand is at
least that of the first summand, once the second is no larger in the order reversing lowest
dominant degrees. -/
private theorem lowestDominantDegree_le_add (hc : 0 < c) (hf : f ≠ 0) (hg : g ≠ 0)
    (hfg : f + g ≠ 0) (heq : gaussValuation hc (f + g) = gaussValuation hc f)
    (hle : gaussValuation hc g ≤ gaussValuation hc f)
    (hdeg : gaussValuation hc g = gaussValuation hc f →
      lowestDominantDegree hc f ≤ lowestDominantDegree hc g) :
    lowestDominantDegree hc f ≤ lowestDominantDegree hc (f + g) :=
  (isLowestDominant_lowestDominantDegree hc hfg).le_of_forall_lt fun m hm ↦ by
    rw [← coe_gaussValuation hc, heq, coe_gaussValuation, AddMemClass.coe_add]
    exact norm_coeff_add_mul_pow_lt_of_isLowestDominant hc
      (isLowestDominant_lowestDominantDegree hc hf) (isLowestDominant_lowestDominantDegree hc hg)
      hle hdeg hm

/-- **The Gauss valuation just above the radius `c`**: the valuation
`f ↦ (|f|_c, s)` on the ring of series restricted at `c`, with values in the lexicographically
ordered group `ℝ≥0ˣ ×ₗ ℤ` (written multiplicatively), where `s` is the distinguished degree of
`f`, the last degree in which its Gauss norm is attained.

It is the Gauss norm at a radius `c · γ` for an infinitesimal `γ > 1`: the weighted coefficient
`‖aₙ‖ (cγ)ⁿ` is largest in the last degree attaining `|f|_c`. It refines `gaussValuation`, which
it recovers by forgetting the second coordinate. -/
noncomputable def gaussValuationAbove (hc : 0 < c) :
    Valuation (PowerSeries.IsRestricted.subring (R := R) c)
      (WithZero (ℝ≥0ˣ ×ₗ Multiplicative ℤ)) :=
  lexValuation hc (fun f ↦ distinguishedDegree hc f)
    (by rw [distinguishedDegree_one, Nat.cast_zero])
    (fun f g hf hg ↦ by rw [distinguishedDegree_mul hc hf hg, Nat.cast_add])
    (fun f g hf hg hfg heq hle hdeg ↦ Nat.cast_le.mpr <|
      distinguishedDegree_add_le hc hf hg hfg heq hle fun h ↦ Nat.cast_le.mp (hdeg h))

/-- **The Gauss valuation just below the radius `c`**: the valuation
`f ↦ (|f|_c, -s)` on the ring of series restricted at `c`, with values in the lexicographically
ordered group `ℝ≥0ˣ ×ₗ ℤ` (written multiplicatively), where `s` is the lowest dominant degree of
`f`, the first degree in which its Gauss norm is attained.

It is the Gauss norm at a radius `c · γ` for an infinitesimal `γ < 1`: the weighted coefficient
`‖aₙ‖ (cγ)ⁿ` is largest in the first degree attaining `|f|_c`. It refines `gaussValuation`, which
it recovers by forgetting the second coordinate. -/
noncomputable def gaussValuationBelow (hc : 0 < c) :
    Valuation (PowerSeries.IsRestricted.subring (R := R) c)
      (WithZero (ℝ≥0ˣ ×ₗ Multiplicative ℤ)) :=
  lexValuation hc (fun f ↦ -(lowestDominantDegree hc f : ℤ))
    (by rw [lowestDominantDegree_one, Nat.cast_zero, neg_zero])
    (fun f g hf hg ↦ by rw [lowestDominantDegree_mul hc hf hg, Nat.cast_add, neg_add])
    (fun f g hf hg hfg heq hle hdeg ↦ neg_le_neg <| Nat.cast_le.mpr <|
      lowestDominantDegree_le_add hc hf hg hfg heq hle fun h ↦
        Nat.cast_le.mp (neg_le_neg_iff.mp (hdeg h)))

private theorem gaussValuationAbove_eq_lexValue (hc : 0 < c) :
    gaussValuationAbove hc f = lexValue hc (fun f ↦ (distinguishedDegree hc f : ℤ)) f :=
  (rfl)

private theorem gaussValuationBelow_eq_lexValue (hc : 0 < c) :
    gaussValuationBelow hc f = lexValue hc (fun f ↦ -(lowestDominantDegree hc f : ℤ)) f :=
  (rfl)

/-- The Gauss valuation just above `c` of a series distinguished of degree `s` is
`(|f|_c, s)`. -/
theorem gaussValuationAbove_eq_coe (hc : 0 < c) {s : ℕ}
    (hs : IsDistinguished c s (f : PowerSeries R)) {u : ℝ≥0ˣ}
    (hu : (u : ℝ≥0) = gaussValuation hc f) :
    gaussValuationAbove hc f =
      (toLex (u, Multiplicative.ofAdd (s : ℤ)) : ℝ≥0ˣ ×ₗ Multiplicative ℤ) := by
  rw [gaussValuationAbove_eq_lexValue, ← distinguishedDegree_eq hc hs]
  exact lexValue_eq_coe hc _ (fun h ↦ hs.ne_zero (by rw [h, ZeroMemClass.coe_zero])) hu

/-- The Gauss valuation just below `c` of a series with lowest dominant degree `s` is
`(|f|_c, -s)`. -/
theorem gaussValuationBelow_eq_coe (hc : 0 < c) {s : ℕ}
    (hs : IsLowestDominant c s (f : PowerSeries R)) {u : ℝ≥0ˣ}
    (hu : (u : ℝ≥0) = gaussValuation hc f) :
    gaussValuationBelow hc f =
      (toLex (u, Multiplicative.ofAdd (-(s : ℤ))) : ℝ≥0ˣ ×ₗ Multiplicative ℤ) := by
  rw [gaussValuationBelow_eq_lexValue, ← lowestDominantDegree_eq hc hs]
  exact lexValue_eq_coe hc _ (fun h ↦ hs.ne_zero (by rw [h, ZeroMemClass.coe_zero])) hu

/-- The Gauss valuation just above `c` vanishes only at zero. -/
@[simp]
theorem gaussValuationAbove_eq_zero_iff (hc : 0 < c) : gaussValuationAbove hc f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ by
    rw [gaussValuationAbove_eq_lexValue, lexValue_of_ne_zero hc _ hf] at h
    exact WithZero.coe_ne_zero h, fun h ↦ h ▸ map_zero _⟩

/-- The Gauss valuation just below `c` vanishes only at zero. -/
@[simp]
theorem gaussValuationBelow_eq_zero_iff (hc : 0 < c) : gaussValuationBelow hc f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by_contra fun hf ↦ by
    rw [gaussValuationBelow_eq_lexValue, lexValue_of_ne_zero hc _ hf] at h
    exact WithZero.coe_ne_zero h, fun h ↦ h ▸ map_zero _⟩

/-- **Comparison just above `c`.** For series distinguished of degrees `s` and `t`, the Gauss
valuation just above `c` compares Gauss norms first and then distinguished degrees. -/
theorem gaussValuationAbove_le_iff (hc : 0 < c) {s t : ℕ}
    (hs : IsDistinguished c s (f : PowerSeries R)) (ht : IsDistinguished c t (g : PowerSeries R)) :
    gaussValuationAbove hc f ≤ gaussValuationAbove hc g ↔
      gaussValuation hc f < gaussValuation hc g ∨
        gaussValuation hc f = gaussValuation hc g ∧ s ≤ t := by
  have hf : f ≠ 0 := fun h ↦ hs.ne_zero (by rw [h, ZeroMemClass.coe_zero])
  have hg : g ≠ 0 := fun h ↦ ht.ne_zero (by rw [h, ZeroMemClass.coe_zero])
  have := lexValue_le_lexValue_iff hc (fun f ↦ (distinguishedDegree hc f : ℤ)) hf hg
  rw [distinguishedDegree_eq hc hs, distinguishedDegree_eq hc ht, Nat.cast_le] at this
  rwa [gaussValuationAbove_eq_lexValue, gaussValuationAbove_eq_lexValue]

/-- **Comparison just below `c`.** For series with lowest dominant degrees `s` and `t`, the Gauss
valuation just below `c` compares Gauss norms first and then lowest dominant degrees, in the
reverse order. -/
theorem gaussValuationBelow_le_iff (hc : 0 < c) {s t : ℕ}
    (hs : IsLowestDominant c s (f : PowerSeries R))
    (ht : IsLowestDominant c t (g : PowerSeries R)) :
    gaussValuationBelow hc f ≤ gaussValuationBelow hc g ↔
      gaussValuation hc f < gaussValuation hc g ∨
        gaussValuation hc f = gaussValuation hc g ∧ t ≤ s := by
  have hf : f ≠ 0 := fun h ↦ hs.ne_zero (by rw [h, ZeroMemClass.coe_zero])
  have hg : g ≠ 0 := fun h ↦ ht.ne_zero (by rw [h, ZeroMemClass.coe_zero])
  have := lexValue_le_lexValue_iff hc (fun f ↦ -(lowestDominantDegree hc f : ℤ)) hf hg
  rw [lowestDominantDegree_eq hc hs, lowestDominantDegree_eq hc ht, neg_le_neg_iff,
    Nat.cast_le] at this
  rwa [gaussValuationBelow_eq_lexValue, gaussValuationBelow_eq_lexValue]

/-- The Gauss valuation just above `c` is strictly monotone in the Gauss norm: a strictly smaller
Gauss norm gives a strictly smaller value, whatever the distinguished degrees. -/
theorem gaussValuationAbove_lt_of_lt (hc : 0 < c)
    (h : gaussValuation hc f < gaussValuation hc g) :
    gaussValuationAbove hc f < gaussValuationAbove hc g := by
  have hg : gaussValuation hc g ≠ 0 := (pos_of_gt h).ne'
  obtain ⟨t, ht⟩ := exists_isDistinguished hc g.property
    (by simpa using (gaussValuation_eq_zero_iff hc).not.mp hg)
  rw [gaussValuationAbove_eq_coe hc ht (u := Units.mk0 _ hg) rfl, gaussValuationAbove_eq_lexValue]
  exact lexValue_lt_coe hc _ h _

/-- The Gauss valuation just below `c` is strictly monotone in the Gauss norm: a strictly smaller
Gauss norm gives a strictly smaller value, whatever the lowest dominant degrees. -/
theorem gaussValuationBelow_lt_of_lt (hc : 0 < c)
    (h : gaussValuation hc f < gaussValuation hc g) :
    gaussValuationBelow hc f < gaussValuationBelow hc g := by
  have hg : gaussValuation hc g ≠ 0 := (pos_of_gt h).ne'
  obtain ⟨t, ht⟩ := exists_isLowestDominant hc g.property
    (by simpa using (gaussValuation_eq_zero_iff hc).not.mp hg)
  rw [gaussValuationBelow_eq_coe hc ht (u := Units.mk0 _ hg) rfl, gaussValuationBelow_eq_lexValue]
  exact lexValue_lt_coe hc _ h _

/-- **Every monomial of `f` is at most `f` just above `c`.** The monomial `aₙ Xⁿ` of `f` has Gauss
norm `‖aₙ‖ cⁿ ≤ |f|_c`, and if the two agree then `n` is at most the distinguished degree of `f`,
the last degree in which `f` attains its Gauss norm. -/
theorem gaussValuationAbove_monomial_coeff_le (hc : 0 < c) (n : ℕ) :
    gaussValuationAbove hc ⟨PowerSeries.monomial n ((f : PowerSeries R).coeff n),
      PowerSeries.isRestricted_monomial c n _⟩ ≤ gaussValuationAbove hc f := by
  rcases eq_or_ne ((f : PowerSeries R).coeff n) 0 with ha | ha
  · -- the monomial with zero coefficient is the zero element of the restricted subring
    have h0 : (⟨PowerSeries.monomial n ((f : PowerSeries R).coeff n),
        PowerSeries.isRestricted_monomial c n _⟩ : PowerSeries.IsRestricted.subring (R := R) c) =
        0 :=
      Subtype.ext (by simp [ha])
    rw [h0, map_zero]
    exact zero_le
  obtain ⟨s, hs⟩ := exists_isDistinguished hc f.property fun h ↦ ha (by simp [h])
  have hm := isDistinguished_monomial hc ha n
  rw [gaussValuationAbove_le_iff hc hm hs, ← NNReal.coe_lt_coe, ← NNReal.coe_inj,
    coe_gaussValuation, coe_gaussValuation, ← hm.norm_coeff_mul_pow_eq,
    PowerSeries.coeff_monomial_same]
  -- the weighted coefficient `‖aₙ‖ cⁿ` attains the Gauss norm only up to the distinguished degree
  exact (PowerSeries.le_gaussNorm norm c _ (hasGaussNorm_of_isRestricted f.property)
      n).lt_or_eq.imp_right
    fun heq ↦ ⟨heq, not_lt.mp fun hsn ↦ (hs.norm_coeff_mul_pow_lt n hsn).ne heq⟩

/-- **Every monomial of `f` is at most `f` just below `c`.** The monomial `aₙ Xⁿ` of `f` has Gauss
norm `‖aₙ‖ cⁿ ≤ |f|_c`, and if the two agree then `n` is at least the lowest dominant degree of
`f`, the first degree in which `f` attains its Gauss norm. -/
theorem gaussValuationBelow_monomial_coeff_le (hc : 0 < c) (n : ℕ) :
    gaussValuationBelow hc ⟨PowerSeries.monomial n ((f : PowerSeries R).coeff n),
      PowerSeries.isRestricted_monomial c n _⟩ ≤ gaussValuationBelow hc f := by
  rcases eq_or_ne ((f : PowerSeries R).coeff n) 0 with ha | ha
  · -- the monomial with zero coefficient is the zero element of the restricted subring
    have h0 : (⟨PowerSeries.monomial n ((f : PowerSeries R).coeff n),
        PowerSeries.isRestricted_monomial c n _⟩ : PowerSeries.IsRestricted.subring (R := R) c) =
        0 :=
      Subtype.ext (by simp [ha])
    rw [h0, map_zero]
    exact zero_le
  obtain ⟨s, hs⟩ := exists_isLowestDominant hc f.property fun h ↦ ha (by simp [h])
  have hm := isLowestDominant_monomial hc ha n
  rw [gaussValuationBelow_le_iff hc hm hs, ← NNReal.coe_lt_coe, ← NNReal.coe_inj,
    coe_gaussValuation, coe_gaussValuation, ← hm.norm_coeff_mul_pow_eq,
    PowerSeries.coeff_monomial_same]
  -- the weighted coefficient `‖aₙ‖ cⁿ` attains the Gauss norm only from the lowest dominant degree
  exact (PowerSeries.le_gaussNorm norm c _ (hasGaussNorm_of_isRestricted f.property)
      n).lt_or_eq.imp_right
    fun heq ↦ ⟨heq, not_lt.mp fun hns ↦ (hs.norm_coeff_mul_pow_lt n hns).ne heq⟩

end LexValuation

end TauCeti.PowerSeries
