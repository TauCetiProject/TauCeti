/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PowerSeries.Log
public import TauCeti.RingTheory.PowerSeries.Entire.Basic
public import TauCeti.RingTheory.PowerSeries.GaussNorm
import Mathlib.Analysis.Normed.Ring.Finite
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.PowerSeries.WellKnown
import TauCeti.Analysis.Normed.Field.NatCast

/-!
# Power series on an open disc

A power series `f = ∑ aₙ Xⁿ` over a normed ring lies *on the open disc* of radius `R₀` when it is
restricted at every radius `0 < r < R₀`, that is, `‖aₙ‖ rⁿ → 0` for each such `r`. No condition
is imposed on the boundary circle `‖x‖ = R₀`: over a complete ultrametric ring such a series can
be summed at every `x` with `‖x‖ < R₀`, being restricted at a radius strictly between `‖x‖`
and `R₀`. These series form the coefficient algebra of analytic functions on an open disc. They
sit between the series restricted at the radius `R₀` and the entire series: a series restricted
at `R₀` lies on the open disc of radius `R₀` (`PowerSeries.IsRestricted.onOpenDisc`), and a
series is entire exactly when it lies on every open disc
(`PowerSeries.isEntire_iff_forall_onOpenDisc`). Mathlib's `FormalMultilinearSeries.radius`
measures the same growth for series of multilinear maps over a nontrivially normed field; here the
coefficients lie in an arbitrary normed ring, which may have nilpotents, and the series are native
power series carrying the restricted-series API.

The condition can equivalently be tested along any family of radii below `R₀` tending to `R₀`
(`PowerSeries.onOpenDisc_iff_of_tendsto`), for instance along a sequence, and it amounts to
bounded weighted coefficient norms at every smaller radius
(`PowerSeries.onOpenDisc_iff_forall_hasGaussNorm`). In particular, a series with bounded
coefficients lies on the open unit disc (`PowerSeries.onOpenDisc_of_bddAbove_norm_coeff`); this is
the inclusion of bounded-coefficient series into the open unit-disc algebra used in Iwasawa theory.

No ultrametric hypothesis is needed for the algebraic structure: products and Hasse derivatives
only lose an arbitrarily small amount of radius, which the open condition absorbs. Thus over any
normed ring the series on the open disc of radius `R₀` form a subring
`PowerSeries.OnOpenDisc.subring R R₀`, stable under Hasse derivatives and bounded coefficient
maps.

The geometric series `∑ aⁿ Xⁿ` lies on the open disc of radius `‖a‖⁻¹`
(`PowerSeries.onOpenDisc_mk_pow`), but for `a ≠ 0` and a multiplicative norm it is not
restricted at that radius (`TauCeti.PowerSeries.not_isRestricted_mk_pow`). Similarly,
over a nontrivial normed ring, `∑ Xⁿ` lies on the open unit disc without being restricted at the
radius `1`
(`PowerSeries.onOpenDisc_mk_one`, `TauCeti.PowerSeries.not_isRestricted_mk_one`). The series
`(1 + X)⁻¹ = ∑ (-1)ⁿ Xⁿ` lies on the open unit disc (`PowerSeries.onOpenDisc_mk_neg_one_pow`), so
`1 + X` is a unit there (`TauCeti.PowerSeries.OnOpenDisc.invOneAddX`). Over a normed
field of characteristic zero, the logarithm series `log (1 + X) = ∑ (-1) ^ (n + 1) Xⁿ / n` lies
on the open unit disc (`PowerSeries.onOpenDisc_log`).

## Main definitions

* `PowerSeries.OnOpenDisc`: `f` is restricted at every radius `0 < r < R₀`.
* `PowerSeries.OnOpenDisc.subring`: the subring of series on the open disc of radius `R₀`, with
  its coefficientwise module structures (`TauCeti.PowerSeries.OnOpenDisc.instModuleSubring`) for
  any scalar action compatible with left multiplication on `R`, and its `S`-algebra structures.
* `PowerSeries.OnOpenDisc.submodule`: the same series as an `R`-submodule of `R⟦X⟧`.
* `PowerSeries.OnOpenDisc.polynomialHom` and `TauCeti.PowerSeries.OnOpenDisc.polynomialAlgHom`:
  the inclusion of polynomials into series on the open disc.
* `TauCeti.PowerSeries.OnOpenDisc.radiusHom` and `TauCeti.PowerSeries.OnOpenDisc.radiusAlgHom`:
  restriction from an open disc of radius `R₀` to a smaller open disc of radius `R₁ ≤ R₀`.
* `TauCeti.PowerSeries.OnOpenDisc.invOneAddX`: the series `(1 + X)⁻¹ = ∑ (-1)ⁿ Xⁿ` as a unit of
  the ring of series on the open unit disc.
* `TauCeti.PowerSeries.OnOpenDisc.ofIsRestricted` and
  `TauCeti.PowerSeries.OnOpenDisc.ofIsRestrictedAlgHom`: inclusion of series restricted at `R₀`
  into series on the open disc of radius `R₀`.

## Main results

* `PowerSeries.OnOpenDisc.summable_norm_coeff_mul_pow`: the weighted coefficient norms
  `‖coeff n f‖ * t ^ n` are summable for `|t| < R₀`.
* `PowerSeries.OnOpenDisc.summable_norm_coeff_mul_pow'` and
  `PowerSeries.OnOpenDisc.summable_coeff_mul_pow`: absolute summability at points inside the
  disc, and summability when the coefficient ring is complete.
* `PowerSeries.OnOpenDisc.isRestricted`: a series on the open disc of radius `R₀` is restricted
  at every radius `r` with `|r| < R₀`; `PowerSeries.OnOpenDisc.isRestricted_max` is the form for
  the larger of two radii below `R₀`, one of them nonnegative.
* `PowerSeries.onOpenDisc_iff_of_tendsto`: the condition can be tested along radii tending
  to `R₀` from below.
* `PowerSeries.onOpenDisc_iff_forall_hasGaussNorm`: the condition amounts to bounded weighted
  coefficient norms at every smaller radius.
* `PowerSeries.HasGaussNorm.onOpenDisc`: bounded weighted coefficients at `R₀` give a series on
  the open disc of radius `R₀`; `PowerSeries.onOpenDisc_of_bddAbove_norm_coeff` is the case
  `R₀ = 1`.
* `PowerSeries.IsRestricted.onOpenDisc` and `PowerSeries.isEntire_iff_forall_onOpenDisc`: the
  comparisons with restricted and entire series.
* `PowerSeries.OnOpenDisc.add`, `PowerSeries.OnOpenDisc.mul`, `PowerSeries.onOpenDisc_coe` and
  their companions: these series form a subring containing the polynomials.
* `PowerSeries.OnOpenDisc.smul_of_tower`: the condition is preserved by any scalar action on the
  coefficients compatible with left multiplication.
* `PowerSeries.OnOpenDisc.hasseDeriv`, `PowerSeries.OnOpenDisc.derivative` and
  `PowerSeries.OnOpenDisc.map`: the condition is preserved by Hasse derivatives and bounded
  coefficient maps.
* `PowerSeries.OnOpenDisc.rescale`: if `f(X)` lies on the open disc of radius `‖a‖ * R₀`, then
  `f(aX)` lies on the open disc of radius `R₀`.
* `PowerSeries.onOpenDisc_log`: over a normed field of characteristic zero, `log (1 + X)` lies on
  the open unit disc.

## References

* P. Colmez, *Fonctions d'une variable p-adique*, Astérisque 330 (2010), 13–59.
-/

public section

namespace PowerSeries

open Filter
open scoped Topology

section NormedRing

variable {R : Type*} [NormedRing R] {R₀ R₁ : ℝ} {f g : R⟦X⟧}

/-- A power series `f = ∑ aₙ Xⁿ` lies *on the open disc* of radius `R₀` when it is restricted at
every radius `0 < r < R₀`, that is, `‖aₙ‖ rⁿ → 0` for each such `r`. -/
def OnOpenDisc (R₀ : ℝ) (f : R⟦X⟧) : Prop :=
  ∀ r : ℝ, 0 < r → r < R₀ → f.IsRestricted r

/-- A series lies on the open disc of radius `R₀` exactly when it is restricted at every radius
`0 < r < R₀`. -/
theorem onOpenDisc_iff : f.OnOpenDisc R₀ ↔ ∀ r : ℝ, 0 < r → r < R₀ → f.IsRestricted r :=
  Iff.rfl

/-- A series on the open disc of radius `R₀` is restricted at every radius `r` with `|r| < R₀`. -/
theorem OnOpenDisc.isRestricted (hf : f.OnOpenDisc R₀) {r : ℝ} (hr : |r| < R₀) :
    f.IsRestricted r := by
  obtain ⟨s, hrs, hsR⟩ := exists_between hr
  have hs : 0 < s := (abs_nonneg r).trans_lt hrs
  exact TauCeti.PowerSeries.isRestricted_of_abs_le (hf s hs hsR)
    (hrs.le.trans_eq (abs_of_pos hs).symm)

/-- A series on the open disc of radius `R₀` is restricted at the larger of a nonnegative radius
`s < R₀` and a radius `t < R₀`. -/
theorem OnOpenDisc.isRestricted_max (hf : f.OnOpenDisc R₀) {s t : ℝ} (hs : 0 ≤ s)
    (hsR : s < R₀) (htR : t < R₀) : f.IsRestricted (max s t) :=
  hf.isRestricted (by rw [abs_of_nonneg (le_max_of_le_left hs)]; exact max_lt hsR htR)

/-- Inside its open disc, the weighted coefficient norms of a power series are summable.
No completeness or ultrametric hypothesis is needed. -/
theorem OnOpenDisc.summable_norm_coeff_mul_pow (hf : f.OnOpenDisc R₀) {t : ℝ}
    (ht : |t| < R₀) : Summable fun n ↦ ‖coeff n f‖ * t ^ n := by
  obtain ⟨s, hts, hsR⟩ := exists_between ht
  have hs : 0 < s := (abs_nonneg t).trans_lt hts
  exact (hf s hs hsR).summable_norm_coeff_mul_pow (by rwa [abs_of_pos hs])

/-- A series on an open disc is absolutely summable at every point inside the disc. -/
theorem OnOpenDisc.summable_norm_coeff_mul_pow' (hf : f.OnOpenDisc R₀) {t : R}
    (ht : ‖t‖ < R₀) : Summable fun n ↦ ‖coeff n f * t ^ n‖ := by
  -- In a general normed ring the power bound holds only in positive degree.
  rw [← summable_nat_add_iff 1]
  refine ((summable_nat_add_iff 1).mpr
    (hf.summable_norm_coeff_mul_pow (t := ‖t‖) (by simpa using ht))).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun n ↦ ?_
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (norm_pow_le' t n.succ_pos) (norm_nonneg _))

/-- Over a complete normed ring, a series on an open disc is summable at every point
inside the disc. -/
theorem OnOpenDisc.summable_coeff_mul_pow [CompleteSpace R] (hf : f.OnOpenDisc R₀) {t : R}
    (ht : ‖t‖ < R₀) : Summable fun n ↦ coeff n f * t ^ n :=
  (hf.summable_norm_coeff_mul_pow' ht).of_norm

/-- For a nonpositive radius `R₀` the open disc is empty, and every series lies on it. -/
theorem onOpenDisc_of_nonpos (h : R₀ ≤ 0) (f : R⟦X⟧) : f.OnOpenDisc R₀ :=
  fun _ hr hrR ↦ absurd (hr.trans hrR) h.not_gt

/-- A series on an open disc lies on every smaller open disc. -/
theorem OnOpenDisc.mono (hf : f.OnOpenDisc R₀) (h : R₁ ≤ R₀) : f.OnOpenDisc R₁ :=
  fun r hr hrR ↦ hf r hr (hrR.trans_le h)

/-- The condition of lying on the open disc of radius `R₀` can be tested along any family of
radii `ρ i` with `|ρ i| < R₀` tending to `R₀`, for instance along a sequence. In particular it
does not depend on the choice of such a family. -/
theorem onOpenDisc_iff_of_tendsto {ι : Type*} {l : Filter ι} [l.NeBot] {ρ : ι → ℝ}
    (hρ : ∀ i, |ρ i| < R₀) (hlim : Tendsto ρ l (𝓝 R₀)) :
    f.OnOpenDisc R₀ ↔ ∀ i, f.IsRestricted (ρ i) := by
  refine ⟨fun hf i ↦ hf.isRestricted (hρ i), fun hf r hr hrR ↦ ?_⟩
  obtain ⟨i, hi⟩ := (hlim.eventually (lt_mem_nhds hrR)).exists
  exact TauCeti.PowerSeries.isRestricted_of_abs_le (hf i)
    ((abs_of_pos hr).trans_le (hi.le.trans (le_abs_self _)))

/-- A series restricted at the radius `R₀` lies on the open disc of radius `R₀`. -/
theorem IsRestricted.onOpenDisc (hf : f.IsRestricted R₀) : f.OnOpenDisc R₀ :=
  fun r hr hrR ↦ TauCeti.PowerSeries.isRestricted_of_abs_le hf
    (by rw [abs_of_pos hr, abs_of_pos (hr.trans hrR)]; exact hrR.le)

/-- A series whose weighted coefficient norms `‖aₙ‖ R₀ⁿ` are bounded lies on the open disc of
radius `R₀`. -/
theorem HasGaussNorm.onOpenDisc (hf : f.HasGaussNorm norm R₀) : f.OnOpenDisc R₀ :=
  fun _ hr hrR ↦ hf.isRestricted_of_abs_lt ((abs_of_pos hr).trans_lt hrR)

/-- A series lies on the open disc of radius `R₀` exactly when its weighted coefficient norms are
bounded at every radius `0 < r < R₀`. -/
theorem onOpenDisc_iff_forall_hasGaussNorm :
    f.OnOpenDisc R₀ ↔ ∀ r : ℝ, 0 < r → r < R₀ → f.HasGaussNorm norm r := by
  refine ⟨fun hf r hr hrR ↦ TauCeti.PowerSeries.hasGaussNorm_of_isRestricted (hf r hr hrR),
    fun hf r hr hrR ↦ ?_⟩
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  exact (hf s (hr.trans hrs) hsR).isRestricted_of_abs_lt ((abs_of_pos hr).trans_lt hrs)

/-- A series with bounded coefficients lies on the open unit disc. -/
theorem onOpenDisc_of_bddAbove_norm_coeff (hf : BddAbove (Set.range fun n ↦ ‖coeff n f‖)) :
    f.OnOpenDisc 1 :=
  HasGaussNorm.onOpenDisc (by simpa only [HasGaussNorm, one_pow, mul_one] using hf)

/-- An entire series lies on every open disc. -/
theorem IsEntire.onOpenDisc (hf : f.IsEntire) (R₀ : ℝ) : f.OnOpenDisc R₀ :=
  fun r _ _ ↦ hf.isRestricted r

/-- A series is entire exactly when it lies on every open disc. -/
theorem isEntire_iff_forall_onOpenDisc : f.IsEntire ↔ ∀ R₀ : ℝ, f.OnOpenDisc R₀ := by
  refine ⟨fun hf R₀ ↦ hf.onOpenDisc R₀, fun hf ↦ isEntire_iff_forall_pos.mpr fun r hr ↦ ?_⟩
  exact hf (r + 1) r hr (lt_add_one r)

/-- The zero series lies on every open disc. -/
@[simp]
theorem onOpenDisc_zero : (0 : R⟦X⟧).OnOpenDisc R₀ :=
  isEntire_zero.onOpenDisc R₀

/-- The constant series `1` lies on every open disc. -/
@[simp]
theorem onOpenDisc_one : (1 : R⟦X⟧).OnOpenDisc R₀ :=
  isEntire_one.onOpenDisc R₀

/-- Constant series lie on every open disc. -/
@[simp]
theorem onOpenDisc_C (a : R) : (C a).OnOpenDisc R₀ :=
  (isEntire_C a).onOpenDisc R₀

/-- Monomials lie on every open disc. -/
@[simp]
theorem onOpenDisc_monomial (n : ℕ) (a : R) : (monomial n a).OnOpenDisc R₀ :=
  (isEntire_monomial n a).onOpenDisc R₀

/-- The variable `X` lies on every open disc. -/
@[simp]
theorem onOpenDisc_X : (X : R⟦X⟧).OnOpenDisc R₀ :=
  isEntire_X.onOpenDisc R₀

/-- Every polynomial lies on every open disc. -/
@[simp]
theorem onOpenDisc_coe (p : Polynomial R) : (p : R⟦X⟧).OnOpenDisc R₀ :=
  (isEntire_coe p).onOpenDisc R₀

/-- A sum of series on an open disc lies on that disc. -/
theorem OnOpenDisc.add (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) : (f + g).OnOpenDisc R₀ :=
  fun r hr hrR ↦ (hf r hr hrR).add (hg r hr hrR)

/-- The negative of a series on an open disc lies on that disc. -/
theorem OnOpenDisc.neg (hf : f.OnOpenDisc R₀) : (-f).OnOpenDisc R₀ :=
  fun r hr hrR ↦ (hf r hr hrR).neg

/-- A difference of series on an open disc lies on that disc. -/
theorem OnOpenDisc.sub (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) : (f - g).OnOpenDisc R₀ :=
  fun r hr hrR ↦ (hf r hr hrR).sub (hg r hr hrR)

/-- A scalar multiple `a • f` of a series on an open disc lies on that disc. -/
theorem OnOpenDisc.smul (a : R) (hf : f.OnOpenDisc R₀) : (a • f).OnOpenDisc R₀ :=
  fun r hr hrR ↦ (hf r hr hrR).smul a

/-- A scalar action on the coefficients compatible with left multiplication preserves the
open-disc condition. -/
theorem OnOpenDisc.smul_of_tower {S : Type*} [Semiring S] [Module S R] [IsScalarTower S R R]
    (s : S) (hf : f.OnOpenDisc R₀) : (s • f).OnOpenDisc R₀ := by
  have heq : s • f = (s • (1 : R)) • f := by
    ext n
    simp
  exact heq ▸ hf.smul (s • (1 : R))

/-- A finite sum of series on an open disc lies on that disc. -/
theorem OnOpenDisc.sum {ι : Type*} {s : Finset ι} {f : ι → R⟦X⟧}
    (hf : ∀ i ∈ s, (f i).OnOpenDisc R₀) : (∑ i ∈ s, f i).OnOpenDisc R₀ :=
  fun r hr hrR ↦ MvPowerSeries.IsRestricted.sum fun i hi ↦ hf i hi r hr hrR

/-- A product of series on an open disc lies on that disc. Over a general normed ring, the
product of two series restricted at a radius `s` is only restricted at the radii below `s`; the
open condition provides such an `s` between `r` and `R₀`. -/
theorem OnOpenDisc.mul (hf : f.OnOpenDisc R₀) (hg : g.OnOpenDisc R₀) : (f * g).OnOpenDisc R₀ := by
  intro r hr hrR
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := hr.trans hrs
  exact (hf s hs hsR).mul_of_abs_lt (hg s hs hsR) (by rwa [abs_of_pos hr, abs_of_pos hs])

/-- A power of a series on an open disc lies on that disc. -/
theorem OnOpenDisc.pow (hf : f.OnOpenDisc R₀) (n : ℕ) : (f ^ n).OnOpenDisc R₀ := by
  induction n with
  | zero => simp
  | succ n hn => simpa [pow_succ] using hn.mul hf

/-- Hasse derivatives of a series on an open disc lie on that disc. -/
theorem OnOpenDisc.hasseDeriv (hf : f.OnOpenDisc R₀) (k : ℕ) :
    (PowerSeries.hasseDeriv k f).OnOpenDisc R₀ := by
  intro r hr hrR
  obtain ⟨s, hrs, hsR⟩ := exists_between hrR
  have hs : 0 < s := hr.trans hrs
  exact (hf s hs hsR).hasseDeriv_of_abs_lt (by rwa [abs_of_pos hr, abs_of_pos hs]) k

/-- A bounded ring homomorphism `φ`, `‖φ x‖ ≤ C ‖x‖`, maps series on an open disc to series on
that disc coefficientwise. -/
theorem OnOpenDisc.map {S : Type*} [NormedRing S] (hf : f.OnOpenDisc R₀) (φ : R →+* S) {C : ℝ}
    (hφ : ∀ x, ‖φ x‖ ≤ C * ‖x‖) : (map φ f).OnOpenDisc R₀ :=
  -- `PowerSeries.map φ` is `MvPowerSeries.map φ` in the single variable `Unit`, and
  -- `MvPowerSeries.map φ f` is definitionally `fun t ↦ φ (coeff t f)`, the series that
  -- `isRestricted_map` shows to be restricted.
  fun r hr hrR ↦ MvPowerSeries.isRestricted_map _ φ hφ (hf r hr hrR)

/-- The geometric series `∑ aⁿ Xⁿ` lies on the open disc of radius `‖a‖⁻¹`: at a radius
`r < ‖a‖⁻¹`, its weighted coefficient norms are bounded by `(‖a‖ r)ⁿ` from `n = 1` on. -/
theorem onOpenDisc_mk_pow (a : R) : (mk fun n ↦ a ^ n).OnOpenDisc ‖a‖⁻¹ := by
  intro r hr hra
  have ha : 0 < ‖a‖ := inv_pos.mp (hr.trans hra)
  have har : ‖a‖ * r < 1 :=
    calc ‖a‖ * r < ‖a‖ * ‖a‖⁻¹ := by gcongr
      _ = 1 := mul_inv_cancel₀ ha.ne'
  rw [isRestricted_iff']
  refine squeeze_zero' (.of_forall fun n ↦ by positivity) ?_
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) har)
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [coeff_mk, mul_pow]
  exact mul_le_mul_of_nonneg_right (norm_pow_le' a hn) (by positivity)

/-- The series `∑ Xⁿ` lies on the open unit disc, its coefficients being bounded. -/
theorem onOpenDisc_mk_one : (mk 1 : R⟦X⟧).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨‖(1 : R)‖, by simp [upperBounds]⟩

/-- The series `(1 + X)⁻¹ = ∑ (-1)ⁿ Xⁿ` lies on the open unit disc, its coefficients being
bounded. -/
theorem onOpenDisc_mk_neg_one_pow : (mk fun n ↦ (-1 : R) ^ n).OnOpenDisc 1 :=
  onOpenDisc_of_bddAbove_norm_coeff ⟨‖(1 : R)‖, by
    rintro _ ⟨n, rfl⟩
    rcases neg_one_pow_eq_or R n with h | h <;> simp [h]⟩

variable (R) in
/-- The power series on the open disc of radius `R₀` form a subring. -/
protected noncomputable def OnOpenDisc.subring (R₀ : ℝ) : Subring R⟦X⟧ where
  carrier := {f | f.OnOpenDisc R₀}
  zero_mem' := onOpenDisc_zero
  one_mem' := onOpenDisc_one
  add_mem' := fun hf hg ↦ hf.add hg
  mul_mem' := fun hf hg ↦ hf.mul hg
  neg_mem' := fun hf ↦ hf.neg

/-- Membership in the subring of series on the open disc of radius `R₀` is lying on that disc. -/
@[simp]
theorem OnOpenDisc.mem_subring : f ∈ OnOpenDisc.subring R R₀ ↔ f.OnOpenDisc R₀ :=
  Iff.rfl

variable (R) in
/-- The power series on the open disc of radius `R₀`, as an `R`-submodule of the formal power
series. -/
protected noncomputable def OnOpenDisc.submodule (R₀ : ℝ) : Submodule R R⟦X⟧ where
  toAddSubmonoid := (OnOpenDisc.subring R R₀).toAddSubmonoid
  smul_mem' a _ hf := OnOpenDisc.mem_subring.2 ((OnOpenDisc.mem_subring.1 hf).smul a)

/-- Membership in the submodule of series on the open disc of radius `R₀` is lying on that disc. -/
@[simp]
theorem OnOpenDisc.mem_submodule : f ∈ OnOpenDisc.submodule R R₀ ↔ f.OnOpenDisc R₀ :=
  OnOpenDisc.mem_subring

/-- The inclusion of polynomials into series on the open disc. -/
noncomputable def OnOpenDisc.polynomialHom : Polynomial R →+* OnOpenDisc.subring R R₀ :=
  Polynomial.coeToPowerSeries.ringHom.codRestrict _ fun p ↦
    OnOpenDisc.mem_subring.mpr (onOpenDisc_coe p)

/-- Polynomial inclusion has the usual underlying formal power series. -/
@[simp]
theorem OnOpenDisc.coe_polynomialHom (p : Polynomial R) :
    (OnOpenDisc.polynomialHom (R₀ := R₀) p : R⟦X⟧) = p :=
  RingHom.codRestrict_apply _ _ _ p

/-- The inclusion of polynomials into series on an open disc is injective at every radius. -/
theorem OnOpenDisc.polynomialHom_injective :
    Function.Injective (OnOpenDisc.polynomialHom (R := R) (R₀ := R₀)) := by
  intro p q h
  apply Polynomial.coe_injective R
  simpa only [OnOpenDisc.coe_polynomialHom] using
    congrArg (fun f : OnOpenDisc.subring R R₀ ↦ (f : R⟦X⟧)) h

variable (R) in
/-- The subring of series on the open disc of radius `R₀` shrinks as `R₀` grows. -/
theorem OnOpenDisc.subring_antitone : Antitone (OnOpenDisc.subring R) :=
  fun _ _ h _ hf ↦ OnOpenDisc.mono hf h

/-- Entire series lie in the subring of series on every open disc. -/
theorem IsEntire.subring_le_onOpenDiscSubring (R₀ : ℝ) :
    IsEntire.subring R ≤ OnOpenDisc.subring R R₀ :=
  fun _ hf ↦ (IsEntire.mem_subring.mp hf).onOpenDisc R₀

/-- Over an ultrametric ring, the subring of series restricted at `R₀` lies in the subring of
series on the open disc of radius `R₀`. -/
theorem IsRestricted.subring_le_onOpenDiscSubring [IsUltrametricDist R] (R₀ : ℝ) :
    IsRestricted.subring R₀ ≤ OnOpenDisc.subring R R₀ :=
  fun _ hf ↦ IsRestricted.onOpenDisc hf

end NormedRing

section NormedCommRing

variable {R : Type*} [NormedCommRing R] {R₀ : ℝ} {f : R⟦X⟧}

/-- The derivative of a series on an open disc lies on that disc. -/
theorem OnOpenDisc.derivative (hf : f.OnOpenDisc R₀) : (d⁄dX f).OnOpenDisc R₀ := by
  rw [← hasseDeriv_one_apply]
  exact hf.hasseDeriv 1

/-- **Rescaling changes the radius of the disc.** If `f(X)` lies on the open disc of radius
`‖a‖ * R₀`, then `f(aX)` lies on the open disc of radius `R₀`. For `a = 0` the series `f(0 · X)`
is the constant `f(0)`, which lies on every open disc. -/
theorem OnOpenDisc.rescale {a : R} (hf : f.OnOpenDisc (‖a‖ * R₀)) :
    (rescale a f).OnOpenDisc R₀ := by
  intro r hr hrR
  rcases (norm_nonneg a).eq_or_lt with ha | ha
  · obtain rfl : a = 0 := norm_eq_zero.mp ha.symm
    rw [rescale_zero_apply]
    exact onOpenDisc_C _ r hr hrR
  · exact (hf.isRestricted (by rw [abs_of_pos (by positivity)]; gcongr)).rescale

end NormedCommRing

section NormedField

variable {K : Type*} [NormedField K] [CharZero K]

/-- The coefficients `(-1) ^ (n + 1) / n` of `log (1 + X)` are dominated by `‖1 / n‖`. -/
theorem norm_coeff_log_le (n : ℕ) : ‖coeff n (log K)‖ ≤ ‖(n : K)⁻¹‖ := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp
  · simp [coeff_log, hn, div_eq_mul_inv]

omit [CharZero K] in
/-- A series whose coefficient norms are bounded by the norms of inverse natural numbers
lies on the open unit disc. -/
theorem onOpenDisc_one_of_norm_coeff_le {f : K⟦X⟧}
    (h : ∀ n, ‖coeff n f‖ ≤ ‖(n : K)⁻¹‖) : f.OnOpenDisc 1 := by
  obtain ⟨p, hp⟩ := CharP.exists K
  rcases CharP.char_is_prime_or_zero K p with hprime | rfl
  · -- In positive characteristic every nonzero natural number has norm `1`.
    have : Fact p.Prime := ⟨hprime⟩
    refine onOpenDisc_of_bddAbove_norm_coeff ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine (h n).trans ?_
    rw [norm_inv]
    by_cases hn : (n : K) = 0
    · simp [hn]
    · have hn' : (n : ZMod p) ≠ 0 := fun h0 ↦ hn (by
        rw [← map_natCast (ZMod.castHom (dvd_refl p) K) n, h0, map_zero])
      have hpow : (n : K) ^ (p - 1) = 1 := by
        simpa using congrArg (ZMod.castHom (dvd_refl p) K) (ZMod.pow_card_sub_one_eq_one hn')
      have hnorm : ‖(n : K)‖ = 1 :=
        (isOfFinOrder_iff_pow_eq_one.mpr
          ⟨p - 1, Nat.sub_pos_of_lt hprime.one_lt, hpow⟩).norm_eq_one
      simp [hnorm]
  · have : CharZero K := (CharP.charP_zero_iff_charZero K).mp hp
    refine onOpenDisc_iff.mpr fun r hr hr1 ↦ ?_
    rw [isRestricted_iff']
    exact squeeze_zero (fun n ↦ by positivity)
      (fun n ↦ mul_le_mul_of_nonneg_right (h n) (pow_nonneg hr.le n))
      (NormedField.tendsto_norm_inv_natCast_mul_pow K hr.le hr1)

omit [CharZero K] in
/-- A series whose coefficients of positive degree `n` are dominated by `a / n`, for a fixed scalar
`a`, lies on the open unit disc. -/
theorem onOpenDisc_one_of_norm_coeff_le_norm_mul {f : K⟦X⟧} (a : K)
    (h : ∀ n, n ≠ 0 → ‖coeff n f‖ ≤ ‖a * (n : K)⁻¹‖) : f.OnOpenDisc 1 := by
  -- Away from its constant term, `f` is `a` times a series with coefficients dominated by `1 / n`.
  let g : K⟦X⟧ := mk fun n ↦ if n = 0 then 0 else a⁻¹ * coeff n f
  have hg : g.OnOpenDisc 1 := onOpenDisc_one_of_norm_coeff_le fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp [g]
    rcases eq_or_ne a 0 with rfl | ha
    · simp [g]
    simp only [g, coeff_mk, hn, ite_false, norm_mul, norm_inv]
    rw [inv_mul_le_iff₀ (norm_pos_iff.2 ha), ← norm_inv, ← norm_mul]
    exact h n hn
  have heq : f = C (constantCoeff f) + a • g := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [map_add, coeff_smul, coeff_zero_C, coeff_mk, ite_eq_left rfl, smul_zero, add_zero,
        coeff_zero_eq_constantCoeff_apply]
    rcases eq_or_ne a 0 with rfl | ha
    · simpa [coeff_C, hn] using h n hn
    · simp [g, coeff_C, hn, ha]
  rw [heq]
  exact (onOpenDisc_C _).add (hg.smul a)

/-- Over a normed field of characteristic zero, the logarithm series `log (1 + X)` lies on the
open unit disc. -/
theorem onOpenDisc_log : (log K).OnOpenDisc 1 :=
  onOpenDisc_one_of_norm_coeff_le norm_coeff_log_le

end NormedField

end PowerSeries

open PowerSeries

namespace TauCeti.PowerSeries.OnOpenDisc

section NormedRing

variable {R : Type*} [NormedRing R] {R₀ R₁ R₂ : ℝ}

/-- Over any normed ring, a scalar action on the coefficients compatible with left
multiplication (for instance `R` acting on itself) makes the series on the open disc of radius
`R₀` a module under coefficientwise scalar multiplication. -/
noncomputable instance instModuleSubring {S : Type*} [Semiring S] [Module S R]
    [IsScalarTower S R R] : Module S (OnOpenDisc.subring R R₀) where
  smul s f := ⟨s • (f : R⟦X⟧),
    OnOpenDisc.mem_subring.mpr ((OnOpenDisc.mem_subring.mp f.property).smul_of_tower s)⟩
  one_smul f := Subtype.ext (one_smul S (f : R⟦X⟧))
  mul_smul s t f := Subtype.ext (mul_smul s t (f : R⟦X⟧))
  smul_zero s := Subtype.ext (smul_zero s)
  smul_add s f g := Subtype.ext (smul_add s (f : R⟦X⟧) g)
  add_smul s t f := Subtype.ext (add_smul s t (f : R⟦X⟧))
  zero_smul f := Subtype.ext (zero_smul S (f : R⟦X⟧))

/-- Scalars act on open-disc series as on their underlying formal power series. -/
@[simp]
theorem coe_smul {S : Type*} [Semiring S] [Module S R] [IsScalarTower S R R] (s : S)
    (f : OnOpenDisc.subring R R₀) :
    ((s • f : OnOpenDisc.subring R R₀) : R⟦X⟧) = s • (f : R⟦X⟧) := (rfl)

/-- Scalar towers on the coefficients induce scalar towers on open-disc power series. -/
instance instIsScalarTowerSubring {S T : Type*} [Semiring S] [Semiring T] [Module S R]
    [Module T R] [IsScalarTower S R R] [IsScalarTower T R R] [SMul S T] [IsScalarTower S T R] :
    IsScalarTower S T (OnOpenDisc.subring R R₀) where
  smul_assoc s t f := Subtype.ext (smul_assoc s t (f : R⟦X⟧))

/-- An algebra structure on the coefficients induces one on series on an open disc through
constant series. Scalars act through `instModuleSubring`, as on the ambient formal series, and
neither commutativity nor an ultrametric norm on `R` is needed. -/
noncomputable instance instAlgebraSubring {S : Type*} [CommSemiring S] [Algebra S R] :
    Algebra S (OnOpenDisc.subring R R₀) where
  algebraMap := (algebraMap S R⟦X⟧).codRestrict _ fun s ↦ OnOpenDisc.mem_subring.mpr <| by
    rw [PowerSeries.algebraMap_apply]
    exact onOpenDisc_C _
  commutes' s f := Subtype.ext <| by
    simpa only [Subring.coe_mul, RingHom.codRestrict_apply] using
      Algebra.commutes s (f : R⟦X⟧)
  smul_def' s f := Subtype.ext <| by
    rw [coe_smul, Subring.coe_mul, RingHom.codRestrict_apply]
    convert Algebra.smul_def s (f : R⟦X⟧) using 1

/-- A scalar maps to the constant open-disc series of its image in the coefficient ring. -/
@[simp]
theorem coe_algebraMap {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    (algebraMap S (OnOpenDisc.subring R R₀) s : R⟦X⟧) = C (algebraMap S R s) := by
  calc
    _ = algebraMap S R⟦X⟧ s := (rfl)
    _ = _ := PowerSeries.algebraMap_apply

/-- The algebra map into open-disc power series sends a scalar `s` to the constant polynomial
`Polynomial.C (algebraMap S R s)`, over any (possibly noncommutative) normed ring `R`. -/
theorem algebraMap_eq_polynomialHom_C {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    algebraMap S (OnOpenDisc.subring R R₀) s =
      OnOpenDisc.polynomialHom (Polynomial.C (algebraMap S R s)) :=
  Subtype.ext (by simp)

/-- Coefficient scalar multiplication associates with multiplication of open-disc power series. -/
instance instIsScalarTowerSelfSubring :
    IsScalarTower R (OnOpenDisc.subring R R₀) (OnOpenDisc.subring R R₀) where
  smul_assoc r f g := Subtype.ext (by simp [smul_eq_mul, PowerSeries.smul_eq_C_mul, mul_assoc])

-- `instModuleSubring` and `instAlgebraSubring` introduce no diamond with `ℕ`, `ℤ`, or
-- `Algebra.toModule`.
example :
    (AddCommMonoid.toNatModule : Module ℕ (OnOpenDisc.subring R R₀)) = instModuleSubring :=
  rfl

example : AddCommGroup.toIntModule (OnOpenDisc.subring R R₀) = instModuleSubring :=
  rfl

example {S : Type*} [CommSemiring S] [Algebra S R] :
    (Algebra.toModule : Module S (OnOpenDisc.subring R R₀)) = instModuleSubring := by
  with_reducible_and_instances rfl

/-- Restriction of series from an open disc of radius `R₀` to a smaller open disc of radius
`R₁ ≤ R₀`. -/
noncomputable def radiusHom (h : R₁ ≤ R₀) :
    OnOpenDisc.subring R R₀ →+* OnOpenDisc.subring R R₁ :=
  Subring.inclusion (OnOpenDisc.subring_antitone R h)

/-- `radiusHom` leaves the underlying formal power series unchanged. -/
@[simp]
theorem coe_radiusHom (h : R₁ ≤ R₀) (f : OnOpenDisc.subring R R₀) :
    (radiusHom h f : R⟦X⟧) = f :=
  Subring.coe_inclusion _ f

/-- Radius restriction on open discs is injective. -/
theorem radiusHom_injective (h : R₁ ≤ R₀) :
    Function.Injective (radiusHom (R := R) h) :=
  Subring.inclusion_injective _

/-- Restricting an open disc to itself is the identity. -/
@[simp]
theorem radiusHom_self : radiusHom (R := R) (le_refl R₀) = RingHom.id _ :=
  RingHom.ext fun _ ↦ Subtype.ext (by simp)

/-- Radius restrictions compose transitively. -/
theorem radiusHom_comp_radiusHom (h₁ : R₁ ≤ R₀) (h₂ : R₂ ≤ R₁) :
    (radiusHom (R := R) h₂).comp (radiusHom h₁) = radiusHom (h₂.trans h₁) :=
  RingHom.ext fun _ ↦ Subtype.ext (by simp)

/-- Applying two open-disc radius restrictions in turn restricts directly. -/
@[simp]
theorem radiusHom_radiusHom (h₁ : R₁ ≤ R₀) (h₂ : R₂ ≤ R₁) (f : OnOpenDisc.subring R R₀) :
    radiusHom h₂ (radiusHom h₁ f) = radiusHom (h₂.trans h₁) f :=
  DFunLike.congr_fun (radiusHom_comp_radiusHom h₁ h₂) f

/-- Radius restriction commutes with the inclusion of polynomials. -/
@[simp]
theorem radiusHom_polynomialHom (h : R₁ ≤ R₀) (p : Polynomial R) :
    radiusHom h (OnOpenDisc.polynomialHom p) = OnOpenDisc.polynomialHom p :=
  Subtype.ext (by simp)

/-- Radius restriction fixes scalar constants from any base algebra. -/
@[simp]
theorem radiusHom_algebraMap {S : Type*} [CommSemiring S] [Algebra S R] (h : R₁ ≤ R₀) (s : S) :
    radiusHom h (algebraMap S (OnOpenDisc.subring R R₀) s) =
      algebraMap S (OnOpenDisc.subring R R₁) s :=
  Subtype.ext (by simp)

/-- Restriction of series from an open disc of radius `R₀` to a smaller open disc of radius
`R₁ ≤ R₀`, bundled as an `S`-algebra homomorphism. -/
noncomputable def radiusAlgHom (S : Type*) [CommSemiring S] [Algebra S R] (h : R₁ ≤ R₀) :
    OnOpenDisc.subring R R₀ →ₐ[S] OnOpenDisc.subring R R₁ where
  __ := radiusHom h
  commutes' := radiusHom_algebraMap h

/-- `radiusAlgHom` agrees with `radiusHom` on each series. -/
@[simp]
theorem radiusAlgHom_apply (S : Type*) [CommSemiring S] [Algebra S R] (h : R₁ ≤ R₀)
    (f : OnOpenDisc.subring R R₀) :
    radiusAlgHom S h f = radiusHom h f := (rfl)

/-- Forgetting `S`-linearity of `radiusAlgHom` gives `radiusHom`. -/
@[simp]
theorem toRingHom_radiusAlgHom (S : Type*) [CommSemiring S] [Algebra S R] (h : R₁ ≤ R₀) :
    (radiusAlgHom (R := R) S h : OnOpenDisc.subring R R₀ →+* OnOpenDisc.subring R R₁) =
      radiusHom h := (rfl)

section Ultrametric

variable [IsUltrametricDist R]

/-- Inclusion of series restricted at `R₀` into series on the open disc of radius `R₀`. -/
noncomputable def ofIsRestricted :
    IsRestricted.subring (R := R) R₀ →+* OnOpenDisc.subring R R₀ :=
  Subring.inclusion (IsRestricted.subring_le_onOpenDiscSubring (R := R) R₀)

/-- `ofIsRestricted` leaves the underlying formal power series unchanged. -/
@[simp]
theorem coe_ofIsRestricted (f : IsRestricted.subring (R := R) R₀) :
    (ofIsRestricted f : R⟦X⟧) = f :=
  Subring.coe_inclusion _ f

/-- Inclusion of restricted series into the open-disc subring is injective. -/
theorem ofIsRestricted_injective :
    Function.Injective (ofIsRestricted (R := R) (R₀ := R₀)) :=
  Subring.inclusion_injective _

/-- `ofIsRestricted` fixes scalar constants from any base algebra. -/
@[simp]
theorem ofIsRestricted_algebraMap {S : Type*} [CommSemiring S] [Algebra S R] (s : S) :
    ofIsRestricted (algebraMap S (IsRestricted.subring (R := R) R₀) s) =
      algebraMap S (OnOpenDisc.subring R R₀) s :=
  Subtype.ext (by simp)

/-- Inclusion of series restricted at `R₀` into series on the open disc of radius `R₀`, bundled as
an `S`-algebra homomorphism. -/
noncomputable def ofIsRestrictedAlgHom (S : Type*) [CommSemiring S] [Algebra S R] :
    IsRestricted.subring (R := R) R₀ →ₐ[S] OnOpenDisc.subring R R₀ where
  __ := ofIsRestricted
  commutes' := ofIsRestricted_algebraMap

/-- `ofIsRestrictedAlgHom` agrees with `ofIsRestricted` on each series. -/
@[simp]
theorem ofIsRestrictedAlgHom_apply (S : Type*) [CommSemiring S] [Algebra S R]
    (f : IsRestricted.subring (R := R) R₀) :
    ofIsRestrictedAlgHom S f = ofIsRestricted f := (rfl)

/-- Forgetting `S`-linearity of `ofIsRestrictedAlgHom` gives `ofIsRestricted`. -/
@[simp]
theorem toRingHom_ofIsRestrictedAlgHom (S : Type*) [CommSemiring S] [Algebra S R] :
    (ofIsRestrictedAlgHom (R := R) (R₀ := R₀) S :
      IsRestricted.subring (R := R) R₀ →+* OnOpenDisc.subring R R₀) = ofIsRestricted := (rfl)

end Ultrametric

end NormedRing

section NormedCommRing

variable {R : Type*} [NormedCommRing R] {R₀ : ℝ}

/-- Polynomial inclusion sends constant polynomials to scalar constants. -/
theorem polynomialHom_C (a : R) :
    OnOpenDisc.polynomialHom (R₀ := R₀) (Polynomial.C a) =
      algebraMap R (OnOpenDisc.subring R R₀) a :=
  Subtype.ext (by simp)

/-- The inclusion of polynomials into the algebra of series on an open disc. -/
noncomputable def polynomialAlgHom : Polynomial R →ₐ[R] OnOpenDisc.subring R R₀ where
  __ := OnOpenDisc.polynomialHom
  commutes' := polynomialHom_C

/-- Polynomial algebra inclusion agrees with `OnOpenDisc.polynomialHom`. -/
@[simp]
theorem polynomialAlgHom_apply (p : Polynomial R) :
    polynomialAlgHom (R₀ := R₀) p = OnOpenDisc.polynomialHom p := (rfl)

/-- Forgetting the `R`-linearity of `polynomialAlgHom` gives `OnOpenDisc.polynomialHom`. -/
@[simp]
theorem toRingHom_polynomialAlgHom :
    (polynomialAlgHom (R := R) (R₀ := R₀) :
      Polynomial R →+* OnOpenDisc.subring R R₀) = OnOpenDisc.polynomialHom := (rfl)

/-- The series `(1 + X)⁻¹ = ∑ (-1)ⁿ Xⁿ` as a unit of the ring of series on the open unit disc,
with inverse `1 + X`. -/
noncomputable def invOneAddX : (OnOpenDisc.subring R 1)ˣ where
  val := ⟨mk fun n ↦ (-1) ^ n, OnOpenDisc.mem_subring.mpr onOpenDisc_mk_neg_one_pow⟩
  inv := 1 + OnOpenDisc.polynomialHom Polynomial.X
  val_inv := Subtype.ext <| by simpa using mk_neg_one_pow_mul_one_add_eq_one R
  inv_val := Subtype.ext <| by
    simpa [mul_comm] using mk_neg_one_pow_mul_one_add_eq_one R

/-- `invOneAddX` is the series `∑ (-1)ⁿ Xⁿ`. -/
@[simp]
theorem coe_invOneAddX :
    ((invOneAddX (R := R) : OnOpenDisc.subring R 1) : R⟦X⟧) = mk fun n ↦ (-1) ^ n := (rfl)

/-- The inverse of `invOneAddX` is `1 + X`. -/
@[simp]
theorem coe_invOneAddX_inv :
    ((invOneAddX⁻¹ : (OnOpenDisc.subring R 1)ˣ) : R⟦X⟧) = 1 + X := by
  simp [invOneAddX, Units.inv_mk]

/-- Including a polynomial into the closed-disc algebra at `R₀` and then into the open-disc
algebra agrees with `OnOpenDisc.polynomialHom`. -/
@[simp]
theorem ofIsRestricted_polynomialToRestricted [IsUltrametricDist R] (p : Polynomial R) :
    ofIsRestricted (TauCeti.PowerSeries.polynomialToRestricted R₀ p) =
      OnOpenDisc.polynomialHom p :=
  Subtype.ext (by simp)

end NormedCommRing

end TauCeti.PowerSeries.OnOpenDisc
