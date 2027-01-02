/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.PowerSeries.GaussNorm
public import TauCeti.RingTheory.MvPowerSeries.TateAlgebra.Basic
public import TauCeti.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.PowerSeries.GaussNorm.FiniteSum
public import TauCeti.RingTheory.PowerSeries.Restricted
import Mathlib.Algebra.Order.GroupWithZero.Finset
import Mathlib.Algebra.Order.Ring.IsNonarchimedean
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.RingTheory.Polynomial.GaussNorm

/-!
# The Gauss norm of restricted power series

A restricted power series has finite Gauss norm. At a positive radius, a nonzero restricted
series has a last coefficient attaining that norm; the degree of that coefficient is the
*distinguished degree* of the series, and `IsDistinguished` names the property. Over a
nonarchimedean ring, a pair of distinguished degrees produces a dominant coefficient in a product
as soon as the two distinguished coefficients multiply without loss of norm; this is automatic
when the norm is multiplicative, and the Gauss norm is then multiplicative on restricted series.

Distinguished degrees govern Weierstrass division and preparation for Tate algebras.
Distinguishedness and its product law need only a seminormed ring; attainment for nonzero restricted
series needs a normed ring. No completeness is needed, and any positive radius is allowed.

At a positive radius, a nonzero restricted series has finitely many active degrees. Their maximum
is the distinguished degree and their minimum the *lowest dominant degree* (`IsLowestDominant`);
both are additive on products.

See `TauCeti.RingTheory.PowerSeries.GaussNorm.Valuation` for the Gauss valuation and its
lexicographic refinements above and below a positive radius, and
`TauCeti.RingTheory.PowerSeries.GaussNorm.InfiniteSum` for coefficientwise infinite sums controlled
by the Gauss norm.

## Main definitions

* `TauCeti.PowerSeries.IsDistinguished`: the Gauss norm is attained in degree `s` and every later
  coefficient is strictly smaller.
* `TauCeti.PowerSeries.IsLowestDominant`: the Gauss norm is positive and attained in degree `s`,
  and every earlier coefficient is strictly smaller.

## Main results

* `TauCeti.PowerSeries.hasGaussNorm_add`, `TauCeti.PowerSeries.hasGaussNorm_mul` and
  `TauCeti.PowerSeries.gaussNorm_mul_le`: boundedness and submultiplicativity at nonnegative radii
  over ultrametric seminormed rings, with `TauCeti.PowerSeries.hasGaussNorm_pow` for powers and
  `TauCeti.PowerSeries.gaussNorm_pow_succ_le` for positive powers.
* `PowerSeries.HasGaussNorm.isRestricted_of_abs_lt`: boundedness gives restrictedness inside.
* `TauCeti.PowerSeries.gaussNorm_eq_of_forall_le`: a dominating coefficient attains the norm;
  `PowerSeries.gaussNorm_zero_right`: at radius `0`, the Gauss norm is the norm of the
  constant coefficient.
* `PowerSeries.gaussNorm_X_pow_mul`: multiplication by `X ^ k` scales the Gauss norm by `c ^ k`
  for real-valued `v` with `0 ≤ c`, `v 0 ≤ 0` and `0 ≤ v (constantCoeff f)`.
* `TauCeti.PowerSeries.gaussNorm_le_gaussNorm_of_le`: monotonicity in the radius;
  `TauCeti.PowerSeries.tendsto_gaussNorm_of_isRestricted`: right continuity for restricted series.
* `TauCeti.PowerSeries.exists_isDistinguished` and `TauCeti.PowerSeries.IsDistinguished.unique`:
  a nonzero restricted series has exactly one distinguished degree at a positive radius.
* `TauCeti.PowerSeries.isDistinguished_of_norm_coeff_sub_lt`: over an ultrametric ring, a series
  is distinguished once its coefficient in degree `s` is close to an element of maximal norm.
* `Polynomial.Monic.isDistinguished`: a monic polynomial is distinguished of its degree at every
  radius at which its leading term dominates, such as `1 + ∑ᵢ ‖pᵢ‖`
  (`Polynomial.Monic.isDistinguished_one_add_sum_norm_coeff`).
* `TauCeti.PowerSeries.IsDistinguished.trunc` preserves the distinguished degree;
  `TauCeti.PowerSeries.IsDistinguished.gaussNorm_trunc` preserves the Gauss norm;
  `TauCeti.PowerSeries.IsDistinguished.gaussNorm_sub_trunc_lt` bounds the tail strictly.
* `TauCeti.PowerSeries.IsDistinguished.norm_coeff_mul_mul_pow_eq_gaussNorm_mul` identifies the
  dominant product coefficient, and `TauCeti.PowerSeries.IsDistinguished.norm_coeff_mul_mul_pow_lt`
  bounds other terms. `TauCeti.PowerSeries.IsDistinguished.gaussNorm_mul` and
  `TauCeti.PowerSeries.IsDistinguished.mul` give the product laws when the dominant coefficients
  multiply without loss of norm.
* `TauCeti.PowerSeries.exists_isLowestDominant` and `TauCeti.PowerSeries.IsLowestDominant.unique`
  give a unique lowest dominant degree; `TauCeti.PowerSeries.IsLowestDominant.mul` adds degrees
  when the lowest dominant coefficients multiply without loss of norm.
* `TauCeti.PowerSeries.gaussNorm_mul_of_isRestricted`: multiplicativity of the Gauss norm.

## References

* Bosch, Güntzer, Remmert, *Non-Archimedean Analysis*, §5.2.

The dominant-coefficient argument follows Mathlib's proof of `Polynomial.gaussNorm_mul`;
restrictedness replaces the finite-support argument for attaining the maximum. We use Mathlib's
`PowerSeries.IsRestricted` and `PowerSeries.gaussNorm` throughout.
-/

public section

namespace TauCeti.PowerSeries

open Filter
open scoped Topology

/-- A monic polynomial of degree `s` has coefficient `1` in degree `s` as a power series. -/
theorem _root_.Polynomial.IsMonicOfDegree.coeff_coe_self {R : Type*} [Semiring R] {s : ℕ}
    {p : Polynomial R} (hp : p.IsMonicOfDegree s) : (p : PowerSeries R).coeff s = 1 := by
  rw [Polynomial.coeff_coe, ← hp.natDegree_eq, hp.monic.coeff_natDegree]

section SeminormedRing

variable {R : Type*} [SeminormedRing R] {c : ℝ} {i j s t : ℕ} {f g : PowerSeries R}

/-- Coefficientwise convergence to zero implies Gauss-norm convergence when the weighted
coefficient norms are bounded by one null sequence, uniformly over the family. -/
theorem tendsto_gaussNorm_zero_of_coeff_bound {α : Type*} {l : Filter α}
    {F : α → PowerSeries R} {b : ℕ → ℝ}
    (hcoeff : ∀ n, Tendsto (fun a ↦ (F a).coeff n) l (𝓝 0))
    (hbound : ∀ a n, ‖(F a).coeff n‖ * c ^ n ≤ b n)
    (hb : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun a ↦ (F a).gaussNorm norm c) l (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hb.eventually (gt_mem_nhds (half_pos hε)))
  have hlow : ∀ᶠ a in l, ∀ n ∈ Finset.range N,
      ‖(F a).coeff n‖ * c ^ n < ε / 2 := by
    refine (Finset.eventually_all _).mpr fun n _ ↦ ?_
    have hzero : Tendsto (fun a ↦ ‖(F a).coeff n‖ * c ^ n) l (𝓝 0) := by
      simpa using ((hcoeff n).norm.mul_const (c ^ n))
    exact hzero.eventually (gt_mem_nhds (half_pos hε))
  filter_upwards [hlow] with a ha
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (PowerSeries.gaussNorm_nonneg norm c (F a) norm_nonneg)]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun n ↦ ?_
  by_cases hn : n < N
  · exact (ha n (Finset.mem_range.mpr hn)).le
  · exact (hbound a n).trans (hN n (by omega)).le

section Ultrametric

variable [IsUltrametricDist R]

/-- The sum of two power series with bounded weighted coefficient norms again has bounded weighted
coefficient norms at a nonnegative radius. -/
theorem hasGaussNorm_add (hc : 0 ≤ c) (hf : f.HasGaussNorm norm c)
    (hg : g.HasGaussNorm norm c) : (f + g).HasGaussNorm norm c :=
  ⟨_, Set.forall_mem_range.mpr fun m ↦ (norm_coeff_add_mul_pow_le_max f g hc m).trans
    (max_le_max (PowerSeries.le_gaussNorm norm c _ hf m) (PowerSeries.le_gaussNorm norm c _ hg m))⟩

/-- Over an ultrametric ring, a weighted coefficient norm of a product is bounded by the largest
weighted norm of the antidiagonal products. -/
private theorem norm_coeff_mul_mul_pow_le_sup' (hc : 0 ≤ c) {m : ℕ}
    (hne : (Finset.antidiagonal m).Nonempty) :
    ‖(f * g).coeff m‖ * c ^ m ≤ (Finset.antidiagonal m).sup' hne
      (fun p : ℕ × ℕ ↦ ‖f.coeff p.1 * g.coeff p.2‖ * c ^ m) := by
  rw [PowerSeries.coeff_mul, ← Finset.sup'_mul₀ (pow_nonneg hc m)]
  exact mul_le_mul_of_nonneg_right (hne.norm_sum_le_sup'_norm _) (pow_nonneg hc m)

/-- The product of two power series with bounded weighted coefficient norms again has bounded
weighted coefficient norms at a nonnegative radius. -/
theorem hasGaussNorm_mul (hc : 0 ≤ c) (hf : f.HasGaussNorm norm c)
    (hg : g.HasGaussNorm norm c) : (f * g).HasGaussNorm norm c := by
  refine ⟨f.gaussNorm norm c * g.gaussNorm norm c, Set.forall_mem_range.mpr fun m ↦ ?_⟩
  have hne := Finset.HasAntidiagonal.nonempty_antidiagonal m
  refine (norm_coeff_mul_mul_pow_le_sup' hc hne).trans (Finset.sup'_le hne _ fun p hp ↦ ?_)
  rw [← Finset.mem_antidiagonal.mp hp, pow_add]
  calc ‖f.coeff p.1 * g.coeff p.2‖ * (c ^ p.1 * c ^ p.2)
      ≤ ‖f.coeff p.1‖ * ‖g.coeff p.2‖ * (c ^ p.1 * c ^ p.2) :=
        mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
    _ = (‖f.coeff p.1‖ * c ^ p.1) * (‖g.coeff p.2‖ * c ^ p.2) := by ring
    _ ≤ f.gaussNorm norm c * g.gaussNorm norm c :=
        mul_le_mul (PowerSeries.le_gaussNorm norm c f hf p.1)
          (PowerSeries.le_gaussNorm norm c g hg p.2) (by positivity)
          (PowerSeries.gaussNorm_nonneg norm c f norm_nonneg)

/-- The Gauss norm is submultiplicative on power series with bounded weighted coefficient norms
over an ultrametric seminormed ring, at a nonnegative radius. -/
theorem gaussNorm_mul_le (hc : 0 ≤ c) (hf : f.HasGaussNorm norm c)
    (hg : g.HasGaussNorm norm c) :
    (f * g).gaussNorm norm c ≤ f.gaussNorm norm c * g.gaussNorm norm c :=
  MvPowerSeries.gaussNorm_mul_le norm (fun _ : Unit ↦ c) f g (fun _ ↦ hc) norm_nonneg
    norm_mul_le IsUltrametricDist.isNonarchimedean_norm norm_zero hf.hasMvGaussNorm
    hg.hasMvGaussNorm

/-- The powers of a power series with bounded weighted coefficient norms again have bounded
weighted coefficient norms, at a nonnegative radius over an ultrametric seminormed ring. -/
theorem hasGaussNorm_pow (hc : 0 ≤ c) (hf : f.HasGaussNorm norm c) (k : ℕ) :
    (f ^ k).HasGaussNorm norm c := by
  induction k with
  | zero =>
    refine ⟨‖(1 : R)‖, ?_⟩
    rintro _ ⟨_ | t, rfl⟩ <;> simp [PowerSeries.coeff_one]
  | succ k ih => rw [pow_succ]; exact hasGaussNorm_mul hc ih hf

/-- The Gauss norm of a positive power is at most the power of the Gauss norm, at a nonnegative
radius over an ultrametric seminormed ring. Unlike the case of the power `0`, which is `‖1‖`, no
assumption on `‖1‖` is needed. -/
theorem gaussNorm_pow_succ_le (hc : 0 ≤ c) (hf : f.HasGaussNorm norm c) (k : ℕ) :
    (f ^ (k + 1)).gaussNorm norm c ≤ f.gaussNorm norm c ^ (k + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ f, pow_succ (f.gaussNorm norm c)]
    exact (gaussNorm_mul_le hc (hasGaussNorm_pow hc hf (k + 1)) hf).trans
      (mul_le_mul_of_nonneg_right ih (PowerSeries.gaussNorm_nonneg norm c f norm_nonneg))

end Ultrametric

/-- A bound on the tail suffices for boundedness of all weighted coefficients. -/
theorem hasGaussNorm_of_tail_le {S : Type*} [Semiring S] {v : S → ℝ} {a : PowerSeries S}
    {N : ℕ} {δ : ℝ} (ha : ∀ n, N ≤ n → v (a.coeff n) * c ^ n ≤ δ) : a.HasGaussNorm v c :=
  (isBoundedUnder_of_eventually_le (eventually_atTop.mpr ⟨N, ha⟩)).bddAbove_range

/-- If the weighted coefficient in degree `s` dominates every other one, the Gauss norm is the
value it takes there. -/
theorem gaussNorm_eq_of_forall_le {S : Type*} [Semiring S] {v : S → ℝ} {a : PowerSeries S}
    (h : ∀ m, v (a.coeff m) * c ^ m ≤ v (a.coeff s) * c ^ s) :
    a.gaussNorm v c = v (a.coeff s) * c ^ s :=
  le_antisymm ((PowerSeries.gaussNorm_eq v c a).trans_le (ciSup_le h))
    (PowerSeries.le_gaussNorm v c a ⟨_, Set.forall_mem_range.mpr h⟩ s)

section Shift

open _root_.PowerSeries

/-- At a nonnegative radius `c`, multiplication by `X ^ k` scales the Gauss norm of `f` by
`c ^ k` if `v` is nonpositive at zero and nonnegative at the constant coefficient of `f`.
This also holds when the weighted coefficients are unbounded above and both suprema are zero. -/
@[simp low]
theorem _root_.PowerSeries.gaussNorm_X_pow_mul {S : Type*} [Semiring S] {v : S → ℝ}
    (f : PowerSeries S) (h0 : v 0 ≤ 0) (hv : 0 ≤ v (constantCoeff f)) (hc : 0 ≤ c) (k : ℕ) :
    (X ^ k * f).gaussNorm v c = f.gaussNorm v c * c ^ k := by
  rw [PowerSeries.gaussNorm_eq, PowerSeries.gaussNorm_eq,
    Real.iSup_mul_of_nonneg (pow_nonneg hc k)]
  -- Compare the ranges in both directions, including when they are unbounded.
  simp only [iSup]
  apply csSup_eq_csSup_of_forall_exists_le <;>
    simp only [Set.forall_mem_range, Set.exists_range_iff]
  · intro n
    rcases lt_or_ge n k with hn | hn
    · refine ⟨0, ?_⟩
      rw [X_pow_dvd_iff.mp (dvd_mul_right _ f) n hn, pow_zero, mul_one,
        coeff_zero_eq_constantCoeff_apply]
      exact (mul_nonpos_of_nonpos_of_nonneg h0 (pow_nonneg hc n)).trans
        (mul_nonneg hv (pow_nonneg hc k))
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
      exact ⟨m, (f.apply_coeff_X_pow_mul_mul_pow v c k m).le⟩
  · exact fun n ↦ ⟨n + k, (f.apply_coeff_X_pow_mul_mul_pow v c k n).ge⟩

end Shift

/-- At radius `0`, only the constant term contributes to the Gauss norm when its value is
nonnegative. -/
theorem _root_.PowerSeries.gaussNorm_zero_right_of_nonneg {S : Type*} [Semiring S] {v : S → ℝ}
    (a : PowerSeries S) (hv : 0 ≤ v (_root_.PowerSeries.constantCoeff a)) :
    a.gaussNorm v 0 = v (_root_.PowerSeries.constantCoeff a) := by
  simpa using gaussNorm_eq_of_forall_le (s := 0) fun m ↦ by
    cases m with | zero => rfl | succ m => simpa [zero_pow m.succ_ne_zero] using hv

/-- At radius `0`, the Gauss norm of a power series is the norm of its constant coefficient. -/
@[simp]
theorem _root_.PowerSeries.gaussNorm_zero_right (a : PowerSeries R) :
    a.gaussNorm norm 0 = ‖_root_.PowerSeries.constantCoeff a‖ :=
  _root_.PowerSeries.gaussNorm_zero_right_of_nonneg a (norm_nonneg _)

/-- Bounded nonnegative weighted coefficients at `s` remain bounded at every radius `0 ≤ r ≤ s`. -/
theorem _root_.PowerSeries.HasGaussNorm.of_le {S : Type*} [Semiring S] {v : S → ℝ}
    {a : PowerSeries S} {r s : ℝ} (ha : a.HasGaussNorm v s) (hv : ∀ x, 0 ≤ v x)
    (hr : 0 ≤ r) (hrs : r ≤ s) : a.HasGaussNorm v r := by
  rw [PowerSeries.HasGaussNorm]
  exact ⟨a.gaussNorm v s, Set.forall_mem_range.mpr fun n ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs n) (hv _)).trans
      (PowerSeries.le_gaussNorm v s a ha n)⟩

/-- **The Gauss norm is monotone in the radius**: if the weighted coefficients of `a` at radius
`s` are bounded, the Gauss norm at a radius `0 ≤ r ≤ s` is at most the one at `s`. -/
theorem gaussNorm_le_gaussNorm_of_le {S : Type*} [Semiring S] {v : S → ℝ} {a : PowerSeries S}
    (hv : ∀ x, 0 ≤ v x) {r s : ℝ} (hr : 0 ≤ r) (hrs : r ≤ s) (ha : a.HasGaussNorm v s) :
    a.gaussNorm v r ≤ a.gaussNorm v s :=
  (PowerSeries.gaussNorm_eq v r a).trans_le <| ciSup_le fun n ↦
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hr hrs n) (hv _)).trans
      (PowerSeries.le_gaussNorm v s a ha n)

end SeminormedRing

section NormedRing

variable {R : Type*} [NormedRing R] {c : ℝ} {f : PowerSeries R}

/-- A restricted power series has bounded weighted coefficient norms. -/
theorem hasGaussNorm_of_isRestricted (hf : f.IsRestricted c) :
    f.HasGaussNorm norm c :=
  ((PowerSeries.isRestricted_iff c f).mp hf).bddAbove_range_of_cofinite

/-- At a positive radius, a nonzero series with bounded weighted coefficient norms has positive
Gauss norm. The norm need not be attained. -/
theorem gaussNorm_pos (hc : 0 < c) (hf : f.HasGaussNorm norm c) (hf0 : f ≠ 0) :
    0 < f.gaussNorm norm c :=
  (PowerSeries.gaussNorm_nonneg norm c f norm_nonneg).lt_of_ne fun h ↦ hf0 <|
    (PowerSeries.gaussNorm_eq_zero_iff norm c f norm_zero norm_nonneg
      (fun _ ↦ norm_eq_zero.mp) hc hf).mp h.symm

/-- **Bounded weighted coefficients give restrictedness at smaller radii.** If the weighted
coefficient norms `‖aₙ‖ c'ⁿ` are bounded, then `‖aₙ‖ cⁿ → 0` for every `c` with `|c| < c'`, being
dominated by a multiple of `(|c| / c')ⁿ`. -/
theorem _root_.PowerSeries.HasGaussNorm.isRestricted_of_abs_lt {c' : ℝ}
    (hf : f.HasGaussNorm norm c') (h : |c| < c') : f.IsRestricted c := by
  have hc' : 0 < c' := (abs_nonneg c).trans_lt h
  obtain ⟨B, hB⟩ := hf
  rw [← PowerSeries.isRestricted_abs_iff, PowerSeries.isRestricted_iff']
  refine squeeze_zero (fun n ↦ by positivity)
    (TauCeti.mul_abs_pow_le_of_forall_mul_pow_le hc' fun n ↦ hB ⟨n, rfl⟩) ?_
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
    ((div_lt_one hc').mpr h)).const_mul B

/-- **The Gauss norm is right continuous in the radius**: for a series restricted at radius `s`,
if radii `rₙ ∈ [ρ, s]` tend to `ρ > 0`, the Gauss norms at `rₙ` tend to the Gauss norm at `ρ`.
The weighted coefficients of high degree are uniformly small on `[ρ, s]`, and the finitely many of
low degree grow by at most the factor `(rₙ / ρ) ^ N`. -/
theorem tendsto_gaussNorm_of_isRestricted {s ρ : ℝ} {r : ℕ → ℝ} (hρ : 0 < ρ)
    (hρr : ∀ n, ρ ≤ r n) (hrs : ∀ n, r n ≤ s) (hr : Tendsto r atTop (𝓝 ρ))
    (hf : f.IsRestricted s) :
    Tendsto (fun n ↦ f.gaussNorm norm (r n)) atTop (𝓝 (f.gaussNorm norm ρ)) := by
  have hbdd {t : ℝ} (ht : 0 ≤ t) (hts : t ≤ s) : f.HasGaussNorm norm t :=
    hasGaussNorm_of_isRestricted (isRestricted_of_abs_le hf (abs_le_abs_of_nonneg ht hts))
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun n ↦ hb.trans_le
    (gaussNorm_le_gaussNorm_of_le (fun _ ↦ norm_nonneg _) hρ.le (hρr n)
      (hbdd (hρ.le.trans (hρr n)) (hrs n))), fun b hb ↦ ?_⟩
  have hG : 0 ≤ f.gaussNorm norm ρ := PowerSeries.gaussNorm_nonneg _ _ _ fun _ ↦ norm_nonneg _
  -- beyond some degree `N`, the weighted coefficients at radius `s` are below `ε`
  have hε : 0 < (b - f.gaussNorm norm ρ) / 2 := half_pos (sub_pos.mpr hb)
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    (((PowerSeries.isRestricted_iff' s f).mp hf).eventually (gt_mem_nhds hε))
  -- below degree `N`, the weighted coefficients at radius `rₙ` are at most `|f|_ρ (rₙ / ρ) ^ N`
  have hlim : Tendsto (fun n ↦ f.gaussNorm norm ρ * (r n / ρ) ^ N) atTop
      (𝓝 (f.gaussNorm norm ρ)) := by
    simpa [div_self hρ.ne'] using ((hr.div_const ρ).pow N).const_mul (f.gaussNorm norm ρ)
  filter_upwards [hlim.eventually (gt_mem_nhds hb)] with n hn
  refine lt_of_le_of_lt (b := max ((b - f.gaussNorm norm ρ) / 2)
    (f.gaussNorm norm ρ * (r n / ρ) ^ N)) ?_ (max_lt (by linarith) hn)
  rw [PowerSeries.gaussNorm_eq]
  refine ciSup_le fun k ↦ ?_
  rcases le_or_gt N k with hk | hk
  · exact le_max_of_le_left ((mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (hρ.le.trans (hρr n)) (hrs n) k) (norm_nonneg _)).trans (hN k hk).le)
  · refine le_max_of_le_right ?_
    calc ‖f.coeff k‖ * r n ^ k = ‖f.coeff k‖ * ρ ^ k * (r n / ρ) ^ k := by
          rw [div_pow]
          field_simp
      _ ≤ f.gaussNorm norm ρ * (r n / ρ) ^ N :=
          mul_le_mul (PowerSeries.le_gaussNorm _ _ _ (hbdd hρ.le ((hρr 0).trans (hrs 0))) k)
            (pow_le_pow_right₀ ((one_le_div hρ).mpr (hρr n)) hk.le)
            (pow_nonneg (div_nonneg (hρ.le.trans (hρr n)) hρ.le) k) hG

end NormedRing

section Distinguished

section SeminormedRing

variable {R : Type*} [SeminormedRing R] {c : ℝ} {s t : ℕ} {f : PowerSeries R}

variable (c) (s) (f) in
/-- `f` is **distinguished of degree `s`** at the radius `c` when its Gauss norm at `c` is attained
in degree `s` and every later coefficient is strictly smaller.

At the unit radius this is a norm-theoretic analogue of the classical condition that the leading
coefficient of `f` dominates, in the sense of Bosch–Güntzer–Remmert §5.2. At a positive radius, a
nonzero restricted series is distinguished of exactly one degree
(`TauCeti.PowerSeries.exists_isDistinguished` and
`TauCeti.PowerSeries.IsDistinguished.unique`), so this is a genuine invariant of `f` and `c` rather
than extra data.

The first field is the univariate reading of Mathlib's `MvPowerSeries.AchievesGaussNorm`; the
second is what makes the degree unique and pins down the dominant coefficient of a product.

This is unrelated to `Polynomial.IsDistinguishedAt`, which asks a polynomial to be monic with its
remaining coefficients in an ideal. -/
structure IsDistinguished : Prop where
  /-- The Gauss norm is attained in degree `s`. -/
  norm_coeff_mul_pow_eq : ‖f.coeff s‖ * c ^ s = f.gaussNorm norm c
  /-- Every coefficient in a degree past `s` is strictly smaller. -/
  norm_coeff_mul_pow_lt : ∀ m, s < m → ‖f.coeff m‖ * c ^ m < f.gaussNorm norm c

/-- A distinguished series has positive Gauss norm, without any sign assumption on the radius. -/
theorem IsDistinguished.gaussNorm_pos (hf : IsDistinguished c s f) :
    0 < f.gaussNorm norm c :=
  lt_of_le_of_lt (mul_nonneg (norm_nonneg _) (pow_mul c 2 (s + 1) ▸ pow_nonneg (sq_nonneg c) _))
    (hf.norm_coeff_mul_pow_lt (2 * (s + 1)) (by omega))

/-- A distinguished series is nonzero. -/
theorem IsDistinguished.ne_zero (hf : IsDistinguished c s f) : f ≠ 0 := by
  rintro rfl
  exact hf.gaussNorm_pos.ne' (PowerSeries.gaussNorm_zero norm c norm_zero)

/-- The coefficient of a distinguished series in its distinguished degree is nonzero. -/
theorem IsDistinguished.coeff_ne_zero (hf : IsDistinguished c s f) : f.coeff s ≠ 0 := fun h ↦ by
  simpa [← hf.norm_coeff_mul_pow_eq, h] using hf.gaussNorm_pos

/-- At the radius `0` only the constant term counts: a series is distinguished there exactly when
its constant term has positive norm, and its distinguished degree is then `0`. -/
@[simp]
theorem isDistinguished_zero_radius_iff :
    IsDistinguished 0 s f ↔ s = 0 ∧ 0 < ‖_root_.PowerSeries.constantCoeff f‖ := by
  refine ⟨fun hf ↦ ⟨?_, by simpa using hf.gaussNorm_pos⟩, ?_⟩
  · by_contra hs
    simpa [← hf.norm_coeff_mul_pow_eq, zero_pow hs] using hf.gaussNorm_pos
  · rintro ⟨rfl, h⟩
    exact ⟨by simp, fun m hm ↦ by simpa [zero_pow hm.ne'] using h⟩

/-- At the radius `0` the distinguished degree is `0`. -/
theorem IsDistinguished.degree_eq_zero_of_radius_eq_zero (hf : IsDistinguished 0 s f) : s = 0 :=
  (isDistinguished_zero_radius_iff.mp hf).1

/-- At the radius `0` a distinguished series has a nonzero constant term. -/
theorem IsDistinguished.constantCoeff_ne_zero_of_radius_eq_zero (hf : IsDistinguished 0 s f) :
    _root_.PowerSeries.constantCoeff f ≠ 0 :=
  ne_zero_of_norm_ne_zero (isDistinguished_zero_radius_iff.mp hf).2.ne'

/-- The weighted coefficient norms of a distinguished series are bounded above. -/
theorem IsDistinguished.hasGaussNorm (hf : IsDistinguished c s f) :
    f.HasGaussNorm norm c := by
  refine (Filter.isBoundedUnder_of_eventually_le (a := f.gaussNorm norm c) ?_).bddAbove_range
  filter_upwards [Filter.eventually_gt_atTop s] with n hn
  exact (hf.norm_coeff_mul_pow_lt n hn).le

/-- The distinguished degree is unique: a series cannot be distinguished of two degrees at the
same radius. -/
theorem IsDistinguished.unique (hf : IsDistinguished c s f) (hf' : IsDistinguished c t f) :
    s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hf'.norm_coeff_mul_pow_eq (hf.norm_coeff_mul_pow_lt t h).ne
  · exact h
  · exact absurd hf.norm_coeff_mul_pow_eq (hf'.norm_coeff_mul_pow_lt s h).ne

/-- The distinguished degree is at most any degree past which every weighted coefficient norm is
strictly below the Gauss norm. -/
theorem IsDistinguished.le_of_forall_lt (hf : IsDistinguished c s f)
    (h : ∀ m, t < m → ‖f.coeff m‖ * c ^ m < f.gaussNorm norm c) : s ≤ t :=
  not_lt.mp fun hts ↦ (h s hts).ne hf.norm_coeff_mul_pow_eq

end SeminormedRing

section NormedRing

variable {R : Type*} [NormedRing R] {c : ℝ} {f : PowerSeries R}

/-- Every nonzero restricted series is distinguished of some degree: its last coefficient
attaining the Gauss norm supplies that degree. -/
theorem exists_isDistinguished (hc : 0 < c) (hf : f.IsRestricted c) (hf0 : f ≠ 0) :
    ∃ s : ℕ, IsDistinguished c s f := by
  classical
  have hex : ∃ i, f.coeff i ≠ 0 := by
    simpa only [not_forall] using (PowerSeries.forall_coeff_eq_zero f).not.mpr hf0
  obtain ⟨i, hi⟩ := hex
  let a : ℕ → ℝ := fun n ↦ ‖f.coeff n‖ * c ^ n
  have hi_pos : 0 < a i := mul_pos (norm_pos_iff.mpr hi) (pow_pos hc _)
  have hfinite : {n | a i ≤ a n}.Finite := by
    have h : ∀ᶠ n in cofinite, a n < a i :=
      ((PowerSeries.isRestricted_iff c f).mp hf).eventually (gt_mem_nhds hi_pos)
    simpa only [eventually_cofinite, not_lt] using h
  let S := hfinite.toFinset
  have hi_mem : i ∈ S := by simp [S]
  obtain ⟨k, hk, hmax⟩ := S.exists_max_image a ⟨i, hi_mem⟩
  have hbound (m : ℕ) : a m ≤ a k := by
    by_cases hm : m ∈ S
    · exact hmax m hm
    · have hm' : a m < a i := by simpa [S] using hm
      exact hm'.le.trans (hmax i hi_mem)
  have heq : a k = f.gaussNorm norm c := (gaussNorm_eq_of_forall_le hbound).symm
  let T := S.filter fun n ↦ a n = a k
  have hk_mem : k ∈ T := by simp [T, hk]
  obtain ⟨n, hn, hnmax⟩ := T.exists_max_image id ⟨k, hk_mem⟩
  have hn_eq : a n = a k := (Finset.mem_filter.mp hn).2
  refine ⟨n, hn_eq.trans heq, fun m hm ↦ ?_⟩
  rw [← heq]
  refine lt_of_le_of_ne (hbound m) fun h ↦ ?_
  have hm_mem : m ∈ T := by
    simp only [T, Finset.mem_filter]
    exact ⟨by simpa [S] using (hmax i hi_mem).trans_eq h.symm, h⟩
  exact (not_le_of_gt hm) (hnmax m hm_mem)

end NormedRing

end Distinguished

/-! ### The lowest dominant degree -/

section LowestDominant

section SeminormedRing

variable {R : Type*} [SeminormedRing R] {c : ℝ} {s t : ℕ} {f : PowerSeries R}

variable (c) (s) (f) in
/-- `s` is the **lowest dominant degree** of `f` at the radius `c` when the Gauss norm of `f` at
`c` is positive and attained in degree `s`, and every earlier weighted coefficient norm is
strictly smaller.

This is the mirror image of `TauCeti.PowerSeries.IsDistinguished`, which singles out the *last*
degree attaining the Gauss norm. The two degrees agree exactly when the Gauss norm is attained
in a single degree. At a positive radius a nonzero restricted series has exactly one lowest
dominant degree (`TauCeti.PowerSeries.exists_isLowestDominant` and
`TauCeti.PowerSeries.IsLowestDominant.unique`), and over an ultrametric norm the lowest dominant
degree of a product is the sum of those of the factors whenever the two lowest dominant
coefficients multiply without loss of norm (`TauCeti.PowerSeries.IsLowestDominant.mul`). -/
structure IsLowestDominant : Prop where
  /-- The Gauss norm is positive. -/
  gaussNorm_pos : 0 < f.gaussNorm norm c
  /-- The Gauss norm is attained in degree `s`. -/
  norm_coeff_mul_pow_eq : ‖f.coeff s‖ * c ^ s = f.gaussNorm norm c
  /-- Every coefficient in a degree before `s` is strictly smaller. -/
  norm_coeff_mul_pow_lt : ∀ m, m < s → ‖f.coeff m‖ * c ^ m < f.gaussNorm norm c

/-- A series with a lowest dominant degree has bounded weighted coefficient norms. -/
theorem IsLowestDominant.hasGaussNorm (hf : IsLowestDominant c s f) : f.HasGaussNorm norm c := by
  by_contra h
  exact hf.gaussNorm_pos.ne' (by rw [PowerSeries.gaussNorm_eq, Real.iSup_of_not_bddAbove h])

/-- The coefficient of a series in its lowest dominant degree is nonzero. -/
theorem IsLowestDominant.coeff_ne_zero (hf : IsLowestDominant c s f) : f.coeff s ≠ 0 := fun h ↦ by
  simpa [← hf.norm_coeff_mul_pow_eq, h] using hf.gaussNorm_pos

/-- A series with a lowest dominant degree is nonzero. -/
theorem IsLowestDominant.ne_zero (hf : IsLowestDominant c s f) : f ≠ 0 :=
  fun h ↦ hf.coeff_ne_zero (by rw [h, map_zero])

/-- At the radius `0` only the constant term counts: a series has a lowest dominant degree there
exactly when its constant term has positive norm, and that degree is then `0`. -/
@[simp]
theorem isLowestDominant_zero_radius_iff :
    IsLowestDominant 0 s f ↔ s = 0 ∧ 0 < ‖_root_.PowerSeries.constantCoeff f‖ := by
  refine ⟨fun hf ↦ ⟨?_, by simpa using hf.gaussNorm_pos⟩, ?_⟩
  · by_contra hs
    simpa [← hf.norm_coeff_mul_pow_eq, zero_pow hs] using hf.gaussNorm_pos
  · rintro ⟨rfl, h⟩
    exact ⟨by simpa using h, by simp, fun m hm ↦ absurd hm m.not_lt_zero⟩

/-- At the radius `0` the lowest dominant degree is `0`. -/
theorem IsLowestDominant.degree_eq_zero_of_radius_eq_zero (hf : IsLowestDominant 0 s f) : s = 0 :=
  (isLowestDominant_zero_radius_iff.mp hf).1

/-- The lowest dominant degree is unique. -/
theorem IsLowestDominant.unique (hf : IsLowestDominant c s f) (hf' : IsLowestDominant c t f) :
    s = t := by
  rcases lt_trichotomy s t with h | h | h
  · exact absurd hf.norm_coeff_mul_pow_eq (hf'.norm_coeff_mul_pow_lt s h).ne
  · exact h
  · exact absurd hf'.norm_coeff_mul_pow_eq (hf.norm_coeff_mul_pow_lt t h).ne

/-- The lowest dominant degree is at least any degree before which every weighted coefficient
norm is strictly below the Gauss norm. -/
theorem IsLowestDominant.le_of_forall_lt (hf : IsLowestDominant c s f)
    (h : ∀ m, m < t → ‖f.coeff m‖ * c ^ m < f.gaussNorm norm c) : t ≤ s :=
  not_lt.mp fun hst ↦ (h s hst).ne hf.norm_coeff_mul_pow_eq

/-- A series distinguished of degree `0` has lowest dominant degree `0`. -/
theorem IsDistinguished.isLowestDominant_zero (hf : IsDistinguished c 0 f) :
    IsLowestDominant c 0 f :=
  ⟨hf.gaussNorm_pos, hf.norm_coeff_mul_pow_eq, fun m hm ↦ absurd hm m.not_lt_zero⟩

/-- A distinguished series has a lowest dominant degree, the first degree in which its Gauss norm
is attained, and that degree is at most the distinguished degree. -/
theorem IsDistinguished.exists_isLowestDominant_le (hf : IsDistinguished c s f) :
    ∃ l ≤ s, IsLowestDominant c l f := by
  classical
  have hex : ∃ n, ‖f.coeff n‖ * c ^ n = f.gaussNorm norm c := ⟨s, hf.norm_coeff_mul_pow_eq⟩
  exact ⟨Nat.find hex, Nat.find_le hf.norm_coeff_mul_pow_eq, hf.gaussNorm_pos, Nat.find_spec hex,
    fun m hm ↦ (PowerSeries.le_gaussNorm norm c f hf.hasGaussNorm m).lt_of_ne (Nat.find_min hex hm)⟩

end SeminormedRing

section NormedRing

variable {R : Type*} [NormedRing R] {c : ℝ} {f : PowerSeries R}

/-- Every nonzero restricted series has a lowest dominant degree at a positive radius: the first
degree in which its Gauss norm is attained. -/
theorem exists_isLowestDominant (hc : 0 < c) (hf : f.IsRestricted c) (hf0 : f ≠ 0) :
    ∃ s : ℕ, IsLowestDominant c s f := by
  obtain ⟨k, hk⟩ := exists_isDistinguished hc hf hf0
  obtain ⟨l, -, hl⟩ := hk.exists_isLowestDominant_le
  exact ⟨l, hl⟩

/-- A monomial `a Xⁿ` with `a ≠ 0` is distinguished of degree `n` at a positive radius. -/
theorem isDistinguished_monomial (hc : 0 < c) {a : R} (ha : a ≠ 0) (n : ℕ) :
    IsDistinguished c n (PowerSeries.monomial n a) := by
  have hnorm : (PowerSeries.monomial n a).gaussNorm norm c = ‖a‖ * c ^ n :=
    PowerSeries.gaussNorm_monomial (v := normRingSeminorm R) (r := a) hc.le n
  refine ⟨by rw [PowerSeries.coeff_monomial_same, hnorm], fun m hm ↦ ?_⟩
  simp only [PowerSeries.coeff_monomial, hm.ne', ite_false, norm_zero, zero_mul, hnorm]
  exact mul_pos (norm_pos_iff.mpr ha) (pow_pos hc n)

/-- A monomial `a Xⁿ` with `a ≠ 0` has lowest dominant degree `n` at a positive radius. -/
theorem isLowestDominant_monomial (hc : 0 < c) {a : R} (ha : a ≠ 0) (n : ℕ) :
    IsLowestDominant c n (PowerSeries.monomial n a) := by
  have hf := isDistinguished_monomial hc ha n
  refine ⟨hf.gaussNorm_pos, hf.norm_coeff_mul_pow_eq, fun m hm ↦ ?_⟩
  simp only [PowerSeries.coeff_monomial, hm.ne, ite_false, norm_zero, zero_mul]
  exact hf.gaussNorm_pos

end NormedRing

end LowestDominant

section SeminormedRing

variable {R : Type*} [SeminormedRing R] {c : ℝ} {s : ℕ} {f : PowerSeries R}

/-- A monic polynomial of degree `s` whose lower weighted coefficients are at most `c ^ s` is
distinguished of degree `s` at the radius `c > 0`: its Gauss norm `c ^ s` is attained by the
leading coefficient, and every later coefficient vanishes. -/
theorem isDistinguished_of_isMonicOfDegree [NormOneClass R] (hc : 0 < c) {p : Polynomial R}
    (hp : p.IsMonicOfDegree s) (hle : ∀ k < s, ‖p.coeff k‖ * c ^ k ≤ c ^ s) :
    IsDistinguished c s (p : PowerSeries R) := by
  have hs : p.coeff s = 1 := (Polynomial.coeff_coe p s).symm.trans hp.coeff_coe_self
  have hzero (m : ℕ) (hm : s < m) : p.coeff m = 0 :=
    Polynomial.coeff_eq_zero_of_natDegree_lt (hp.natDegree_eq ▸ hm)
  have hnorm : (p : PowerSeries R).gaussNorm norm c = c ^ s := by
    rw [gaussNorm_eq_of_forall_le (s := s)]
    · simp [hs]
    · intro m
      simp only [Polynomial.coeff_coe, hs, norm_one, one_mul]
      rcases lt_trichotomy m s with hm | rfl | hm
      · exact hle m hm
      · simp [hs]
      · simp [hzero m hm, (pow_pos hc s).le]
  refine ⟨by simp [hnorm, hs], fun m hm ↦ ?_⟩
  simp [hnorm, hzero m hm, pow_pos hc s]

/-- A linear polynomial `X - b` whose root lies in the closed disc of radius `c > 0` is
distinguished of degree `1` at `c`: its Gauss norm `max ‖b‖ c` is `c`, attained by the leading
coefficient. -/
theorem isDistinguished_X_sub_C [NormOneClass R] (hc : 0 < c) {b : R} (hb : ‖b‖ ≤ c) :
    IsDistinguished c 1 (PowerSeries.X - PowerSeries.C b) := by
  have : Nontrivial R := NormOneClass.nontrivial
  have h := isDistinguished_of_isMonicOfDegree hc (Polynomial.isMonicOfDegree_X_sub_one b)
    fun k hk ↦ by obtain rfl : k = 0 := by omega
                  simpa using hb
  rwa [← Polynomial.coeToPowerSeries.ringHom_apply, map_sub,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coeToPowerSeries.ringHom_apply,
    Polynomial.coe_X, Polynomial.coe_C] at h

/-- A linear polynomial `X - b` whose root lies in the open disc of radius `c > 0` has lowest
dominant degree `1` at `c`: its Gauss norm `c` is attained by the leading coefficient and not by
the constant term `-b`. -/
theorem isLowestDominant_X_sub_C [NormOneClass R] {b : R} (hb : ‖b‖ < c) :
    IsLowestDominant c 1 (PowerSeries.X - PowerSeries.C b) := by
  have hf := isDistinguished_X_sub_C ((norm_nonneg b).trans_lt hb) hb.le
  have hnorm : (PowerSeries.X - PowerSeries.C b).gaussNorm norm c = c := by
    simpa using hf.norm_coeff_mul_pow_eq.symm
  refine ⟨hf.gaussNorm_pos, hf.norm_coeff_mul_pow_eq, fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := by omega
  simpa [hnorm] using hb

/-- A monic polynomial `p` is distinguished of its degree at a radius `c > 0` at which no term
`‖pᵢ‖ cⁱ` exceeds `c ^ natDegree p`, the size of the leading term. -/
theorem _root_.Polynomial.Monic.isDistinguished [NormOneClass R] {p : Polynomial R}
    (hp : p.Monic) (hc : 0 < c) (h : ∀ i, ‖p.coeff i‖ * c ^ i ≤ c ^ p.natDegree) :
    IsDistinguished c p.natDegree (p : PowerSeries R) := by
  have hnorm : (p : PowerSeries R).gaussNorm norm c = c ^ p.natDegree := by
    rw [gaussNorm_eq_of_forall_le (s := p.natDegree)]
    · simp [hp.coeff_natDegree]
    · simpa only [Polynomial.coeff_coe, hp.coeff_natDegree, norm_one, one_mul] using h
  refine ⟨by simp [hnorm, hp.coeff_natDegree], fun m hm ↦ ?_⟩
  simp [hnorm, Polynomial.coeff_eq_zero_of_natDegree_lt hm, hc]

/-- A monic polynomial `p` is distinguished of its degree at the radius `1 + ∑ᵢ ‖pᵢ‖`, which
bounds the norms of all its coefficients. -/
theorem _root_.Polynomial.Monic.isDistinguished_one_add_sum_norm_coeff [NormOneClass R]
    {p : Polynomial R} (hp : p.Monic) :
    IsDistinguished (1 + ∑ i ∈ p.support, ‖p.coeff i‖) p.natDegree (p : PowerSeries R) := by
  set c := 1 + ∑ i ∈ p.support, ‖p.coeff i‖
  have hc1 : 1 ≤ c := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
  have hcoeff (i : ℕ) : ‖p.coeff i‖ ≤ c := by
    by_cases hi : i ∈ p.support
    · exact (Finset.single_le_sum (fun j _ ↦ norm_nonneg (p.coeff j)) hi).trans
        (le_add_of_nonneg_left zero_le_one)
    · rw [Polynomial.notMem_support_iff.mp hi, norm_zero]
      exact zero_le_one.trans hc1
  refine hp.isDistinguished (zero_lt_one.trans_le hc1) fun i ↦ ?_
  rcases lt_trichotomy i p.natDegree with hi | rfl | hi
  · calc ‖p.coeff i‖ * c ^ i ≤ c * c ^ i := by gcongr; exact hcoeff i
      _ = c ^ (i + 1) := by ring
      _ ≤ c ^ p.natDegree := pow_le_pow_right₀ hc1 hi
  · simp [hp.coeff_natDegree]
  · simp only [Polynomial.coeff_eq_zero_of_natDegree_lt hi, norm_zero, zero_mul]
    positivity

/-- Truncating a series just past a degree in which its Gauss norm is attained leaves that norm
unchanged. -/
@[simp] theorem IsDistinguished.gaussNorm_trunc (hf : IsDistinguished c s f) :
    ((f.trunc (s + 1) : Polynomial R) : PowerSeries R).gaussNorm norm c
      = f.gaussNorm norm c := by
  refine (gaussNorm_eq_of_forall_le (s := s) fun m ↦ ?_).trans ?_
  · simp only [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left (by omega : s < s + 1)]
    rw [hf.norm_coeff_mul_pow_eq]
    split_ifs
    · exact PowerSeries.le_gaussNorm norm c f hf.hasGaussNorm m
    · simpa using PowerSeries.gaussNorm_nonneg norm c f norm_nonneg
  · simpa only [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left (by omega : s < s + 1)] using hf.norm_coeff_mul_pow_eq

/-- The truncation of a distinguished series just past its distinguished degree is again
distinguished of that degree. It is the polynomial part `f⁻` a Weierstrass division divides by. -/
theorem IsDistinguished.trunc (hf : IsDistinguished c s f) :
    IsDistinguished c s ((f.trunc (s + 1) : Polynomial R) : PowerSeries R) := by
  refine ⟨?_, fun m hm ↦ ?_⟩
  · rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_left (by omega : s < s + 1), hf.gaussNorm_trunc]
    exact hf.norm_coeff_mul_pow_eq
  · simpa only [Polynomial.coeff_coe, PowerSeries.coeff_trunc,
      ite_eq_right (by omega : ¬ m < s + 1), norm_zero, zero_mul, hf.gaussNorm_trunc]
      using hf.gaussNorm_pos

end SeminormedRing

section NormedRing

variable {R : Type*} [NormedRing R] {c : ℝ} {s : ℕ} {f : PowerSeries R}

/-- The tail `f⁺` left by truncating a restricted distinguished series just past its
distinguished degree has strictly smaller Gauss norm than the series itself. This is the
contraction factor of the Weierstrass division algorithm. -/
theorem IsDistinguished.gaussNorm_sub_trunc_lt (hf : IsDistinguished c s f) (hc : 0 < c)
    (hfr : f.IsRestricted c) :
    (f - ((f.trunc (s + 1) : Polynomial R) : PowerSeries R)).gaussNorm norm c
      < f.gaussNorm norm c := by
  have hcoeff (m : ℕ) : (f - ((f.trunc (s + 1) : Polynomial R) : PowerSeries R)).coeff m =
      if m < s + 1 then 0 else f.coeff m := by
    rw [map_sub, Polynomial.coeff_coe, PowerSeries.coeff_trunc]
    split_ifs <;> simp
  have htr : (f - ((f.trunc (s + 1) : Polynomial R) : PowerSeries R)).IsRestricted c := by
    rw [sub_eq_add_neg]
    exact MvPowerSeries.IsRestricted.add hfr
      (MvPowerSeries.IsRestricted.neg (isRestricted_polynomial _))
  rcases eq_or_ne (f - ((f.trunc (s + 1) : Polynomial R) : PowerSeries R)) 0 with h0 | h0
  · rw [h0, PowerSeries.gaussNorm_zero norm c (norm_zero : ‖(0 : R)‖ = 0)]
    exact hf.gaussNorm_pos
  · obtain ⟨n, hn⟩ := exists_isDistinguished hc htr h0
    have hns : s < n := by
      by_contra hcon
      exact hn.coeff_ne_zero (by rw [hcoeff n, ite_eq_left (by omega)])
    rw [← hn.norm_coeff_mul_pow_eq, hcoeff n, ite_eq_right (by omega)]
    exact hf.norm_coeff_mul_pow_lt n hns

end NormedRing

section Recognition

variable {R : Type*} [SeminormedRing R] [IsUltrametricDist R] {c : ℝ} {s : ℕ} {f : PowerSeries R}

/-- **Recognising a distinguished series.** `f` is distinguished of degree `s` once its weighted
coefficient in degree `s` is closer than the Gauss norm to an element `a` of weighted norm equal to
the Gauss norm, and every later weighted coefficient norm is smaller than the Gauss norm. -/
theorem isDistinguished_of_norm_coeff_sub_lt {a : R} (ha : ‖a‖ * c ^ s = f.gaussNorm norm c)
    (hs : ‖f.coeff s - a‖ * c ^ s < f.gaussNorm norm c)
    (hm : ∀ m, s < m → ‖f.coeff m‖ * c ^ m < f.gaussNorm norm c) :
    IsDistinguished c s f := by
  have hcs : 0 ≤ c ^ s := by -- else `c ^ (s + 1) > 0`, but `ha` gives Gauss norm `≤ 0`
    refine le_of_not_gt fun h ↦ ?_
    have hc : c < 0 := not_le.mp fun hc ↦ h.not_ge (pow_nonneg hc s)
    have h1 : 0 ≤ c ^ (s + 1) := by rw [pow_succ]; exact mul_nonneg_of_nonpos_of_nonpos h.le hc.le
    linarith [hm (s + 1) s.lt_succ_self, mul_nonpos_of_nonneg_of_nonpos (norm_nonneg a) h.le,
      mul_nonneg (norm_nonneg (f.coeff (s + 1))) h1]
  have hlt : ‖f.coeff s - a‖ < ‖a‖ := lt_of_mul_lt_mul_right (ha ▸ hs) hcs
  refine ⟨?_, hm⟩
  rw [← ha, ← sub_add_cancel (f.coeff s) a,
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm hlt.ne, max_eq_right hlt.le]

end Recognition

section SeminormedRing

variable {R : Type*} [SeminormedRing R] {c : ℝ} {i j : ℕ} {f g : PowerSeries R}

section Multiplication

/-- A product term is strictly below the product of the Gauss norms, both positive, when one of
its weighted coefficients is strictly below the corresponding Gauss norm. -/
private theorem norm_coeff_mul_mul_pow_lt_of_lt (hc : 0 < c) (hbf : f.HasGaussNorm norm c)
    (hbg : g.HasGaussNorm norm c) (hf0 : 0 < f.gaussNorm norm c) (hg0 : 0 < g.gaussNorm norm c)
    {m n : ℕ}
    (h : ‖f.coeff m‖ * c ^ m < f.gaussNorm norm c ∨ ‖g.coeff n‖ * c ^ n < g.gaussNorm norm c) :
    ‖f.coeff m * g.coeff n‖ * c ^ (m + n) <
      f.gaussNorm norm c * g.gaussNorm norm c := by
  have hweight : ‖f.coeff m * g.coeff n‖ * c ^ (m + n) ≤
      (‖f.coeff m‖ * c ^ m) * (‖g.coeff n‖ * c ^ n) := by
    rw [pow_add, mul_mul_mul_comm ‖f.coeff m‖]
    exact mul_le_mul_of_nonneg_right (norm_mul_le _ _) (by positivity)
  refine hweight.trans_lt ?_
  rcases h with h | h
  · exact (mul_le_mul_of_nonneg_left (PowerSeries.le_gaussNorm norm c g hbg n)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hc.le _))).trans_lt
        (mul_lt_mul_of_pos_right h hg0)
  · exact (mul_le_mul_of_nonneg_right (PowerSeries.le_gaussNorm norm c f hbf m)
      (mul_nonneg (norm_nonneg _) (pow_nonneg hc.le _))).trans_lt
        (mul_lt_mul_of_pos_left h hf0)

/-- **The strict estimate for the other product terms.** If `f` and `g` are distinguished of
degrees `i` and `j`, a product term `f.coeff m * g.coeff n` with `i < m` or `j < n` has weighted
norm strictly below the product of the Gauss norms. In degree `i + j` these are all the terms
except the dominant one. -/
theorem IsDistinguished.norm_coeff_mul_mul_pow_lt (hf : IsDistinguished c i f)
    (hg : IsDistinguished c j g) (hc : 0 < c) {m n : ℕ} (h : i < m ∨ j < n) :
    ‖f.coeff m * g.coeff n‖ * c ^ (m + n) <
      f.gaussNorm norm c * g.gaussNorm norm c :=
  norm_coeff_mul_mul_pow_lt_of_lt hc hf.hasGaussNorm hg.hasGaussNorm hf.gaussNorm_pos
    hg.gaussNorm_pos (h.imp (hf.norm_coeff_mul_pow_lt _) (hg.norm_coeff_mul_pow_lt _))

/-- A product term is strictly below the product of the Gauss norms when one of its
coefficients lies before the corresponding lowest dominant degree. -/
private theorem IsLowestDominant.norm_coeff_mul_mul_pow_lt (hf : IsLowestDominant c i f)
    (hg : IsLowestDominant c j g) (hc : 0 < c) {m n : ℕ} (h : m < i ∨ n < j) :
    ‖f.coeff m * g.coeff n‖ * c ^ (m + n) < f.gaussNorm norm c * g.gaussNorm norm c :=
  norm_coeff_mul_mul_pow_lt_of_lt hc hf.hasGaussNorm hg.hasGaussNorm hf.gaussNorm_pos
    hg.gaussNorm_pos (h.imp (hf.norm_coeff_mul_pow_lt _) (hg.norm_coeff_mul_pow_lt _))

variable [IsUltrametricDist R]

/-- If every product term in degree `m` is strictly below the product of the Gauss norms, so is
the coefficient of `f * g` in degree `m`. -/
private theorem norm_coeff_mul_mul_pow_lt_of_forall_lt (hc : 0 ≤ c) {m : ℕ}
    (hlt : ∀ m₁ m₂, m₁ + m₂ = m →
      ‖f.coeff m₁ * g.coeff m₂‖ * c ^ (m₁ + m₂) < f.gaussNorm norm c * g.gaussNorm norm c) :
    ‖(f * g).coeff m‖ * c ^ m < f.gaussNorm norm c * g.gaussNorm norm c := by
  have hne := Finset.HasAntidiagonal.nonempty_antidiagonal m
  refine (norm_coeff_mul_mul_pow_le_sup' hc hne).trans_lt <|
    (Finset.sup'_lt_iff hne).2 fun p hp ↦ by
      have hsum : p.1 + p.2 = m := Finset.mem_antidiagonal.mp hp
      simpa only [hsum] using hlt p.1 p.2 hsum

/-- A degree in which the coefficient of `f * g` realises the product of the Gauss norms makes the
Gauss norm of `f * g` that product. -/
private theorem gaussNorm_mul_eq_of_norm_coeff_mul_pow_eq (hc : 0 < c)
    (hbf : f.HasGaussNorm norm c) (hbg : g.HasGaussNorm norm c) {k : ℕ}
    (hk : ‖(f * g).coeff k‖ * c ^ k = f.gaussNorm norm c * g.gaussNorm norm c) :
    (f * g).gaussNorm norm c = f.gaussNorm norm c * g.gaussNorm norm c :=
  le_antisymm
    (gaussNorm_mul_le hc.le hbf hbg)
    (hk.symm.trans_le (PowerSeries.le_gaussNorm norm c (f * g) (hasGaussNorm_mul hc.le hbf hbg) k))

/-- If degrees `i` and `j` attain the Gauss norms of `f` and `g`, the product of the two
attaining coefficients has the product of their norms, and every other product term in degree
`i + j` is strictly below the product of the Gauss norms, then the coefficient of `f * g` in
degree `i + j` realises that product. -/
private theorem norm_coeff_mul_mul_pow_eq_of_lt (hc : 0 < c)
    (hfi : ‖f.coeff i‖ * c ^ i = f.gaussNorm norm c)
    (hgj : ‖g.coeff j‖ * c ^ j = g.gaussNorm norm c)
    (hij : ‖f.coeff i * g.coeff j‖ = ‖f.coeff i‖ * ‖g.coeff j‖)
    (hlt : ∀ m n, m + n = i + j → (m, n) ≠ (i, j) →
      ‖f.coeff m * g.coeff n‖ * c ^ (m + n) < f.gaussNorm norm c * g.gaussNorm norm c) :
    ‖(f * g).coeff (i + j)‖ * c ^ (i + j) = f.gaussNorm norm c * g.gaussNorm norm c := by
  have hdom (p : ℕ × ℕ) (hp : p ∈ Finset.antidiagonal (i + j)) (hne : p ≠ (i, j)) :
      ‖f.coeff p.1 * g.coeff p.2‖ < ‖f.coeff i * g.coeff j‖ := by
    have hsum : p.1 + p.2 = i + j := Finset.mem_antidiagonal.mp hp
    apply (mul_lt_mul_iff_left₀ (pow_pos hc (i + j))).mp
    calc
      ‖f.coeff p.1 * g.coeff p.2‖ * c ^ (i + j)
          < f.gaussNorm norm c * g.gaussNorm norm c := by
        simpa only [hsum] using hlt p.1 p.2 hsum hne
      _ = ‖f.coeff i * g.coeff j‖ * c ^ (i + j) := by
        rw [hij, pow_add, ← hfi, ← hgj]
        ring
  have hcoeff : ‖(f * g).coeff (i + j)‖ = ‖f.coeff i * g.coeff j‖ := by
    rw [PowerSeries.coeff_mul]
    exact IsUltrametricDist.isNonarchimedean_norm.apply_sum_eq_of_lt
      (fun p : ℕ × ℕ ↦ f.coeff p.1 * g.coeff p.2) norm_neg
      (Finset.mem_antidiagonal.mpr (rfl : i + j = i + j)) hdom
  rw [hcoeff, hij, pow_add, ← hfi, ← hgj]
  ring

/-- **The dominant coefficient of a product of distinguished series.** If `f` is distinguished of
degree `i`, `g` of degree `j`, and the product of their distinguished coefficients has the product
of their norms, then the coefficient of `f * g` in degree `i + j` realises the product of the two
Gauss norms. The norm condition holds when the distinguished coefficient of `f` is a
multiplicative unit, or when the norm of `R` is multiplicative. -/
theorem IsDistinguished.norm_coeff_mul_mul_pow_eq_gaussNorm_mul (hf : IsDistinguished c i f)
    (hg : IsDistinguished c j g) (hc : 0 < c)
    (hij : ‖f.coeff i * g.coeff j‖ = ‖f.coeff i‖ * ‖g.coeff j‖) :
    ‖(f * g).coeff (i + j)‖ * c ^ (i + j) = f.gaussNorm norm c * g.gaussNorm norm c :=
  norm_coeff_mul_mul_pow_eq_of_lt hc hf.norm_coeff_mul_pow_eq hg.norm_coeff_mul_pow_eq hij
    fun m n hmn hne ↦ hf.norm_coeff_mul_mul_pow_lt hg hc <| by
      have : m ≠ i ∨ n ≠ j := by simpa only [Ne, Prod.ext_iff, not_and_or] using hne
      omega

/-- If `f` and `g` are distinguished of degrees `i` and `j` and the product of their
distinguished coefficients has the product of their norms, then the Gauss norm of `f * g` is the
product of the Gauss norms. -/
theorem IsDistinguished.gaussNorm_mul (hf : IsDistinguished c i f) (hg : IsDistinguished c j g)
    (hc : 0 < c) (hij : ‖f.coeff i * g.coeff j‖ = ‖f.coeff i‖ * ‖g.coeff j‖) :
    (f * g).gaussNorm norm c = f.gaussNorm norm c * g.gaussNorm norm c :=
  gaussNorm_mul_eq_of_norm_coeff_mul_pow_eq hc hf.hasGaussNorm hg.hasGaussNorm
    (hf.norm_coeff_mul_mul_pow_eq_gaussNorm_mul hg hc hij)

/-- If `f` and `g` are distinguished of degrees `i` and `j` at a positive radius and the product
of their distinguished coefficients has the product of their norms, then `f * g` is distinguished
of degree `i + j`. -/
theorem IsDistinguished.mul (hf : IsDistinguished c i f) (hg : IsDistinguished c j g)
    (hc : 0 < c) (hij : ‖f.coeff i * g.coeff j‖ = ‖f.coeff i‖ * ‖g.coeff j‖) :
    IsDistinguished c (i + j) (f * g) := by
  have hmul := hf.gaussNorm_mul hg hc hij
  refine ⟨(hf.norm_coeff_mul_mul_pow_eq_gaussNorm_mul hg hc hij).trans hmul.symm, fun m hm ↦
    hmul ▸ norm_coeff_mul_mul_pow_lt_of_forall_lt hc.le
      fun m₁ m₂ hsum ↦ hf.norm_coeff_mul_mul_pow_lt hg hc (by omega)⟩

/-- The product of series with lowest dominant degrees `i` and `j` has lowest dominant degree
`i + j` at a positive radius, provided the product of their lowest dominant coefficients has the
product of their norms. -/
theorem IsLowestDominant.mul (hf : IsLowestDominant c i f) (hg : IsLowestDominant c j g)
    (hc : 0 < c) (hij : ‖f.coeff i * g.coeff j‖ = ‖f.coeff i‖ * ‖g.coeff j‖) :
    IsLowestDominant c (i + j) (f * g) := by
  have hdom : ‖(f * g).coeff (i + j)‖ * c ^ (i + j) = f.gaussNorm norm c * g.gaussNorm norm c :=
    norm_coeff_mul_mul_pow_eq_of_lt hc hf.norm_coeff_mul_pow_eq hg.norm_coeff_mul_pow_eq
      hij fun m n hmn hne ↦ hf.norm_coeff_mul_mul_pow_lt hg hc <| by
        have : m ≠ i ∨ n ≠ j := by simpa only [Ne, Prod.ext_iff, not_and_or] using hne
        omega
  have hmul := gaussNorm_mul_eq_of_norm_coeff_mul_pow_eq hc hf.hasGaussNorm hg.hasGaussNorm hdom
  refine ⟨hmul ▸ mul_pos hf.gaussNorm_pos hg.gaussNorm_pos, hdom.trans hmul.symm,
    fun m hm ↦ hmul ▸ norm_coeff_mul_mul_pow_lt_of_forall_lt hc.le
      fun m₁ m₂ hsum ↦ hf.norm_coeff_mul_mul_pow_lt hg hc (by omega)⟩

end Multiplication

end SeminormedRing

variable {R : Type*} [NormedRing R] [IsUltrametricDist R] {c : ℝ} {f g : PowerSeries R}

/-- The Gauss norm is multiplicative on restricted power series at every positive radius. -/
theorem gaussNorm_mul_of_isRestricted [NormMulClass R] (hc : 0 < c) (hf : f.IsRestricted c)
    (hg : g.IsRestricted c) :
    (f * g).gaussNorm norm c = f.gaussNorm norm c * g.gaussNorm norm c := by
  let : Fact (0 < c) := ⟨hc⟩
  -- Mathlib's univariate predicates and norms abbreviate the Unit-indexed multivariate ones.
  simp only [PowerSeries.IsRestricted] at hf hg
  simpa only [PowerSeries.gaussNorm] using
    (MvPowerSeries.IsRestricted.gaussNorm_mul (c := fun _ : Unit ↦ c) hf hg)

end TauCeti.PowerSeries
