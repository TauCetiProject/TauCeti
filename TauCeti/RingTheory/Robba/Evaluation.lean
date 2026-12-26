/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.LaurentSeries
public import Mathlib.Topology.Algebra.Valued.NormedValued
public import TauCeti.RingTheory.Robba.LaurentOn
public import TauCeti.Topology.Algebra.Valued.ResidueField
import TauCeti.Analysis.Normed.Ring.Ultra
import TauCeti.RingTheory.Polynomial.Gauss.Valuation.ResidueField

/-!
# Evaluating Laurent series on an annulus at points

A coefficient family `a : ℤ → K` converging on the circle `|t| = ρ` defines a function on that
circle, and a member of `TauCeti.LaurentOn K I` defines a function on the annulus `|t| ∈ I`. The
points may lie in any complete ultrametric normed field `L` over `K`, for instance `ℂ_p` over a
complete subfield `K`: over `ℚ_p` the annulus `1/p < |t| < 1` has no `ℚ_p`-points at all, so the
values at points of a bigger field are needed to see a series as a function.

This file defines the value `∑ₙ aₙ wⁿ` at a point `w` (`TauCeti.laurentSeriesEval`) and shows that
evaluation at a nonzero point `w` with `‖w‖ ∈ I` is a homomorphism of `K`-algebras
`TauCeti.LaurentOn.eval` from `LaurentOn K I` to `L`. Evaluation is compatible with restriction to
smaller annuli, with extension of the coefficients and with the substitution `t ↦ c t`, and on
power series it is the usual sum `∑_{n ≥ 0} aₙ wⁿ`. A value has norm at most the Gauss norm on the
circle through the point.

When the residue field of `L` is infinite, the Gauss norm is attained. This applies to every
algebraically closed `L`, such as `ℂ_p`, whose residue field is algebraically closed
(`Valued.instIsAlgClosedResidueField`) and hence infinite. On every circle `|t| = ρ` through a
point of `L`, the largest value of `|f|` is `|f|_ρ`. The series is rescaled to the unit circle, and
the finitely many coefficients of largest weighted norm form a Laurent polynomial whose reduction
is nonzero; at a unit whose residue is not a root of that reduction, the value has norm exactly
`|f|_ρ`. In particular a series converging on the circle through a nonzero point of `L` is
determined by its values on that circle.

## Main definitions

* `TauCeti.laurentSeriesEval`: the value `∑ₙ aₙ wⁿ` of a coefficient family at a point.
* `TauCeti.LaurentOn.eval`: evaluation at a point of the annulus, as a `K`-algebra homomorphism.

## Main results

* `TauCeti.LaurentConvergesAt.hasSum_laurentSeriesEval`: the series converges at every point of
  a circle of convergence.
* `TauCeti.LaurentConvergesAt.laurentSeriesEval_add`,
  `TauCeti.LaurentConvergesAt.laurentSeriesEval_sub`, `TauCeti.laurentSeriesEval_smul`,
  `TauCeti.laurentSeriesEval_neg`: evaluation is linear on a circle of convergence.
* `TauCeti.norm_laurentSeriesEval_le`: a value has norm at most the Gauss norm.
* `TauCeti.laurentSeriesEval_coeff_coe`: on power series, the value is `∑_{n ≥ 0} aₙ wⁿ`.
* `TauCeti.LaurentOn.eval_restrict`, `TauCeti.LaurentOn.eval_map`,
  `TauCeti.LaurentOn.eval_rescale`: compatibility with restriction, extension of coefficients and
  `t ↦ c t`.
* `TauCeti.LaurentConvergesAt.isGreatest_norm_laurentSeriesEval`: when the residue field of `L` is
  infinite, the Gauss norm on a circle through a point of `L` is the maximum of the norms of the
  values on that circle.
* `TauCeti.LaurentConvergesAt.eq_of_laurentSeriesEval_eq`,
  `TauCeti.LaurentOn.eq_of_laurentSeriesEval_eq`: under the same hypothesis on `L`, two series
  converging on the circle through a nonzero point of `L` with the same values on it are equal.

## References

* M. Lazard, *Les zéros des fonctions analytiques d'une variable sur un corps valué complet*,
  Publ. Math. IHÉS 14 (1962), §1, p. 48, for the values of a Laurent series at points of a complete
  valued extension and the convergence condition.
* S. Bosch, U. Güntzer and R. Remmert, *Non-Archimedean Analysis*, §5.1.4, for the maximum principle
  for power series on the closed unit disc, whose reduction argument is used here on circles.
-/

public section

open Filter Topology
open scoped PowerSeries LaurentSeries

namespace TauCeti

/-! ### Values of coefficient families -/

section Def

variable {R L : Type*} [SMul R L] [DivisionRing L] [TopologicalSpace L]

/-- The value `∑ₙ aₙ wⁿ` of the Laurent series with coefficients `a` at the point `w`. It is
meaningful when the series converges on the circle `|t| = ‖w‖`
(`TauCeti.LaurentConvergesAt.hasSum_laurentSeriesEval`); otherwise it is the junk value of an
unconvergent `tsum`. -/
noncomputable def laurentSeriesEval (a : ℤ → R) (w : L) : L :=
  ∑' n : ℤ, a n • w ^ n

theorem laurentSeriesEval_def (a : ℤ → R) (w : L) :
    laurentSeriesEval a w = ∑' n : ℤ, a n • w ^ n :=
  (rfl)

end Def

/-- The value of the zero family is zero. -/
@[simp]
theorem laurentSeriesEval_zero {R L : Type*} [Zero R] [DivisionRing L] [TopologicalSpace L]
    [SMulWithZero R L] (w : L) : laurentSeriesEval (0 : ℤ → R) w = 0 := by
  simp [laurentSeriesEval_def]

/-- The value of a monomial: `laurentSeriesEval (c tⁿ) w = c wⁿ`. -/
@[simp]
theorem laurentSeriesEval_single {R L : Type*} [Zero R] [DivisionRing L] [TopologicalSpace L]
    [SMulWithZero R L] (n : ℤ) (c : R) (w : L) :
    laurentSeriesEval (Pi.single n c) w = c • w ^ n := by
  rw [laurentSeriesEval_def, tsum_eq_single n fun m hm ↦ by simp [Pi.single_eq_of_ne hm]]
  simp

/-- **The value of a power series**: for the coefficient family of a power series, which vanishes
in negative degrees, the value at `w` is `∑_{n ≥ 0} aₙ wⁿ`. -/
theorem laurentSeriesEval_coeff_coe {R L : Type*} [Semiring R] [DivisionRing L]
    [TopologicalSpace L] [SMulWithZero R L] (f : R⟦X⟧) (w : L) :
    laurentSeriesEval (f : R⸨X⸩).coeff w = ∑' n : ℕ, PowerSeries.coeff n f • w ^ n := by
  rw [laurentSeriesEval_def, ← Nat.cast_injective.tsum_eq]
  · simp
  · intro n hn
    rcases lt_or_ge n 0 with hneg | hnn
    · exact (hn (by simp [PowerSeries.coeff_coe, hneg])).elim
    · exact ⟨n.toNat, Int.toNat_of_nonneg hnn⟩

/-- Evaluation at `w` commutes with multiplication by a scalar. No convergence hypothesis is
needed. -/
@[simp]
theorem laurentSeriesEval_smul {R L : Type*} [DivisionRing R] [DivisionRing L] [TopologicalSpace L]
    [T2Space L] [Module R L] [ContinuousConstSMul R L] (c : R) (a : ℤ → R) (w : L) :
    laurentSeriesEval (c • a) w = c • laurentSeriesEval a w := by
  simp only [laurentSeriesEval_def, Pi.smul_apply, smul_assoc, tsum_const_smul'']

/-- Evaluation at `w` commutes with negation. No convergence hypothesis is needed. -/
@[simp]
theorem laurentSeriesEval_neg {R L : Type*} [Ring R] [DivisionRing L] [TopologicalSpace L]
    [T2Space L] [IsTopologicalAddGroup L] [Module R L] (a : ℤ → R) (w : L) :
    laurentSeriesEval (-a) w = -laurentSeriesEval a w := by
  simp only [laurentSeriesEval_def, Pi.neg_apply, neg_smul, tsum_neg]

section Normed

variable {K L : Type*} [NormedField K] [NormedField L] [NormedAlgebra K L] {a : ℤ → K} {w : L}

/-- The terms of a Laurent series tend to zero at every point of a circle of convergence. -/
theorem LaurentConvergesAt.tendsto_smul_zpow (ha : LaurentConvergesAt ‖w‖ a) :
    Tendsto (fun n ↦ a n • w ^ n) cofinite (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simpa only [norm_smul, norm_zpow] using laurentConvergesAt_iff.1 ha

variable [IsUltrametricDist L]

/-- **A value has norm at most the Gauss norm** on the circle through the point:
`‖∑ aₙ wⁿ‖ ≤ |a|_{‖w‖}`. The bound needs no convergence hypothesis; without convergence the value
is the junk value of the `tsum`. -/
theorem norm_laurentSeriesEval_le (a : ℤ → K) (w : L) :
    ‖laurentSeriesEval a w‖ ≤ laurentGaussNorm ‖w‖ a := by
  by_cases hb : BddAbove (Set.range fun n ↦ ‖a n‖ * ‖w‖ ^ n)
  · exact IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (laurentGaussNorm_nonneg _ _)
      fun n ↦ by simpa only [norm_smul, norm_zpow] using le_laurentGaussNorm hb n
  · -- unbounded terms do not tend to zero, so the series diverges and its value is `0`
    have hs : ¬Summable fun n ↦ a n • w ^ n := fun hs ↦ hb <| by
      have h := (tendsto_zero_iff_norm_tendsto_zero.1 hs.tendsto_cofinite_zero)
      simp only [norm_smul, norm_zpow] at h
      exact h.isBoundedUnder_le.bddAbove_range_of_cofinite
    rw [laurentSeriesEval_def, tsum_eq_zero_of_not_summable hs, norm_zero]
    exact laurentGaussNorm_nonneg _ _

variable [CompleteSpace L]

/-- **The Laurent series converges at every point of a circle of convergence.** -/
theorem LaurentConvergesAt.hasSum_laurentSeriesEval (ha : LaurentConvergesAt ‖w‖ a) :
    HasSum (fun n ↦ a n • w ^ n) (laurentSeriesEval a w) :=
  (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero ha.tendsto_smul_zpow).hasSum

/-- Evaluation at `w` is additive on coefficient families converging on the circle through `w`. -/
theorem LaurentConvergesAt.laurentSeriesEval_add {b : ℤ → K} (ha : LaurentConvergesAt ‖w‖ a)
    (hb : LaurentConvergesAt ‖w‖ b) :
    laurentSeriesEval (a + b) w = laurentSeriesEval a w + laurentSeriesEval b w := by
  simpa [laurentSeriesEval_def, add_smul] using
    (ha.hasSum_laurentSeriesEval.add hb.hasSum_laurentSeriesEval).tsum_eq

/-- Evaluation at `w` commutes with subtraction of coefficient families converging on the circle
through `w`. -/
theorem LaurentConvergesAt.laurentSeriesEval_sub {b : ℤ → K} (ha : LaurentConvergesAt ‖w‖ a)
    (hb : LaurentConvergesAt ‖w‖ b) :
    laurentSeriesEval (a - b) w = laurentSeriesEval a w - laurentSeriesEval b w := by
  rw [sub_eq_add_neg, ha.laurentSeriesEval_add hb.neg, laurentSeriesEval_neg, sub_eq_add_neg]

end Normed

/-! ### Evaluation as an algebra homomorphism -/

namespace LaurentOn

open IsConvolutionRing

/-- A series converging on `I` converges on the circle through every nonzero point `w` with
`‖w‖ ∈ I`. -/
theorem laurentConvergesAt {K L : Type*} [SeminormedRing K] [NormedField L] {I : Set ℝ} {w : L}
    (f : LaurentOn K I) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0) : LaurentConvergesAt ‖w‖ (f : ℤ → K) :=
  mem_laurentOnCoeff.1 f.property _ hw (norm_pos_iff.2 hw₀)

variable {K L : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [NormedAlgebra K L]
  {I J : Set ℝ} [Fact (I ∩ Set.Ioi 0).Nonempty] [Fact (J ∩ Set.Ioi 0).Nonempty] {w : L}

variable (K I) in
/-- **Evaluation at a point of the annulus**: for a nonzero `w ∈ L` with `‖w‖ ∈ I`, the map
`f ↦ f(w) = ∑ₙ aₙ wⁿ` is a homomorphism of `K`-algebras from the series converging on `I` to `L`.
-/
noncomputable def eval (w : L) (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0) : LaurentOn K I →ₐ[K] L where
  toFun f := laurentSeriesEval (f : ℤ → K) w
  map_one' := by simp
  map_mul' f g := by
    have hf := (laurentConvergesAt f hw hw₀).hasSum_laurentSeriesEval
    have hg := (laurentConvergesAt g hw hw₀).hasSum_laurentSeriesEval
    -- the products of the terms of `f(w)` and `g(w)` are summable over `ℤ × ℤ`
    have hprod := hf.mul_of_nonarchimedean hg
    -- group them by total degree `n`; the `n`-th group sums to the `n`-th coefficient of `f g`
    let e : ℤ × ℤ ≃ ℤ × ℤ :=
      { toFun := fun p ↦ (p.1 - p.2, p.2)
        invFun := fun p ↦ (p.1 + p.2, p.2)
        left_inv := fun p ↦ by simp
        right_inv := fun p ↦ by simp }
    refine ((laurentConvergesAt (f * g) hw hw₀).hasSum_laurentSeriesEval).unique
      (HasSum.prod_fiberwise ((e.hasSum_iff).2 hprod) fun n ↦ ?_)
    convert (hasSum_coeff_mul f g n).smul_const (w ^ n) using 1
    funext m
    simp only [Function.comp_apply, e, Equiv.coe_fn_mk]
    rw [smul_mul_smul_comm, ← zpow_add₀ hw₀, sub_add_cancel]
  map_zero' := by simp
  map_add' f g := (laurentConvergesAt f hw hw₀).laurentSeriesEval_add (laurentConvergesAt g hw hw₀)
  commutes' c := by
    rw [coe_algebraMap, laurentSeriesEval_single, zpow_zero, Algebra.algebraMap_eq_smul_one]

variable (hw : ‖w‖ ∈ I) (hw₀ : w ≠ 0)

theorem eval_apply (f : LaurentOn K I) :
    eval K I w hw hw₀ f = laurentSeriesEval (f : ℤ → K) w :=
  (rfl)

/-- The value `f(w)` is the sum of the convergent series `∑ₙ aₙ wⁿ`. -/
theorem hasSum_eval (f : LaurentOn K I) :
    HasSum (fun n ↦ (f : ℤ → K) n • w ^ n) (eval K I w hw hw₀ f) :=
  (laurentConvergesAt f hw hw₀).hasSum_laurentSeriesEval

@[simp]
theorem eval_monomial (n : ℤ) (c : K) : eval K I w hw hw₀ (monomial n c) = c • w ^ n := by
  simp [eval_apply]

/-- `|f(w)| ≤ |f|_{‖w‖}`. -/
theorem norm_eval_le (f : LaurentOn K I) :
    ‖eval K I w hw hw₀ f‖ ≤ laurentGaussNorm ‖w‖ (f : ℤ → K) :=
  norm_laurentSeriesEval_le _ _

/-- Evaluation is compatible with restriction to a smaller set of radii. -/
@[simp]
theorem eval_restrict (h : J ⊆ I) (hw : ‖w‖ ∈ J) (f : LaurentOn K I) :
    eval K J w hw hw₀ (restrict h f) = eval K I w (h hw) hw₀ f := by
  simp only [eval_apply, coe_restrict]

/-- Evaluation is compatible with extension of the coefficients along `K → K'`, for a complete
ultrametric normed field `K'` between `K` and `L`. -/
@[simp]
theorem eval_map {K' : Type*} [NormedField K'] [IsUltrametricDist K'] [CompleteSpace K']
    [NormedAlgebra K K'] [NormedAlgebra K' L] [IsScalarTower K K' L] (f : LaurentOn K I) :
    eval K' I w hw hw₀ (map (algebraMap K K') (algebraMap_isometry K K') f) =
      eval K I w hw hw₀ f := by
  simp [eval_apply, laurentSeriesEval_def, coe_map_apply, algebraMap_smul]

/-- **Evaluation after the substitution `t ↦ c t`** is evaluation at `c w`. -/
@[simp]
theorem eval_rescale (c : Kˣ) (h : ∀ ρ ∈ J, ‖(c : K)‖ * ρ ∈ I) (hw : ‖w‖ ∈ J)
    (f : LaurentOn K I) :
    eval K J w hw hw₀ (rescale c h f) =
      eval K I ((c : K) • w) (by simpa [norm_smul] using h _ hw)
        (smul_ne_zero c.ne_zero hw₀) f := by
  simp only [eval_apply, laurentSeriesEval_def, coe_rescale_apply]
  congr 1 with n
  rw [Algebra.smul_def (c : K) w, mul_zpow, ← map_zpow₀, ← Algebra.smul_def, smul_smul, mul_comm]

end LaurentOn

/-! ### The maximum principle on circles -/

section MaximumPrinciple

open scoped NormedField Valued

variable {L : Type*} [NormedField L] [IsUltrametricDist L] [Infinite 𝓀[L]]

/-- Over an ultrametric field with infinite residue field, a Laurent polynomial `∑_{n ∈ F} bₙ uⁿ`
has at some `u` of norm one a value of norm at least that of any given coefficient. -/
private theorem exists_norm_eq_one_and_norm_le_norm_sum_mul_zpow {F : Finset ℤ} (b : ℤ → L) {j : ℤ}
    (hj : j ∈ F) : ∃ u : L, ‖u‖ = 1 ∧ ‖b j‖ ≤ ‖∑ n ∈ F, b n * u ^ n‖ := by
  classical
  set N := F.min' ⟨j, hj⟩
  -- the polynomial `P = ∑ bₙ X^(n - N)` attains its Gauss norm at some `u` of norm one
  let P : Polynomial L := ∑ n ∈ F, Polynomial.C (b n) * Polynomial.X ^ (n - N).toNat
  have hPj : P.coeff (j - N).toNat = b j := by
    simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul_X_pow]
    refine (Finset.sum_eq_single j (fun n hn hnj ↦ ?_) fun h ↦ (h hj).elim).trans (by simp)
    have := F.min'_le n hn
    have := F.min'_le j hj
    exact ite_eq_right_iff.2 fun h ↦ absurd (by omega) hnj
  have : Infinite (IsLocalRing.ResidueField (NormedField.valuation (K := L)).valuationSubring) :=
    ‹Infinite 𝓀[L]›
  obtain ⟨u, hu, hP⟩ := Polynomial.exists_forall_valuation_eval_eq_gaussValuation
    (NormedField.valuation (K := L)) {()} (fun _ ↦ P) 1
  have hu1 : ‖u‖ = 1 := by simpa using congrArg NNReal.toReal hu
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (hu1 ▸ one_ne_zero)
  -- `∑ bₙ uⁿ = uᴺ P(u)`
  have hsum : ∑ n ∈ F, b n * u ^ n = u ^ N * P.eval u := by
    simp only [P, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    rw [← zpow_natCast, Int.toNat_of_nonneg (sub_nonneg.2 (F.min'_le n hn)), mul_left_comm,
      ← zpow_add₀ hu0, add_sub_cancel]
  refine ⟨u, hu1, ?_⟩
  rw [hsum, norm_mul, norm_zpow, hu1, one_zpow, one_mul]
  have h := Polynomial.le_gaussValuation (NormedField.valuation (K := L))
    (NormedField.valuation (1 : L)) P (j - N).toNat
  rw [← hP () (Finset.mem_singleton_self _), hPj] at h
  simpa [← NNReal.coe_le_coe] using h

variable {K : Type*} [NormedField K] [NormedAlgebra K L] [CompleteSpace L] {a : ℤ → K} {c : L}

/-- **The maximum principle on a circle**: over a complete ultrametric field `L` with infinite
residue field, a Laurent series converging on the circle `|t| = ‖c‖` through a point `c` of `L`
has a value of norm exactly `|a|_{‖c‖}` at some point of that circle. -/
theorem LaurentConvergesAt.exists_norm_laurentSeriesEval_eq (ha : LaurentConvergesAt ‖c‖ a) :
    ∃ z : L, ‖z‖ = ‖c‖ ∧ ‖laurentSeriesEval a z‖ = laurentGaussNorm ‖c‖ a := by
  rcases (laurentGaussNorm_nonneg ‖c‖ a).eq_or_lt with h0 | hM
  · exact ⟨c, rfl, le_antisymm (h0 ▸ norm_laurentSeriesEval_le a c) (h0 ▸ norm_nonneg _)⟩
  set M := laurentGaussNorm ‖c‖ a
  -- the rescaled coefficients are `aₙ cⁿ`, the largest of which has norm `M`
  obtain ⟨j, hj⟩ := ha.exists_norm_mul_zpow_eq_laurentGaussNorm
  -- the finitely many indices `F` whose terms reach `M / 2`
  have hS : {n | ¬‖a n‖ * ‖c‖ ^ n < M / 2}.Finite :=
    eventually_cofinite.1 <| (laurentConvergesAt_iff.1 ha).eventually (gt_mem_nhds (half_pos hM))
  set F := hS.toFinset
  have hjF : j ∈ F := by
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hj, not_lt]
    linarith
  -- the Laurent polynomial of these terms has a value of norm at least `M` on the unit circle
  obtain ⟨u, hu1, hu⟩ := exists_norm_eq_one_and_norm_le_norm_sum_mul_zpow (fun n ↦ a n • c ^ n) hjF
  have hz1 : ‖c * u‖ = ‖c‖ := by rw [norm_mul, hu1, mul_one]
  have hz : LaurentConvergesAt ‖c * u‖ a := by rwa [hz1]
  refine ⟨c * u, hz1,
    le_antisymm ((norm_laurentSeriesEval_le a (c * u)).trans_eq (by rw [hz1])) ?_⟩
  have hhead : M ≤ ‖∑ n ∈ F, a n • (c * u) ^ n‖ := by
    simpa only [norm_smul, norm_zpow, hj, mul_zpow, smul_mul_assoc] using hu
  -- the other terms sum to an element of norm at most `M / 2`
  have htail : ‖∑' n : ↥((F : Set ℤ)ᶜ), a n • (c * u) ^ (n : ℤ)‖ ≤ M / 2 := by
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (half_pos hM).le fun n ↦ ?_
    have hn : (n : ℤ) ∉ F := n.property
    simp only [F, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hn
    rw [norm_smul, norm_zpow, hz1]
    exact hn.le
  rw [laurentSeriesEval_def, ← hz.hasSum_laurentSeriesEval.summable.sum_add_tsum_compl (s := F),
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith)]
  exact hhead.trans (le_max_left _ _)

/-- **The Gauss norm is the maximum of the values on the circle**: over a complete ultrametric field
`L` with infinite residue field, `|a|_{‖c‖}` is the largest norm of a value of a convergent Laurent
series on the circle of radius `‖c‖` in `L`. -/
theorem LaurentConvergesAt.isGreatest_norm_laurentSeriesEval (ha : LaurentConvergesAt ‖c‖ a) :
    IsGreatest ((fun z : L ↦ ‖laurentSeriesEval a z‖) '' Metric.sphere 0 ‖c‖)
      (laurentGaussNorm ‖c‖ a) := by
  obtain ⟨z, hz, hza⟩ := ha.exists_norm_laurentSeriesEval_eq
  refine ⟨⟨z, mem_sphere_zero_iff_norm.2 hz, hza⟩, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  rw [mem_sphere_zero_iff_norm] at hy
  simpa only [hy] using norm_laurentSeriesEval_le a y

/-- **A Laurent series vanishing on a circle is zero**: over a complete ultrametric field `L` with
infinite residue field, a series converging on the circle through a nonzero point `c` of `L` and
vanishing at every point of that circle has all coefficients zero. -/
theorem LaurentConvergesAt.eq_zero_of_laurentSeriesEval_eq_zero (ha : LaurentConvergesAt ‖c‖ a)
    (hc : c ≠ 0) (h : ∀ z : L, ‖z‖ = ‖c‖ → laurentSeriesEval a z = 0) : a = 0 := by
  obtain ⟨z, hz, hza⟩ := ha.exists_norm_laurentSeriesEval_eq
  rw [h z hz, norm_zero, eq_comm] at hza
  exact (laurentGaussNorm_eq_zero_iff (norm_pos_iff.2 hc) ha.bddAbove).1 hza

/-- **A Laurent series is determined by its values on one circle**: over a complete ultrametric
field `L` with infinite residue field, two series converging on the circle through a nonzero point
`c` of `L` that agree at every point of that circle are equal. -/
theorem LaurentConvergesAt.eq_of_laurentSeriesEval_eq {b : ℤ → K} (ha : LaurentConvergesAt ‖c‖ a)
    (hb : LaurentConvergesAt ‖c‖ b) (hc : c ≠ 0)
    (h : ∀ z : L, ‖z‖ = ‖c‖ → laurentSeriesEval a z = laurentSeriesEval b z) : a = b :=
  sub_eq_zero.1 <| (ha.sub hb).eq_zero_of_laurentSeriesEval_eq_zero hc fun z hz ↦ by
    rw [LaurentConvergesAt.laurentSeriesEval_sub (hz ▸ ha) (hz ▸ hb), h z hz, sub_self]

/-- **A series on an annulus is determined by its values on one circle**: over a complete
ultrametric field `L` with infinite residue field, two series converging on `I` that agree at every
point of the circle through a nonzero point `c` of `L` with `‖c‖ ∈ I` are equal. -/
theorem LaurentOn.eq_of_laurentSeriesEval_eq {I : Set ℝ} {f g : LaurentOn K I} (hc : ‖c‖ ∈ I)
    (hc₀ : c ≠ 0) (h : ∀ z : L, ‖z‖ = ‖c‖ →
      laurentSeriesEval (f : ℤ → K) z = laurentSeriesEval (g : ℤ → K) z) : f = g :=
  Subtype.ext <|
    (f.laurentConvergesAt hc hc₀).eq_of_laurentSeriesEval_eq (g.laurentConvergesAt hc hc₀) hc₀ h

end MaximumPrinciple

end TauCeti
