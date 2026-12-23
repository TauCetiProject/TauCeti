/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Order.Filter.Cofinite.Basic
public import TauCeti.RingTheory.NovikovSeries.ExpLog
public import TauCeti.RingTheory.NovikovSeries.InfiniteProduct

/-!
# Orbit zeta functions and their Euler products

Let `γ : ι → H` be a family of exponents of positive period `N (γ i) > 0`, with only finitely many
below each cutoff, that is `N ∘ γ` tends to `∞` along the cofinite filter. Think of `γ i` as the
class of the `i`-th primitive periodic orbit of a flow, of the `(k + 1)`-fold iterate of that orbit
as having class `(k + 1) • γ i` and multiplicity `k + 1`, and of `ε i (k + 1)` as the Lefschetz sign
of that iterate. Over a commutative `ℚ`-algebra `K`, the *orbit logarithm*
(`TauCeti.NovikovSeries.orbitLog`) is the series of all iterates of all orbits, each weighted by
its sign divided by its multiplicity,

`L = ∑ᵢ ∑ₖ ε i (k + 1) / (k + 1) · e^((k + 1) • γ i)`,

and the *orbit zeta function* (`TauCeti.NovikovSeries.orbitZeta`) is its exponential `ζ = exp L`.
The orbit logarithm lies in the positive ideal, so `ζ` is a unit whose difference with `1` is
supported in positive periods (`TauCeti.NovikovSeries.isUnit_orbitZeta`,
`TauCeti.NovikovSeries.orbitZeta_sub_one_mem_periodFiltration`).

Over any commutative ring `R`, for coefficients `r : ι → R` and integer exponents `m : ι → ℤ`, the
*Euler product* `∏ᵢ (1 - r i e^(γ i)) ^ m i` (`TauCeti.NovikovSeries.eulerProduct`, in
`TauCeti.RingTheory.NovikovSeries.InfiniteProduct`) converges in the period topology, and it is
natural in the coefficient ring and in exponent maps rescaling periods
(`TauCeti.NovikovSeries.mapRingHom_eulerProduct`).

**Product formula.** Suppose that the signs of the iterates of each orbit form a geometric
sequence: `ε i (k + 1) = ε i 1 * σ i ^ k` for a sign `σ i = ±1`. For the iterates of a periodic
orbit whose return map has `i₋` real eigenvalues below `-1`, this holds with `σ = (-1) ^ i₋`. Then
the logarithm `log (1 - σ e^γ) = -∑ₖ σᵏ⁺¹ e^((k + 1) • γ) / (k + 1)` shows that each orbit
contributes `exp (∑ₖ ε (k + 1) / (k + 1) · e^((k + 1) • γ)) = (1 - σ e^γ) ^ (-ε 1 * σ)`, and since
the exponential carries convergent sums in the positive ideal to convergent products,

`ζ = ∏ᵢ (1 - σ i e^(γ i)) ^ (-(ε i 1 * σ i))`

(`TauCeti.NovikovSeries.orbitZeta_eq_eulerProduct`). The right side is the image of the same
Euler product with integer coefficients, so `ζ` has integer coefficients
(`TauCeti.NovikovSeries.orbitZeta_eq_mapRingHom_eulerProduct`). Neither the injectivity of `N` nor
the discreteness of its image is used, and the exponent group may have torsion.

The orbit logarithm and the orbit zeta function are natural: the pushforward along a ring
homomorphism of coefficients and an exponent homomorphism `φ` rescaling periods
(`TauCeti.NovikovSeries.mapRingHom`) sends them to those of the classes `φ (γ i)`, with the same
signs (`TauCeti.NovikovSeries.mapRingHom_orbitLog`, `TauCeti.NovikovSeries.mapRingHom_orbitZeta`).
For an integer-valued period map this is the specialisation to one variable, treated in
`TauCeti.RingTheory.NovikovSeries.OrbitZeta.Univariate`.

The specialisation of the product formula to the Lefschetz signs `sgn det (1 - f ^ k)` of
linearized return maps `f` is in `TauCeti.RingTheory.NovikovSeries.OrbitZeta.ReturnMap`, and the
orbit zeta function of a single orbit is computed in
`TauCeti.RingTheory.NovikovSeries.OrbitZeta.Single`.

## Main definitions

* `TauCeti.NovikovSeries.orbitLog`: the orbit logarithm `∑ᵢ ∑ₖ ε i (k + 1) / (k + 1) ·
  e^((k + 1) • γ i)`.
* `TauCeti.NovikovSeries.orbitZeta`: the orbit zeta function, the exponential of the orbit
  logarithm.

## Main results

* `TauCeti.NovikovSeries.orbitZeta_def`: the orbit zeta function is the exponential of the orbit
  logarithm.
* `TauCeti.NovikovSeries.hasSum_orbitLog`, `TauCeti.NovikovSeries.orbitLog_mem_periodFiltration`:
  convergence and support of the orbit logarithm.
* `TauCeti.NovikovSeries.orbitLog_mem_nonnegSubring`, `TauCeti.NovikovSeries.orbitLog_mem_posIdeal`:
  the orbit logarithm lies in the positive ideal of the nonnegative subring.
* `TauCeti.NovikovSeries.isUnit_orbitZeta`,
  `TauCeti.NovikovSeries.orbitZeta_sub_one_mem_periodFiltration`: the orbit zeta function is a unit
  congruent to `1` above every positive lower bound of the periods.
* `TauCeti.NovikovSeries.coeff_orbitZeta_eq_zero_of_lt_of_ne_zero`: the orbit zeta function
  vanishes at every nonzero class of period below a positive lower bound of the periods.
* `TauCeti.NovikovSeries.log_orbitZeta`, `TauCeti.NovikovSeries.orbitZeta_eq_orbitZeta_iff`: the
  logarithm of the orbit zeta function is the orbit logarithm, so the orbit zeta function
  determines it.
* `TauCeti.NovikovSeries.orbitLog_sub_orbitLog_mem_periodFiltration`,
  `TauCeti.NovikovSeries.orbitZeta_sub_orbitZeta_mem_periodFiltration`: below a period cutoff `C`,
  the orbit logarithm and the orbit zeta function only depend on the signs of the iterates of
  period below `C`.
* `TauCeti.NovikovSeries.orbitZeta_eq_eulerProduct`: the product formula.
* `TauCeti.NovikovSeries.orbitZeta_eq_mapRingHom_eulerProduct`: integrality of the orbit zeta
  function.
* `TauCeti.NovikovSeries.orbitLog_sigma`, `TauCeti.NovikovSeries.orbitZeta_sigma`: listing the
  `i`-th orbit `c i` times multiplies its signs by `c i`.
* `TauCeti.NovikovSeries.orbitLog_sumElim`, `TauCeti.NovikovSeries.orbitZeta_sumElim`: the orbit
  logarithm of a disjoint union of orbit families is the sum, and the orbit zeta function the
  product.
* `TauCeti.NovikovSeries.hasSum_orbitLog_sigma_fin`: listing the `i`-th orbit `c i` times and
  dividing the weight of each copy by `c i` sums to the orbit logarithm.
* `TauCeti.NovikovSeries.finite_setOf_succ_nsmul_eq`,
  `TauCeti.NovikovSeries.finite_support_ite_succ_nsmul_eq`, `TauCeti.NovikovSeries.coeff_orbitLog`:
  only finitely many iterates have a given class, and the coefficient of the orbit logarithm at a
  class is the sum of `ε i (k + 1) / (k + 1)` over them.
* `TauCeti.NovikovSeries.coeff_orbitLog_succ_nsmul`,
  `TauCeti.NovikovSeries.orbitLog_eq_orbitLog_iff_of_injective`,
  `TauCeti.NovikovSeries.orbitZeta_eq_orbitZeta_iff_of_injective`: when distinct iterates have
  distinct classes, the coefficient at the class of an iterate is its sign divided by its
  multiplicity, so the orbit logarithm and the orbit zeta function determine the signs.
* `TauCeti.NovikovSeries.mapRingHom_orbitLog`, `TauCeti.NovikovSeries.mapRingHom_orbitZeta`:
  naturality under pushforward along coefficient and exponent maps.

## References

* M. Hutchings and Y.-J. Lee, *Circle-valued Morse theory and Reidemeister torsion*,
  Geom. Topol. 3 (1999), Section 2.
* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
-/

public section

noncomputable section

open Filter Topology

namespace TauCeti.NovikovSeries

section OrbitZeta

variable {ι H : Type*} [AddCommMonoid H] {N : H →+ ℝ} {γ : ι → H} {K : Type*} [CommRing K]
  [Algebra ℚ K]

/-- The **orbit logarithm** `∑ᵢ ∑ₖ ε i (k + 1) / (k + 1) · e^((k + 1) • γ i)`: for primitive
periodic orbits of classes `γ i`, with `ε i n` the sign of the `n`-fold iterate of the `i`-th
orbit, each iterate contributes its class weighted by its sign divided by its multiplicity. The
value `ε i 0` is not used. -/
def orbitLog (K : Type*) [CommRing K] [Algebra ℚ K] (N : H →+ ℝ) (γ : ι → H) (ε : ι → ℕ → ℤ) :
    NovikovSeries K H N :=
  ∑' p : ι × ℕ, single ((p.2 + 1) • γ p.1) (algebraMap ℚ K ((ε p.1 (p.2 + 1) : ℚ) / (p.2 + 1 : ℕ)))

/-- The orbit logarithm is the sum over the pairs `(i, k)` of the terms
`ε i (k + 1) / (k + 1) · e^((k + 1) • γ i)`. -/
theorem orbitLog_def (ε : ι → ℕ → ℤ) :
    orbitLog K N γ ε = ∑' p : ι × ℕ,
      single ((p.2 + 1) • γ p.1) (algebraMap ℚ K ((ε p.1 (p.2 + 1) : ℚ) / (p.2 + 1 : ℕ))) :=
  (rfl)

/-- The **orbit zeta function** `exp (∑ᵢ ∑ₖ ε i (k + 1) / (k + 1) · e^((k + 1) • γ i))`, the
exponential of the orbit logarithm `TauCeti.NovikovSeries.orbitLog`. -/
def orbitZeta (K : Type*) [CommRing K] [Algebra ℚ K] (N : H →+ ℝ) (γ : ι → H)
    (ε : ι → ℕ → ℤ) : NovikovSeries K H N :=
  NormedSpace.exp (orbitLog K N γ ε)

/-- The orbit zeta function is the exponential of the orbit logarithm. -/
theorem orbitZeta_def (ε : ι → ℕ → ℤ) :
    orbitZeta K N γ ε = NormedSpace.exp (orbitLog K N γ ε) :=
  (rfl)

/-- The `(k + 1)`-fold iterate of an orbit of class `g` has period `(k + 1) * N g`. -/
private theorem period_succ_nsmul (g : H) (k : ℕ) : N ((k + 1) • g) = ((k : ℝ) + 1) * N g := by
  rw [map_nsmul, nsmul_eq_mul]
  push_cast
  ring

/-- The term of the orbit logarithm of the `(k + 1)`-fold iterate of an orbit of class `g` lies
above the period `N g` when `N g ≥ 0`. -/
private theorem single_iterate_mem_periodFiltration {g : H} (hg : 0 ≤ N g) (k : ℕ) (q : ℚ) :
    (single ((k + 1) • g) (algebraMap ℚ K q) : NovikovSeries K H N) ∈ periodFiltration K N (N g) :=
  antitone_periodFiltration (by
    rw [period_succ_nsmul]
    nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]) (single_mem_periodFiltration _ _)

/-- Only finitely many iterates of the orbits have period at most `C`, when only finitely many
periods lie below each cutoff. -/
private theorem finite_setOf_succ_mul_le (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (C : ℝ) :
    {p : ι × ℕ | ((p.2 : ℝ) + 1) * N (γ p.1) ≤ C}.Finite := by
  obtain ⟨c, hc, hcγ⟩ := hfin.exists_gt_forall_le hpos
  -- An iterate of period at most `C` comes from an orbit of period at most `C`, iterated at most
  -- `C / c` times.
  refine ((((northcott_iff_tendsto _).2 hfin).finite_le C).prod
    (Set.finite_Iic ⌊C / c⌋₊)).subset ?_
  rintro ⟨i, k⟩ (hik : ((k : ℝ) + 1) * N (γ i) ≤ C)
  have hk : (k : ℝ) ≤ C / c := by
    rw [le_div_iff₀ hc]
    nlinarith [hcγ i, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
  refine ⟨?_, Nat.le_floor hk⟩
  simp only [Set.mem_ofPred_eq]
  nlinarith [hpos i, (Nat.cast_nonneg k : (0 : ℝ) ≤ k)]

/-- The orbit logarithm converges in the period topology when only finitely many periods lie below
each cutoff. -/
theorem hasSum_orbitLog (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) :
    HasSum (fun p : ι × ℕ => (single ((p.2 + 1) • γ p.1)
      (algebraMap ℚ K ((ε p.1 (p.2 + 1) : ℚ) / (p.2 + 1 : ℕ))) : NovikovSeries K H N))
      (orbitLog K N γ ε) := by
  refine (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (hasBasis_nhds_zero.tendsto_right_iff.2 fun C _ => eventually_cofinite.2 ?_)).hasSum
  -- A term below the cutoff `C` comes from an iterate of period below `C`.
  refine (finite_setOf_succ_mul_le hpos hfin C).subset fun p hp => ?_
  have hlt : ((p.2 : ℝ) + 1) * N (γ p.1) < C := by
    refine lt_of_not_ge fun hC =>
      hp (antitone_periodFiltration ?_ (single_mem_periodFiltration _ _))
    rwa [period_succ_nsmul]
  exact hlt.le

/-- The orbit logarithm lies above every nonnegative lower bound of the periods. -/
theorem orbitLog_mem_periodFiltration {c : ℝ} (hc₀ : 0 ≤ c) (hc : ∀ i, c ≤ N (γ i))
    (ε : ι → ℕ → ℤ) : orbitLog K N γ ε ∈ periodFiltration K N c :=
  tsum_mem (isClosed_periodFiltration c) fun p =>
    antitone_periodFiltration (hc p.1) (single_iterate_mem_periodFiltration (hc₀.trans (hc p.1))
      _ _)

/-- The orbit logarithm lies in the nonnegative subring when all periods are nonnegative. -/
theorem orbitLog_mem_nonnegSubring (hγ : ∀ i, 0 ≤ N (γ i)) (ε : ι → ℕ → ℤ) :
    orbitLog K N γ ε ∈ nonnegSubring K N :=
  mem_nonnegSubring.2 (mem_periodFiltration.1 (orbitLog_mem_periodFiltration le_rfl hγ ε))

/-- The orbit logarithm lies in the positive ideal when all periods are positive: every term
vanishes at the exponents of nonpositive period. -/
theorem orbitLog_mem_posIdeal (hpos : ∀ i, 0 < N (γ i)) (ε : ι → ℕ → ℤ) :
    (⟨orbitLog K N γ ε, orbitLog_mem_nonnegSubring (fun i => (hpos i).le) ε⟩ :
      nonnegSubring K N) ∈ posIdeal K N :=
  mem_posIdeal.2 fun h hh => coeff_tsum_eq_zero fun p => mem_periodFiltration.1
    (single_iterate_mem_periodFiltration (hpos p.1).le _ _) h (hh.trans_lt (hpos p.1))

/-- The orbit zeta function is congruent to `1` above every positive lower bound of the periods.
In particular its coefficients of nonpositive period are those of `1`. -/
theorem orbitZeta_sub_one_mem_periodFiltration {c : ℝ} (hc₀ : 0 < c) (hc : ∀ i, c ≤ N (γ i))
    (ε : ι → ℕ → ℤ) : orbitZeta K N γ ε - 1 ∈ periodFiltration K N c := by
  have hLpos := orbitLog_mem_posIdeal (K := K) (fun i => hc₀.trans_le (hc i)) ε
  have h := (isTopologicallyNilpotent_of_mem_posIdeal' hLpos).exp_sub_one_mem
    (I := periodIdeal K N c) (mem_periodIdeal.2 (orbitLog_mem_periodFiltration hc₀.le hc ε))
  rw [orbitZeta_def, ← coe_exp_nonnegSubring ⟨orbitLog K N γ ε,
    orbitLog_mem_nonnegSubring (fun i => hc₀.le.trans (hc i)) ε⟩]
  simpa using h

/-- The orbit zeta function vanishes at every nonzero class `h` of period below a positive lower
bound `c` of the periods: there it agrees with `1`. -/
theorem coeff_orbitZeta_eq_zero_of_lt_of_ne_zero {c : ℝ} (hc₀ : 0 < c) (hc : ∀ i, c ≤ N (γ i))
    {ε : ι → ℕ → ℤ} {h : H} (hh : h ≠ 0) (hN : N h < c) : (orbitZeta K N γ ε).coeff h = 0 := by
  classical
  simpa [coeff_sub, sub_eq_zero, coeff_one, hh] using
    mem_periodFiltration.1 (orbitZeta_sub_one_mem_periodFiltration (K := K) hc₀ hc ε) h hN

/-- The orbit zeta function is a unit. -/
theorem isUnit_orbitZeta (hpos : ∀ i, 0 < N (γ i)) (ε : ι → ℕ → ℤ) :
    IsUnit (orbitZeta K N γ ε) := by
  rw [orbitZeta_def, ← coe_exp_nonnegSubring ⟨orbitLog K N γ ε,
    orbitLog_mem_nonnegSubring (fun i => (hpos i).le) ε⟩,
    ← coe_expMulEquiv_apply (K := K) (N := N) ⟨_, orbitLog_mem_posIdeal hpos ε⟩]
  exact (Units.isUnit _).map (nonnegSubring K N).subtype

/-- **The logarithm of the orbit zeta function** is the orbit logarithm, when all periods are
positive: on the positive ideal the logarithm inverts the exponential. -/
theorem log_orbitZeta (hpos : ∀ i, 0 < N (γ i)) (ε : ι → ℕ → ℤ) :
    NormedSpace.log (orbitZeta K N γ ε) = orbitLog K N γ ε := by
  have h := congrArg (fun a : nonnegSubring K N => (a : NovikovSeries K H N))
    (isTopologicallyNilpotent_of_mem_posIdeal' (orbitLog_mem_posIdeal (K := K) hpos ε)).log_exp
  simpa only [coe_log_nonnegSubring, coe_exp_nonnegSubring, orbitZeta_def] using h

/-- **The orbit zeta function determines the orbit logarithm.** When all periods are positive, two
sign assignments have the same orbit zeta function exactly when they have the same orbit
logarithm. -/
theorem orbitZeta_eq_orbitZeta_iff (hpos : ∀ i, 0 < N (γ i)) {ε ε' : ι → ℕ → ℤ} :
    orbitZeta K N γ ε = orbitZeta K N γ ε' ↔ orbitLog K N γ ε = orbitLog K N γ ε' := by
  refine ⟨fun h => ?_, fun h => by rw [orbitZeta_def, orbitZeta_def, h]⟩
  rw [← log_orbitZeta hpos ε, ← log_orbitZeta hpos ε', h]

/-- **Orbit logarithms agree below a cutoff.** If two sign assignments agree on every iterate of
period below `C`, that is `ε i n = ε' i n` whenever `n ≠ 0` and `n * N (γ i) < C`, then their
orbit logarithms agree below `C`. -/
theorem orbitLog_sub_orbitLog_mem_periodFiltration (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) {C : ℝ} {ε ε' : ι → ℕ → ℤ}
    (hε : ∀ i (n : ℕ), n ≠ 0 → n * N (γ i) < C → ε i n = ε' i n) :
    orbitLog K N γ ε - orbitLog K N γ ε' ∈ periodFiltration K N C := by
  have h := (hasSum_orbitLog (K := K) hpos hfin ε).sub (hasSum_orbitLog hpos hfin ε')
  refine h.tsum_eq ▸ tsum_mem (isClosed_periodFiltration C) fun ⟨i, k⟩ => ?_
  by_cases hk : ((k : ℝ) + 1) * N (γ i) < C
  · rw [hε i (k + 1) k.succ_ne_zero (by push_cast; exact hk), sub_self]
    exact zero_mem _
  -- Otherwise both terms lie above the period `(k + 1) * N (γ i) ≥ C` of the iterate.
  have hC : C ≤ N ((k + 1) • γ i) := by
    rw [period_succ_nsmul]
    exact not_lt.1 hk
  exact sub_mem (antitone_periodFiltration hC (single_mem_periodFiltration _ _))
    (antitone_periodFiltration hC (single_mem_periodFiltration _ _))

/-- **Orbit zeta functions agree below a cutoff.** If two sign assignments agree on every iterate
of period below `C`, that is `ε i n = ε' i n` whenever `n ≠ 0` and `n * N (γ i) < C`, then their
orbit zeta functions agree below `C`: the coefficients of `exp L` below `C` only see those of `L`
below `C`. -/
theorem orbitZeta_sub_orbitZeta_mem_periodFiltration (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) {C : ℝ} {ε ε' : ι → ℕ → ℤ}
    (hε : ∀ i (n : ℕ), n ≠ 0 → n * N (γ i) < C → ε i n = ε' i n) :
    orbitZeta K N γ ε - orbitZeta K N γ ε' ∈ periodFiltration K N C :=
  (exp_sub_exp_mem_periodFiltration_iff (orbitLog_mem_posIdeal hpos ε)
    (orbitLog_mem_posIdeal hpos ε')).2 (orbitLog_sub_orbitLog_mem_periodFiltration hpos hfin hε)

/-- The orbit logarithm of a single orbit whose iterates have signs `ε (k + 1) = ε 1 * σ ^ k` is
`-(ε 1 * σ)` times the logarithm of `1 - σ e^g`. -/
private theorem hasSum_single_iterate {g : H} (hg : 0 < N g) (ε : ℕ → ℤ) (σ : ℤˣ)
    (hε : ∀ k, ε (k + 1) = ε 1 * σ ^ k) :
    HasSum (fun k : ℕ => (single ((k + 1) • g) (algebraMap ℚ K ((ε (k + 1) : ℚ) / (k + 1 : ℕ))) :
      NovikovSeries K H N)) ((-(ε 1 * σ) : ℤ) •
        ((NormedSpace.log ((unitsOneSubSingle hg ((σ : ℤ) : K) : nonnegSubring K N)) :
          nonnegSubring K N) : NovikovSeries K H N)) := by
  have h := (hasSum_log_one_sub (single_mem_posIdeal hg ((σ : ℤ) : K))).const_smul
    (-(ε 1 * σ) : ℤ)
  rw [val_unitsOneSubSingle, coe_log_nonnegSubring]
  convert h using 1
  funext k
  simp only [single_pow, smul_single, smul_neg, ← single_neg]
  congr 1
  have hq : ((ε (k + 1) : ℚ) / (k + 1 : ℕ)) =
      ((-(ε 1 * σ) : ℤ) : ℚ) * -(((k + 1 : ℕ) : ℚ)⁻¹ * ((σ : ℤ) : ℚ) ^ (k + 1)) := by
    rw [hε]
    rcases Int.units_eq_one_or σ with rfl | rfl <;> push_cast <;> ring
  rw [hq]
  simp [Algebra.smul_def]

/-- **The product formula.** If the signs of the iterates of each orbit form a geometric sequence,
`ε i (k + 1) = ε i 1 * σ i ^ k` with `σ i = ±1`, then the orbit zeta function is the Euler product
`∏ᵢ (1 - σ i e^(γ i)) ^ (-(ε i 1 * σ i))`. -/
theorem orbitZeta_eq_eulerProduct (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) (σ : ι → ℤˣ)
    (hε : ∀ i k, ε i (k + 1) = ε i 1 * σ i ^ k) :
    orbitZeta K N γ ε =
      eulerProduct γ hpos (fun i => ((σ i : ℤ) : K)) (fun i => -(ε i 1 * σ i)) := by
  have hLpos := orbitLog_mem_posIdeal (K := K) hpos ε
  -- `u i = 1 - σ i e^(γ i)` is a principal unit for the positive ideal; `ℓ i` is the multiple
  -- `-(ε i 1 * σ i) • log (u i)` of its logarithm.
  let u (i : ι) := unitsOneSubSingle (hpos i) ((σ i : ℤ) : K)
  have hu (i : ι) : u i ∈ (posIdeal K N).principalUnitGroup :=
    unitsOneSubSingle_mem_principalUnitGroup_posIdeal (hpos i) _
  let ℓ (i : ι) : posIdeal K N := (-(ε i 1 * σ i) : ℤ) •
    ((expMulEquiv K N).symm ⟨u i, hu i⟩).toAdd
  have hℓ (i : ι) : ((ℓ i : nonnegSubring K N) : NovikovSeries K H N) =
      (-(ε i 1 * σ i) : ℤ) •
        ((NormedSpace.log (u i : nonnegSubring K N) : nonnegSubring K N) :
          NovikovSeries K H N) := by
    simp [ℓ]
  -- The orbit logarithm is the sum over the orbits of the `ℓ i`, computed in the nonnegative
  -- subring.
  have hsum : HasSum (fun i => (ℓ i : nonnegSubring K N))
      ⟨_, orbitLog_mem_nonnegSubring (fun i => (hpos i).le) ε⟩ := by
    refine (Topology.IsInducing.subtypeVal.hasSum_iff (g := (nonnegSubring K N).subtype)
      _ _).1 ?_
    refine (hasSum_orbitLog hpos hfin ε).prod_fiberwise fun i => ?_
    rw [Function.comp_apply, Subring.coe_subtype, hℓ]
    exact hasSum_single_iterate (hpos i) (ε i) (σ i) (hε i)
  -- So its exponential is the product of the `exp (ℓ i) = u i ^ (-(ε i 1 * σ i))`.
  have hprod := HasSum.exp_of_mem_ideal (S := nonnegSubring K N) (I := posIdeal K N)
    (fun _ => isTopologicallyNilpotent_of_mem_posIdeal') hsum (fun i => (ℓ i).property) hLpos
  have hexp (i : ι) : NormedSpace.exp (ℓ i : nonnegSubring K N) =
      (↑(u i ^ (-(ε i 1 * σ i))) : nonnegSubring K N) := by
    have h1 : expMulEquiv K N (.ofAdd (ℓ i)) = ⟨u i, hu i⟩ ^ (-(ε i 1 * σ i)) := by
      rw [ofAdd_zsmul, map_zpow, ofAdd_toAdd, MulEquiv.apply_symm_apply]
    rw [← coe_expMulEquiv_apply (K := K) (N := N) (ℓ i), h1, SubgroupClass.coe_zpow]
  have h := hprod.map (nonnegSubring K N).subtype continuous_subtypeVal
  rw [Subring.coe_subtype] at h
  rw [orbitZeta_def, ← coe_exp_nonnegSubring ⟨orbitLog K N γ ε, _⟩]
  exact h.unique ((hasProd_eulerProduct hfin _ _).congr_fun fun i => by simp [hexp, u])

/-- **Integrality of the orbit zeta function.** Under the hypotheses of the product formula, the
orbit zeta function is the image of the Euler product `∏ᵢ (1 - σ i e^(γ i)) ^ (-(ε i 1 * σ i))`
with integer coefficients. -/
theorem orbitZeta_eq_mapRingHom_eulerProduct (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) (σ : ι → ℤˣ)
    (hε : ∀ i k, ε i (k + 1) = ε i 1 * σ i ^ k) :
    orbitZeta K N γ ε = mapRingHom (Int.castRingHom K) (AddMonoidHom.id H) ⟨1, one_pos, by simp⟩
      (eulerProduct γ hpos (fun i => (σ i : ℤ)) (fun i => -(ε i 1 * σ i))) := by
  rw [orbitZeta_eq_eulerProduct hpos hfin ε σ hε, mapRingHom_eulerProduct _ _ _ hpos hfin]
  simp

/-- A natural multiple of a monomial with rational coefficient is the monomial whose rational
coefficient is scaled by that multiple. -/
private theorem nsmul_single_algebraMap (n : ℕ) (h : H) (q : ℚ) :
    n • (single h (algebraMap ℚ K q) : NovikovSeries K H N) =
      single h (algebraMap ℚ K (n * q)) := by
  rw [smul_single, nsmul_eq_mul, ← map_natCast (algebraMap ℚ K) n, ← _root_.map_mul]

/-- Multiplying the integer numerator of a rational monomial by a natural number `c` multiplies the
monomial by `c`. -/
private theorem single_algebraMap_intCast_mul_div (h : H) (c : ℕ) (e : ℤ) (m : ℕ) :
    (single h (algebraMap ℚ K (((c * e : ℤ) : ℚ) / m)) : NovikovSeries K H N) =
      c • single h (algebraMap ℚ K ((e : ℚ) / m)) := by
  rw [nsmul_single_algebraMap]
  congr 2
  push_cast
  ring

/-- **Repeated orbits.** The orbit logarithm of the family in which the `i`-th orbit is listed
`c i` times is the orbit logarithm of the original family with the signs of the `i`-th orbit
multiplied by `c i`. -/
theorem orbitLog_sigma (ε : ι → ℕ → ℤ) (c : ι → ℕ) :
    orbitLog K N (fun p : (i : ι) × Fin (c i) => γ p.1) (fun p => ε p.1) =
      orbitLog K N γ (fun i n => c i * ε i n) := by
  have : HasUniqueDiv K := .of_module_rat K
  -- Group the terms of the repeated family by orbit and iterate: each group has `c i` equal terms.
  let e : ((p : ι × ℕ) × Fin (c p.1)) ≃ ((i : ι) × Fin (c i)) × ℕ :=
    { toFun q := (⟨q.1.1, q.2⟩, q.1.2)
      invFun q := ⟨(q.1.1, q.2), q.1.2⟩
      left_inv _ := rfl
      right_inv _ := rfl }
  rw [orbitLog, orbitLog, ← e.tsum_eq]
  simpa only [e, Equiv.coe_fn_mk, single_algebraMap_intCast_mul_div] using
    tsum_sigma_fin (fun p : ι × ℕ => c p.1) fun p => (single ((p.2 + 1) • γ p.1)
      (algebraMap ℚ K ((ε p.1 (p.2 + 1) : ℚ) / (p.2 + 1 : ℕ))) : NovikovSeries K H N)

/-- **Repeated orbits.** The orbit zeta function of the family in which the `i`-th orbit is listed
`c i` times is the orbit zeta function of the original family with the signs of the `i`-th orbit
multiplied by `c i`. -/
theorem orbitZeta_sigma (ε : ι → ℕ → ℤ) (c : ι → ℕ) :
    orbitZeta K N (fun p : (i : ι) × Fin (c i) => γ p.1) (fun p => ε p.1) =
      orbitZeta K N γ (fun i n => c i * ε i n) := by
  rw [orbitZeta_def, orbitZeta_def, orbitLog_sigma]

/-- **Disjoint unions of orbits.** The orbit logarithm of the disjoint union of two families of
orbits, each of positive periods with only finitely many below each cutoff, is the sum of their
orbit logarithms. -/
theorem orbitLog_sumElim {ι' : Type*} {γ' : ι' → H} (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (hpos' : ∀ i, 0 < N (γ' i))
    (hfin' : Tendsto (fun i => N (γ' i)) cofinite atTop) (ε : ι → ℕ → ℤ) (ε' : ι' → ℕ → ℤ) :
    orbitLog K N (Sum.elim γ γ') (Sum.elim ε ε') = orbitLog K N γ ε + orbitLog K N γ' ε' := by
  rw [orbitLog, ← (Equiv.sumProdDistrib ι ι' ℕ).symm.tsum_eq]
  exact (HasSum.sum (hasSum_orbitLog hpos hfin ε) (hasSum_orbitLog hpos' hfin' ε')).tsum_eq

/-- **Disjoint unions of orbits.** The orbit zeta function of the disjoint union of two families
of orbits, each of positive periods with only finitely many below each cutoff, is the product of
their orbit zeta functions. -/
theorem orbitZeta_sumElim {ι' : Type*} {γ' : ι' → H} (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (hpos' : ∀ i, 0 < N (γ' i))
    (hfin' : Tendsto (fun i => N (γ' i)) cofinite atTop) (ε : ι → ℕ → ℤ) (ε' : ι' → ℕ → ℤ) :
    orbitZeta K N (Sum.elim γ γ') (Sum.elim ε ε') = orbitZeta K N γ ε * orbitZeta K N γ' ε' := by
  rw [orbitZeta_def, orbitZeta_def, orbitZeta_def, orbitLog_sumElim hpos hfin hpos' hfin']
  exact exp_add_of_mem_posIdeal (orbitLog_mem_posIdeal hpos ε) (orbitLog_mem_posIdeal hpos' ε')

/-- **The orbit logarithm as a sum over the points of the orbits.** List the `i`-th orbit
`c i ≠ 0` times, think of `c i` as its number of points, and weight the `(k + 1)`-fold iterate of
each copy by `ε i (k + 1) / (c i * (k + 1))`, one over the total period of that iterate when `c i`
is the least period. These terms sum to the orbit logarithm: the `c i` copies of each iterate
together contribute `ε i (k + 1) / (k + 1)`. For the periodic orbits of a map, the copies are the
points of the orbit, and the terms are those of the fixed points of the iterates of the map,
weighted by one over the period. -/
theorem hasSum_orbitLog_sigma_fin (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) {c : ι → ℕ}
    (hc : ∀ i, c i ≠ 0) :
    HasSum (fun q : (p : ι × ℕ) × Fin (c p.1) => (single ((q.1.2 + 1) • γ q.1.1)
      (algebraMap ℚ K ((ε q.1.1 (q.1.2 + 1) : ℚ) / (c q.1.1 * (q.1.2 + 1) : ℕ))) :
        NovikovSeries K H N))
      (orbitLog K N γ ε) := by
  have : HasUniqueDiv K := .of_module_rat K
  let f : ι × ℕ → NovikovSeries K H N := fun p => single ((p.2 + 1) • γ p.1)
    (algebraMap ℚ K ((ε p.1 (p.2 + 1) : ℚ) / (c p.1 * (p.2 + 1) : ℕ)))
  -- The `c i` copies of each term add up to the term of the orbit logarithm.
  have hcf : (fun p : ι × ℕ => c p.1 • f p) = fun p => (single ((p.2 + 1) • γ p.1)
      (algebraMap ℚ K ((ε p.1 (p.2 + 1) : ℚ) / (p.2 + 1 : ℕ))) : NovikovSeries K H N) := by
    funext p
    rw [nsmul_single_algebraMap]
    have hcp : (c p.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (hc p.1)
    congr 2
    push_cast
    field_simp
  have h := hasSum_orbitLog (K := K) hpos hfin ε
  rw [← hcf] at h
  have hs := (summable_sigma_fin_iff (fun p : ι × ℕ => c p.1) f).2 h.summable
  convert hs.hasSum using 1
  rw [tsum_sigma_fin, h.tsum_eq]

/-- Only finitely many iterates of the orbits have a given class, when only finitely many periods
lie below each cutoff. -/
theorem finite_setOf_succ_nsmul_eq (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (h : H) :
    {p : ι × ℕ | (p.2 + 1) • γ p.1 = h}.Finite :=
  (finite_setOf_succ_mul_le hpos hfin (N h)).subset fun p (hp : (p.2 + 1) • γ p.1 = h) => by
    rw [Set.mem_ofPred_eq, ← period_succ_nsmul, hp]

/-- A family supported on the iterates of a given class has finite support, when only finitely
many periods lie below each cutoff. -/
theorem finite_support_ite_succ_nsmul_eq [DecidableEq H] {M : Type*} [Zero M]
    (hpos : ∀ i, 0 < N (γ i)) (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (h : H)
    (f : ι × ℕ → M) :
    (Function.support fun p : ι × ℕ => if (p.2 + 1) • γ p.1 = h then f p else 0).Finite :=
  (finite_setOf_succ_nsmul_eq hpos hfin h).subset
    (Function.support_subset_iff'.2 fun _ hp => ite_eq_right hp)

/-- **Coefficients of the orbit logarithm.** The coefficient of the orbit logarithm at `h` is the
sum of `ε i (k + 1) / (k + 1)` over the finitely many iterates `(i, k)` of class
`(k + 1) • γ i = h`. -/
theorem coeff_orbitLog [DecidableEq H] (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) (h : H) :
    (orbitLog K N γ ε).coeff h = algebraMap ℚ K (∑ᶠ p : ι × ℕ,
      if (p.2 + 1) • γ p.1 = h then (ε p.1 (p.2 + 1) : ℚ) / (p.2 + 1 : ℕ) else 0) := by
  rw [coeff_eq_finsum_of_hasSum (hasSum_orbitLog hpos hfin ε) h,
    map_finsum _ (finite_support_ite_succ_nsmul_eq hpos hfin h _)]
  refine finsum_congr fun p => ?_
  rw [coeff_single, Pi.single_apply]
  by_cases hp : (p.2 + 1) • γ p.1 = h
  · simp [hp]
  · simp [hp, Ne.symm hp]

/-- **Coefficients of the orbit logarithm at an iterate.** When distinct iterates of the orbits
have distinct classes, the coefficient of the orbit logarithm at the class `(k + 1) • γ i` of the
`(k + 1)`-fold iterate of the `i`-th orbit is its sign divided by its multiplicity,
`ε i (k + 1) / (k + 1)`. -/
theorem coeff_orbitLog_succ_nsmul (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop)
    (hinj : Function.Injective fun p : ι × ℕ => (p.2 + 1) • γ p.1) (ε : ι → ℕ → ℤ) (i : ι)
    (k : ℕ) :
    (orbitLog K N γ ε).coeff ((k + 1) • γ i) =
      algebraMap ℚ K ((ε i (k + 1) : ℚ) / (k + 1 : ℕ)) := by
  classical
  rw [coeff_orbitLog hpos hfin ε,
    finsum_eq_single _ (i, k) fun p hp => ite_eq_right fun h => hp (hinj h), ite_eq_left rfl]

/-- **The orbit logarithm determines the signs.** Over a nonzero `ℚ`-algebra, when distinct
iterates of the orbits have distinct classes, two sign assignments have the same orbit logarithm
exactly when they agree on every iterate. The value at `0`, which is not used, is free. -/
theorem orbitLog_eq_orbitLog_iff_of_injective [Nontrivial K] (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop)
    (hinj : Function.Injective fun p : ι × ℕ => (p.2 + 1) • γ p.1) {ε ε' : ι → ℕ → ℤ} :
    orbitLog K N γ ε = orbitLog K N γ ε' ↔ ∀ i n, n ≠ 0 → ε i n = ε' i n := by
  refine ⟨fun h i n hn => ?_, fun h => ?_⟩
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero hn
    -- Compare the coefficients at the class of the `(k + 1)`-fold iterate of the `i`-th orbit.
    have hc := congrArg (fun a : NovikovSeries K H N => a.coeff ((k + 1) • γ i)) h
    simp only [coeff_orbitLog_succ_nsmul hpos hfin hinj] at hc
    have hk : ((k + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 k.succ_ne_zero
    exact_mod_cast (div_left_inj₀ hk).1 ((algebraMap ℚ K).injective hc)
  · rw [orbitLog, orbitLog]
    exact tsum_congr fun p => by rw [h p.1 (p.2 + 1) p.2.succ_ne_zero]

/-- **The orbit zeta function determines the signs.** Over a nonzero `ℚ`-algebra, when distinct
iterates of the orbits have distinct classes, two sign assignments have the same orbit zeta
function exactly when they agree on every iterate. -/
theorem orbitZeta_eq_orbitZeta_iff_of_injective [Nontrivial K] (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop)
    (hinj : Function.Injective fun p : ι × ℕ => (p.2 + 1) • γ p.1) {ε ε' : ι → ℕ → ℤ} :
    orbitZeta K N γ ε = orbitZeta K N γ ε' ↔ ∀ i n, n ≠ 0 → ε i n = ε' i n :=
  (orbitZeta_eq_orbitZeta_iff hpos).trans (orbitLog_eq_orbitLog_iff_of_injective hpos hfin hinj)

section Map

variable {H' K' : Type*} [AddCommMonoid H'] {N' : H' →+ ℝ} [CommRing K'] [Algebra ℚ K']

/-- **Naturality of the orbit logarithm.** The pushforward along a ring homomorphism `ρ` of
coefficients and an exponent homomorphism `φ` rescaling periods sends the orbit logarithm of the
classes `γ i` to the orbit logarithm of their images `φ (γ i)`, with the same signs. -/
theorem mapRingHom_orbitLog (ρ : K →+* K') (φ : H →+ H')
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) :
    mapRingHom ρ φ hφ (orbitLog K N γ ε) = orbitLog K' N' (φ ∘ γ) ε := by
  rw [← ((hasSum_orbitLog hpos hfin ε).map _ (continuous_mapRingHom ρ φ hφ)).tsum_eq, orbitLog]
  exact tsum_congr fun p => by simp [map_single, map_nsmul]

/-- **Naturality of the orbit zeta function.** The pushforward along a ring homomorphism `ρ` of
coefficients and an exponent homomorphism `φ` rescaling periods sends the orbit zeta function of
the classes `γ i` to the orbit zeta function of their images `φ (γ i)`, with the same signs. -/
theorem mapRingHom_orbitZeta (ρ : K →+* K') (φ : H →+ H')
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hpos : ∀ i, 0 < N (γ i))
    (hfin : Tendsto (fun i => N (γ i)) cofinite atTop) (ε : ι → ℕ → ℤ) :
    mapRingHom ρ φ hφ (orbitZeta K N γ ε) = orbitZeta K' N' (φ ∘ γ) ε := by
  rw [orbitZeta_def, orbitZeta_def, ← mapRingHom_orbitLog ρ φ hφ hpos hfin ε]
  exact mapRingHom_exp ρ φ hφ (orbitLog_mem_posIdeal hpos ε)

end Map

end OrbitZeta

end TauCeti.NovikovSeries
