/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PowerSeries.EvalAt
public import TauCeti.RingTheory.PowerSeries.GaussNorm

/-!
# Evaluating a substitution of restricted series in an ultrametric algebra

Let `R` be an ultrametric normed commutative ring and `A` a complete ultrametric normed
`R`-algebra with bounded scalar action. Let `g = ∑ bₙ Xⁿ` be a substitutable series over `R`
(its constant coefficient is nilpotent) which is restricted at a radius `c`, with Gauss norm
`‖g‖_c ≤ ρ`, and let `f = ∑ aₖ Xᵏ` be restricted at the radius `ρ`. Then at every `b ∈ A` with
`‖b‖ ≤ c`, the formal substitution `f ∘ g` evaluates to `f (g b)`:

`∑ₙ [Xⁿ](f ∘ g) • bⁿ = f (g b)`   (`PowerSeries.IsRestricted.hasSum_coeff_subst_smul_pow`).

This is the ultrametric counterpart of `PowerSeries.hasSum_coeff_subst_smul_pow`, which asks for
absolute convergence, `∑ₖ ‖aₖ‖ (∑ₙ ‖bₙ • bⁿ‖) ᵏ < ∞`. In an ultrametric algebra only the
largest term counts: the Gauss norm `‖g‖_c` replaces the sum `∑ₙ ‖bₙ‖ cⁿ`, and decay of the terms
replaces their summability. This matters on the boundary of the discs of convergence: for
`f = exp` and `g = s • log (1 + X)` over a complete extension of `ℚ_p`, the substitution can be
evaluated on the whole disc where `‖s‖ ‖b‖` stays below the radius of the exponential, while the
sum `∑ₙ ‖s‖ ‖b‖ⁿ / ‖n‖` may exceed it.

The proof sums the double family `aₖ • ([Xⁿ] gᵏ • bⁿ)` in both orders. Its terms tend to zero
along the cofinite filter of `ℕ × ℕ`: the Gauss norm is submultiplicative, so the row `k` is
bounded by `‖aₖ‖ ρᵏ`, which tends to zero, and each single row tends to zero because `gᵏ` is
restricted at `c`. In the complete ultrametric algebra `A` the family is therefore summable.
Summing the row `k` evaluates `gᵏ` at `b`, which is `(g b) ^ k`
(`PowerSeries.IsRestricted.evalAt_pow`); summing the column `n` gives the coefficient of `Xⁿ` in
`f ∘ g`, a finite sum since `gᵏ` has order at least `k`.

## Main results

* `PowerSeries.IsRestricted.hasSum_coeff_subst_smul_pow`: the terms of `f ∘ g` at `b` sum to
  `f (g b)`.
* `PowerSeries.IsRestricted.evalAt_subst`: `(f ∘ g)(b) = f (g b)`.
-/

public section

open Filter Topology

namespace PowerSeries

/-- A family on `ℕ × ℕ` tends to zero along the cofinite filter if each row tends to zero and the
rows `k + 1` are bounded uniformly by a sequence tending to zero. -/
private theorem tendsto_cofinite_zero_of_rows {E : Type*} [SeminormedAddCommGroup E]
    {F : ℕ × ℕ → E} {u : ℕ → ℝ} (hu : Tendsto u atTop (𝓝 0)) (hle : ∀ k n, ‖F (k + 1, n)‖ ≤ u k)
    (hrow : ∀ k, Tendsto (fun n ↦ F (k, n)) cofinite (𝓝 0)) : Tendsto F cofinite (𝓝 0) := by
  rw [NormedAddGroup.tendsto_nhds_zero]
  intro ε hε
  -- Only finitely many rows can carry a term of norm at least `ε`.
  have hbig : {k | ¬u k < ε}.Finite := by
    rw [← Nat.cofinite_eq_atTop] at hu
    exact eventually_cofinite.mp (hu.eventually (gt_mem_nhds hε))
  have hfin (k : ℕ) : {n | ¬‖F (k, n)‖ < ε}.Finite :=
    eventually_cofinite.mp (NormedAddGroup.tendsto_nhds_zero.mp (hrow k) ε hε)
  have hrows := (hbig.image (· + 1)).union (Set.finite_singleton 0)
  refine eventually_cofinite.mpr <| (hrows.biUnion fun k _ ↦ (hfin k).image (Prod.mk k)).subset
    fun kn hkn ↦ ?_
  refine Set.mem_biUnion (x := kn.1) ?_ ⟨kn.2, hkn, rfl⟩
  rcases kn with ⟨_ | k, n⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨k, fun hk ↦ hkn ((hle k n).trans_lt hk), rfl⟩

variable {R A : Type*} [NormedCommRing R] [IsUltrametricDist R] [NormedRing A] [Algebra R A]
  [IsBoundedSMul R A] [IsUltrametricDist A] [CompleteSpace A]
  {f g : R⟦X⟧} {b : A} {c ρ : ℝ}

/-- **Evaluation of a substitution of restricted series.** In a complete ultrametric normed
`R`-algebra `A` with bounded scalar action, let `g` be a substitutable series restricted at the
radius `c`, with Gauss norm `‖g‖_c ≤ ρ`, and let `f` be restricted at the radius `ρ`. Then at every
`b` with `‖b‖ ≤ c`, the terms `[Xⁿ](f ∘ g) • bⁿ` of the formal substitution sum to `f (g b)`. -/
theorem IsRestricted.hasSum_coeff_subst_smul_pow (hg0 : HasSubst g) (hg : g.IsRestricted c)
    (hgρ : g.gaussNorm norm c ≤ ρ) (hf : f.IsRestricted ρ) (hb : ‖b‖ ≤ c) :
    HasSum (fun n ↦ coeff n (f.subst g) • b ^ n) (f.evalAt (g.evalAt b)) := by
  have hc : 0 ≤ c := (norm_nonneg b).trans hb
  set F : ℕ × ℕ → A := fun kn ↦ coeff kn.1 f • (coeff kn.2 (g ^ kn.1) • b ^ kn.2) with hF
  -- With `M = max ‖1‖ 1`, the powers of `b` satisfy `‖bⁿ‖ ≤ M cⁿ`, including `n = 0`.
  set M : ℝ := max ‖(1 : A)‖ 1 with hM
  have hpow (n : ℕ) : ‖b ^ n‖ ≤ M * c ^ n := by
    rcases n.eq_zero_or_pos with rfl | hn
    · simp [hM]
    · exact (norm_pow_le' b hn).trans <| (pow_le_pow_left₀ (norm_nonneg b) hb n).trans
        (le_mul_of_one_le_left (pow_nonneg hc n) (le_max_right _ _))
  -- The rows `k ≥ 1` are bounded by `M ‖aₖ‖ ρᵏ`.
  have hrow_le (k n : ℕ) :
      ‖F (k + 1, n)‖ ≤ M * (‖coeff (k + 1) f‖ * ρ ^ (k + 1)) := by
    calc ‖F (k + 1, n)‖ ≤ ‖coeff (k + 1) f‖ * (‖coeff n (g ^ (k + 1))‖ * (M * c ^ n)) :=
          (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left ((norm_smul_le _ _).trans
            (mul_le_mul_of_nonneg_left (hpow n) (norm_nonneg _))) (norm_nonneg _))
      _ = M * (‖coeff (k + 1) f‖ * (‖coeff n (g ^ (k + 1))‖ * c ^ n)) := by ring
      _ ≤ M * (‖coeff (k + 1) f‖ * ρ ^ (k + 1)) := by
          gcongr
          -- The Gauss norm is submultiplicative, so `‖gᵏ⁺¹‖_c ≤ ρᵏ⁺¹`.
          have hg' := TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hg
          exact (PowerSeries.le_gaussNorm norm c _
            (TauCeti.PowerSeries.hasGaussNorm_pow_succ hc hg' k) n).trans
            ((TauCeti.PowerSeries.gaussNorm_pow_succ_le hc hg' k).trans (pow_le_pow_left₀
              (PowerSeries.gaussNorm_nonneg norm c g norm_nonneg) hgρ _))
  have hgk (k : ℕ) : (g ^ k).IsRestricted c := hg.pow k
  -- Each row tends to zero, since `gᵏ` is restricted at `c`.
  have hrow_tendsto (k : ℕ) : Tendsto (fun n ↦ F (k, n)) cofinite (𝓝 0) := by
    simpa only [hF, smul_zero] using ((hgk k).tendsto_smul_pow hb).const_smul (coeff k f)
  -- Hence the double family tends to zero, and is summable.
  have hFs : HasSum F (∑' kn, F kn) := (NonarchimedeanAddGroup.summable_of_tendsto_cofinite_zero
    (tendsto_cofinite_zero_of_rows (by simpa only [mul_zero, Function.comp_def] using
      (((isRestricted_iff' ρ f).mp hf).comp (tendsto_add_atTop_nat 1)).const_mul M)
      hrow_le hrow_tendsto)).hasSum
  -- Summing the row `k` evaluates `gᵏ` at `b`, which is `(g b) ^ k`.
  have h1 : HasSum (fun k ↦ coeff k f • g.evalAt b ^ k) (∑' kn, F kn) := by
    refine hFs.prod_fiberwise fun k ↦ ?_
    rw [← hg.evalAt_pow k hb]
    exact ((hgk k).hasSum_evalAt hb).const_smul _
  -- Summing the column `n` gives the coefficient of `Xⁿ` in `f ∘ g`, a finite sum.
  have h2 : HasSum (fun n ↦ coeff n (f.subst g) • b ^ n) (∑' kn, F kn) := by
    refine ((Equiv.prodComm ℕ ℕ).hasSum_iff.2 hFs).prod_fiberwise fun n ↦ ?_
    have hfin := coeff_subst_finite' hg0 f n
    rw [coeff_subst' hg0, finsum_eq_sum _ hfin, Finset.sum_smul]
    refine (hasSum_sum_of_ne_finset_zero fun k hk ↦ ?_).congr_fun fun k ↦ ?_
    · rw [hfin.mem_toFinset, Function.notMem_support] at hk
      rw [hk, zero_smul]
    · simp only [hF, Function.comp_apply, Equiv.prodComm_apply, Prod.fst_swap, Prod.snd_swap,
        smul_assoc]
  rw [evalAt_def, h1.tsum_eq]
  exact h2

/-- **Evaluation of a substitution of restricted series.** Under the hypotheses of
`PowerSeries.IsRestricted.hasSum_coeff_subst_smul_pow`, `(f ∘ g)(b) = f (g b)`. -/
theorem IsRestricted.evalAt_subst (hg0 : HasSubst g) (hg : g.IsRestricted c)
    (hgρ : g.gaussNorm norm c ≤ ρ) (hf : f.IsRestricted ρ) (hb : ‖b‖ ≤ c) :
    PowerSeries.evalAt (f.subst g : R⟦X⟧) b = f.evalAt (g.evalAt b) := by
  rw [evalAt_def]
  exact (hg.hasSum_coeff_subst_smul_pow hg0 hgρ hf hb).tsum_eq

end PowerSeries
