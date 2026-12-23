/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Analysis.Normed.Module.RCLike.Basic

/-!
# Uniform convergence of multivariate polynomials on compact sets

Polynomials in finitely many variables whose total degrees are bounded by a fixed `D` live in a
finite-dimensional space of coefficient vectors, and evaluation is a continuous function of the
coefficient vector and the point. Hence coefficientwise convergence of such polynomials gives
uniform convergence of their evaluations on every compact set
(`MvPolynomial.tendstoUniformlyOn_eval_of_tendsto_coeff`). Over `ℝ`, the unit sphere of that
space is compact, so every sequence of nonzero polynomials of degree at most `D` has, after
rescaling each term by a positive real number, a coefficientwise convergent subsequence with
nonzero limit (`MvPolynomial.exists_pos_smul_subseq_tendsto_coeff`).

This is the compactness step in the proof of the polynomial ham sandwich theorem for arbitrary
finite measures, where a limit of bisecting polynomials of bounded degree is again bisecting.
Positive rescaling does not change the sign sets of a polynomial.

## References

* Larry Guth and Nets Hawk Katz, *On the Erdős distinct distances problem in the plane*,
  Ann. of Math. 181 (2015), §4.
-/

public section

open Filter Set Topology Uniformity

namespace MvPolynomial

variable {σ R : Type*}

section UniformConvergence

variable [CommSemiring R] [UniformSpace R] [IsTopologicalSemiring R]

/-- Polynomials in finitely many variables whose total degrees are eventually bounded by a fixed
`D`, and whose coefficients converge to those of `f`, converge to `f` uniformly on every compact
set. -/
theorem tendstoUniformlyOn_eval_of_tendsto_coeff [Finite σ] {ι : Type*} {l : Filter ι}
    {F : ι → MvPolynomial σ R} {f : MvPolynomial σ R} {D : ℕ}
    (hdeg : ∀ᶠ j in l, (F j).totalDegree ≤ D)
    (hcoeff : ∀ m, Tendsto (fun j => (F j).coeff m) l (𝓝 (f.coeff m)))
    {K : Set (σ → R)} (hK : IsCompact K) :
    TendstoUniformlyOn (fun j x => eval x (F j)) (fun x => eval x f) l K := by
  classical
  cases nonempty_fintype σ
  -- All the polynomials involved are supported in the finite set `S` of exponents, so they are
  -- the values of one continuous function `Φ` of the coefficient vector and the point.
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le D).toFinset ∪ f.support
  let Φ : ((σ →₀ ℕ) → R) → (σ → R) → R := fun c x => ∑ m ∈ S, c m * ∏ i, x i ^ m i
  have hΦ : Continuous (Function.uncurry Φ) := by
    simp only [Φ, Function.uncurry_def]
    fun_prop
  have hΦeval (p : MvPolynomial σ R) (hp : p.support ⊆ S) (x : σ → R) :
      Φ (fun m => p.coeff m) x = eval x p := by
    rw [eval_eq']
    exact (Finset.sum_subset hp fun m _ hm => by simp [notMem_support_iff.mp hm]).symm
  have hF : ∀ᶠ j in l, ∀ x, Φ (fun m => (F j).coeff m) x = eval x (F j) := by
    filter_upwards [hdeg] with j hj x
    refine hΦeval _ (fun m hm => Finset.mem_union_left _ ?_) x
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply]
    exact (le_totalDegree hm).trans hj
  have hc : Tendsto (fun j m => (F j).coeff m) l (𝓝 fun m => f.coeff m) :=
    tendsto_pi_nhds.2 hcoeff
  intro u hu
  obtain ⟨v, hv, hvu⟩ := hK.mem_uniformity_of_prod hΦ.continuousOn
    (mem_univ fun m => f.coeff m) (symm_le_uniformity hu)
  rw [nhdsWithin_univ] at hv
  filter_upwards [hc hv, hF] with j hj hFj x hx
  rw [← hFj x, ← hΦeval f Finset.subset_union_right x]
  exact hvu _ hj x hx

end UniformConvergence

section Compactness

/-- Nonzero real polynomials of total degree at most `D` in finitely many variables are
sequentially compact up to positive scaling: every sequence `g` of them has a subsequence
`g ∘ φ` which, after multiplying each term by a positive real number, converges coefficientwise
to a nonzero polynomial of total degree at most `D`. -/
theorem exists_pos_smul_subseq_tendsto_coeff [Finite σ] {D : ℕ} {g : ℕ → MvPolynomial σ ℝ}
    (hg : ∀ k, g k ≠ 0) (hdeg : ∀ k, (g k).totalDegree ≤ D) :
    ∃ f : MvPolynomial σ ℝ, f ≠ 0 ∧ f.totalDegree ≤ D ∧ ∃ c : ℕ → ℝ, (∀ k, 0 < c k) ∧
      ∃ φ : ℕ → ℕ, StrictMono φ ∧
        ∀ m, Tendsto (fun k => (c (φ k) • g (φ k)).coeff m) atTop (𝓝 (f.coeff m)) := by
  classical
  -- The coefficients of a polynomial of degree at most `D` are supported in the finite set `S`
  -- of exponents of degree at most `D`, so its coefficient vector lives in `S → ℝ`.
  let S : Finset (σ →₀ ℕ) := (Finsupp.finite_of_degree_le D).toFinset
  have hS {p : MvPolynomial σ ℝ} (hp : p.totalDegree ≤ D) {m : σ →₀ ℕ} (hm : m ∉ S) :
      p.coeff m = 0 := by
    by_contra h
    refine hm ?_
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply]
    exact (le_totalDegree (mem_support_iff.2 h)).trans hp
  let v : ℕ → S → ℝ := fun k d => (g k).coeff d
  have hv (k : ℕ) : v k ≠ 0 := fun h => hg k <| ext _ _ fun m => by
    by_cases hm : m ∈ S
    · simpa using congr_fun h ⟨m, hm⟩
    · simpa using hS (hdeg k) hm
  -- The normalized coefficient vectors lie on the unit sphere, which is compact.
  let u : ℕ → S → ℝ := fun k => ‖v k‖⁻¹ • v k
  have hu (k : ℕ) : u k ∈ Metric.sphere (0 : S → ℝ) 1 := by
    simpa [u] using norm_smul_inv_norm (𝕜 := ℝ) (hv k)
  obtain ⟨a, ha, φ, hφ, hlim⟩ := (isCompact_sphere (0 : S → ℝ) 1).tendsto_subseq hu
  let f : MvPolynomial σ ℝ := ∑ d : S, monomial (d : σ →₀ ℕ) (a d)
  have hf (d : S) : f.coeff d = a d := by
    rw [coeff_sum, Finset.sum_eq_single d (fun d' _ hd' => by
      simp [coeff_monomial, hd'.symm]) (by simp)]
    simp [coeff_monomial]
  have hfS {m : σ →₀ ℕ} (hm : m ∉ S) : f.coeff m = 0 := by
    rw [coeff_sum]
    exact Finset.sum_eq_zero fun d _ => by
      simp only [coeff_monomial, ite_eq_right_iff]
      exact fun h => absurd (h ▸ d.property) hm
  refine ⟨f, fun h0 => ?_, ?_, fun k => ‖v k‖⁻¹, fun k => inv_pos.2 (norm_pos_iff.2 (hv k)),
    φ, hφ, fun m => ?_⟩
  · refine Metric.ne_of_mem_sphere ha one_ne_zero (funext fun d => ?_)
    simpa [h0] using (hf d).symm
  · refine (totalDegree_finsetSum _ _).trans <| Finset.sup_le fun d _ =>
      (totalDegree_monomial_le _ _).trans ?_
    have hd := d.property
    rwa [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finsupp.degree_apply] at hd
  · by_cases hm : m ∈ S
    · rw [hf ⟨m, hm⟩]
      convert ((continuous_apply (⟨m, hm⟩ : S)).tendsto a).comp hlim using 1
      ext k
      simp [u, v]
    · simp [hS (hdeg _) hm, hfS hm]

end Compactness

end MvPolynomial
