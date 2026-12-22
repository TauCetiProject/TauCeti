/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Uniform convergence of multivariate polynomials on compact sets

Polynomials in finitely many variables whose total degrees are bounded by a fixed `D` live in a
finite-dimensional space of coefficient vectors, and evaluation is a continuous function of the
coefficient vector and the point. Hence coefficientwise convergence of such polynomials gives
uniform convergence of their evaluations on every compact set
(`MvPolynomial.tendstoUniformlyOn_eval_of_tendsto_coeff`).

This is the compactness step in the proof of the polynomial ham sandwich theorem for arbitrary
finite measures, where a limit of bisecting polynomials of bounded degree is again bisecting.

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

end MvPolynomial
