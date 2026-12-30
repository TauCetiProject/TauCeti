/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.Topology.MetricSpace.Ultra.Basic
public import TauCeti.RingTheory.MvPowerSeries.CopySubst
import Mathlib.Algebra.BigOperators.Fin
import TauCeti.RingTheory.MvPowerSeries.MonomialSelection
import TauCeti.RingTheory.MvPowerSeries.Rescale

/-!
# Coefficient witnesses in products of power series

For a fixed series `Θ` and a set of allowed multipliers, a coefficient witness consists of
one coefficient of each multiplied copy. The exponents add to the desired multidegree, and
the product of the norms records a lower bound without having to take the logarithm of zero.
This formulation lets valuation bounds from independent blocks of copies be combined.
In an ultrametric ring with `‖1‖ = 1`, a positive lower bound on a coefficient norm of a
product of copies rescaled by scalars in the closed unit ball yields a witness for the
unrescaled copies at the same multidegree. Over a seminormed ultrametric commutative ring,
substitute each variable of each factor in a nonempty family of multiplied copies by a linear
combination of finitely many copies of that variable, using scalars of norm at most one. A
coefficient norm lower bound for the product of the substituted factors gives a witness at the
degree obtained by adding the exponents of the copies of each variable. For integral multipliers
in substituted coordinates, it suffices to test monomials of bounded combined degree
(`MvPowerSeries.hasCoeffNormProductGE_iff_exists_monomials`).

## Main results

* `MvPowerSeries.HasCoeffNormProductGE.of_le_nnNorm_coeff_prod_copySubst`: a witness from a
  coefficient norm lower bound for the product of a nonempty family of copy substitutions
  with entries of norm at most one over a seminormed ultrametric commutative ring.

## References

The statements use the coefficient-witness formulation of `New.CMLattice.LeastValLE`,
`New.CMLattice.LeastValLE.add`, `New.CMLattice.LeastValLE.exists_monomial` and
`New.CMLattice.leastValLE_of_rescale` and `New.CMLattice.leastValLE_of_copySubst` in
`grh/src/New/Derivatives/Sharpness/LeastValuation.lean` of [grh-lean] (revision `72fead1`).

[grh-lean]: https://github.com/lsernau/grh-lean/tree/72fead102f663d5c7a407964a13dc0cf9d977207/grh
-/

public section

open scoped NNReal

namespace MvPowerSeries

variable {σ R : Type*} [SeminormedCommRing R]

/-- There are `n` copies of `Θ` multiplied by elements of `S`, with coefficients whose
exponents sum to `ν` and whose norms have product at least `r`. At positive `r`, this is an
upper bound on the sum of the negative logarithms of the coefficient norms. -/
def HasCoeffNormProductGE (Θ : MvPowerSeries σ R) (S : Set (MvPowerSeries σ R))
    (n : ℕ) (ν : σ →₀ ℕ) (r : ℝ≥0) : Prop :=
  ∃ (H : Fin n → S) (α : Fin n → σ →₀ ℕ),
    ∑ i, α i = ν ∧ r ≤ ∏ i, ‖coeff (α i) ((H i : MvPowerSeries σ R) * Θ)‖₊

/-- A coefficient witness specifies the multipliers, exponents and product bound. -/
theorem hasCoeffNormProductGE_iff {Θ : MvPowerSeries σ R} {S : Set (MvPowerSeries σ R)}
    {n : ℕ} {ν : σ →₀ ℕ} {r : ℝ≥0} :
    Θ.HasCoeffNormProductGE S n ν r ↔
      ∃ (H : Fin n → S) (α : Fin n → σ →₀ ℕ),
        ∑ i, α i = ν ∧ r ≤ ∏ i, ‖coeff (α i) ((H i : MvPowerSeries σ R) * Θ)‖₊ := (Iff.rfl)

variable {Θ : MvPowerSeries σ R} {S : Set (MvPowerSeries σ R)}
  {n m : ℕ} {ν μ : σ →₀ ℕ} {r s : ℝ≥0}

/-- A witness also gives any weaker lower bound on the product of norms. -/
theorem HasCoeffNormProductGE.mono (h : Θ.HasCoeffNormProductGE S n ν r) (hs : s ≤ r) :
    Θ.HasCoeffNormProductGE S n ν s := by
  obtain ⟨H, α, hα, hr⟩ := hasCoeffNormProductGE_iff.mp h
  exact hasCoeffNormProductGE_iff.mpr ⟨H, α, hα, hs.trans hr⟩

/-- The empty family witnesses just degree zero, with product of norms one. -/
@[simp] theorem hasCoeffNormProductGE_zero_copies_iff :
    Θ.HasCoeffNormProductGE S 0 ν r ↔ ν = 0 ∧ r ≤ 1 := by
  simp only [hasCoeffNormProductGE_iff, Finset.univ_eq_empty, Finset.sum_empty, Finset.prod_empty,
    eq_comm (a := (0 : σ →₀ ℕ))]
  exact ⟨fun ⟨_, _, h⟩ ↦ h, fun h ↦ ⟨Fin.elim0, Fin.elim0, h⟩⟩

/-- For one copy, the witness is a single allowed multiplier with a coefficient at `ν`
of norm at least `r`. -/
@[simp] theorem hasCoeffNormProductGE_one_copy_iff :
    Θ.HasCoeffNormProductGE S 1 ν r ↔ ∃ H ∈ S, r ≤ ‖coeff ν (H * Θ)‖₊ := by
  constructor
  · rintro ⟨H, α, hα, hr⟩
    have he : α 0 = ν := by simpa only [Fin.sum_univ_one] using hα
    exact ⟨H 0, (H 0).property, by simpa only [Fin.prod_univ_one, he] using hr⟩
  · rintro ⟨H, hH, hr⟩
    exact hasCoeffNormProductGE_iff.mpr ⟨fun _ ↦ ⟨H, hH⟩, fun _ ↦ ν, by simp, by simpa⟩

/-- A single allowed multiplier whose constant coefficient contributes norm at least one
can be used in every copy to witness the degree-zero bound. -/
theorem hasCoeffNormProductGE_zero_degree {H : MvPowerSeries σ R} (hH : H ∈ S)
    (hΘ : 1 ≤ ‖(H * Θ).constantCoeff‖₊) : Θ.HasCoeffNormProductGE S n 0 1 := by
  refine hasCoeffNormProductGE_iff.mpr ⟨fun _ ↦ ⟨H, hH⟩, fun _ ↦ 0, by simp, ?_⟩
  exact Finset.one_le_prod fun _ _ ↦ by simpa only [coeff_zero_eq_constantCoeff_apply] using hΘ

/-- Concatenating coefficient witnesses adds the degrees and multiplies the norm bounds. -/
theorem HasCoeffNormProductGE.add (h : Θ.HasCoeffNormProductGE S n ν r)
    (h' : Θ.HasCoeffNormProductGE S m μ s) : Θ.HasCoeffNormProductGE S (n + m) (ν + μ) (r * s) := by
  obtain ⟨H, α, hα, hr⟩ := hasCoeffNormProductGE_iff.mp h
  obtain ⟨K, β, hβ, hs⟩ := hasCoeffNormProductGE_iff.mp h'
  refine hasCoeffNormProductGE_iff.mpr ⟨Fin.append H K, Fin.append α β, ?_, ?_⟩
  · rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, hα, hβ]
  · rw [Fin.prod_univ_add]
    simpa only [Fin.append_left, Fin.append_right] using mul_le_mul' hr hs

/-- In an ultrametric ring with `‖1‖ = 1`, a positive lower bound on a coefficient norm of a
product of multiplied copies rescaled by scalars in the closed unit ball gives a witness
for the same total degree without rescaling. -/
theorem HasCoeffNormProductGE.of_le_nnNorm_coeff_prod_rescale [IsUltrametricDist R] [NormOneClass R]
    (H : Fin n → S) (a : Fin n → σ → R) (ha : ∀ i j, ‖a i j‖₊ ≤ 1) (hr : 0 < r)
    (h : r ≤ ‖coeff ν (∏ i, rescale (a i) ((H i : MvPowerSeries σ R) * Θ))‖₊) :
    Θ.HasCoeffNormProductGE S n ν r := by
  classical
  cases n with
  | zero =>
    rw [hasCoeffNormProductGE_zero_copies_iff]
    by_cases hν : ν = 0
    · exact ⟨hν, by simpa [hν, coeff_one] using h⟩
    · exact (hr.not_ge (by simpa [coeff_one, hν] using h)).elim
  | succ n =>
    obtain ⟨α, hα, hb⟩ := TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_rescale
      (fun i ↦ (H i : MvPowerSeries σ R) * Θ) Finset.univ_nonempty a (fun i _ ↦ ha i) h
    exact hasCoeffNormProductGE_iff.mpr ⟨H, α, hα, hb⟩

/-- Take at least one copy of `Θ`, each with an allowed multiplier `H i`, in a seminormed
ultrametric commutative ring. If all entries of the copy substitution `a` have norm at most one,
then a lower bound `r` for the norm of the coefficient at `γ` in the product of the substituted
factors gives a witness with bound `r` at the degree obtained by summing the exponents of the
finitely many copies of each variable. -/
theorem HasCoeffNormProductGE.of_le_nnNorm_coeff_prod_copySubst {K : Type*} [Fintype K]
    [IsUltrametricDist R] (hn : 0 < n) (H : Fin n → S) (a : Fin n → K → R)
    (ha : ∀ i k, ‖a i k‖₊ ≤ 1) {γ : σ × K →₀ ℕ}
    (h : r ≤ ‖coeff γ (∏ i, copySubst (a i) ((H i : MvPowerSeries σ R) * Θ))‖₊) :
    Θ.HasCoeffNormProductGE S n (γ.mapDomain Prod.fst) r := by
  have ht : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨α, hα, hr⟩ := TauCeti.exists_le_prod_nnNorm_coeff_of_le_nnNorm_coeff_prod_copySubst
    (fun i ↦ (H i : MvPowerSeries σ R) * Θ) ht a (fun i _ ↦ ha i) h
  exact hasCoeffNormProductGE_iff.mpr ⟨H, α, hα, hr⟩

/-- Integral multipliers can be replaced by monomials without decreasing the product
bound. The monomials need not belong to the original set of allowed multipliers. -/
theorem HasCoeffNormProductGE.exists_monomials {ι : Type*} [IsUltrametricDist R]
    {a : ι → MvPowerSeries σ R} (hsub : HasSubst a) (ha : ∀ j, constantCoeff (a j) = 0)
    (hS : ∀ H ∈ S, ∃ G : MvPowerSeries ι R, substAlgHom hsub G = H ∧
      ∀ e : ι →₀ ℕ, e.degree ≤ ν.degree → ‖coeff e G‖ ≤ 1)
    (h : Θ.HasCoeffNormProductGE S n ν r) :
      ∃ (α : Fin n → σ →₀ ℕ) (e : Fin n → ι →₀ ℕ), ∑ i, α i = ν ∧
        (∑ i, (e i).degree) ≤ ν.degree ∧
        r ≤ ∏ i, ‖coeff (α i) (((e i).prod fun j k ↦ a j ^ k) * Θ)‖₊ := by
  obtain ⟨H, α, rfl, hr⟩ := hasCoeffNormProductGE_iff.mp h
  choose G hG hbound using fun i ↦ hS (H i) (H i).property
  have hdeg (i : Fin n) : (α i).degree ≤ (∑ j, α j).degree := by
    rw [map_sum]
    exact Finset.single_le_sum (f := fun j ↦ (α j).degree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)
  obtain ⟨e, he, hle⟩ := exists_monomials_prod_norm_coeff_subst_mul_le hsub ha G
    (fun _ ↦ Θ) α fun i d hd ↦ hbound i d (hd.trans (hdeg i))
  refine ⟨α, e, rfl, he, hr.trans ?_⟩
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_prod, coe_nnNorm, hG] using hle

/-- **Monomial criterion for coefficient witnesses.** Suppose every allowed multiplier is
an integral series in the `a j` through degree `ν.degree`, and every monomial in the `a j`
through that degree is allowed. Then one can use monomials whose *combined* degree is at
most `ν.degree`. For finite `ι`, this leaves only finitely many choices of multipliers. -/
theorem hasCoeffNormProductGE_iff_exists_monomials {ι : Type*} [IsUltrametricDist R]
    {a : ι → MvPowerSeries σ R} (hsub : HasSubst a) (ha : ∀ j, constantCoeff (a j) = 0)
    (hS : ∀ H ∈ S, ∃ G : MvPowerSeries ι R, substAlgHom hsub G = H ∧
      ∀ e : ι →₀ ℕ, e.degree ≤ ν.degree → ‖coeff e G‖ ≤ 1)
    (hM : ∀ e : ι →₀ ℕ, e.degree ≤ ν.degree → (e.prod fun j k ↦ a j ^ k) ∈ S) :
    Θ.HasCoeffNormProductGE S n ν r ↔
      ∃ (α : Fin n → σ →₀ ℕ) (e : Fin n → ι →₀ ℕ), ∑ i, α i = ν ∧
        (∑ i, (e i).degree) ≤ ν.degree ∧
        r ≤ ∏ i, ‖coeff (α i) (((e i).prod fun j k ↦ a j ^ k) * Θ)‖₊ := by
  refine ⟨HasCoeffNormProductGE.exists_monomials hsub ha hS, ?_⟩
  rw [hasCoeffNormProductGE_iff]
  rintro ⟨α, e, hα, he, hr⟩
  have hm (i : Fin n) : (e i).degree ≤ ν.degree :=
    le_trans (Finset.single_le_sum (f := fun j ↦ (e j).degree) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_univ i)) he
  exact ⟨fun i ↦ ⟨_, hM (e i) (hm i)⟩, α, hα, hr⟩

end MvPowerSeries
