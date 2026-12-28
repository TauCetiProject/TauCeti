/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.IntervalRing.LubinTate.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import TauCeti.Analysis.Normed.Group.Ultra
import TauCeti.Topology.MetricSpace.Ultra.Completion

/-!
# Lubin–Tate series and the eigenspace of the Frobenius for the eigenvalue `π`

Let `O` be a local ring with finite residue field of cardinality `q` and maximal ideal generated
by a nonzerodivisor `π`. Let `A` be a commutative `O`-algebra with `π = 0` and a
power-multiplicative ring seminorm `f`, and let `B_[r,s]` be the ring of functions on the relative
period annulus with exponents in `[r, s]`. The Frobenius `φ` maps `B_[q r, q s]` to `B_[r,s]`, so
for a function on the annulus with exponents in `[r, q s]` the equation `φ(b) = a b` makes sense on
the annulus with exponents in `[r, s]`. This file defines the eigenspace of these functions `b` for
an eigenvalue `a : O`, and determines it for `a = π` if `A` is perfect and complete for the norm
`f`: every eigenvector is a series

```text
Θ(x) = ∑ᵢ πⁱ [x ^ (q⁻ⁱ)],    i ∈ ℤ,
```

for a unique `x : A` with `f(x) < 1`. For a perfectoid Banach algebra `A`, Fargues and Scholze
identify in this way the global sections of `O(1)` on the relative Fargues–Fontaine curve, the
functions on the relative period domain with `φ(b) = π b`, with the topologically nilpotent elements
of `A`, which are the points of the universal cover of the Lubin–Tate formal group. This file treats
one annulus at a time and shows that eigenvectors extend uniquely to larger annuli. It does not
construct `O(1)`, and it does not compare the addition of eigenvectors with the formal group law.

## Method

Injectivity is `TauCeti.RamifiedWittVector.lubinTateSeries_injOn`. For surjectivity, the norm of an
eigenvector `b` for the eigenvalue `π` is attained on the inner boundary circle, since `φ` is
isometric and `π` has norm `c < 1`. Approximate `b` by a finite sum `∑ᵢ πⁱ [dᵢ]`. The equation
`φ(b) = π b` shows that `dᵢ ^ q` is close to `dᵢ₋₁`, and it follows that all `dᵢ` are close to
`x ^ (q⁻ⁱ)` for one `x`. So `b` is approximated by `Θ(x)` up to the factor `c ^ (1 / q)`. Since
`Θ` is additive up to a smaller error, these approximations can be improved successively, and since
`‖Θ(x) - Θ(y)‖ = ‖Θ(x - y)‖` they converge.

## Main definitions

* `TauCeti.RamifiedWittVector.frobeniusEigenspace`: the functions `b` with `φ(b) = a b`.
* `TauCeti.RamifiedWittVector.lubinTateSeriesEquiv`: the equivalence `x ↦ Θ(x)` between `{f < 1}`
  and the eigenspace for the eigenvalue `π`.

## Main results

* `TauCeti.RamifiedWittVector.norm_intervalRingRestrict_of_mem_frobeniusEigenspace`: an eigenvector
  for the eigenvalue `π` attains its norm on the inner boundary circle.
* `TauCeti.RamifiedWittVector.bijOn_lubinTateSeries`: if `A` is perfect and complete for the norm
  `f`, then `x ↦ Θ(x)` is a bijection from `{f < 1}` to the eigenspace for the eigenvalue `π`.
* `TauCeti.RamifiedWittVector.bijOn_intervalRingRestrict_frobeniusEigenspace`: for such `A`,
  eigenvectors for the eigenvalue `π` extend uniquely to larger annuli.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  Proposition II.2.2, p. 60. The proof here is by direct estimates, and does not use the formal
  group.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Filter Topology UniformSpace

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c r s : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1)
  (hr : 0 < r) (hrs : r ≤ s)

local notation "q" => Nat.card (ResidueField O)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The interval ring of an interval. -/
local notation "B[" hr ", " hs "]" => IntervalRing hpow hπ hc hr hs

/-- The Teichmüller monomials in the interval ring of an interval. -/
local notation "t[" hr ", " hs "]" => teichmullerMonomial hpow hπ hc hr hs

/-- The Teichmüller series in the interval ring of an interval. -/
local notation "Θ[" hr ", " hs "]" => lubinTateSeries hpow hπ hc hr hs

/-- Multiplication by `q` preserves positive exponents. -/
local notation "q*" hr:max => mul_pos (Iff.mpr Nat.cast_pos (Nat.card_pos (α := ResidueField O))) hr

/-- Multiplication by `q` increases positive exponents. -/
local notation "≤q*" hr:max => le_mul_of_one_le_left (le_of_lt hr)
  (Iff.mpr Nat.one_le_cast (Nat.card_pos (α := ResidueField O)))

/-- Multiplication by `q` preserves inequalities of exponents. -/
local notation "mono" hrs:max =>
  mul_le_mul_of_nonneg_left hrs (Nat.cast_nonneg (Nat.card (ResidueField O)))

/-! ### Eigenvectors of the Frobenius -/

/-- **The eigenspace of the Frobenius** `φ` on the functions on the annulus with exponents in
`[r, q s]`, for an eigenvalue `a : O`: the functions `b` with `φ(b) = a b` on the annulus with
exponents in `[r, s]`, where `φ(b)` is the image of the restriction of `b` to `[q r, q s]`. -/
noncomputable def frobeniusEigenspace (a : O) : Submodule O B[hr, q*(hr.trans_le hrs)] :=
  LinearMap.eqLocus
    ((intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)).toLinearMap ∘ₗ
      ((intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) (≤q*hr) (mono hrs)
        le_rfl).restrictScalars O).toLinearMap)
    (a • ((intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) le_rfl hrs
      (≤q*(hr.trans_le hrs))).restrictScalars O).toLinearMap)

variable {hpow hπ hc hr hrs}

theorem mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]} :
    b ∈ frobeniusEigenspace hpow hπ hc hr hrs a ↔
      intervalRingFrobenius hpow hπ hc hr (hr.trans_le hrs)
          (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl b) =
        algebraMap O _ a *
          intervalRingRestrict hpow hπ hc hr _ le_rfl hrs (≤q*(hr.trans_le hrs)) b := by
  rw [← Algebra.smul_def]
  exact LinearMap.mem_eqLocus

/-- Restriction to a smaller annulus maps eigenvectors of the Frobenius to eigenvectors. -/
theorem intervalRingRestrict_mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {r' s' : ℝ} (h₁ : r ≤ r') (h₁₂ : r' ≤ s')
    (h₂ : s' ≤ s) :
    intervalRingRestrict hpow hπ hc hr _ h₁
        (h₁₂.trans (≤q*((hr.trans_le h₁).trans_le h₁₂))) (mono h₂) b ∈
      frobeniusEigenspace hpow hπ hc (hr.trans_le h₁) h₁₂ a := by
  have h := congrArg (intervalRingRestrict hpow hπ hc hr (hr.trans_le hrs) h₁ h₁₂ h₂)
    (mem_frobeniusEigenspace.1 hb)
  rw [intervalRingRestrict_intervalRingFrobenius, IsScalarTower.algebraMap_apply O Wᵇ, map_mul,
    AlgHom.commutes, ← IsScalarTower.algebraMap_apply] at h
  rw [mem_frobeniusEigenspace]
  simpa only [intervalRingRestrict_intervalRingRestrict] using h

/-- A map of coefficient algebras maps eigenvectors of the Frobenius to eigenvectors. -/
theorem intervalRingMap_mem_frobeniusEigenspace {a : O} {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs a) {A' : Type*} [CommRing A'] [Algebra O A']
    {F' : Type*} [FunLike F' A' ℝ] [RingSeminormClass F' A' ℝ] {f' : F'} {hpow' : IsPowMul f'}
    {hπ' : algebraMap O A' π = 0} {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a) :
    intervalRingMap hpow hπ hc hr _ hpow' hπ' g hg b ∈
      frobeniusEigenspace hpow' hπ' hc hr hrs a := by
  have h := congrArg (intervalRingMap hpow hπ hc hr (hr.trans_le hrs) hpow' hπ' g hg)
    (mem_frobeniusEigenspace.1 hb)
  rw [mem_frobeniusEigenspace, ← intervalRingMap_intervalRingRestrict,
    ← intervalRingMap_intervalRingRestrict, ← intervalRingMap_intervalRingFrobenius, h, map_mul,
    AlgHom.commutes]

/-- The norm on an annulus is bounded by the norms on the two boundary circles. -/
private theorem norm_le_max_norm_intervalRingRestrict {s : ℝ} {hs : 0 < s} (hrs : r ≤ s)
    (x : B[hr, hs]) : ‖x‖ ≤ max ‖intervalRingRestrict hpow hπ hc hr hs le_rfl le_rfl hrs x‖
      ‖intervalRingRestrict hpow hπ hc hr hs hrs le_rfl le_rfl x‖ := by
  induction x using Completion.induction_on with
  | hp => exact isClosed_le (by fun_prop) (by fun_prop)
  | ih x =>
    obtain ⟨x, ⟨_, n, rfl⟩, rfl⟩ :=
      IsLocalization.exists_mk'_eq (Submonoid.powers (algebraMap O Wᵇ π)) x
    simp only [intervalRingRestrict_coe_mk', Completion.norm_coe, IntervalLocalization.norm_mk',
      max_self]
    rw [max_div_div_right (pow_pos hc.1 n).le]

/-- **An eigenvector of the Frobenius for the eigenvalue `π` attains its norm on the inner boundary
circle.** -/
theorem norm_intervalRingRestrict_of_mem_frobeniusEigenspace {b : B[hr, q*(hr.trans_le hrs)]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr hrs π) :
    ‖intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl
      (hrs.trans (≤q*(hr.trans_le hrs))) b‖ = ‖b‖ := by
  refine (norm_intervalRingRestrict_le ..).antisymm ?_
  by_contra! hlt
  -- The norm on the outer circle is at most `c * ‖b‖`.
  have h := congrArg norm (mem_frobeniusEigenspace.1 hb)
  rw [norm_intervalRingFrobenius, norm_algebraMap_self_mul_intervalRing] at h
  have houter := norm_intervalRingRestrict_le (hpow := hpow) (hπ := hπ) (hc := hc)
    (mono hrs) le_rfl le_rfl (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) (mono hrs) le_rfl b)
  rw [intervalRingRestrict_intervalRingRestrict, h] at houter
  have hb0 : 0 < ‖b‖ := (norm_nonneg _).trans_lt hlt
  refine (norm_le_max_norm_intervalRingRestrict (hrs.trans (≤q*(hr.trans_le hrs))) b).not_gt
    (max_lt hlt (houter.trans_lt ?_))
  exact (mul_le_mul_of_nonneg_left (norm_intervalRingRestrict_le ..) hc.1.le).trans_lt
    (mul_lt_of_lt_one_left hb0 hc.2)

/-! ### Approximation of eigenvectors by Teichmüller series -/

variable [PerfectRing A (Nat.card (ResidueField O))]

/-- The iterated `q`-th powers and `q`-th roots on `A`. -/
local notation "ψ" => powMulEquiv A q

/-- **The series `Θ(a)` is an eigenvector of the Frobenius for the eigenvalue `π`.** -/
theorem lubinTateSeries_mem_frobeniusEigenspace (a : A) :
    Θ[hr, q*(hr.trans_le hrs)] a ∈ frobeniusEigenspace hpow hπ hc hr hrs π := by
  rw [mem_frobeniusEigenspace, intervalRingRestrict_lubinTateSeries,
    intervalRingRestrict_lubinTateSeries, intervalRingFrobenius_lubinTateSeries]

omit [PerfectRing A (Nat.card (ResidueField O))] in
/-- If two finite sums of monomials are close, then so are their coefficients. -/
private theorem norm_teichmullerMonomial_sub_le_of_norm_sum_le {S : Finset ℤ} {u v : ℤ → A} {K : ℝ}
    (hu : ‖∑ n ∈ S, t[hr, hr] n (u n)‖ ≤ K) (hv : ‖∑ n ∈ S, t[hr, hr] n (v n)‖ ≤ K)
    (huv : ‖∑ n ∈ S, t[hr, hr] n (u n) - ∑ n ∈ S, t[hr, hr] n (v n)‖ ≤ c * K) {n : ℤ}
    (hn : n ∈ S) : ‖t[hr, hr] n (u n - v n)‖ ≤ c * K := by
  have hK : 0 ≤ K := (norm_nonneg _).trans hu
  refine (norm_teichmullerMonomial_le_norm_sum hpow hπ hc hr hr (fun n ↦ u n - v n) hn).trans
    (IsUltrametricDist.norm_le_of_norm_sub_le huv ?_)
  rw [norm_sub_rev, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hc.1.le hK) fun n hn ↦
    (norm_teichmullerMonomial_sub_sub_le ..).trans
      (mul_le_mul_of_nonneg_left (max_le ?_ ?_) hc.1.le)
  · exact (norm_teichmullerMonomial_le_norm_sum hpow hπ hc hr hr u hn).trans hu
  · exact (norm_teichmullerMonomial_le_norm_sum hpow hπ hc hr hr v hn).trans hv

omit [PerfectRing A (Nat.card (ResidueField O))] in
/-- An element `g` close to an eigenvector `b` is almost an eigenvector. -/
private theorem norm_frobenius_sub_le_of_norm_sub_le {b g : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl π) (hg : ‖b - g‖ ≤ c ^ 2 * ‖b‖) :
    ‖algebraMap O B[hr, hr] π * intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl (≤q*hr) g‖ ≤
        c * ‖b‖ ∧
      ‖intervalRingFrobenius hpow hπ hc hr hr
          (intervalRingRestrict hpow hπ hc hr _ (≤q*hr) le_rfl le_rfl g) -
        algebraMap O B[hr, hr] π * intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl (≤q*hr) g‖ ≤
        c * (c * ‖b‖) := by
  have hc0 := hc.1
  have hcb : c ^ 2 * ‖b‖ ≤ ‖b‖ :=
    mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hc0.le hc.2.le)
  have hgb : ‖g‖ ≤ ‖b‖ := IsUltrametricDist.norm_le_of_norm_sub_le le_rfl
    ((norm_sub_rev g b).trans_le (hg.trans hcb))
  have hR (x : B[hr, q*hr]) : ‖algebraMap O B[hr, hr] π *
      intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl (≤q*hr) x‖ ≤ c * ‖x‖ := by
    rw [norm_algebraMap_self_mul_intervalRing]
    exact mul_le_mul_of_nonneg_left (norm_intervalRingRestrict_le ..) hc0.le
  refine ⟨(hR g).trans (by gcongr), ?_⟩
  have h := mem_frobeniusEigenspace.1 hb
  rw [← sub_eq_zero] at h
  rw [← sub_zero (_ - _), ← h, sub_sub_sub_comm, ← map_sub, ← map_sub, ← mul_sub, ← map_sub,
    ← mul_assoc, ← sq]
  rw [norm_sub_rev] at hg
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · rw [norm_intervalRingFrobenius]
    exact (norm_intervalRingRestrict_le ..).trans hg
  · exact (hR _).trans ((mul_le_of_le_one_left (norm_nonneg _) hc.2.le).trans hg)

/-- An eigenvector `b` is close to a finite sum `∑ₙ πⁿ [dₙ]` for which `dₙ ^ q` is close to
`dₙ₋₁`. -/
private theorem exists_approx_of_mem_frobeniusEigenspace {b : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl π) (hb0 : 0 < ‖b‖) :
    ∃ (S : Finset ℤ) (d : ℤ → A), (∀ n ∉ S, d n = 0) ∧
      ‖b - ∑ n ∈ S, t[hr, q*hr] n (d n)‖ ≤ c * ‖b‖ ∧ ∀ n, ‖t[hr, q*hr] n (d n)‖ ≤ ‖b‖ ∧
        ‖t[hr, hr] n (d n ^ q)‖ ≤ c * ‖b‖ ∧
        ‖t[hr, hr] n (d n ^ q - d (n - 1))‖ ≤ c * (c * ‖b‖) := by
  classical
  have hc0 := hc.1
  have hq0 : q ≠ 0 := Nat.card_pos.ne'
  obtain ⟨S, d, hd, hS⟩ := exists_norm_sub_sum_teichmullerMonomial_lt hpow hπ hc hr (q*hr) b
    (mul_pos (pow_pos hc0 2) hb0)
  have hcb : c ^ 2 * ‖b‖ ≤ c * ‖b‖ := by
    rw [sq, mul_assoc]
    exact mul_le_of_le_one_left (by positivity) hc.2.le
  have hbb : c * ‖b‖ ≤ ‖b‖ := mul_le_of_le_one_left (norm_nonneg _) hc.2.le
  have hgb := IsUltrametricDist.norm_le_of_norm_sub_le le_rfl
    ((norm_sub_rev _ b).trans_le (hS.le.trans (hcb.trans hbb)))
  -- The restriction and the Frobenius of the sum are sums over the same set of exponents.
  let S' := S ∪ S.image (· + 1)
  have hS' {n} (hn : n ∉ S') : d n = 0 ∧ d (n - 1) = 0 := by
    simp only [S', Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and] at hn
    exact ⟨hd n hn.1, hd _ fun h ↦ hn.2 _ h (sub_add_cancel n 1)⟩
  have hΦS : intervalRingFrobenius hpow hπ hc hr hr (intervalRingRestrict hpow hπ hc hr _ (≤q*hr)
      le_rfl le_rfl (∑ n ∈ S, t[hr, q*hr] n (d n))) = ∑ n ∈ S', t[hr, hr] n (d n ^ q) := by
    rw [← Finset.sum_subset Finset.subset_union_left fun n _ hn ↦ by simp [hd n hn, hq0]]
    simp
  have hRS : algebraMap O B[hr, hr] π * intervalRingRestrict hpow hπ hc hr _ le_rfl le_rfl (≤q*hr)
      (∑ n ∈ S, t[hr, q*hr] n (d n)) = ∑ n ∈ S', t[hr, hr] n (d (n - 1)) := by
    rw [← Finset.sum_subset Finset.subset_union_right fun n _ hn ↦ by
      rw [hd (n - 1) fun h ↦ hn (Finset.mem_image.2 ⟨_, h, sub_add_cancel n 1⟩),
        teichmullerMonomial_zero_right], Finset.sum_image (by simp)]
    simp [Finset.mul_sum, algebraMap_self_mul_teichmullerMonomial]
  obtain ⟨hR, hdiff⟩ := norm_frobenius_sub_le_of_norm_sub_le hb hS.le
  rw [hΦS, hRS] at hdiff
  rw [hRS] at hR
  have hΦ := IsUltrametricDist.norm_le_of_norm_sub_le hR
    (hdiff.trans (mul_le_of_le_one_left (by positivity) hc.2.le))
  refine ⟨S, d, hd, hS.le.trans hcb, fun n ↦ ⟨?_, ?_⟩⟩
  · by_cases hn : n ∈ S
    · exact (norm_teichmullerMonomial_le_norm_sum hpow hπ hc hr _ d hn).trans hgb
    · simp [hd n hn]
  by_cases hn : n ∈ S'
  · exact ⟨(norm_teichmullerMonomial_le_norm_sum hpow hπ hc hr hr (fun n ↦ d n ^ q) hn).trans hΦ,
      norm_teichmullerMonomial_sub_le_of_norm_sum_le hΦ hR hdiff hn⟩
  · rw [(hS' hn).1, (hS' hn).2, zero_pow hq0, sub_zero, teichmullerMonomial_zero_right, norm_zero]
    constructor <;> positivity

/-- The recursive estimate behind `exists_norm_teichmullerMonomial_sub_le`. -/
private theorem le_mul_of_pow_le_max {c γ : ℝ} {Q : ℕ} {m : ℤ} {y d : ℤ → ℝ} (hQ : 2 ≤ Q)
    (hc : 0 < c) (hγ : 0 < γ) (hγ1 : γ < 1) (hγc : γ ^ Q = c) (hy0 : ∀ n, 0 < y n)
    (hy : ∀ n, y n = c * y (n + 1)) (hm : c < y m) (hm1 : y m ≤ 1) (hd : ∀ n, 0 ≤ d n)
    (hdm : d m = 0) (hup : ∀ n, d (n + 1) ^ Q ≤ max (c * y n) (d n))
    (hdown : ∀ n, d n ≤ max (c * y n) (d (n + 1) ^ Q)) (n : ℤ) : d n ≤ γ * y n := by
  have hQ0 : Q ≠ 0 := by omega
  have hc1 : c ≤ 1 := hγc ▸ pow_le_one₀ hγ.le hγ1.le
  have hcγ : c ≤ γ := hγc ▸ pow_le_of_le_one hγ.le hγ1.le hQ0
  have hstep (n : ℤ) : c * y n ≤ γ * y n := mul_le_mul_of_nonneg_right hcγ (hy0 n).le
  rcases le_total m n with hn | hn
  · suffices h : d n ≤ γ * y n ∧ c < y n from h.1
    induction n, hn using Int.leInduction with
    | base => exact ⟨hdm.trans_le (mul_pos hγ (hy0 m)).le, hm⟩
    | succ n _ ih =>
      have h1 : 1 < y (n + 1) := (lt_mul_iff_one_lt_right hc).1 (ih.2.trans_eq (hy n))
      refine ⟨le_of_pow_le_pow_left₀ hQ0 (mul_pos hγ (hy0 _)).le ?_, hc1.trans_lt h1⟩
      calc d (n + 1) ^ Q ≤ γ * y n := (hup n).trans (max_le (hstep n) ih.1)
        _ ≤ y n := mul_le_of_le_one_left (hy0 n).le hγ1.le
        _ ≤ c * y (n + 1) ^ Q := by
          rw [hy n]
          exact mul_le_mul_of_nonneg_left (le_self_pow₀ h1.le hQ0) hc.le
        _ = _ := by rw [mul_pow, hγc]
  · suffices h : d n ≤ γ * y n ∧ d n ^ Q ≤ γ * (c * y n) ∧ y n ≤ 1 from h.1
    induction n, hn using Int.leInductionDown with
    | base =>
      rw [hdm, zero_pow hQ0]
      exact ⟨(mul_pos hγ (hy0 m)).le, (mul_pos hγ (mul_pos hc (hy0 m))).le, hm1⟩
    | pred n _ ih =>
      have hyn := hy (n - 1)
      have hdn := hdown (n - 1)
      rw [sub_add_cancel] at hyn hdn
      have h1 : d (n - 1) ≤ γ * y (n - 1) := hdn.trans (max_le (hstep _) (hyn ▸ ih.2.1))
      have h2 : y (n - 1) ≤ c := hyn.trans_le (mul_le_of_le_one_right hc.le ih.2.2)
      refine ⟨h1, ?_, h2.trans hc1⟩
      calc d (n - 1) ^ Q ≤ (γ * y (n - 1)) ^ Q := pow_le_pow_left₀ (hd _) h1 Q
        _ ≤ c * y (n - 1) ^ 2 := by
          rw [mul_pow, hγc]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (hy0 _).le (h2.trans hc1) hQ) hc.le
        _ ≤ c * (γ * y (n - 1)) := by
          rw [sq]
          exact mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (h2.trans hcγ) (hy0 _).le) hc.le
        _ = _ := by ring

omit [PerfectRing A (Nat.card (ResidueField O))] in
private theorem norm_teichmullerMonomial_le_iff (n : ℤ) (a : A) (K : ℝ) :
    ‖t[hr, hr] n a‖ ≤ K ↔ f a ^ r ≤ c ^ (-n) * K := by
  rw [norm_teichmullerMonomial, max_self, zpow_neg, le_inv_mul_iff₀ (zpow_pos hc.1 n)]

/-- For `M > 0` and `0 < c < 1` there is an integer `m` with `c < c ^ (-m) * M ≤ 1`. -/
private theorem exists_zpow_neg_mul_mem_Ioc {c M : ℝ} (hc : c ∈ Set.Ioo 0 1) (hM : 0 < M) :
    ∃ m : ℤ, c < c ^ (-m) * M ∧ c ^ (-m) * M ≤ 1 := by
  obtain ⟨k, hk1, hk2⟩ := exists_mem_Ioc_zpow hM ((one_lt_inv₀ hc.1).2 hc.2)
  refine ⟨-(k + 1), ?_, ?_⟩
  · rwa [neg_neg, zpow_add_one₀ hc.1.ne', mul_right_comm, lt_mul_iff_one_lt_left hc.1,
      ← inv_lt_iff_one_lt_mul₀' (zpow_pos hc.1 k), ← inv_zpow]
  · rwa [neg_neg, ← le_inv_mul_iff₀ (zpow_pos hc.1 _), mul_one, ← inv_zpow]

omit [Fact (π ∈ nonZeroDivisors O)] [PerfectRing A (Nat.card (ResidueField O))] in
private theorem apply_add_rpow_le_max (hpow : IsPowMul f)
    (hπ : algebraMap O A π = 0) (hr : 0 < r) (y z : A) :
    f (y + z) ^ r ≤ max (f y ^ r) (f z ^ r) := by
  rw [← Real.rpow_max (apply_nonneg f _) (apply_nonneg f _) hr.le]
  exact Real.rpow_le_rpow (apply_nonneg f _)
    (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ y z) hr.le

omit [Fact (π ∈ nonZeroDivisors O)] in
private theorem sub_zpow_powMulEquiv_pow (hπ : algebraMap O A π = 0) (a x : A) (n : ℤ) :
    (a - (ψ ^ (-(n + 1))) x) ^ q = a ^ q - (ψ ^ (-n)) x := by
  have h := IsLocalRing.add_pow_natCard_residueField_pow (R := O)
    ((le_of_eq Fact.out).trans ((Ideal.span_singleton_le_iff_mem _).2 hπ))
    (a - (ψ ^ (-(n + 1))) x) ((ψ ^ (-(n + 1))) x) 1
  rw [sub_add_cancel, pow_one, zpow_powMulEquiv_neg_add_one_pow] at h
  exact eq_sub_of_add_eq h.symm

/-- The coefficients of the finite sum in `exists_approx_of_mem_frobeniusEigenspace` are close to
the coefficients of the series `Θ(x)` of an element `x`. -/
private theorem exists_norm_teichmullerMonomial_sub_le {M : ℝ} (hM : 0 < M) {d : ℤ → A}
    (hd : ∀ n, ‖t[hr, hr] n (d n ^ q)‖ ≤ c * M)
    (hd' : ∀ n, ‖t[hr, hr] n (d n ^ q - d (n - 1))‖ ≤ c * (c * M)) :
    ∃ x, f x < 1 ∧ ∀ n, ‖t[hr, hr] n (d n - (ψ ^ (-n)) x)‖ ≤ c ^ (1 / q : ℝ) * M := by
  have hc0 := hc.1
  have hq : 2 ≤ q := Finite.one_lt_card
  have hadd := apply_add_rpow_le_max (f := f) hpow hπ hr
  have hq' (y : A) : f (y ^ q) ^ r = (f y ^ r) ^ q := by
    rw [hpow y Nat.card_pos, Real.rpow_pow_comm (apply_nonneg f y)]
  obtain ⟨m, hm1, hm2⟩ := exists_zpow_neg_mul_mem_Ioc hc hM
  have hdm : f (d m) < 1 := by
    by_contra! h
    have h1 := (norm_teichmullerMonomial_le_iff _ _ _).1 (hd m)
    rw [hq', mul_left_comm] at h1
    exact (h1.trans_lt ((mul_le_of_le_one_right hc0.le hm2).trans_lt hc.2)).not_ge
      (one_le_pow₀ (Real.one_le_rpow h hr.le))
  -- The element `x` is chosen such that the coefficients agree for the exponent `m`.
  let x := (ψ ^ m) (d m)
  have hx : (ψ ^ (-m)) x = d m := by
    rw [← MulAut.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, MulAut.one_apply]
  have hstep (n : ℤ) : (d (n + 1) - (ψ ^ (-(n + 1))) x) ^ q =
      (d (n + 1) ^ q - d n) + (d n - (ψ ^ (-n)) x) := by
    rw [sub_zpow_powMulEquiv_pow hπ]
    ring
  have hd' (n : ℤ) : f (d (n + 1) ^ q - d n) ^ r ≤ c * (c ^ (-n) * M) := by
    have h := (norm_teichmullerMonomial_le_iff _ _ _).1 (hd' (n + 1))
    rw [add_sub_cancel_right, ← mul_assoc, neg_add, zpow_add₀ hc0.ne', zpow_neg_one,
      inv_mul_cancel_right₀ hc0.ne', mul_left_comm] at h
    exact h
  refine ⟨x, ?_, fun n ↦ (norm_teichmullerMonomial_le_iff _ _ _).2 ?_⟩
  · rw [hpow.apply_zpow_powMulEquiv Nat.card_pos (apply_nonneg f)]
    exact Real.rpow_lt_one (apply_nonneg f _) hdm (by positivity)
  rw [mul_left_comm]
  refine le_mul_of_pow_le_max (γ := c ^ (1 / q : ℝ)) (y := fun n ↦ c ^ (-n) * M) hq hc0
    (by positivity) (Real.rpow_lt_one hc0.le hc.2 (by positivity))
    (by rw [one_div, Real.rpow_inv_natCast_pow hc0.le (by omega)]) (fun n ↦ by positivity)
    (fun n ↦ ?_) hm1 hm2 (d := fun n ↦ f (d n - (ψ ^ (-n)) x) ^ r)
    (fun n ↦ Real.rpow_nonneg (apply_nonneg f _) r) (by rw [hx]; simp [hr.ne'])
    (fun n ↦ ?_) (fun n ↦ ?_) n
  · rw [neg_add, zpow_add₀ hc0.ne', zpow_neg_one]
    field_simp
  · rw [← hq', hstep]
    exact (hadd _ _).trans (max_le_max_right _ (hd' n))
  · rw [← hq', ← neg_add_cancel_left (d (n + 1) ^ q - d n) (d n - (ψ ^ (-n)) x), ← hstep]
    refine (hadd _ _).trans (max_le_max_right _ ?_)
    rw [map_neg_eq_map]
    exact hd' n

variable (hpow hπ hc hr) in
/-- **Every eigenvector is close to a Teichmüller series**: for `b` in the eigenspace there is an
`x` such that the norm of `b - Θ(x)` is at most `c ^ (1 / q) * ‖b‖`. -/
private theorem exists_norm_sub_lubinTateSeries_le {b : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl π) :
    ∃ x, f x < 1 ∧ ‖b - Θ[hr, q*hr] x‖ ≤ c ^ (1 / q : ℝ) * ‖b‖ := by
  rcases (norm_nonneg b).eq_or_lt with hb0 | hb0
  · exact ⟨0, by simp, by simp [← hb0]⟩
  have hc0 := hc.1
  have hcγ : c ≤ c ^ (1 / q : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hc0 hc.2.le
      (div_le_one_of_le₀ (Nat.one_le_cast.2 Nat.card_pos) (Nat.cast_nonneg q))
  have hγ1 : c ^ (1 / q : ℝ) ≤ 1 := Real.rpow_le_one hc0.le hc.2.le (by positivity)
  obtain ⟨S, d, hd, hS, h⟩ := exists_approx_of_mem_frobeniusEigenspace hb hb0
  obtain ⟨x, hx1, hx⟩ := exists_norm_teichmullerMonomial_sub_le hb0 (fun n ↦ (h n).2.1)
    fun n ↦ (h n).2.2
  refine ⟨x, hx1, ?_⟩
  rw [← norm_intervalRingRestrict_of_mem_frobeniusEigenspace
    (sub_mem hb (lubinTateSeries_mem_frobeniusEigenspace x)), map_sub,
    intervalRingRestrict_lubinTateSeries]
  have hsum : HasSum (fun n ↦ t[hr, hr] n (d n)) (∑ n ∈ S, t[hr, hr] n (d n)) :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by simp [hd n hn]
  refine IsUltrametricDist.norm_le_of_norm_sub_le
    (x := ∑ n ∈ S, t[hr, hr] n (d n) - Θ[hr, hr] x) ?_ ?_
  · rw [← hsum.tsum_eq, lubinTateSeries_def,
      ← hsum.summable.tsum_sub (summable_lubinTateSeries hpow hπ hc hr hr hx1)]
    refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg (by positivity) fun n ↦ ?_
    have h1 : ‖t[hr, hr] n (d n)‖ ≤ ‖b‖ := by
      refine le_trans ?_ (h n).1
      rw [← intervalRingRestrict_teichmullerMonomial le_rfl le_rfl (≤q*hr)]
      exact norm_intervalRingRestrict_le ..
    have h2 : ‖t[hr, hr] n ((ψ ^ (-n)) x)‖ ≤ ‖b‖ := by
      rw [← sub_sub_cancel (d n) ((ψ ^ (-n)) x)]
      exact (norm_teichmullerMonomial_sub_le ..).trans
        (max_le h1 ((hx n).trans (mul_le_of_le_one_left hb0.le hγ1)))
    exact IsUltrametricDist.norm_le_of_norm_sub_le (hx n)
      ((norm_teichmullerMonomial_sub_sub_le ..).trans
        (mul_le_mul hcγ (max_le h1 h2) (le_max_of_le_left (norm_nonneg _)) (by positivity)))
  · rw [sub_sub_sub_cancel_right]
    refine le_trans ?_ (hS.trans (mul_le_mul_of_nonneg_right hcγ hb0.le))
    rw [← show intervalRingRestrict hpow hπ hc hr (q*hr) le_rfl le_rfl (≤q*hr)
      (∑ n ∈ S, t[hr, q*hr] n (d n)) = ∑ n ∈ S, t[hr, hr] n (d n) by simp, ← map_sub]
    exact norm_intervalRingRestrict_le ..

/-- The improvement of an approximation `Θ(x)` of an eigenvector `b`. The hypotheses `hmK` and
`hadd` are the uniform estimates of `exists_apply_le_of_norm_lubinTateSeries_le` and
`exists_norm_lubinTateSeries_add_sub_sub_le`. -/
private theorem exists_norm_sub_lubinTateSeries_le_max {b : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl π) {K m η e : ℝ} (hbK : ‖b‖ ≤ K)
    (hmK : ∀ a, f a < 1 → ‖Θ[hr, q*hr] a‖ ≤ K → f a ≤ m)
    (hadd : ∀ a b : A, f a ≤ m → f b ≤ m → ‖Θ[hr, q*hr] (a + b) - Θ[hr, q*hr] a - Θ[hr, q*hr] b‖ ≤
      max e (η * ‖Θ[hr, q*hr] b‖)) {x : A} (hx1 : f x < 1) (hxK : ‖b - Θ[hr, q*hr] x‖ ≤ K) :
    ∃ y, f y < 1 ∧ ‖b - Θ[hr, q*hr] y‖ ≤
      max e (max (c ^ (1 / q : ℝ)) η * ‖b - Θ[hr, q*hr] x‖) := by
  have hc0 := hc.1
  have hγ1 : c ^ (1 / q : ℝ) ≤ 1 := Real.rpow_le_one hc0.le hc.2.le (by positivity)
  obtain ⟨w, hw1, hw⟩ := exists_norm_sub_lubinTateSeries_le hpow hπ hc hr
    (sub_mem hb (lubinTateSeries_mem_frobeniusEigenspace x))
  have hwx : ‖Θ[hr, q*hr] w‖ ≤ ‖b - Θ[hr, q*hr] x‖ :=
    IsUltrametricDist.norm_le_of_norm_sub_le le_rfl ((norm_sub_rev _ _).trans_le
      (hw.trans (mul_le_of_le_one_left (norm_nonneg _) hγ1)))
  have hxm := hmK x hx1 (IsUltrametricDist.norm_le_of_norm_sub_le hbK
    ((norm_sub_rev _ _).trans_le hxK))
  have hwm := hmK w hw1 (hwx.trans hxK)
  refine ⟨x + w, (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ x w).trans_lt
    (max_lt hx1 hw1), ?_⟩
  rw [show b - Θ[hr, q*hr] (x + w) = (b - Θ[hr, q*hr] x - Θ[hr, q*hr] w) -
    (Θ[hr, q*hr] (x + w) - Θ[hr, q*hr] x - Θ[hr, q*hr] w) by abel]
  refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ?_ ?_)
  · exact le_max_of_le_right
      (hw.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)))
  · refine (hadd x w hxm hwm).trans (max_le_max_left _ ?_)
    exact mul_le_mul (le_max_right _ _) hwx (norm_nonneg _) (le_max_of_le_left (by positivity))

variable (hpow hπ hc hr) in
/-- **The Teichmüller series are dense in the eigenspace.** -/
private theorem exists_norm_sub_lubinTateSeries_lt {b : B[hr, q*hr]}
    (hb : b ∈ frobeniusEigenspace hpow hπ hc hr le_rfl π) {ε : ℝ} (hε : 0 < ε) :
    ∃ x, f x < 1 ∧ ‖b - Θ[hr, q*hr] x‖ < ε := by
  have hc0 := hc.1
  have hq0 : 0 < q := Nat.card_pos
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one hε hc.2
  -- A uniform bound for the elements that occur, and a uniform constant for the defect of `Θ`.
  obtain ⟨m, hm, hmK⟩ := exists_apply_le_of_norm_lubinTateSeries_le hpow hπ hc hr (q*hr)
    (max (c ^ J) ‖b‖)
  obtain ⟨η, hη, hadd⟩ := exists_norm_lubinTateSeries_add_sub_sub_le hpow hπ hc hr (q*hr) hm.2 J
  rw [zpow_natCast] at hadd
  set θ := max (c ^ (1 / q : ℝ)) η
  have hθ0 : 0 < θ := lt_max_of_lt_left (by positivity)
  have hθ1 : θ < 1 := max_lt (Real.rpow_lt_one hc0.le hc.2 (by positivity)) hη.2
  have key (k : ℕ) : ∃ x, f x < 1 ∧ ‖b - Θ[hr, q*hr] x‖ ≤ max (c ^ J) (θ ^ k * ‖b‖) := by
    induction k with
    | zero => exact ⟨0, by simp, by simp⟩
    | succ k ih =>
      obtain ⟨x, hx1, hx⟩ := ih
      obtain ⟨y, hy1, hy⟩ := exists_norm_sub_lubinTateSeries_le_max hb (le_max_right _ _) hmK hadd
        hx1 (hx.trans (max_le_max_left _
          (mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ hθ0.le hθ1.le))))
      refine ⟨y, hy1, hy.trans (max_le (le_max_left _ _) ?_)⟩
      refine (mul_le_mul_of_nonneg_left hx hθ0.le).trans ?_
      rw [mul_max_of_nonneg _ _ hθ0.le, pow_succ', mul_assoc]
      exact max_le_max_right _ (mul_le_of_le_one_left (by positivity) hθ1.le)
  obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show 0 < ε / (‖b‖ + 1) by positivity) hθ1
  obtain ⟨x, hx1, hx⟩ := key k
  refine ⟨x, hx1, hx.trans_lt (max_lt hJ ?_)⟩
  rw [lt_div_iff₀ (by positivity)] at hk
  exact (mul_le_mul_of_nonneg_left (by simp) (by positivity)).trans_lt hk

/-- The norm of `Θ` is lower semicontinuous: a bound for `Θ(z - xₙ)` passes to the limit. -/
private theorem norm_lubinTateSeries_sub_le_of_tendsto {s : ℝ} {hs : 0 < s} {x : ℕ → A} {y z : A}
    (hlim : Tendsto (fun n ↦ f (x n - y)) atTop (𝓝 0)) {K : ℝ}
    (hz : ∀ᶠ n in atTop, f (z - x n) < 1 ∧ ‖Θ[hr, hs] (z - x n)‖ ≤ K) :
    ‖Θ[hr, hs] (z - y)‖ ≤ K := by
  have hlim' : Tendsto (fun n ↦ f (z - x n)) atTop (𝓝 (f (z - y))) := by
    refine tendsto_iff_norm_sub_tendsto_zero.2 (squeeze_zero (fun _ ↦ norm_nonneg _)
      (fun n ↦ (abs_sub_map_le_sub f _ _).trans_eq ?_) hlim)
    rw [sub_sub_sub_cancel_left, map_sub_rev]
  obtain ⟨_, -, hK⟩ := hz.exists
  rw [lubinTateSeries_def]
  -- Estimate each term of `Θ(z - y)` by the corresponding terms of `Θ(z - xₙ)`.
  refine IsUltrametricDist.norm_tsum_le_of_forall_le_of_nonneg ((norm_nonneg _).trans hK) fun i ↦ ?_
  rw [norm_teichmullerMonomial_zpow_powMulEquiv]
  have hq0 : (0 : ℝ) < (q : ℝ) ^ (-i) := zpow_pos (Nat.cast_pos.2 Nat.card_pos) _
  refine le_of_tendsto (((hlim'.rpow_const (.inr (by positivity))).max
    (hlim'.rpow_const (.inr (by positivity)))).const_mul (c ^ i)) (hz.mono fun n hn ↦ ?_)
  rw [← norm_teichmullerMonomial_zpow_powMulEquiv (hpow := hpow) (hπ := hπ) (hc := hc) (hr := hr)
    (hs := hs)]
  exact (norm_teichmullerMonomial_le_norm_lubinTateSeries hn.1 i).trans hn.2

/-! ### The comparison -/

section Complete

variable [UniformSpace A] [IsUniformAddGroup A] [CompleteSpace A]

/-- The elements of `{f < 1}` whose series converge to `b` form a Cauchy sequence, and the series of
the limit is `b`. -/
private theorem exists_lubinTateSeries_eq_of_forall_exists_lt {s : ℝ} {hs : 0 < s}
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {b : B[hr, hs]}
    (hb : ∀ ε > 0, ∃ x, f x < 1 ∧ ‖b - Θ[hr, hs] x‖ < ε) : ∃ x, f x < 1 ∧ Θ[hr, hs] x = b := by
  have hna := hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ
  have hsub (y z : A) : f (y - z) ≤ max (f y) (f z) := by
    simpa [sub_eq_add_neg] using hna y (-z)
  choose x hx1 hx using fun n : ℕ ↦ hb ((1 / 2) ^ n) (by positivity)
  have hxx {N m n : ℕ} (hm : N ≤ m) (hn : N ≤ n) : ‖Θ[hr, hs] (x m - x n)‖ ≤ (1 / 2) ^ N := by
    rw [← norm_lubinTateSeries_sub_lubinTateSeries (hx1 m) (hx1 n),
      ← sub_sub_sub_cancel_left _ _ b]
    refine (IsUltrametricDist.norm_sub_le_max _ _).trans (max_le ((hx n).le.trans ?_)
      ((hx m).le.trans ?_)) <;>
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by assumption)
  have hx_sub (m n) : f (x m - x n) < 1 := (hsub _ _).trans_lt (max_lt (hx1 m) (hx1 n))
  have hcau : CauchySeq x := by
    refine hf.uniformity_of_nhds_zero.cauchySeq_iff.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_pow_lt_of_lt_one (Real.rpow_pos_of_pos hε r)
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨N, fun m hm n hn ↦ ?_⟩
    refine (Real.rpow_lt_rpow_iff (apply_nonneg f _) hε.le hr).1 (lt_of_le_of_lt ?_ hN)
    exact ((le_max_left _ _).trans (max_rpow_le_norm_lubinTateSeries (hx_sub n m))).trans
      (hxx hn hm)
  obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hcau
  have hlim : Tendsto (fun n ↦ f (x n - y)) atTop (𝓝 0) := by
    refine tendsto_order.2 ⟨fun ε hε ↦ .of_forall fun n ↦ hε.trans_le (apply_nonneg f _),
      fun ε hε ↦ ?_⟩
    exact (tendsto_sub_nhds_zero_iff.2 hy).eventually (hf.mem_of_mem hε)
  have hy1 : f y < 1 := by
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const one_pos).exists
    exact (sub_sub_cancel (x n) y ▸ hsub (x n) (x n - y)).trans_lt (max_lt (hx1 n) hn)
  refine ⟨y, hy1, (sub_eq_zero.1 (norm_le_zero_iff.1 ?_)).symm⟩
  refine ge_of_tendsto' (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
    (by norm_num)) fun N ↦ ?_
  refine IsUltrametricDist.norm_le_of_norm_sub_le (hx N).le ?_
  rw [sub_sub_sub_cancel_left, norm_lubinTateSeries_sub_lubinTateSeries (hx1 N) hy1]
  exact norm_lubinTateSeries_sub_le_of_tendsto hlim
    ((eventually_ge_atTop N).mono fun n hn ↦ ⟨hx_sub N n, hxx le_rfl hn⟩)

variable (hpow hπ hc hr hrs) [T0Space A]

/-- **Every eigenvector of the Frobenius for the eigenvalue `π` is a unique series `Θ(a)`.** If `A`
is perfect and complete for the norm `f`, then `a ↦ Θ(a)` is a bijection from `{f < 1}` to the
eigenspace of the Frobenius for the eigenvalue `π` on every annulus with exponents in `[r, q s]`. -/
theorem bijOn_lubinTateSeries
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) :
    Set.BijOn Θ[hr, q*(hr.trans_le hrs)] {a | f a < 1}
      (frobeniusEigenspace hpow hπ hc hr hrs π) := by
  refine ⟨fun a _ ↦ lubinTateSeries_mem_frobeniusEigenspace a,
    lubinTateSeries_injOn hpow hπ hc _ _ fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · exact (specializes_iff_pure.2 (hf.ge_iff.2 fun ε hε ↦ by simpa [ha] using hε)).eq
  -- It suffices to find the series on the annulus with exponents in `[r, q r]`.
  · obtain ⟨x, hx1, hx⟩ := exists_lubinTateSeries_eq_of_forall_exists_lt hf fun ε hε ↦
      exists_norm_sub_lubinTateSeries_lt hpow hπ hc hr
        (intervalRingRestrict_mem_frobeniusEigenspace hb le_rfl le_rfl hrs) hε
    refine ⟨x, hx1, (sub_eq_zero.1 (norm_eq_zero.1 ?_)).symm⟩
    rw [← norm_intervalRingRestrict_of_mem_frobeniusEigenspace
      (sub_mem hb (lubinTateSeries_mem_frobeniusEigenspace x)),
      ← intervalRingRestrict_intervalRingRestrict (h₁ := le_rfl) (h₁₂ := ≤q*hr) (h₂ := mono hrs)
        (h₁' := le_rfl) (h₁₂' := le_rfl) (h₂' := ≤q*hr), map_sub,
      intervalRingRestrict_lubinTateSeries, hx, sub_self, map_zero, norm_zero]

/-- The bijection of `TauCeti.RamifiedWittVector.bijOn_lubinTateSeries` as an equivalence between
`{f < 1}` and the eigenspace of the Frobenius for the eigenvalue `π`. -/
noncomputable def lubinTateSeriesEquiv
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) :
    {a // f a < 1} ≃ frobeniusEigenspace hpow hπ hc hr hrs π :=
  (bijOn_lubinTateSeries hpow hπ hc hr hrs hf).equiv

@[simp]
theorem coe_lubinTateSeriesEquiv
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) (a : {a // f a < 1}) :
    (lubinTateSeriesEquiv hpow hπ hc hr hrs hf a : B[hr, q*(hr.trans_le hrs)]) =
      Θ[hr, q*(hr.trans_le hrs)] a :=
  (rfl)

@[simp]
theorem lubinTateSeries_lubinTateSeriesEquiv_symm
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε})
    (b : frobeniusEigenspace hpow hπ hc hr hrs π) :
    Θ[hr, q*(hr.trans_le hrs)] ((lubinTateSeriesEquiv hpow hπ hc hr hrs hf).symm b) = b := by
  rw [← coe_lubinTateSeriesEquiv hpow hπ hc hr hrs hf, Equiv.apply_symm_apply]

/-- **Eigenvectors for the eigenvalue `π` extend uniquely to larger annuli.** If `A` is perfect
and complete for the norm `f`, then for the eigenvalue `π` restriction from the eigenspace on the
annulus with exponents in `[r, q s]` to the eigenspace on a smaller annulus with exponents in
`[r', q s']` is bijective. -/
theorem bijOn_intervalRingRestrict_frobeniusEigenspace
    (hf : (𝓝 (0 : A)).HasBasis (fun ε : ℝ ↦ 0 < ε) fun ε ↦ {a | f a < ε}) {r' s' : ℝ}
    (h₁ : r ≤ r') (h₁₂ : r' ≤ s') (h₂ : s' ≤ s) :
    Set.BijOn (intervalRingRestrict hpow hπ hc hr (q*(hr.trans_le hrs)) h₁
        (h₁₂.trans (≤q*((hr.trans_le h₁).trans_le h₁₂))) (mono h₂))
      (frobeniusEigenspace hpow hπ hc hr hrs π)
      (frobeniusEigenspace hpow hπ hc (hr.trans_le h₁) h₁₂ π) := by
  have h := bijOn_lubinTateSeries hpow hπ hc hr hrs hf
  rw [← h.image_eq, ← Set.bijOn_comp_iff h.injOn]
  exact (bijOn_lubinTateSeries hpow hπ hc (hr.trans_le h₁) h₁₂ hf).congr fun a _ ↦
    (intervalRingRestrict_lubinTateSeries _ _ _ a).symm

end Complete

end TauCeti.RamifiedWittVector
