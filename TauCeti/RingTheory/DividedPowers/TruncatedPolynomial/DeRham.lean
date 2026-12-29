/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DividedPowers.TruncatedPolynomial.Basic
import TauCeti.RingTheory.Ideal.Quotient.Regular

/-!
# The graded pieces of the divided power de Rham complex of a truncated polynomial algebra

Let `W` be a commutative ring, let `n` and `p` be natural numbers, and let `D` be the divided power
envelope of `(z ^ n)` in `W[z]`, with the product `N` of the `p`-adic filtration and the divided
power filtration. By Griffiths transversality `d/dz` maps `N i` to `N (i - 1)`, with truncated
subtraction, so that `N i → N (i - 1) dz` is a filtered version of the divided power de Rham complex
`D → D dz`, which is the case `i = 0`. With `z` and `dz` in degree `1`, it is graded, and this file
computes its homogeneous parts of positive degree `j + 1`. The differential is injective, and if `W`
has no `ℤ`-torsion and `n, p ≥ 1`, then

`H¹(N i → N (i - 1) dz)_{j + 1} ≃ W / p ^ ε(i, j + 1) {j + 1, n}`,

where `{j, n}` is `n` if `n ∣ j` and `j` otherwise, and `ε(i, j)` is `1` if `j < i n` and `n ∤ j`,
and `0` otherwise. So the order of `H¹` in degree `j` grows by the factor `|W / p| ^ ε(i, j)` when
passing from `i = 0` to `i`, and by `|W / p| ^ (i (n - 1))` in total over the degrees `1 ≤ j < i n`.
In degrees `j ≥ i n` the inclusion of `N i` in `N 0` induces an isomorphism.

For the Witt vectors `W` of a finite field of characteristic `p` these are the groups which
Antieau, Krause and Nikolaus use to compute the quotient of the orders of the K-groups
`K_{2i-1}` and `K_{2i-2}` of a finite chain ring. The comparison with prismatic cohomology is not
formalized here.

## Main definitions

* `TauCeti.truncatedPDEnvelope.filtrationPart W n p i j`: the degree `j` part of `N i`.
* `TauCeti.truncatedPDEnvelope.gradedDifferential W n p i j`: the degree `j + 1` part of the
  differential.
* `TauCeti.truncatedPDEnvelope.GradedCohomology W n p i j`: its cokernel.
* `TauCeti.truncatedPDEnvelope.gradedCohomologyMap`: the maps between the cokernels for varying `i`.

## Main results

* `TauCeti.truncatedPDEnvelope.gradedDifferential_injective`: the differential is injective.
* `TauCeti.truncatedPDEnvelope.gradedCohomologyEquiv`: the cokernel is
  `W / p ^ ε(i, j + 1) {j + 1, n}`.
* `TauCeti.truncatedPDEnvelope.gradedCohomologyMap_bijective`: the comparison in degrees `≥ i n`.
* `TauCeti.truncatedPDEnvelope.prod_natCard_gradedCohomology`: the total order over the degrees
  below `i n`.

## References

* Benjamin Antieau, Achim Krause, Thomas Nikolaus, *On the K-theory of ℤ/p^n*, arXiv:2405.04329v1
  (2024), Lemma 2.8 and Proposition 2.18.
-/

public section

open Polynomial Submodule
open scoped Nat TensorProduct

namespace TauCeti.truncatedPDEnvelope

open rationalPDPreEnvelope FiniteChainRing

variable (W : Type*) [CommRing W] (n p : ℕ)

/-- The degree `j` part of step `i` of the product filtration. -/
noncomputable def filtrationPart (i j : ℕ) : Submodule W (truncatedPDEnvelope W n) :=
  (filtration W n p i).restrictScalars W ⊓ W ∙ divMonomial W n j

variable {W n p}

theorem mem_filtrationPart_iff {i j : ℕ} {x : truncatedPDEnvelope W n} :
    x ∈ filtrationPart W n p i j ↔ x ∈ filtration W n p i ∧ x ∈ W ∙ divMonomial W n j := by
  rw [filtrationPart, mem_inf, restrictScalars_mem]

/-- The degree `j` parts of the filtration are decreasing. -/
theorem filtrationPart_antitone (j : ℕ) : Antitone (filtrationPart W n p · j) := fun i i' h x ↦ by
  rw [mem_filtrationPart_iff, mem_filtrationPart_iff, filtration_def, filtration_def]
  exact And.imp_left fun hx ↦ DividedPowers.adicPDFiltration_antitone _ h hx

/-- For `j ≥ i n`, the degree `j` part of step `i` is the whole degree `j` part of the envelope. -/
theorem filtrationPart_of_mul_le {i j : ℕ} (h : i * n ≤ j) :
    filtrationPart W n p i j = W ∙ divMonomial W n j :=
  inf_eq_right.2 <| (span_singleton_le_iff_mem _ _).2 (divMonomial_mem_filtration h)

/-- The degree `j` part of step `i` is spanned by `p ^ (i - ⌊j / n⌋) z ^ j / ⌊j / n⌋!`. -/
theorem filtrationPart_eq_span [NeZero n] (i j : ℕ) :
    filtrationPart W n p i j = W ∙ ((p : W) ^ (i - j / n) • divMonomial W n j) := by
  refine le_antisymm (fun x hx ↦ ?_) <| (span_singleton_le_iff_mem _ _).2 <|
    mem_filtrationPart_iff.2 ⟨pow_smul_divMonomial_mem_filtration p i j,
      mem_span_singleton.2 ⟨_, rfl⟩⟩
  rw [mem_filtrationPart_iff, ← restrictScalars_mem W, restrictScalars_filtration,
    mem_span_singleton] at hx
  obtain ⟨hx, c, rfl⟩ := hx
  -- the projection of `W[z] ⊗ ℚ` to its degree `j` part
  let π : W[X] ⊗[ℤ] ℚ →ₗ[W] W[X] ⊗[ℤ] ℚ :=
    TensorProduct.AlgebraTensorModule.map ((monomial j).comp (lcoeff W j)) LinearMap.id
  have hπ (l : ℕ) : π (divMonomial W n l).val = if l = j then (divMonomial W n j).val else 0 := by
    rw [val_divMonomial, val_divMonomial, TensorProduct.AlgebraTensorModule.map_tmul]
    split_ifs with hl
    · simp [hl, X_pow_eq_monomial]
    · simp [coeff_X_pow, Ne.symm hl]
  let v : truncatedPDEnvelope W n →ₗ[W] W[X] ⊗[ℤ] ℚ :=
    ((truncatedPDEnvelope W n).val.restrictScalars W).toLinearMap
  have hle : (span W (Set.range fun l ↦ (p : W) ^ (i - l / n) • divMonomial W n l)).map
      (π.comp v) ≤ (W ∙ ((p : W) ^ (i - j / n) • divMonomial W n j)).map v := by
    refine (map_span_le _ _ _).2 ?_
    rintro _ ⟨l, rfl⟩
    have hl : π.comp v ((p : W) ^ (i - l / n) • divMonomial W n l) =
        (p : W) ^ (i - l / n) • if l = j then (divMonomial W n j).val else 0 := by
      rw [LinearMap.map_smul, ← hπ l]
      rfl
    rw [hl]
    split_ifs with h
    · exact ⟨_, h ▸ mem_span_singleton_self _, v.map_smul _ _⟩
    · rw [smul_zero]
      exact zero_mem _
  obtain ⟨y, hy, hyx⟩ := hle (mem_map_of_mem hx)
  have hc : π.comp v (c • divMonomial W n j) = v (c • divMonomial W n j) := by
    rw [LinearMap.map_smul, v.map_smul]
    exact congrArg (c • ·) ((hπ j).trans (ite_eq_left rfl))
  have hy' : y = c • divMonomial W n j := Subtype.ext (hyx.trans hc)
  exact hy' ▸ hy

/-- An element lies in a step of the product filtration if and only if all its homogeneous
components do: the filtration is the direct sum of its homogeneous parts. -/
theorem mem_filtration_iff_forall_mem_filtrationPart [Module.IsTorsionFree ℤ W] [NeZero n] {i : ℕ}
    {x : truncatedPDEnvelope W n} : x ∈ filtration W n p i ↔
      ∀ j, (basis W n).repr x j • divMonomial W n j ∈ filtrationPart W n p i j := by
  refine mem_filtration_iff.trans (forall_congr' fun j ↦ ?_)
  rw [mem_filtrationPart_iff, and_iff_left (mem_span_singleton.2 ⟨_, rfl⟩), mem_filtration_iff]
  refine ⟨fun h l ↦ ?_, fun h ↦ ?_⟩
  · rw [LinearEquiv.map_smul, basis_repr_divMonomial, Finsupp.smul_single, smul_eq_mul, mul_one,
      Finsupp.single_apply]
    split_ifs with hl
    · exact hl ▸ h
    · exact dvd_zero _
  · simpa [-map_smul, LinearEquiv.map_smul] using h j

/-- `d/dz` maps the degree `j + 1` part of step `i` to the degree `j` part of step `i - 1`. -/
theorem derivation_mem_filtrationPart {i j : ℕ} {x : truncatedPDEnvelope W n}
    (hx : x ∈ filtrationPart W n p i (j + 1)) :
    derivation W n x ∈ filtrationPart W n p (i - 1) j := by
  rw [mem_filtrationPart_iff] at hx ⊢
  refine ⟨derivation_mem_filtration hx.1, ?_⟩
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 hx.2
  rw [Derivation.map_smul, derivation_divMonomial_succ]
  exact smul_mem _ _ (nsmul_mem (mem_span_singleton_self _) _)

variable (W n p) in
/-- The degree `j + 1` part of the differential. -/
noncomputable def gradedDifferential (i j : ℕ) :
    filtrationPart W n p i (j + 1) →ₗ[W] filtrationPart W n p (i - 1) j :=
  (derivation W n : truncatedPDEnvelope W n →ₗ[W] truncatedPDEnvelope W n).restrict
    fun _ ↦ derivation_mem_filtrationPart

@[simp]
theorem coe_gradedDifferential (i j : ℕ) (x : filtrationPart W n p i (j + 1)) :
    (gradedDifferential W n p i j x : truncatedPDEnvelope W n) = derivation W n x := (rfl)

/-- The differential is injective in positive degrees: the filtered divided power de Rham complex
has no cohomology in cohomological degree zero there. -/
theorem gradedDifferential_injective (i j : ℕ) :
    Function.Injective (gradedDifferential W n p i j) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨x, hx⟩ h
  obtain ⟨c, rfl⟩ := mem_span_singleton.1 (mem_filtrationPart_iff.1 hx).2
  have h := congrArg Subtype.val h
  rw [coe_gradedDifferential, Derivation.map_smul, derivation_divMonomial_succ, smul_comm,
    ← Nat.cast_smul_eq_nsmul (truncatedPDEnvelope W n)] at h
  -- the envelope has no `ℤ`-torsion, so `c z ^ j = 0` and hence `c z ^ (j + 1) = 0`
  have h₀ : c • divMonomial W n j = 0 :=
    isSMulRegular_natCast (by simp) (h.trans (smul_zero _).symm)
  refine Subtype.ext (isSMulRegular_natCast ((j + 1) / n).factorial_ne_zero ?_)
  simp only [ZeroMemClass.coe_zero, smul_eq_mul]
  rw [mul_smul_comm, factorial_mul_divMonomial, pow_succ, map_mul, ← factorial_mul_divMonomial,
    ← smul_mul_assoc, ← mul_smul_comm, h₀, mul_zero, zero_mul, mul_zero]

variable (W n p) in
/-- The first cohomology in degree `j + 1` of step `i` of the filtered divided power de Rham
complex. -/
abbrev GradedCohomology (i j : ℕ) : Type _ :=
  filtrationPart W n p (i - 1) j ⧸ LinearMap.range (gradedDifferential W n p i j)

variable (W n p) in
/-- The map on cohomology induced by the inclusion of step `i` in step `i' ≤ i`. -/
noncomputable def gradedCohomologyMap {i i' : ℕ} (h : i' ≤ i) (j : ℕ) :
    GradedCohomology W n p i j →ₗ[W] GradedCohomology W n p i' j :=
  Submodule.mapQ _ _
    (Submodule.inclusion (filtrationPart_antitone j (Nat.sub_le_sub_right h 1))) <| by
      rintro _ ⟨x, rfl⟩
      exact ⟨Submodule.inclusion (filtrationPart_antitone (j + 1) h) x, rfl⟩

@[simp]
theorem gradedCohomologyMap_mk {i i' : ℕ} (h : i' ≤ i) (j : ℕ)
    (x : filtrationPart W n p (i - 1) j) :
    gradedCohomologyMap W n p h j (Submodule.Quotient.mk x) = Submodule.Quotient.mk
      (Submodule.inclusion (filtrationPart_antitone j (Nat.sub_le_sub_right h 1)) x) := (rfl)

/-- In degrees `j + 1 ≥ i n` the inclusions between the first `i` steps of the filtration induce
isomorphisms on cohomology. -/
theorem gradedCohomologyMap_bijective {i i' : ℕ} (h : i' ≤ i) {j : ℕ} (hj : i * n ≤ j + 1) :
    Function.Bijective (gradedCohomologyMap W n p h j) := by
  have hj' : (i - 1) * n ≤ j := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · rw [Nat.sub_mul]
      omega
  constructor
  · rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rw [gradedCohomologyMap_mk, Submodule.Quotient.mk_eq_zero] at hx
    obtain ⟨⟨z, hz⟩, hzx⟩ := hx
    rw [filtrationPart_of_mul_le ((Nat.mul_le_mul_right n h).trans hj),
      ← filtrationPart_of_mul_le hj] at hz
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨⟨z, hz⟩, Subtype.ext (by
      simpa only [coe_gradedDifferential, coe_inclusion] using congrArg Subtype.val hzx)⟩
  · intro y
    obtain ⟨⟨y, hy⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    have hy' := hy
    rw [filtrationPart_of_mul_le
        ((Nat.mul_le_mul_right n (Nat.sub_le_sub_right h 1)).trans hj'),
      ← filtrationPart_of_mul_le hj'] at hy'
    exact ⟨Submodule.Quotient.mk ⟨y, hy'⟩, rfl⟩

section TorsionFree

variable [Module.IsTorsionFree ℤ W] [NeZero n] [NeZero p]

private theorem natCast_mul_injective {m : ℕ} (hm : m ≠ 0) :
    Function.Injective fun a : W ↦ (m : W) * a := by
  simpa only [nsmul_eq_mul] using (HasUniqueDiv.of_isTorsionFree ℤ W).nsmul_right_injective hm

variable (W n p) in
/-- The generator `p ^ (i - ⌊j / n⌋) z ^ j / ⌊j / n⌋!` identifies the degree `j` part of step `i`
of the filtration with `W`. -/
noncomputable def filtrationPartEquiv (i j : ℕ) : W ≃ₗ[W] filtrationPart W n p i j :=
  .ofBijective ((LinearMap.toSpanSingleton W _
    ((p : W) ^ (i - j / n) • divMonomial W n j)).codRestrict _ fun c ↦ by
      rw [filtrationPart_eq_span]
      exact mem_span_singleton.2 ⟨c, rfl⟩) <| by
    refine ⟨fun a b h ↦ ?_, fun ⟨x, hx⟩ ↦ ?_⟩
    · have h' := congrArg (fun y : filtrationPart W n p i j ↦ (basis W n).repr y j) h
      simp only [LinearMap.codRestrict_apply, LinearMap.toSpanSingleton_apply, smul_smul] at h'
      rw [LinearEquiv.map_smul, LinearEquiv.map_smul, basis_repr_divMonomial, Finsupp.smul_single,
        Finsupp.smul_single, Finsupp.single_eq_same, Finsupp.single_eq_same, smul_eq_mul,
        smul_eq_mul, mul_one, mul_one, ← Nat.cast_pow, mul_comm a, mul_comm b] at h'
      exact natCast_mul_injective (pow_ne_zero (i - j / n) (NeZero.ne p)) h'
    · rw [filtrationPart_eq_span] at hx
      exact (mem_span_singleton.1 hx).imp fun c hc ↦ Subtype.ext hc

@[simp]
theorem coe_filtrationPartEquiv (i j : ℕ) (c : W) :
    (filtrationPartEquiv W n p i j c : truncatedPDEnvelope W n) =
      c • (p : W) ^ (i - j / n) • divMonomial W n j := (rfl)

/-- In terms of the generators, the differential is multiplication by
`p ^ ε(i, j + 1) {j + 1, n}`. -/
theorem gradedDifferential_filtrationPartEquiv (i j : ℕ) (c : W) :
    gradedDifferential W n p i j (filtrationPartEquiv W n p i (j + 1) c) =
      filtrationPartEquiv W n p (i - 1) j
        ((p : W) ^ epsilon n i (j + 1) * weightDivisor n (j + 1) * c) := by
  ext1
  rw [coe_gradedDifferential, coe_filtrationPartEquiv, coe_filtrationPartEquiv, Derivation.map_smul,
    Derivation.map_smul, derivation_divMonomial_succ, ← epsilon_succ_add (NeZero.pos n) i j,
    pow_add, ← Nat.cast_smul_eq_nsmul W]
  simp only [smul_smul]
  congr 1
  ring

variable (W n p) in
private theorem map_filtrationPartEquiv_span (i j : ℕ) :
    Submodule.map (filtrationPartEquiv W n p (i - 1) j : W →ₗ[W] filtrationPart W n p (i - 1) j)
        (Ideal.span {(p : W) ^ epsilon n i (j + 1) * weightDivisor n (j + 1)}) =
      LinearMap.range (gradedDifferential W n p i j) := by
  ext x
  simp only [mem_map, Ideal.mem_span_singleton', LinearEquiv.coe_toLinearMap, LinearMap.mem_range]
  constructor
  · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
    exact ⟨filtrationPartEquiv W n p i (j + 1) c, by
      rw [gradedDifferential_filtrationPartEquiv, mul_comm]⟩
  · rintro ⟨y, rfl⟩
    obtain ⟨c, rfl⟩ := (filtrationPartEquiv W n p i (j + 1)).surjective y
    exact ⟨_, ⟨c, rfl⟩, by rw [gradedDifferential_filtrationPartEquiv, mul_comm]⟩

variable (W n p) in
/-- **The graded pieces of the filtered divided power de Rham complex.** The first cohomology in
degree `j + 1` of step `i` is `W / p ^ ε(i, j + 1) {j + 1, n}`, generated by the class of
`p ^ (i - 1 - ⌊j / n⌋) z ^ j / ⌊j / n⌋! dz`. -/
noncomputable def gradedCohomologyEquiv (i j : ℕ) : GradedCohomology W n p i j ≃ₗ[W]
    W ⧸ Ideal.span {(p : W) ^ epsilon n i (j + 1) * weightDivisor n (j + 1)} :=
  (Submodule.Quotient.equiv _ _ (filtrationPartEquiv W n p (i - 1) j)
    (map_filtrationPartEquiv_span W n p i j)).symm

@[simp]
theorem gradedCohomologyEquiv_symm_mk (i j : ℕ) (c : W) :
    (gradedCohomologyEquiv W n p i j).symm (Ideal.Quotient.mk _ c) =
      Submodule.Quotient.mk (filtrationPartEquiv W n p (i - 1) j c) := (rfl)

@[simp]
theorem gradedCohomologyEquiv_mk (i j : ℕ) (c : W) :
    gradedCohomologyEquiv W n p i j
        (Submodule.Quotient.mk (filtrationPartEquiv W n p (i - 1) j c)) =
      Ideal.Quotient.mk _ c := by
  rw [← gradedCohomologyEquiv_symm_mk, LinearEquiv.apply_symm_apply]

omit [NeZero n] in
/-- The order of the first cohomology in degree `j + 1` of step `i`, compared with that of the
unfiltered complex. The order of an infinite group is `0` here. -/
theorem natCard_gradedCohomology (i j : ℕ) : Nat.card (GradedCohomology W n p i j) =
    Nat.card (W ⧸ Ideal.span {(p : W)}) ^ epsilon n i (j + 1) *
      Nat.card (GradedCohomology W n p 0 j) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [epsilon_eq_zero_of_mul_lt (by simp), pow_zero, one_mul]
    exact Nat.card_eq_of_bijective _ (gradedCohomologyMap_bijective i.zero_le (by simp))
  have : NeZero n := ⟨hn.ne'⟩
  have hp : (p : W) ∈ nonZeroDivisors W := mem_nonZeroDivisors_iff_left.2 fun a h ↦
    natCast_mul_injective (NeZero.ne p) (h.trans (mul_zero _).symm)
  rw [Nat.card_congr (gradedCohomologyEquiv W n p i j).toEquiv,
    Nat.card_congr (gradedCohomologyEquiv W n p 0 j).toEquiv,
    epsilon_eq_zero_of_mul_lt (i := 0) (by omega), pow_zero, one_mul,
    Ideal.natCard_quotient_span_singleton_mul (pow_mem hp _),
    Ideal.natCard_quotient_span_singleton_pow hp]

omit [NeZero n] in
variable (W n p) in
/-- **The total order of the first cohomology in the degrees `1 ≤ j < i n`.** It is
`|W / p| ^ (i (n - 1))` times that of the unfiltered complex. -/
theorem prod_natCard_gradedCohomology (i : ℕ) :
    ∏ j ∈ Finset.range (i * n - 1), Nat.card (GradedCohomology W n p i j) =
      Nat.card (W ⧸ Ideal.span {(p : W)}) ^ (i * (n - 1)) *
        ∏ j ∈ Finset.range (i * n - 1), Nat.card (GradedCohomology W n p 0 j) := by
  simp_rw [natCard_gradedCohomology i]
  rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, ← sum_epsilon_eq_mul_sub_one,
    ← Finset.sum_image (f := epsilon n i) (g := (· + 1)) (by simp)]
  congr 3
  ext j
  simp only [Finset.mem_Ioc, Finset.mem_image, Finset.mem_range]
  exact ⟨by omega, fun h ↦ ⟨j - 1, by omega, by omega⟩⟩

end TorsionFree

end TauCeti.truncatedPDEnvelope
