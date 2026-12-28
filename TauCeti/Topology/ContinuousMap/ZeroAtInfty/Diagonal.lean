/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
public import Mathlib.Algebra.Algebra.Spectrum.Basic
import TauCeti.Topology.ContinuousMap.Bounded.Units

/-!
# Diagonal operators on the model space `C₀(I, R)`

Let `R` be a seminormed ring and `I` a discrete index type. A bounded family `d : I →ᵇ R`
acts on `C₀(I, R)` coordinatewise, `x ↦ (x i * d i)ᵢ`: the product of a family tending to zero
with a bounded family tends to zero. This is the **diagonal operator**
`ZeroAtInftyContinuousMap.diagonalCLM d`, a continuous linear map of norm at most `‖d‖`, with
equality over Tate scalars. The scalar `d i` multiplies on the right, so that the map is linear
over a noncommutative `R`; its matrix is `Matrix.diagonal d`
(`ZeroAtInftyContinuousMap.matrixCoeff_diagonalCLM`).

Diagonal operators are the basic test cases for compactness of operators between model spaces:
the identity is the diagonal operator of the constant family `1`, while in orthonormal bases of
rescaled monomials the inclusion of power series restricted at a larger radius into those
restricted at a smaller one is a diagonal operator with geometrically decaying entries. Their row
compactness is treated in `TauCeti.Analysis.Normed.Operator.RowCompact.Diagonal`.

They are also the basic examples of non-strict injections. On an infinite index type, the
diagonal operator of a family `d` tending to zero whose entries are right regular, such as
`n ↦ c ^ n` on `ℕ` for a scalar `0 < ‖c‖ < 1`, is injective, but its range is not closed. When
the entries are units the range is moreover dense.

Over Tate scalars a diagonal operator is invertible exactly when its family is a unit of the ring
of bounded families, that is, when the entries are units with uniformly bounded inverses. For a
family `d` tending to zero this decides which operators `1 - a • diagonalCLM d` are invertible:
those for which every `1 - a * d i` is a unit. On an infinite index type the operator itself is
never invertible, so `0` lies in its spectrum. Over a nontrivially normed field the spectrum of
`diagonalCLM d` is the closure of the set of entries, which for a null family on an infinite index
type is the set of entries together with `0`. These are the test cases for the description of the
nonzero spectrum of a compact operator by the zeros of its Fredholm series.

## Main definitions

* `ZeroAtInftyContinuousMap.diagonalCLM`: the diagonal operator of a bounded family.

## Main results

* `ZeroAtInftyContinuousMap.diagonalCLM_apply`: `diagonalCLM d x i = x i * d i`.
* `ZeroAtInftyContinuousMap.norm_diagonalCLM_apply_le`: `‖diagonalCLM d x‖ ≤ ‖d‖ * ‖x‖`.
* `ZeroAtInftyContinuousMap.ringOpNorm_diagonalCLM_le`,
  `ZeroAtInftyContinuousMap.ringOpNorm_diagonalCLM`: the operator norm is at most `‖d‖`, and
  equals it over Tate scalars.
* `ZeroAtInftyContinuousMap.matrixCoeff_diagonalCLM`: the matrix is `Matrix.diagonal d`.
* `ZeroAtInftyContinuousMap.diagonalCLM_one`, `ZeroAtInftyContinuousMap.diagonalCLM_mul`:
  the constant family `1` gives the identity, and products of families give composites.
* `ZeroAtInftyContinuousMap.aeval_diagonalCLM_apply`: over a commutative ring, a polynomial `P`
  in the diagonal operator of `d` multiplies the `i`-th coordinate by `P (d i)`.
* `ZeroAtInftyContinuousMap.not_isFiniteRank_diagonalCLM`: over a ring with the strong rank
  condition, unit entries at infinitely many indices rule out finite rank.
* `ZeroAtInftyContinuousMap.diagonalCLM_injective_iff`: a diagonal operator is injective exactly
  when its entries are right regular.
* `ZeroAtInftyContinuousMap.denseRange_diagonalCLM`: unit entries give dense range.
* `ZeroAtInftyContinuousMap.not_surjective_diagonalCLM_toBCF`: over a ring without zero divisors,
  on an infinite index type, the diagonal operator of a null family is not surjective.
* `ZeroAtInftyContinuousMap.isUnit_diagonalCLM_iff`: over Tate scalars, `diagonalCLM d` is
  invertible exactly when `d` is a unit of `I →ᵇ R`.
* `ZeroAtInftyContinuousMap.isUnit_one_sub_smul_diagonalCLM_iff`: for `d` tending to zero,
  `1 - a • diagonalCLM d` is invertible exactly when every `1 - a * d i` is a unit.
* `ZeroAtInftyContinuousMap.zero_mem_spectrum_diagonalCLM`: on an infinite index type, `0` lies in
  the spectrum of the diagonal operator of a family tending to zero.
* `ZeroAtInftyContinuousMap.spectrum_diagonalCLM`,
  `ZeroAtInftyContinuousMap.spectrum_diagonalCLM_of_tendsto`: over a field the spectrum is the
  closure of the set of entries, and `insert 0 (Set.range d)` for a null family on an infinite
  index type.
* `ZeroAtInftyContinuousMap.not_isClosed_range_diagonalCLM_toBCF`: on an infinite index type, the
  diagonal operator of a null family of right regular entries has non-closed range: the family
  lies in the closure of the range (`ZeroAtInftyContinuousMap.mem_closure_range_diagonalCLM_toBCF`)
  but not in the range (`ZeroAtInftyContinuousMap.notMem_range_diagonalCLM_toBCF`).

## References

* J.-P. Serre, *Endomorphismes complètement continus des espaces de Banach p-adiques*,
  Publ. Math. IHÉS 12 (1962), 69–85, §§2–3.
-/

public section

open Filter Topology
open scoped ZeroAtInfty BoundedContinuousFunction TauCeti.RingOpNorm

namespace ZeroAtInftyContinuousMap

variable {I R : Type*} [TopologicalSpace I] [DiscreteTopology I]

section SeminormedRing

variable [SeminormedRing R]

private theorem tendsto_mul_cofinite (d : I →ᵇ R) (x : C₀(I, R)) :
    Tendsto (fun i ↦ x i * d i) cofinite (𝓝 0) :=
  x.tendsto_cofinite.zero_mul_isBoundedUnder_le
    ⟨‖d‖, eventually_map.2 <| Eventually.of_forall d.norm_coe_le_norm⟩

private theorem norm_mkOfDiscrete_mul_le (d : I →ᵇ R) (x : C₀(I, R)) :
    ‖mkOfDiscrete (fun i ↦ x i * d i) (tendsto_mul_cofinite d x)‖ ≤ ‖d‖ * ‖x‖ :=
  (norm_le (by positivity)).2 fun i ↦ by
    rw [coe_mkOfDiscrete]
    exact (norm_mul_le _ _).trans <| (mul_le_mul (norm_coe_le_norm x i) (d.norm_coe_le_norm i)
      (norm_nonneg _) (norm_nonneg _)).trans_eq (mul_comm _ _)

/-- The **diagonal operator** of a bounded family `d : I →ᵇ R`: the continuous linear map of
`C₀(I, R)` multiplying the `i`-th coordinate on the right by `d i`. Its matrix is
`Matrix.diagonal d` (`ZeroAtInftyContinuousMap.matrixCoeff_diagonalCLM`). -/
noncomputable def diagonalCLM (d : I →ᵇ R) : C₀(I, R) →L[R] C₀(I, R) :=
  LinearMap.mkContinuous
    { toFun x := mkOfDiscrete (fun i ↦ x i * d i) (tendsto_mul_cofinite d x)
      map_add' x y := by ext i; simp [add_mul]
      map_smul' c x := by ext i; simp [mul_assoc] }
    ‖d‖ (norm_mkOfDiscrete_mul_le d)

@[simp]
theorem diagonalCLM_apply (d : I →ᵇ R) (x : C₀(I, R)) (i : I) : diagonalCLM d x i = x i * d i :=
  congrFun (coe_mkOfDiscrete (fun i ↦ x i * d i) (tendsto_mul_cofinite d x)) i

/-- The diagonal operator of `d` multiplies norms by at most `‖d‖`. -/
theorem norm_diagonalCLM_apply_le (d : I →ᵇ R) (x : C₀(I, R)) :
    ‖diagonalCLM d x‖ ≤ ‖d‖ * ‖x‖ :=
  norm_mkOfDiscrete_mul_le d x

/-- The diagonal operator of `d` has operator norm at most `‖d‖`. -/
theorem ringOpNorm_diagonalCLM_le (d : I →ᵇ R) : ‖diagonalCLM d‖ ≤ ‖d‖ :=
  ContinuousLinearMap.ringOpNorm_le_bound _ (norm_nonneg _) (norm_diagonalCLM_apply_le d)

@[simp]
theorem diagonalCLM_single [DecidableEq I] (d : I →ᵇ R) (i : I) (b : R) :
    diagonalCLM d (single i b) = single i (b * d i) := by
  ext j
  by_cases h : j = i
  · subst h; simp
  · simp [h]

@[simp]
theorem matrixCoeff_diagonalCLM [DecidableEq I] (d : I →ᵇ R) :
    (diagonalCLM d).matrixCoeff = Matrix.diagonal d := by
  ext i j
  by_cases h : i = j
  · subst h; simp [ContinuousLinearMap.matrixCoeff_apply]
  · simp [ContinuousLinearMap.matrixCoeff_apply, h, single_apply]

/-- Over Tate scalars, the diagonal operator of `d` has operator norm exactly `‖d‖`. -/
@[simp]
theorem ringOpNorm_diagonalCLM [TauCeti.NormedRing.IsTate R] (d : I →ᵇ R) :
    ‖diagonalCLM d‖ = ‖d‖ := by
  classical
  refine (ringOpNorm_diagonalCLM_le d).antisymm <|
    (BoundedContinuousFunction.norm_le (ContinuousLinearMap.ringOpNorm_nonneg _)).2 fun i ↦ ?_
  simpa using (diagonalCLM d).norm_matrixCoeff_le i i

@[simp]
theorem diagonalCLM_zero : diagonalCLM (0 : I →ᵇ R) = 0 := by
  ext; simp

@[simp]
theorem diagonalCLM_one : diagonalCLM (1 : I →ᵇ R) = 1 := by
  ext; simp

@[simp]
theorem diagonalCLM_add (d e : I →ᵇ R) : diagonalCLM (d + e) = diagonalCLM d + diagonalCLM e := by
  ext; simp [mul_add]

@[simp]
theorem diagonalCLM_neg (d : I →ᵇ R) : diagonalCLM (-d) = -diagonalCLM d := by
  ext; simp

@[simp]
theorem diagonalCLM_sub (d e : I →ᵇ R) : diagonalCLM (d - e) = diagonalCLM d - diagonalCLM e := by
  ext; simp [mul_sub]

/-- The diagonal operator of a product is the composite of the diagonal operators, in the order
dictated by multiplication on the right. -/
@[simp]
theorem diagonalCLM_mul (d e : I →ᵇ R) : diagonalCLM (d * e) = diagonalCLM e * diagonalCLM d := by
  ext; simp [mul_assoc]

/-- Powers of a diagonal operator are the diagonal operators of the powers of the family. -/
@[simp]
theorem diagonalCLM_pow (d : I →ᵇ R) (n : ℕ) : diagonalCLM (d ^ n) = diagonalCLM d ^ n := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, diagonalCLM_mul, ih, pow_succ']

/-- **Diagonal operators of infinite rank**: over a ring with the strong rank condition, a
diagonal operator whose entries are units at infinitely many indices does not have finite rank. -/
theorem not_isFiniteRank_diagonalCLM [StrongRankCondition R] {d : I →ᵇ R}
    (hd : {i | IsUnit (d i)}.Infinite) :
    ¬((diagonalCLM d : C₀(I, R) →L[R] C₀(I, R)) : C₀(I, R) →ₗ[R] C₀(I, R)).IsFiniteRank := by
  classical
  intro h
  obtain ⟨Q, hQ, hrange⟩ := LinearMap.isFiniteRank_iff.1 h
  refine hd ((finite_setOf_single_one_mem hQ).subset fun i hi ↦ hrange ⟨single i ↑hi.unit⁻¹, ?_⟩)
  simp

/-- **Injective diagonal operators**: the diagonal operator of `d` is injective exactly when every
entry `d i` is right regular, that is, cancellable on the right. -/
theorem diagonalCLM_injective_iff {d : I →ᵇ R} :
    Function.Injective (diagonalCLM d) ↔ ∀ i, IsRightRegular (d i) := by
  classical
  refine ⟨fun h i a b hab ↦ single_injective i (h ?_), fun hd x y hxy ↦ ?_⟩
  · simpa using congrArg (single i) hab
  · ext i
    exact hd i (by simpa using congr($hxy i))

/-- A diagonal operator whose entries are right regular is injective. -/
theorem diagonalCLM_injective {d : I →ᵇ R} (hd : ∀ i, IsRightRegular (d i)) :
    Function.Injective (diagonalCLM d) :=
  diagonalCLM_injective_iff.2 hd

/-- **Dense range**: a diagonal operator whose entries are units has dense range, since its range
contains every unit vector `single i 1`. -/
theorem denseRange_diagonalCLM {d : I →ᵇ R} (hd : ∀ i, IsUnit (d i)) :
    DenseRange (diagonalCLM d) := by
  classical
  have h : Submodule.span R (Set.range fun i ↦ single i (1 : R)) ≤ LinearMap.range
      (diagonalCLM d : C₀(I, R) →ₗ[R] C₀(I, R)) :=
    Submodule.span_le.2 <| Set.range_subset_iff.2 fun i ↦
      LinearMap.mem_range.2 ⟨single i ((hd i).unit⁻¹ : Rˣ), by simp⟩
  exact dense_span_single_one.mono fun x hx ↦ LinearMap.mem_range.1 (h hx)

/-- A family `d` tending to zero lies in the closure of the range of its own diagonal operator:
it is the limit of the images `diagonalCLM d.toBCF (∑ i ∈ s, single i 1)` over finite sets `s`. -/
theorem mem_closure_range_diagonalCLM_toBCF (d : C₀(I, R)) :
    d ∈ closure (Set.range (diagonalCLM d.toBCF)) := by
  classical
  exact mem_closure_of_tendsto (hasSum_single d) <| Eventually.of_forall fun s ↦
    ⟨∑ i ∈ s, single i 1, by simp [map_sum]⟩

/-- **Invertible diagonal operators.** Over Tate scalars, the diagonal operator of a bounded
family `d` is invertible exactly when `d` is a unit of the ring of bounded families: every entry
is a unit and the inverses of the entries are uniformly bounded
(`BoundedContinuousFunction.isUnit_iff_forall_isUnit_and_bddAbove`). -/
@[simp]
theorem isUnit_diagonalCLM_iff [TauCeti.NormedRing.IsTate R] {d : I →ᵇ R} :
    IsUnit (diagonalCLM d) ↔ IsUnit d := by
  classical
  refine ⟨fun ⟨w, hw⟩ ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · -- The inverse family is the diagonal of the inverse operator, which is bounded.
    set v : C₀(I, R) →L[R] C₀(I, R) := ↑w⁻¹
    obtain ⟨C, -, hC⟩ := ContinuousLinearMap.ringOpNorm_bound v
    have hbound (i : I) : ‖v (single i 1) i‖ ≤ C := by
      simpa using (norm_coe_le_norm (v (single i 1)) i).trans (hC (single i 1))
    let e : I →ᵇ R := BoundedContinuousFunction.mkOfDiscrete (fun i ↦ v (single i 1) i) (C + C)
      fun i j ↦ (dist_le_norm_add_norm _ _).trans (add_le_add (hbound i) (hbound j))
    have hl (i : I) : diagonalCLM d (v (single i 1)) = single i 1 := by
      have h := congr($(w.mul_inv) (single i (1 : R)))
      rwa [mul_apply_eq_comp, one_apply_eq_self, hw] at h
    have hr (i : I) : d i • v (single i 1) = single i 1 := by
      have h := congr($(w.inv_mul) (single i (1 : R)))
      rwa [mul_apply_eq_comp, one_apply_eq_self, hw, diagonalCLM_single,
        one_mul, ← smul_single_one, map_smul] at h
    refine isUnit_iff_exists.2 ⟨e, BoundedContinuousFunction.ext fun i ↦ ?_,
      BoundedContinuousFunction.ext fun i ↦ ?_⟩
    · simpa [e] using congr($(hr i) i)
    · simpa [e] using congr($(hl i) i)
  · subst hu
    exact ⟨⟨diagonalCLM u, diagonalCLM ↑u⁻¹, by rw [← diagonalCLM_mul, u.inv_mul, diagonalCLM_one],
      by rw [← diagonalCLM_mul, u.mul_inv, diagonalCLM_one]⟩, rfl⟩

end SeminormedRing

section SeminormedCommRing

variable [SeminormedCommRing R]

/-- A polynomial `P` in a diagonal operator acts coordinatewise: it multiplies the `i`-th
coordinate by `P (d i)`. -/
@[simp]
theorem aeval_diagonalCLM_apply (d : I →ᵇ R) (P : Polynomial R) (x : C₀(I, R)) (i : I) :
    Polynomial.aeval (diagonalCLM d) P x i = x i * P.eval (d i) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, mul_add]
  | monomial n a => simp [← diagonalCLM_pow, mul_left_comm]

/-- Over a commutative ring, the diagonal operator of a rescaled family is the rescaled diagonal
operator. -/
@[simp]
theorem diagonalCLM_smul (c : R) (d : I →ᵇ R) : diagonalCLM (c • d) = c • diagonalCLM d := by
  ext; simp [mul_left_comm]

section Tate

variable [TauCeti.NormedRing.IsTate R]

/-- **Invertibility of `1 - a • diag (d i)`.** Over commutative Tate scalars, for a family `d`
tending to zero, `1 - a • diagonalCLM d` is invertible exactly when every `1 - a * d i` is a
unit. The inverses of the entries are automatically bounded, since the entries tend to `1`. -/
theorem isUnit_one_sub_smul_diagonalCLM_iff {d : I →ᵇ R} (hd : Tendsto d cofinite (𝓝 0))
    (a : R) : IsUnit (1 - a • diagonalCLM d) ↔ ∀ i, IsUnit (1 - a * d i) := by
  rw [← diagonalCLM_smul, ← diagonalCLM_one, ← diagonalCLM_sub, isUnit_diagonalCLM_iff,
    BoundedContinuousFunction.isUnit_iff_forall_isUnit_of_tendsto isUnit_one]
  · simp
  · have h := (tendsto_const_nhds (x := (1 : R))).sub (hd.const_smul a)
    rw [smul_zero, sub_zero] at h
    exact h.congr fun i ↦ by simp

/-- **Zero lies in the spectrum of a null diagonal operator.** Over commutative Tate scalars, on
an infinite index type, the diagonal operator of a family tending to zero is not invertible. -/
theorem zero_mem_spectrum_diagonalCLM [Infinite I] {d : I →ᵇ R}
    (hd : Tendsto d cofinite (𝓝 0)) : 0 ∈ spectrum R (diagonalCLM d) := by
  rw [spectrum.zero_mem_iff, isUnit_diagonalCLM_iff]
  exact BoundedContinuousFunction.not_isUnit_of_tendsto_zero hd

end Tate

end SeminormedCommRing

section Field

variable {K : Type*} [NontriviallyNormedField K]

/-- **The spectrum of a diagonal operator.** Over a nontrivially normed field, the spectrum of the
diagonal operator of a bounded family `d` on `C₀(I, K)` is the closure of the set of its
entries. -/
@[simp]
theorem spectrum_diagonalCLM (d : I →ᵇ K) :
    spectrum K (diagonalCLM d) = closure (Set.range d) := by
  ext μ
  rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one, ← diagonalCLM_one, ← diagonalCLM_smul,
    ← diagonalCLM_sub, isUnit_diagonalCLM_iff,
    BoundedContinuousFunction.isUnit_iff_forall_isUnit_and_bddAbove, Metric.mem_closure_range_iff]
  simp only [FunLike.coe_sub, FunLike.coe_smul, FunLike.coe_one, Pi.sub_apply, Pi.smul_apply,
    Pi.one_apply, smul_eq_mul, mul_one, isUnit_iff_ne_zero, sub_ne_zero, Ring.inverse_eq_inv',
    norm_inv, dist_eq_norm]
  constructor
  · -- If `μ` stays away from the entries, the inverses `(μ - d i)⁻¹` are bounded.
    intro h
    by_contra! hε
    obtain ⟨ε, hε0, hεd⟩ := hε
    exact h ⟨fun i hi ↦ by simpa [hi] using (hεd i).trans_lt' hε0, ε⁻¹, by
      rintro _ ⟨i, rfl⟩
      exact inv_anti₀ hε0 (hεd i)⟩
  · -- If entries come arbitrarily close to `μ`, the inverses are unbounded.
    rintro h ⟨hne, C, hC⟩
    obtain ⟨i, hi⟩ := h (|C| + 1)⁻¹ (by positivity)
    have hpos : 0 < ‖μ - d i‖ := norm_pos_iff.2 (sub_ne_zero.2 (hne i))
    have : |C| + 1 < ‖μ - d i‖⁻¹ := by
      rwa [lt_inv_comm₀ (by positivity) hpos]
    exact (hC ⟨i, rfl⟩).not_gt ((le_abs_self C).trans_lt (by linarith))

/-- **The spectrum of a null diagonal operator.** On an infinite index type, the spectrum of the
diagonal operator of a family `d` tending to zero is the set of its entries together with `0`. -/
theorem spectrum_diagonalCLM_of_tendsto [Infinite I] {d : I →ᵇ K}
    (hd : Tendsto d cofinite (𝓝 0)) :
    spectrum K (diagonalCLM d) = insert 0 (Set.range d) := by
  rw [spectrum_diagonalCLM]
  refine (closure_minimal (Set.subset_insert _ _)
    hd.isCompact_insert_range_of_cofinite.isClosed).antisymm (Set.insert_subset ?_ subset_closure)
  exact mem_closure_of_tendsto hd (.of_forall Set.mem_range_self)

end Field

section NormedRing

variable [NormedRing R] [Nontrivial R] [Infinite I]

/-- On an infinite index type, a family `d` tending to zero whose entries are right regular is
not in the range of its own diagonal operator: its only preimage candidate is the constant
family `1`, which does not tend to zero. -/
theorem notMem_range_diagonalCLM_toBCF {d : C₀(I, R)} (hd : ∀ i, IsRightRegular (d i)) :
    d ∉ Set.range (diagonalCLM d.toBCF) := by
  rintro ⟨x, hx⟩
  have hx₁ : ⇑x = fun _ ↦ (1 : R) := funext fun i ↦ hd i (by simpa using congr($hx i))
  have h := x.tendsto_cofinite
  rw [hx₁] at h
  exact one_ne_zero (tendsto_const_nhds_iff.1 h)

/-- **Diagonal operators with non-closed range**: on an infinite index type, the diagonal
operator of a family `d` tending to zero whose entries are right regular is injective
(`diagonalCLM_injective`), but its range is not closed: `d` lies in the closure of the range
(`mem_closure_range_diagonalCLM_toBCF`) but not in the range. Over a nontrivially normed field,
any `c` with `0 < ‖c‖ < 1` gives such a family `n ↦ c ^ n` on `ℕ`. -/
theorem not_isClosed_range_diagonalCLM_toBCF {d : C₀(I, R)} (hd : ∀ i, IsRightRegular (d i)) :
    ¬IsClosed (Set.range (diagonalCLM d.toBCF)) := fun h ↦
  notMem_range_diagonalCLM_toBCF hd (h.closure_subset (mem_closure_range_diagonalCLM_toBCF d))

/-- **Null diagonal operators are not surjective.** Over a ring without zero divisors, on an
infinite index type, the diagonal operator of a family tending to zero is not surjective: a zero
entry `d i` misses `single i 1`, and otherwise `d` itself is not in the range. -/
theorem not_surjective_diagonalCLM_toBCF [NoZeroDivisors R] (d : C₀(I, R)) :
    ¬Function.Surjective (diagonalCLM d.toBCF) := by
  classical
  intro h
  by_cases hd : ∀ i, d i ≠ 0
  · exact notMem_range_diagonalCLM_toBCF (fun i ↦ (IsRegular.of_ne_zero' (hd i)).right) (h d)
  · obtain ⟨i, hi⟩ : ∃ i, d i = 0 := by simpa using hd
    obtain ⟨x, hx⟩ := h (single i 1)
    simpa [hi] using congr($hx i)

end NormedRing

end ZeroAtInftyContinuousMap
