/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Matrix.Basic
import TauCeti.Order.Filter.Cofinite.Basic
import TauCeti.Topology.ContinuousMap.Bounded.Normed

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
the entries are units the range is moreover dense. Over a normed division ring the diagonal operator
is invertible, and already surjective, exactly when the entries are bounded away from zero.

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
* `ZeroAtInftyContinuousMap.isUnit_diagonalCLM_iff`: over scalars with a pseudouniformiser, such
  as Tate scalars, a diagonal operator is invertible exactly when its family is a unit of the ring
  of bounded families.
* `ZeroAtInftyContinuousMap.diagonalCLM_surjective_iff`,
  `ZeroAtInftyContinuousMap.isUnit_diagonalCLM_iff_exists_pos_le_norm`: over a normed division ring
  a diagonal operator is surjective, equivalently invertible, exactly when its entries are bounded
  away from zero.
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

/-- The diagonal operator of a unit of the ring of bounded families is invertible, with inverse the
diagonal operator of the inverse family. -/
theorem isUnit_diagonalCLM {d : I →ᵇ R} (hd : IsUnit d) : IsUnit (diagonalCLM d) := by
  obtain ⟨u, rfl⟩ := hd
  exact ⟨⟨diagonalCLM u, diagonalCLM ↑u⁻¹, by simp [← diagonalCLM_mul],
    by simp [← diagonalCLM_mul]⟩, rfl⟩

/-- **Invertible diagonal operators**: over scalars with a pseudouniformiser, such as Tate scalars,
the diagonal operator of `d` is invertible exactly when `d` is a unit of the ring of bounded
families, that is, when every entry is a unit and the inverses are bounded. -/
theorem isUnit_diagonalCLM_iff {ϖ : R} (hϖ : TauCeti.Huber.IsPseudoUniformizer ϖ) {d : I →ᵇ R} :
    IsUnit (diagonalCLM d) ↔ IsUnit d := by
  classical
  refine ⟨?_, isUnit_diagonalCLM⟩
  rintro ⟨u, hu⟩
  -- the inverse family is the diagonal of the matrix of the inverse operator
  let v : C₀(I, R) →L[R] C₀(I, R) := ↑u⁻¹
  -- by continuity, `v` maps every `single i (ϖ ^ n)` into the unit ball for a suitable `n`
  obtain ⟨δ, hδ, hv⟩ := Metric.continuousAt_iff.1 (v.continuous.continuousAt (x := 0)) 1 one_pos
  obtain ⟨n, hn⟩ := (NormedAddGroup.tendsto_nhds_zero.1 hϖ.isTopologicallyNilpotent δ hδ).exists
  obtain ⟨w, hw⟩ := hϖ.isUnit.pow n
  have hbound (i : I) : ‖v.matrixCoeff i i‖ ≤ ‖(↑w⁻¹ : R)‖ := by
    have hsmall : ‖v (single i (w : R))‖ < 1 := by
      simpa using @hv (single i (w : R)) (by simpa [hw] using hn)
    have h : v (single i (w : R)) i = w * v.matrixCoeff i i := by
      rw [← smul_single_one i (w : R), map_smul]
      simp [ContinuousLinearMap.matrixCoeff_apply]
    calc ‖v.matrixCoeff i i‖ = ‖↑w⁻¹ * v (single i (w : R)) i‖ := by
          rw [h, Units.inv_mul_cancel_left]
      _ ≤ ‖(↑w⁻¹ : R)‖ * 1 :=
        norm_mul_le_of_le le_rfl ((norm_coe_le_norm _ i).trans hsmall.le)
      _ = ‖(↑w⁻¹ : R)‖ := mul_one _
  let e : I →ᵇ R := .ofNormedAddCommGroupDiscrete (fun i ↦ v.matrixCoeff i i) ‖(↑w⁻¹ : R)‖ hbound
  have h₁ (i : I) : d i * v.matrixCoeff i i = 1 := by
    have h : v (diagonalCLM d (single i 1)) = single i 1 := by
      rw [← hu]
      exact congr($(u.inv_mul) (single i 1))
    rw [diagonalCLM_single, one_mul, ← smul_single_one i (d i), map_smul] at h
    simpa [ContinuousLinearMap.matrixCoeff_apply] using congr($h i)
  have h₂ (i : I) : v.matrixCoeff i i * d i = 1 := by
    have h : diagonalCLM d (v (single i 1)) = single i 1 := by
      rw [← hu]
      exact congr($(u.mul_inv) (single i 1))
    simpa [ContinuousLinearMap.matrixCoeff_apply] using congr($h i)
  exact ⟨⟨d, e, by ext i; exact h₁ i, by ext i; exact h₂ i⟩, rfl⟩

/-- A family `d` tending to zero lies in the closure of the range of its own diagonal operator:
it is the limit of the images `diagonalCLM d.toBCF (∑ i ∈ s, single i 1)` over finite sets `s`. -/
theorem mem_closure_range_diagonalCLM_toBCF (d : C₀(I, R)) :
    d ∈ closure (Set.range (diagonalCLM d.toBCF)) := by
  classical
  exact mem_closure_of_tendsto (hasSum_single d) <| Eventually.of_forall fun s ↦
    ⟨∑ i ∈ s, single i 1, by simp [map_sum]⟩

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

end SeminormedCommRing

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

end NormedRing

section NormedDivisionRing

variable {K : Type*} [NormedDivisionRing K]

/-- **Surjective diagonal operators**: over a normed division ring, the diagonal operator of `d` is
surjective exactly when the entries of `d` are bounded away from zero. Completeness is not
needed. -/
theorem diagonalCLM_surjective_iff {d : I →ᵇ K} :
    Function.Surjective (diagonalCLM d) ↔ ∃ c > 0, ∀ i, c ≤ ‖d i‖ := by
  classical
  refine ⟨fun hs ↦ ?_, fun hd ↦ ?_⟩
  · by_contra! H
    have h0 (i : I) : d i ≠ 0 := fun hi ↦ by
      obtain ⟨x, hx⟩ := hs (single i 1)
      simpa [hi] using congr($hx i)
    -- there are entries `d (s n)` tending to zero, and `d` is null along the range of `s`
    have : (comap (fun i ↦ ‖d i‖) (𝓝 0)).NeBot := by
      refine comap_neBot_iff.2 fun t ht ↦ ?_
      obtain ⟨c, hc, hct⟩ := Metric.mem_nhds_iff.1 ht
      obtain ⟨i, hi⟩ := H c hc
      exact ⟨i, hct (by simpa using hi)⟩
    obtain ⟨s, hs'⟩ := exists_seq_tendsto (comap (fun i ↦ ‖d i‖) (𝓝 0))
    have hds : Tendsto (fun n ↦ ‖d (s n)‖) atTop (𝓝 0) :=
      (tendsto_comap (f := fun i ↦ ‖d i‖)).comp hs'
    have hnull : Tendsto (Function.extend s (d ∘ s) fun _ ↦ 0) cofinite (𝓝 0) := by
      refine Tendsto.extend_cofinite ?_ s (pure_le_nhds 0)
      rw [Nat.cofinite_eq_atTop]
      exact tendsto_zero_iff_norm_tendsto_zero.2 hds
    -- a preimage of this null family would be `1` on the range of `s`, which is infinite
    obtain ⟨x, hx⟩ := hs (mkOfDiscrete _ hnull)
    have hx1 (n : ℕ) : x (s n) = 1 := by
      have hfac : (d ∘ s).FactorsThrough s := fun _ _ h ↦ congrArg d h
      have h := congr($hx (s n))
      simpa [hfac.extend_apply, h0 (s n)] using h
    have hfin : (Set.range s).Finite := by
      have h := NormedAddGroup.tendsto_nhds_zero.1 x.tendsto_cofinite 1 one_pos
      refine (eventually_cofinite.1 h).subset ?_
      rintro _ ⟨n, rfl⟩
      simp [hx1]
    obtain ⟨i, -, hi⟩ := (hfin.image fun i ↦ ‖d i‖).isClosed.mem_of_tendsto hds <|
      .of_forall fun n ↦ Set.mem_image_of_mem _ ⟨n, rfl⟩
    exact h0 i (norm_eq_zero.1 hi)
  · have h := isUnit_diagonalCLM (BoundedContinuousFunction.isUnit_iff_exists_pos_le_norm.2 hd)
    exact (ContinuousLinearMap.isHomeomorph_of_isUnit h).surjective

/-- **Invertible diagonal operators**: over a normed division ring, the diagonal operator of `d` is
invertible exactly when the entries of `d` are bounded away from zero, equivalently when `d` is a
unit of the ring of bounded families (`BoundedContinuousFunction.isUnit_iff_exists_pos_le_norm`),
whose inverse is then the bounded family of inverses. -/
theorem isUnit_diagonalCLM_iff_exists_pos_le_norm {d : I →ᵇ K} :
    IsUnit (diagonalCLM d) ↔ ∃ c > 0, ∀ i, c ≤ ‖d i‖ := by
  refine ⟨fun h ↦ diagonalCLM_surjective_iff.1 ?_, fun h ↦
    isUnit_diagonalCLM (BoundedContinuousFunction.isUnit_iff_exists_pos_le_norm.2 h)⟩
  exact (ContinuousLinearMap.isHomeomorph_of_isUnit h).surjective

end NormedDivisionRing

end ZeroAtInftyContinuousMap
