/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.StdBasis
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import TauCeti.Algebra.Module.Filtration.Basis
public import TauCeti.RingTheory.Isocrystal.StandardBlock
public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.DegreeSum
import TauCeti.Algebra.GroupWithZero.Pi
import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.WeightBasis

/-!
# Weakly admissible filtrations on standard Frobenius blocks

Let `L` be a field with an automorphism `σ` fixing `π ≠ 0`, let `D(s, r)` be the standard block, on
which the Frobenius sends `e_i` to `e_(i+1)` for `i < r - 1` and `e_(r-1)` to `π ^ s • e_0`, and let
`K` be a field extension of `L`. For integers `d_0, …, d_(r-1)`, this file studies the filtration of
`K ⊗ D(s, r)` whose member at `j` is spanned by the vectors `1 ⊗ e_i` with `j ≤ d_i`. The jump of
`1 ⊗ e_i` is `d_i`.

For `s = ∑ i, d_i` the result is the filtered isocrystal `X(d_0, …, d_(r-1))` of Chen. The elements
`a` of `L` fixed by `σ ^ r`, which for the completed maximal unramified extension of `ℚ_p` form the
unramified extension `ℚ_{p^r}` of degree `r`, act on it by `e_i ↦ σ ^ i a • e_i`
(`TauCeti.FiniteIsocrystal.standardBlockDiagonal`). This action is diagonal, so it preserves the
filtration, and `X(d)` is an object of rank one with coefficients in `ℚ_{p^r}`.

Let `r > 0`, and let `L` have a `σ`-invariant discrete valuation for which `π` has additive
valuation `1`. The main result is that the filtration is weakly admissible exactly when
`s = ∑ i, d_i`. The individual jumps are arbitrary: only their sum over a period of the Frobenius
matters. The Newton number is `s` and the Hodge number is `∑ i, d_i`, so the condition is necessary.
For the converse, `Φ ^ m e_j` is a nonzero multiple of `e_(j+m)`, with indices modulo `r`. So the
filtration is given by the weights `d_(j+m)` in the basis `Φ ^ m e_j`, and their average over
`m < r` is the slope `s / r`. The criterion `LinearMap.isWeaklyAdmissible_of_forall_eq_span` then
applies.

## Main definitions

* `TauCeti.standardBlockFiltration K d`: the filtration of `K ⊗ D(s, r)` whose member at `j` is
  spanned by the `1 ⊗ e_i` with `j ≤ d i`.

## Main results

* `TauCeti.newtonNumber_standardBlockFrobenius`: the Newton number of `D(s, r)` is `s`.
* `TauCeti.isWeaklyAdmissible_standardBlockFiltration_iff`: weak admissibility means
  `∑ i, d i = s`.
* `TauCeti.single_zero_mem_newtonHodgeVectors_standardBlockFrobenius`: if `∑ i, d i = s`, then
  `e_0` satisfies the Newton and Hodge equations.

## References

* M. Chen, *Composantes connexes géométriques de la tour des espaces de modules de groupes
  p-divisibles*, Ann. Sci. Éc. Norm. Supér. 47 (2014), §3.3, Lemme 3.3.5.
-/

public section

open Finset Function Module
open scoped TensorProduct WithZero

namespace TauCeti

variable {L : Type*} [Field L] (K : Type*) [Field K] [Algebra L K] {σ : L ≃+* L} {π : L} {s : ℤ}
  {r : ℕ}

/-- The filtration of `K ⊗ D(s, r)` with the jumps `d` on the standard basis: its member at `j` is
spanned by the vectors `1 ⊗ e_i` with `j ≤ d i`. -/
noncomputable abbrev standardBlockFiltration (d : Fin r → ℤ) :
    ℤ → Submodule K (K ⊗[L] (Fin r → L)) :=
  ((Pi.basisFun L (Fin r)).baseChange K).jumpFiltration d

/-- The vector `1 ⊗ e_i` has the jump `d i` for the filtration of `K ⊗ D(s, r)` with jumps `d`. -/
@[simp]
theorem filtrationJump_standardBlockFiltration_one_tmul_single (d : Fin r → ℤ) (i : Fin r) :
    filtrationJump (standardBlockFiltration K d) ((1 : K) ⊗ₜ[L] Pi.single i 1) = d i := by
  simpa using ((Pi.basisFun L (Fin r)).baseChange K).filtrationJump_jumpFiltration (w := d) i

/-- The basis vector `e_i` has the jump `d i` for the trace on `D(s, r)` of the filtration with
jumps `d`. -/
theorem filtrationJump_tensorTraceFiltration_standardBlockFiltration_single (d : Fin r → ℤ)
    (i : Fin r) :
    filtrationJump (tensorTraceFiltration L (standardBlockFiltration K d)) (Pi.single i 1) =
      d i := by
  simp

/-- Let `σ` preserve the valuation `v` and let `π` be fixed by `σ` and have additive valuation `1`.
The Newton number of the standard block `D(s, r)`, for `r ≠ 0`, is `s`. -/
theorem newtonNumber_standardBlockFrobenius [NeZero r] {v : Valuation L ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) :
    (standardBlockFrobenius σ π s r).newtonNumber v = s := by
  have h := LinearMap.mul_newtonNumber_eq_sum (Φ := standardBlockFrobenius σ π s r)
    (e := Pi.basisFun L (Fin r)) (r := r) (d := fun _ ↦ π ^ s) hv
    (fun _ ↦ zpow_ne_zero s (v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero))) fun i ↦ by
      simpa [Nat.div_self (NeZero.pos r)] using
        standardBlockFrobenius_iterate_single_of_dvd (s := s) hσπ dvd_rfl i
  simp only [map_zpow₀, hvπ, WithZero.log_zpow, WithZero.log_exp, smul_eq_mul, mul_neg_one,
    neg_neg, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
  exact mul_left_cancel₀ (Nat.cast_ne_zero.2 (NeZero.ne r)) h

section Shift

open Fin.NatCast

/-- The power `Φ ^ m` of the Frobenius of `D(s, r)` carries `e_j` to a nonzero multiple of
`e_(j + m)`. -/
private theorem exists_iterate_single_eq [NeZero r] (hπ : π ≠ 0) (hσπ : σ π = π) (m : ℕ)
    (j : Fin r) :
    ∃ c : L, c ≠ 0 ∧
      (standardBlockFrobenius σ π s r)^[m] (Pi.single j 1) = c • Pi.single (j + (m : Fin r)) 1 := by
  refine ⟨π ^ (s * ((m + j : ℕ) / r : ℕ)), zpow_ne_zero _ hπ, ?_⟩
  rw [← standardBlockFrobenius_iterate_single_zero (σ := σ) (π := π) (s := s) j,
    ← iterate_add_apply, standardBlockFrobenius_iterate_single_zero_eq_single_natCast hσπ,
    Pi.smul_single_one, Nat.cast_add, Fin.cast_val_eq_self, add_comm]

/-- The filtration of `K ⊗ D(s, r)` with jumps `d` is given by the shifted weights `d (j + m)` in
the basis of the `Φ ^ m e_j`. -/
private theorem standardBlockFiltration_eq_span_iterate [NeZero r] (hπ : π ≠ 0) (hσπ : σ π = π)
    (d : Fin r → ℤ) (m : ℕ) (i : ℤ) :
    standardBlockFiltration K d i = Submodule.span K
      ((fun j ↦ 1 ⊗ₜ[L] (standardBlockFrobenius σ π s r)^[m] (Pi.basisFun L (Fin r) j)) ''
        {j | i ≤ d (j + (m : Fin r))}) := by
  rw [standardBlockFiltration, Basis.jumpFiltration_def]
  apply le_antisymm <;> rw [Submodule.span_le]
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨c, hc, h⟩ := exists_iterate_single_eq (s := s) hπ hσπ m (j - (m : Fin r))
    rw [sub_add_cancel] at h
    have hj' : (1 : K) ⊗ₜ[L] (Pi.single j 1 : Fin r → L) = algebraMap L K c⁻¹ •
        1 ⊗ₜ[L] (standardBlockFrobenius σ π s r)^[m] (Pi.single (j - (m : Fin r)) 1) := by
      rw [h, algebraMap_smul, ← TensorProduct.tmul_smul, inv_smul_smul₀ hc]
    rw [SetLike.mem_coe, Basis.baseChange_apply, Pi.basisFun_apply, hj']
    exact Submodule.smul_mem _ _ (Submodule.subset_span
      ⟨j - (m : Fin r), by simpa using hj, by simp⟩)
  · rintro _ ⟨j, hj, rfl⟩
    obtain ⟨c, -, h⟩ := exists_iterate_single_eq (s := s) hπ hσπ m j
    simp only [Pi.basisFun_apply, h]
    rw [TensorProduct.tmul_smul, ← algebraMap_smul K c, SetLike.mem_coe]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j + (m : Fin r), hj, by simp⟩)

/-- **Weak admissibility of the rank-one objects.** Let `σ` preserve the valuation `v` and let `π`
be a fixed element of additive valuation `1`. The filtration of `K ⊗ D(s, r)` with the jumps `d`,
for `r ≠ 0`, is weakly admissible if and only if the sum of the `d i` is `s`. -/
theorem isWeaklyAdmissible_standardBlockFiltration_iff [NeZero r] {v : Valuation L ℤᵐ⁰}
    (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1)) (hσπ : σ π = π) (d : Fin r → ℤ) :
    (standardBlockFrobenius σ π s r).IsWeaklyAdmissible v (standardBlockFiltration K d) ↔
      ∑ i, d i = s := by
  have hπ : π ≠ 0 := v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← newtonNumber_standardBlockFrobenius (s := s) (r := r) hv hvπ hσπ, ← h.hodgeNumber_eq,
      Basis.hodgeNumber_jumpFiltration]
  · refine LinearMap.isWeaklyAdmissible_of_forall_eq_span (e := Pi.basisFun L (Fin r))
      (d := fun _ ↦ π ^ s) (w := fun m j ↦ d (j + (m : Fin r))) hv (NeZero.pos r)
      (fun _ ↦ zpow_ne_zero s hπ) (fun i ↦ ?_) (NeZero.pos r) (fun j ↦ ?_)
      fun m _ ↦ standardBlockFiltration_eq_span_iterate K hπ hσπ d m
    · simpa [Nat.div_self (NeZero.pos r)] using
        standardBlockFrobenius_iterate_single_of_dvd (s := s) hσπ dvd_rfl i
    · -- The sum of the shifted weights over a period is the sum of the jumps.
      have hsum : ∑ m ∈ Finset.range r, d (j + (m : Fin r)) = s := by
        rw [← Fin.sum_univ_eq_sum_range fun m ↦ d (j + (m : Fin r))]
        simpa [h] using Equiv.sum_comp (Equiv.addLeft j) d
      simp [hvπ, ← hsum]

end Shift

/-- The basis vector `e_0` of `D(s, r)`, with the filtration of jumps `d` summing to `s`, satisfies
the Newton and Hodge equations for the period `r` and the integer `s`. -/
theorem single_zero_mem_newtonHodgeVectors_standardBlockFrobenius [NeZero r]
    {d : Fin r → ℤ} (hd : ∑ i, d i = s) :
    Pi.single 0 1 ∈ (standardBlockFrobenius σ π s r).newtonHodgeVectors
      (tensorTraceFiltration L (standardBlockFiltration K d)) π r s := by
  refine LinearMap.mem_newtonHodgeVectors.2 ⟨by simp, ?_, ?_⟩
  · rw [standardBlockFrobenius_iterate_rank_single_zero, Pi.smul_single_one]
  · rw [birkhoffSum, ← Fin.sum_univ_eq_sum_range, ← hd]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [standardBlockFrobenius_iterate_single_zero,
      filtrationJump_tensorTraceFiltration_standardBlockFiltration_single]

/-! ### Examples -/

/-- For `r = 2` and the jumps `1, -1`, the filtration of `D(0, 2)` is weakly admissible although its
two jumps differ, and the filtration of `D(1, 2)` with the same jumps is not. -/
example {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (hσπ : σ π = π) :
    (standardBlockFrobenius σ π 0 2).IsWeaklyAdmissible v (standardBlockFiltration K ![1, -1]) ∧
      ¬(standardBlockFrobenius σ π 1 2).IsWeaklyAdmissible v
        (standardBlockFiltration K ![1, -1]) := by
  simp [isWeaklyAdmissible_standardBlockFiltration_iff K hv hvπ hσπ]

/-- Weak admissibility of the target is needed in
`LinearMap.IsWeaklyAdmissible.apply_mem_newtonHodgeVectors`. On `L²`, with the coordinatewise
Frobenius `σ` and the filtration of jumps `0, 1` on the standard basis, the vector `e_0 + e_1`
satisfies the equations for the period `1` and the integer `0`. The projection to the second
coordinate is a morphism of filtered isocrystals to `D(0, 1)` with the filtration of jump `1`, which
is not weakly admissible. The image of `e_0 + e_1` is nonzero but has the jump `1`, so it does not
satisfy the equations. -/
example {v : Valuation L ℤᵐ⁰} (hv : ∀ x, v (σ x) = v x) (hvπ : v π = WithZero.exp (-1))
    (hσπ : σ π = π) :
    let Φ : (Fin 2 → L) →ₛₗ[(σ : L →+* L)] (Fin 2 → L) :=
      { toFun x i := σ (x i), map_add' _ _ := by ext; simp, map_smul' _ _ := by ext; simp }
    let Fil := ((Pi.basisFun L (Fin 2)).baseChange K).jumpFiltration ![0, 1]
    let Fil' := standardBlockFiltration K (L := L) ![1]
    let f : (Fin 2 → L) →ₗ[L] (Fin 1 → L) := LinearMap.funLeft L L fun _ ↦ 1
    Semiconj f Φ (standardBlockFrobenius σ π 0 1) ∧
      (∀ i, Fil i ≤ (Fil' i).comap (f.baseChange K)) ∧
      ¬(standardBlockFrobenius σ π 0 1).IsWeaklyAdmissible v Fil' ∧
      1 ∈ Φ.newtonHodgeVectors (tensorTraceFiltration L Fil) π 1 0 ∧ f 1 ≠ 0 ∧
      f 1 ∉ (standardBlockFrobenius σ π 0 1).newtonHodgeVectors
        (tensorTraceFiltration L Fil') π 1 0 := by
  intro Φ Fil Fil' f
  have hf1 : f 1 = Pi.single 0 1 := by
    ext i
    simp [f, LinearMap.funLeft_apply, Subsingleton.elim i 0]
  have hjump : HasFiltrationJump (tensorTraceFiltration L Fil) (1 : Fin 2 → L) 0 := by
    constructor <;> simp [Fil, Fin.forall_fin_two]
  refine ⟨fun x ↦ ?_, (Basis.jumpFiltration_le_comap_iff
    (Basis.jumpFiltration_antitone _ _) _).2 fun j ↦ ?_, ?_, ?_, by simp [hf1], fun h ↦ ?_⟩
  · ext i
    simp [f, Φ, LinearMap.funLeft_apply, Subsingleton.elim i 0]
  · fin_cases j <;> simp [f, LinearMap.funLeft_apply]
  · simp [Fil', isWeaklyAdmissible_standardBlockFiltration_iff K hv hvπ hσπ]
  · refine LinearMap.mem_newtonHodgeVectors.2 ⟨one_ne_zero, ?_, ?_⟩
    · ext i
      simp [Φ]
    · rw [birkhoffSum_one_apply,
        hjump.filtrationJump_eq
          (tensorTraceFiltration_antitone (Basis.jumpFiltration_antitone _ _))]
  · have hsum := (LinearMap.mem_newtonHodgeVectors.1 h).2.2
    rw [birkhoffSum_one_apply, hf1,
      filtrationJump_tensorTraceFiltration_standardBlockFiltration_single] at hsum
    exact one_ne_zero hsum

end TauCeti
