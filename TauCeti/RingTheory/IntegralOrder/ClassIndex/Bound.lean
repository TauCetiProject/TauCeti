/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.ClassIndex.Minkowski
import TauCeti.RingTheory.IntegralOrder.Discriminant
import TauCeti.RingTheory.IntegralOrder.LeftOrder
import TauCeti.RingTheory.IntegralOrder.NormBody.LowerBound

/-!
# The Masser–Wüstholz bound for the class index of an order

Let `O` be a full order in a division `ℚ`-algebra `D`, which is then finite-dimensional, let `b`
be a `ℤ`-basis of `O`, and write `disc O` for the regular discriminant `Algebra.regularDiscr ℤ b`,
the Gram determinant of the trace of left multiplication. The class index
`O.classIndex e` is the supremum, over the full `O`-stable lattices `M ⊆ D ^ e`, of the least
additive index of an injective image of `O ^ e` in `M`.

This file proves the class-index bound of Masser and Wüstholz,
`i_e(O) ≤ |disc O| ^ (e / 2)`:

* `TauCeti.IntegralOrder.IsOrder.classIndex_one_le_floor_sqrt`: the class index in rank one is at
  most `⌊√|disc O|⌋`;
* `TauCeti.IntegralOrder.IsOrder.classIndex_le_floor_sqrt_pow`: the class index in rank `e` is at
  most `⌊√|disc O|⌋ ^ e`;
* `TauCeti.IntegralOrder.IsOrder.exists_injective_index_le_rpow`: every full `O`-stable lattice in
  `D ^ e` contains an injective image of `O ^ e` of positive finite additive index at most
  `|disc O| ^ (e / 2)`;
* `TauCeti.IntegralOrder.IsOrder.rightClassIndex_le_floor_sqrt_pow`: the same bound for the class
  index of right modules, that is, of left modules over the opposite order;
* `Submodule.exists_norm_sq_le_abs_regularDiscr`: the rank-one bound applied to the left order of
  an arbitrary full lattice `M ⊆ D` with `ℤ`-basis `u`. Some nonzero `μ ∈ M` has
  `N(μ) ^ 2 ≤ |disc(u)|`, where `N` is the regular norm and `disc(u)` the regular discriminant
  of `u` over `ℚ`.

In rank one the bound follows from Minkowski's estimate
`i_1(O) ≤ 2 ^ m * √|disc O| / p(D)`, where `m = dim_ℚ D`, and the lower bound `p(D) ≥ 2 ^ m` for
the normalized norm-body volume. The class index in rank `e` is at most the `e`-th power of the
class index in rank one. These bounds turn discriminant bounds for endomorphism orders of abelian
varieties into degree bounds for isogenies.

## References

* D. Masser and G. Wüstholz, *Factorization estimates for abelian varieties*, Publ. Math. IHÉS 81
  (1995), §2, Class Index Lemma, and §3, pp. 13–14.
-/

public section

open Module

namespace TauCeti.IntegralOrder.IsOrder

variable {D : Type*} [DivisionRing D] [Algebra ℚ D]
  {O : Subalgebra ℤ D} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Masser–Wüstholz class-index bound in rank one.** For a full order `O` in a rational
division algebra, every full stable lattice in `D` contains a sublattice `O * μ` of index at most
`√|disc O|`. -/
theorem classIndex_one_le_floor_sqrt (hO : IsOrder ℚ O) (b : Basis ι ℤ O) :
    O.classIndex 1 ≤ ⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ := by
  have := isOrder_iff_isFullLattice.1 hO
  have : FiniteDimensional ℚ D := Module.Finite.of_isFullLattice (A := ℚ) O.toSubmodule
  refine (hO.classIndex_one_le b).trans (Nat.cast_le.2 (Nat.floor_mono ?_))
  rw [div_le_iff₀ regularNormBodyInvariant_pos, mul_comm]
  exact mul_le_mul_of_nonneg_left two_pow_finrank_le_regularNormBodyInvariant
    (Real.sqrt_nonneg _)

/-- **Masser–Wüstholz class-index bound.** For a full order `O` in a rational division algebra,
the class index in rank `e` is at most `⌊√|disc O|⌋ ^ e`, and in particular at most
`|disc O| ^ (e / 2)`. -/
theorem classIndex_le_floor_sqrt_pow (hO : IsOrder ℚ O) (b : Basis ι ℤ O) (e : ℕ) :
    O.classIndex e ≤ (⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ : ℕ∞) ^ e :=
  (O.classIndex_le_classIndex_one_pow e).trans (by gcongr; exact hO.classIndex_one_le_floor_sqrt b)

/-- **Masser–Wüstholz class-index bound, lattice form.** Every full `O`-stable lattice `M` in
`D ^ e` contains an injective image of `O ^ e` of positive finite additive index at most
`|disc O| ^ (e / 2)`. -/
theorem exists_injective_index_le_rpow (hO : IsOrder ℚ O) (b : Basis ι ℤ O) {e : ℕ}
    (M : Submodule O (Fin e → D)) [(M.restrictScalars ℤ).IsFullLattice ℚ] :
    ∃ f : (Fin e → O) →ₗ[O] M, Function.Injective f ∧
      (LinearMap.range f).toAddSubgroup.index ≠ 0 ∧
      ((LinearMap.range f).toAddSubgroup.index : ℝ) ≤
        |(Algebra.regularDiscr ℤ b : ℝ)| ^ ((e : ℝ) / 2) := by
  set d := |(Algebra.regularDiscr ℤ b : ℝ)|
  have h := hO.classIndex_le_floor_sqrt_pow b e
  rw [← Nat.cast_pow, Subalgebra.classIndex_le_natCast_iff] at h
  obtain ⟨f, hf, hi, hle⟩ := h M inferInstance
  refine ⟨f, hf, hi, ?_⟩
  calc ((LinearMap.range f).toAddSubgroup.index : ℝ) ≤ (⌊√d⌋₊ : ℝ) ^ e := by
        rw [← Nat.cast_pow]
        exact Nat.cast_le.2 hle
    _ ≤ √d ^ e := by gcongr; exact Nat.floor_le (Real.sqrt_nonneg _)
    _ = d ^ ((e : ℝ) / 2) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _),
        one_div_mul_eq_div]

/-- **Masser–Wüstholz class-index bound for right modules.** For a full order `O` in a rational
division algebra, the class index of right `O`-modules in rank `e` is at most `⌊√|disc O|⌋ ^ e`,
and in particular at most `|disc O| ^ (e / 2)`. -/
theorem rightClassIndex_le_floor_sqrt_pow (hO : IsOrder ℚ O) (b : Basis ι ℤ O) (e : ℕ) :
    O.rightClassIndex e ≤ (⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ : ℕ∞) ^ e := by
  have := isOrder_iff_isFullLattice.1 hO
  have : FiniteDimensional ℚ D := Module.Finite.of_isFullLattice (A := ℚ) O.toSubmodule
  rw [Subalgebra.rightClassIndex_def,
    ← hO.regularDiscr_op nondegenerate_regularTraceForm b]
  exact (isOrder_op_iff.2 hO).classIndex_le_floor_sqrt_pow _ e

end TauCeti.IntegralOrder.IsOrder

namespace Submodule

open TauCeti.IntegralOrder

variable {D : Type*} [DivisionRing D] [Algebra ℚ D] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The rank-one class-index bound for the left order `O` of a full lattice `M ⊆ D`, made
explicit: with `ℤ`-bases `u` of `M` and `b` of `O`, some nonzero `μ ∈ M` satisfies
`(N(μ) * det_u(b)) ^ 2 ≤ |disc O|`. The number `|N(μ) * det_u(b)|` is the index of `O * μ` in `M`
(`TauCeti.IntegralOrder.IsOrder.index_range_eq_abs_norm_mul`). -/
private theorem exists_norm_mul_det_sq_le {M : Submodule ℤ D} [M.IsFullLattice ℚ]
    (b : Basis ι ℤ M.leftOrder) (u : Basis ι ℤ M) :
    ∃ μ ∈ M, μ ≠ 0 ∧
      (Algebra.norm ℚ μ *
          (u.extendOfIsFullLattice ℚ).det ((M.leftOrder_isOrder (F := ℚ)).ambientBasis b)) ^ 2 ≤
        |(Algebra.regularDiscr ℤ b : ℚ)| := by
  let O := M.leftOrder
  have hO : IsOrder ℚ O := M.leftOrder_isOrder
  have := isOrder_iff_isFullLattice.1 hO
  have : FiniteDimensional ℚ D := Module.Finite.of_isFullLattice (A := ℚ) O.toSubmodule
  -- `M` as an `O`-submodule of `D`, and as an `O`-submodule of `D ^ 1`.
  let N : Submodule O D :=
    { M.toAddSubmonoid with
      smul_mem' := fun o x hx => by
        rw [Subalgebra.smul_def, smul_eq_mul]
        exact Submodule.mem_leftOrder_iff.1 o.property x hx }
  let e := LinearEquiv.funUnique (Fin 1) O D
  have : ((N.map e.symm.toLinearMap).restrictScalars ℤ).IsFullLattice ℚ := by
    have h : (N.map e.symm.toLinearMap).restrictScalars ℤ =
        M.map ((LinearEquiv.funUnique (Fin 1) ℚ D).symm.toLinearMap.restrictScalars ℤ) := by
      ext x
      simp only [Submodule.restrictScalars_mem, Submodule.mem_map, LinearEquiv.coe_toLinearMap,
        LinearMap.restrictScalars_apply, e, N]
      -- Both inverses send `x` to the constant family `fun _ ↦ x`.
      rfl
    rw [h]
    exact (Submodule.isFullLattice_map_iff _ _).2 inferInstance
  have hN : Module.freeClassIndex O 1 N ≤ ⌊√|(Algebra.regularDiscr ℤ b : ℝ)|⌋₊ := by
    rw [Module.freeClassIndex_equiv (e.symm.submoduleMap N)]
    exact (O.freeClassIndex_le_classIndex 1 _).trans (hO.classIndex_one_le_floor_sqrt b)
  obtain ⟨f, hf, -, hle⟩ := (Module.freeClassIndex_le_natCast_iff _).1 hN
  have hf1 : (f 1 : D) ≠ 0 := fun h => one_ne_zero (hf (Subtype.ext h |>.trans (map_zero f).symm))
  have hidx := IsOrder.index_range_eq_abs_norm_mul b (hO.ambientBasis b) (hO.ambientBasis_apply b) N
    (u.extendOfIsFullLattice ℚ) u.toAddSubgroup_eq_closure_range_extendOfIsFullLattice f
  refine ⟨f 1, (f 1).property, hf1, ?_⟩
  -- The index is at most `⌊√|disc O|⌋`, so its square is at most `|disc O|`.
  have hR : ((LinearMap.range f).toAddSubgroup.index : ℝ) ≤ √|(Algebra.regularDiscr ℤ b : ℝ)| :=
    (Nat.cast_le.2 hle).trans (Nat.floor_le (Real.sqrt_nonneg _))
  have hR' : ((((LinearMap.range f).toAddSubgroup.index : ℚ) ^ 2 : ℚ) : ℝ) ≤
      ((|(Algebra.regularDiscr ℤ b : ℚ)| : ℚ) : ℝ) := by
    push_cast
    exact (Real.le_sqrt (Nat.cast_nonneg _) (abs_nonneg _)).1 hR
  rw [hidx, ← abs_mul, sq_abs] at hR'
  exact_mod_cast hR'

/-- **An element of small norm in a lattice.** Every full lattice `M` in a division `ℚ`-algebra,
with `ℤ`-basis `u`, contains a nonzero `μ` with `N(μ) ^ 2 ≤ |disc(u)|`, where `N` is the regular
norm and `disc(u)` is the regular discriminant of `u` over `ℚ`, the Gram determinant of the trace
form. This is the Masser–Wüstholz rank-one class-index bound for the left order of `M`: the
discriminant of the order cancels against its covolume in `M`. -/
theorem exists_norm_sq_le_abs_regularDiscr {M : Submodule ℤ D} [M.IsFullLattice ℚ]
    (u : Basis ι ℤ M) :
    ∃ μ ∈ M, μ ≠ 0 ∧ Algebra.norm ℚ μ ^ 2 ≤ |Algebra.regularDiscr ℚ fun i ↦ (u i : D)| := by
  have hO : IsOrder ℚ M.leftOrder := M.leftOrder_isOrder
  have := hO.finite
  have := hO.free
  let cu := u.extendOfIsFullLattice ℚ
  -- A `ℤ`-basis `b` of the left order indexed like `u`, and the rational basis `c` it gives.
  let b₀ := Module.Free.chooseBasis ℤ M.leftOrder
  let b := b₀.reindex ((hO.ambientBasis b₀).indexEquiv cu)
  let c := hO.ambientBasis b
  obtain ⟨μ, hμ, hμ0, hle⟩ := exists_norm_mul_det_sq_le b u
  refine ⟨μ, hμ, hμ0, ?_⟩
  -- `disc O = det_u(b) ^ 2 * disc(u)`, and `det_u(b) ≠ 0`.
  have hd : (Algebra.regularDiscr ℤ b : ℚ) =
      cu.det c ^ 2 * Algebra.regularDiscr ℚ fun i ↦ (u i : D) := by
    have hspan : Submodule.span ℚ (Set.range M.leftOrder.val) = ⊤ :=
      (congrArg (Submodule.span ℚ) Subtype.range_coe).trans hO.span_eq_top
    have h := Algebra.algebraMap_regularDiscr M.leftOrder.val Subtype.val_injective hspan b
    rw [show M.leftOrder.val ∘ b = c from funext fun i => (hO.ambientBasis_apply b i).symm,
      algebraMap_int_eq, eq_intCast, Algebra.regularDiscr_eq_det_toMatrix_sq_mul cu c,
      ← Basis.det_apply] at h
    rw [h, show (fun i ↦ (u i : D)) = ⇑cu from
      funext fun i => (Basis.extendOfIsFullLattice_apply ℚ u i).symm]
  rw [hd, abs_mul, abs_sq, mul_pow, mul_comm] at hle
  exact le_of_mul_le_mul_left hle
    (pow_pos (abs_pos.2 (cu.isUnit_det c).ne_zero) 2 |>.trans_eq (sq_abs _))

end Submodule
