/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Module.LinearMap.End
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Filtration
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.LinearAlgebra.End.ReduceModIdeal

/-!
# Endomorphisms of invertible finite period and the ideal-adic filtration

If `T ^ n = 1`, the geometric sum of `T` annihilates the image of `T - 1`. When `T` is the
identity modulo an ideal `I`, `n - (1 + T + ⋯ + T ^ (n - 1))` raises the `I`-adic filtration.
On the image of `T - 1` this endomorphism is multiplication by `n`, so if `n` is invertible,
the image belongs to every step of the filtration. Consequently a linear map to an adically
separated module is invariant under `T`, and on a quotient `M / IᵐM` such a `T` is the identity.

## References

* J. S. Milne, *Abelian Varieties*, proof of Theorem IV.3.5,
  for the related torsion reduction result.
-/

public section

open LinearMap

universe u v

namespace Module.End

variable {R : Type u} [CommRing R] {M : Type v} [AddCommGroup M] [Module R M]

/-- In a finite-period endomorphism congruent to the identity modulo an ideal, the discrepancy
lies in every step of the ideal-adic filtration if the period is a unit. -/
theorem sub_mem_pow_smul_top_of_pow_eq_one (I : Ideal R) (T : Module.End R M) {n : ℕ}
    (hn : IsUnit (n : R)) (hper : T ^ n = 1)
    (hmod : ∀ x, T x - x ∈ I • (⊤ : Submodule R M)) (x : M) (k : ℕ) :
    T x - x ∈ (I.stableFiltration (⊤ : Submodule R M)).N k := by
  let S : Module.End R M := ∑ i ∈ Finset.range n, T ^ i
  let D : Module.End R M := (n : R) • 1 - S
  have hS : S * (T - 1) = 0 := by
    simp only [S, geom_sum_mul, hper, sub_self]
  have hf : LinearMap.range (T - 1) ≤ I • ⊤ := by
    rintro _ ⟨y, rfl⟩
    simpa only [LinearMap.sub_apply, one_apply_eq_self] using hmod y
  have hD (y : M) : D y ∈ I • (⊤ : Submodule R M) := by
    simpa only [D, S, LinearMap.sub_apply, LinearMap.smul_apply, one_apply_eq_self, neg_sub]
      using Submodule.neg_mem _ (T.geom_sum_apply_sub_smul_mem I n hf y)
  have hDy : D (T x - x) = (n : R) • (T x - x) := by
    have hsx := congrArg (fun F : Module.End R M ↦ F x) hS
    simp only [mul_apply_eq_comp, LinearMap.sub_apply, one_apply_eq_self,
      LinearMap.zero_apply] at hsx
    simp [D, hsx]
  simp only [Ideal.stableFiltration_N]
  induction k with
  | zero => simp
  | succ k hk =>
    have hmap : (I ^ k • (⊤ : Submodule R M)).map D ≤ I ^ (k + 1) • ⊤ := by
      rw [Submodule.map_smul'', pow_succ, ← Ideal.smul_eq_mul, Submodule.smul_assoc]
      exact smul_le_smul_left (I ^ k) (Submodule.map_le_iff_le_comap.mpr fun y _ ↦ hD y)
    have hmem := hmap (Submodule.mem_map_of_mem hk)
    rw [hDy] at hmem
    exact (Submodule.smul_mem_iff_of_isUnit _ hn).mp hmem

/-- An endomorphism of `M / IᵐM` of invertible period that is the identity modulo `I` is the
identity. -/
theorem eq_one_of_pow_eq_one_of_sub_mem_smul_top (I : Ideal R) {m n : ℕ}
    {T : Module.End R (M ⧸ (I ^ m • ⊤ : Submodule R M))} (hn : IsUnit (n : R)) (hper : T ^ n = 1)
    (hmod : ∀ x, T x - x ∈ I • (⊤ : Submodule R (M ⧸ (I ^ m • ⊤ : Submodule R M)))) : T = 1 := by
  have h : I ^ m • (⊤ : Submodule R (M ⧸ (I ^ m • ⊤ : Submodule R M))) ≤ ⊥ :=
    Submodule.smul_le.2 fun r hr x _ ↦ by
      simpa using Module.isTorsionBySet_quotient_ideal_smul M (I ^ m) (x := x) (a := ⟨r, hr⟩)
  refine LinearMap.ext fun x ↦ sub_eq_zero.1 ?_
  simpa using h (by simpa using sub_mem_pow_smul_top_of_pow_eq_one I T hn hper hmod x m)

/-- A linear map to an `I`-adically separated module is invariant under an endomorphism of
invertible period that is the identity modulo `I`. -/
theorem comp_eq_of_pow_eq_one_of_sub_mem_smul_top (I : Ideal R)
    {N : Type*} [AddCommGroup N] [Module R N] [IsHausdorff I N]
    (T : Module.End R M) {n : ℕ} (hn : IsUnit (n : R)) (hper : T ^ n = 1)
    (hmod : ∀ x, T x - x ∈ I • (⊤ : Submodule R M)) (e : M →ₗ[R] N) :
    e.comp T = e := by
  ext x
  rw [IsHausdorff.eq_iff_smodEq (I := I)]
  intro k
  rw [SModEq.sub_mem, comp_apply, ← map_sub]
  exact Submodule.smul_top_le_comap_smul_top (I ^ k) e
    (sub_mem_pow_smul_top_of_pow_eq_one I T hn hper hmod x k)

end Module.End
