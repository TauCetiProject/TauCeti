/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.InformationGeometry.Simplex
import TauCeti.Statistics.InformationGeometry.Chentsov
import TauCeti.LinearAlgebra.BilinearForm.Trilinear.Perm
import Mathlib.Tactic.FieldSimp

/-!
# Uniqueness of the Amari–Chentsov tensor

Let `h m p` be a trilinear form on `Fin m → ℝ` for every `m` and every `p`, continuous in `p` on
the open simplex `S_m`, and invariant under congruent embeddings:
`h n (e p) (e u) (e v) (e w) = h m p u v w` for every congruent embedding `e` of `S_m` into
`S_n`, every `p` in `S_m` and all tangent vectors `u`, `v`, `w`. Then there is one constant `c`
with `h m p u v w = c * amariChentsov p u v w` for every `m`, every `p` in `S_m` and all tangent
`u`, `v`, `w`. No symmetry of the forms is assumed. For `m ≤ 1` there are no nonzero tangent
vectors. For `m = 2` the Amari–Chentsov tensor vanishes on the tangent vectors at the centre of
`S_2`, so the constant is determined at the centres of the simplices `S_n` with `n ≥ 3`.

The proof follows that of Čencov's theorem for bilinear forms
(`TauCeti.exists_eq_smul_fisherRao_of_invariant`).

* At the centre of `S_n` the form is invariant under the permutations of the coordinates, so it
  is a multiple of `∑ uᵢ vᵢ wᵢ` on the vectors of coordinate sum `0`
  (`LinearMap.exists_eq_mul_sum_mul_mul_of_forall_comp_perm`), hence `a n` times the
  Amari–Chentsov tensor.
* The splitting embedding `TauCeti.CongruentEmbedding.split` maps the point
  `(k₁ / N, …, k_m / N)` of `S_m` to the centre of `S_N`, so the form at this point is `a N`
  times the Amari–Chentsov tensor. For `n ≥ 3` the Amari–Chentsov tensor does not vanish on the
  tangent space at the centre of `S_n`, and splitting every block into equal parts shows that
  the constants `a n`, `n ≥ 3`, agree. Every point `(k₁ / N, …, k_m / N)` can be written with
  `N ≥ 3`, by tripling all the `kᵢ`.
* These points are dense in `S_m`, and both sides are continuous in the base point.

## Main results

* `TauCeti.exists_eq_smul_amariChentsov_of_invariant`: an invariant continuous family of
  trilinear forms on the tangent spaces of the simplices is a constant multiple of the
  Amari–Chentsov tensor.

## References

* N. N. Čencov (Chentsov), *Statistical Decision Rules and Optimal Inference*, Translations of
  Mathematical Monographs 53, American Mathematical Society, 1982, p. 165 (stated without proof).
-/

public section

noncomputable section

open Finset

namespace TauCeti

section AmariChentsov

variable (h : (m : ℕ) → (Fin m → ℝ) →
  (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) →ₗ[ℝ] ℝ)

/-- At the centre of `S_n` an invariant family of trilinear forms is a multiple of the
Amari–Chentsov tensor on tangent vectors: the form at the centre is invariant under the
permutations. -/
private theorem exists_eq_mul_amariChentsov_const
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        ∀ w ∈ singleParityCheckCode ℝ (Fin m),
          h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) (e.toLinearMap w) =
            h m p u v w)
    (n : ℕ) :
    ∃ a : ℝ, ∀ u ∈ singleParityCheckCode ℝ (Fin n), ∀ v ∈ singleParityCheckCode ℝ (Fin n),
      ∀ w ∈ singleParityCheckCode ℝ (Fin n),
        h n (fun _ ↦ (n : ℝ)⁻¹) u v w = a * amariChentsov (fun _ ↦ (n : ℝ)⁻¹) u v w := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, fun u hu v _ w _ ↦ by
      rw [eq_zero_of_mem_singleParityCheckCode hu, map_zero, LinearMap.zero_apply,
        LinearMap.zero_apply, zero_mul]⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc := inv_natCast_mem_openStdSimplex (R := ℝ) hn
  obtain ⟨a, ha⟩ := (h n fun _ ↦ (n : ℝ)⁻¹).exists_eq_mul_sum_mul_mul_of_forall_comp_perm
    (fun _ ↦ by simpa using hn'.isUnit.isRegular.left) fun σ u hu v hv w hw ↦ by
      simpa only [CongruentEmbedding.toLinearMap_ofPerm_apply, Function.comp_def] using
        hinv n n (CongruentEmbedding.ofPerm σ) _ hc u hu v hv w hw
  refine ⟨a / n ^ 2, fun u hu v hv w hw ↦ ?_⟩
  rw [ha u hu v hv w hw, amariChentsov_def]
  simp only [inv_pow, div_inv_eq_mul, ← sum_mul]
  field_simp

/-- **Uniqueness of the Amari–Chentsov tensor.** A family `h m p` of trilinear forms on the
spaces `Fin m → ℝ`, continuous in the base point `p` on the open simplices and invariant under
all congruent embeddings on tangent vectors, is a constant multiple of the Amari–Chentsov tensor
on the tangent vectors at the points of the open simplices, with one constant for all `m`. No
symmetry of the forms is assumed. (For `m ≤ 1` there are no nonzero tangent vectors, and for
`m = 2` the Amari–Chentsov tensor vanishes on tangent vectors at the centre of `S_2`.) -/
theorem exists_eq_smul_amariChentsov_of_invariant
    (hcont : ∀ m, ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
      ∀ w ∈ singleParityCheckCode ℝ (Fin m),
        ContinuousOn (fun p ↦ h m p u v w) (openStdSimplex ℝ (Fin m)))
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        ∀ w ∈ singleParityCheckCode ℝ (Fin m),
          h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) (e.toLinearMap w) =
            h m p u v w) :
    ∃ c : ℝ, ∀ m, ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        ∀ w ∈ singleParityCheckCode ℝ (Fin m),
          h m p u v w = c * amariChentsov p u v w := by
  choose a ha using exists_eq_mul_amariChentsov_const h hinv
  obtain ⟨x, hx, y, hy, z, hz, hne⟩ :=
    exists_amariChentsov_ne_zero (inv_natCast_mem_openStdSimplex three_pos) (by simp)
  refine ⟨a 3, fun m p hp u hu v hv w hw ↦ ?_⟩
  exact eq_mul_of_invariant_of_eq_mul_const (κ := Fin 3)
    (fun n q t ↦ h n q (t 0) (t 1) (t 2)) (fun _ q t ↦ amariChentsov q (t 0) (t 1) (t 2))
    (fun n t ht ↦ hcont n _ (ht 0) _ (ht 1) _ (ht 2))
    (fun _ _ _ ↦ continuousOn_amariChentsov _ _ _)
    (fun n l e q hq t ht ↦ hinv n l e q hq _ (ht 0) _ (ht 1) _ (ht 2))
    (fun _ _ e _ _ _ _ ↦ amariChentsov_congruentEmbedding e _ _ _ _)
    (a := a) (fun n t ht ↦ ha n _ (ht 0) _ (ht 1) _ (ht 2)) three_pos
    (v := ![x, y, z]) (by intro i; fin_cases i <;> assumption) hne m p hp ![u, v, w]
    (by intro i; fin_cases i <;> assumption)

end AmariChentsov

end TauCeti
