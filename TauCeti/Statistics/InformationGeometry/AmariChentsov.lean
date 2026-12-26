/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.InformationGeometry.Simplex
import TauCeti.Analysis.Convex.StdSimplex.Dense
import TauCeti.LinearAlgebra.BilinearForm.TrilinearPerm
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
  have hc : (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ openStdSimplex ℝ (Fin n) :=
    mem_openStdSimplex_iff_sum_eq_one.2 ⟨fun _ ↦ inv_pos.2 (Nat.cast_pos.2 hn), by simp [hn']⟩
  obtain ⟨a, ha⟩ := (h n fun _ ↦ (n : ℝ)⁻¹).exists_eq_mul_sum_mul_mul_of_forall_comp_perm
    (fun _ ↦ by simpa only [Fintype.card_fin] using hn'.isUnit) fun σ u hu v hv w hw ↦ by
      simpa only [CongruentEmbedding.toLinearMap_ofPerm_apply, Function.comp_def] using
        hinv n n (CongruentEmbedding.ofPerm σ) _ hc u hu v hv w hw
  refine ⟨a / n ^ 2, fun u hu v hv w hw ↦ ?_⟩
  rw [ha u hu v hv w hw, amariChentsov_def]
  simp only [inv_pow, div_inv_eq_mul, ← sum_mul]
  field_simp

/-- If an invariant family of trilinear forms is `a` times the Amari–Chentsov tensor at the
centre of `S_N`, `N = ∑ j, k j`, then it is `a` times the Amari–Chentsov tensor at the point
`(k i / N)ᵢ` of `S_m`: the splitting embedding maps this point to the centre. -/
private theorem eq_mul_amariChentsov_natCast_div_sum
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        ∀ w ∈ singleParityCheckCode ℝ (Fin m),
          h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) (e.toLinearMap w) =
            h m p u v w)
    {m : ℕ} {k : Fin m → ℕ} (hk : ∀ i, 0 < k i) {a : ℝ}
    (ha : ∀ u ∈ singleParityCheckCode ℝ (Fin (∑ j, k j)),
      ∀ v ∈ singleParityCheckCode ℝ (Fin (∑ j, k j)),
        ∀ w ∈ singleParityCheckCode ℝ (Fin (∑ j, k j)),
          h (∑ j, k j) (fun _ ↦ ((∑ j, k j : ℕ) : ℝ)⁻¹) u v w =
            a * amariChentsov (fun _ ↦ ((∑ j, k j : ℕ) : ℝ)⁻¹) u v w)
    {u v w : Fin m → ℝ} (hu : u ∈ singleParityCheckCode ℝ (Fin m))
    (hv : v ∈ singleParityCheckCode ℝ (Fin m)) (hw : w ∈ singleParityCheckCode ℝ (Fin m)) :
    h m (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) u v w =
      a * amariChentsov (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) u v w := by
  rcases m.eq_zero_or_pos with rfl | hm
  · rw [eq_zero_of_mem_singleParityCheckCode hu, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, amariChentsov_zero_left, mul_zero]
  have : NeZero m := ⟨hm.ne'⟩
  have he {x : Fin m → ℝ} (hx : x ∈ singleParityCheckCode ℝ (Fin m)) :=
    (CongruentEmbedding.split k hk).toLinearMap_mem_singleParityCheckCode hx
  rw [← hinv m _ (CongruentEmbedding.split k hk) _ (natCast_div_sum_mem_openStdSimplex hk) u hu
      v hv w hw, CongruentEmbedding.toLinearMap_split_div_sum, ha _ (he hu) _ (he hv) _ (he hw),
    ← CongruentEmbedding.toLinearMap_split_div_sum k hk, amariChentsov_congruentEmbedding]

/-- For `n ≥ 3` the Amari–Chentsov tensor does not vanish on the tangent space at the centre
of `S_n`. -/
private theorem exists_amariChentsov_const_ne_zero {n : ℕ} (hn : 3 ≤ n) :
    ∃ u ∈ singleParityCheckCode ℝ (Fin n), ∃ v ∈ singleParityCheckCode ℝ (Fin n),
      ∃ w ∈ singleParityCheckCode ℝ (Fin n),
        amariChentsov (fun _ ↦ (n : ℝ)⁻¹) u v w ≠ 0 := by
  classical
  let i₀ : Fin n := ⟨0, by omega⟩
  let i₁ : Fin n := ⟨1, by omega⟩
  let i₂ : Fin n := ⟨2, by omega⟩
  refine ⟨_, single_sub_single_mem_singleParityCheckCode i₀ i₁, _,
    single_sub_single_mem_singleParityCheckCode i₀ i₁, _,
    single_sub_single_mem_singleParityCheckCode i₀ i₂, ?_⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h02 : i₀ ≠ i₂ := by simp [i₀, i₂, Fin.ext_iff]
  have h12 : i₁ ≠ i₂ := by simp [i₁, i₂, Fin.ext_iff]
  rw [amariChentsov_def, Fintype.sum_eq_single i₀ fun i hi ↦ ?_]
  · simp [h01.symm, h02.symm, Nat.cast_ne_zero.2 (by omega : n ≠ 0)]
  · by_cases hi₁ : i = i₁
    · simp [hi₁, h01.symm, h12]
    · simp [hi, hi₁]

/-- The constants of an invariant family of trilinear forms at the centres of `S_m` and of
`S_{m m'}` agree, for `m ≥ 3`: splitting every block into `m'` equal parts maps the one centre
to the other. -/
private theorem eq_of_eq_mul_amariChentsov_const
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        ∀ w ∈ singleParityCheckCode ℝ (Fin m),
          h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) (e.toLinearMap w) =
            h m p u v w)
    {a : ℕ → ℝ}
    (ha : ∀ n, ∀ u ∈ singleParityCheckCode ℝ (Fin n), ∀ v ∈ singleParityCheckCode ℝ (Fin n),
      ∀ w ∈ singleParityCheckCode ℝ (Fin n),
        h n (fun _ ↦ (n : ℝ)⁻¹) u v w = a n * amariChentsov (fun _ ↦ (n : ℝ)⁻¹) u v w)
    {m m' : ℕ} (hm : 3 ≤ m) (hm' : 0 < m') : a (m * m') = a m := by
  have hN : ∑ _j : Fin m, m' = m * m' := by simp
  have hp : (fun _ : Fin m ↦ (m' : ℝ) / (∑ _j : Fin m, m' : ℕ)) = fun _ ↦ (m : ℝ)⁻¹ := by
    funext _
    rw [hN, Nat.cast_mul]
    field_simp
  obtain ⟨u, hu, v, hv, w, hw, hne⟩ := exists_amariChentsov_const_ne_zero hm
  have h1 := eq_mul_amariChentsov_natCast_div_sum h hinv (k := fun _ : Fin m ↦ m')
    (fun _ ↦ hm') (ha _) hu hv hw
  rw [hp, ha m u hu v hv w hw, hN] at h1
  exact (mul_right_cancel₀ hne h1).symm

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
  have hconst (n : ℕ) (hn : 3 ≤ n) : a n = a 3 := by
    rw [← eq_of_eq_mul_amariChentsov_const h hinv ha hn three_pos, mul_comm,
      eq_of_eq_mul_amariChentsov_const h hinv ha le_rfl (by omega)]
  refine ⟨a 3, fun m p hp u hu v hv w hw ↦ ?_⟩
  rcases m.eq_zero_or_pos with rfl | hm
  · -- For `m = 0` the only tangent vector is `0`.
    rw [eq_zero_of_mem_singleParityCheckCode hu, map_zero, LinearMap.zero_apply,
      LinearMap.zero_apply, amariChentsov_zero_left, mul_zero]
  have : NeZero m := ⟨hm.ne'⟩
  -- The two sides are continuous in `p` and agree at the points `(k i / ∑ j, k j)ᵢ`, which are
  -- written with `∑ j, k j ≥ 3` after tripling the numerators.
  refine Set.EqOn.of_subset_closure (f := fun p ↦ h m p u v w)
    (g := fun p ↦ a 3 * amariChentsov p u v w) ?_ (hcont m u hu v hv w hw)
    ((continuousOn_amariChentsov u v w).const_mul _) ?_
    (openStdSimplex_subset_closure_natCast_div_sum (Fin m)) hp
  · rintro _ ⟨k, hk, rfl⟩
    have hk3 (i : Fin m) : 0 < 3 * k i := by have := hk i; omega
    have hN : 3 ≤ ∑ j, 3 * k j :=
      (Nat.le_mul_of_pos_right 3 (hk 0)).trans
        (single_le_sum (f := fun j ↦ 3 * k j) (fun j _ ↦ Nat.zero_le _) (mem_univ 0))
    have hpt : (fun i ↦ ((3 * k i : ℕ) : ℝ) / (∑ j, 3 * k j : ℕ)) =
        fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ) := by
      funext i
      rw [← mul_sum, Nat.cast_mul, Nat.cast_mul, Nat.cast_ofNat,
        mul_div_mul_left _ _ three_ne_zero]
    rw [← hpt, ← hconst _ hN]
    exact eq_mul_amariChentsov_natCast_div_sum h hinv hk3 (ha _) hu hv hw
  · rintro _ ⟨k, hk, rfl⟩
    exact natCast_div_sum_mem_openStdSimplex hk

end AmariChentsov

end TauCeti
