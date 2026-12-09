/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.InformationGeometry.Simplex
public import TauCeti.Analysis.Convex.StdSimplex.Dense
public import TauCeti.LinearAlgebra.BilinearForm.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Čencov's theorem for invariant bilinear forms on the probability simplices

Let `h m p` be a bilinear form on `Fin m → ℝ` for every `m` and every `p`, continuous in `p` on
the open simplex `S_m`, and invariant under congruent embeddings:
`h n (e p) (e u) (e v) = h m p u v` for every congruent embedding `e` of `S_m` into `S_n`, every
`p` in `S_m` and all tangent vectors `u`, `v`. **Čencov's theorem** says that there is one
constant `c` with `h m p u v = c * fisherRao p u v` for every `m`, every `p` in `S_m` and all
tangent `u`, `v` (for `m ≤ 1` there are no nonzero tangent vectors). No symmetry of the forms is
assumed. If the forms are positive definite on the tangent spaces, then `c > 0`: up to a factor,
the Fisher–Rao metric is the only Riemannian metric on the simplices that is invariant under
congruent embeddings.

Continuity in the base point cannot be dropped from the first statement: for an additive function
`D : ℝ → ℝ` the forms `∑ D (pᵢ) uᵢ vᵢ / pᵢ²` are invariant under congruent embeddings, because
`D` is additive over the parts of a block, and they are multiples of the Fisher–Rao forms only
if `D` is linear.

The proof follows Chentsov.

* At the centre `(1 / n, …, 1 / n)` of `S_n` the form is invariant under the permutations of the
  coordinates. A bilinear form on the vectors of coordinate sum `0` that is invariant under
  all permutations is a multiple of `∑ uᵢ vᵢ`
  (`LinearMap.BilinForm.exists_eq_mul_sum_mul_of_forall_comp_perm`): its matrix in the projected
  coordinate vectors `eᵢ - (1 / n, …, 1 / n)` has one value on the diagonal and one off it. So the
  form at the centre of `S_n` is `a n` times the Fisher–Rao form.
* For positive integers `k₁, …, k_m` with sum `N`, the congruent embedding
  `TauCeti.CongruentEmbedding.split` that splits block `i` into `kᵢ` equal parts maps the point
  `(k₁ / N, …, k_m / N)` of `S_m` to the centre of `S_N`. By invariance of both forms, the form
  at this point is `a N` times the Fisher–Rao form. Equal parts `kᵢ = m'` give `a (m * m') = a m`
  for `m ≥ 2`, so all the constants `a n`, `n ≥ 2`, agree.
* The points `(k₁ / N, …, k_m / N)` are dense in `S_m`
  (`TauCeti.openStdSimplex_subset_closure_natCast_div_sum`), and both sides are continuous in the
  base point.

## Main definitions

* `TauCeti.CongruentEmbedding.split`: the congruent embedding of `S_m` into `S_N`, `N = ∑ kᵢ`,
  that splits block `i` into `kᵢ` parts of equal weight.

## Main results

* `TauCeti.exists_eq_smul_fisherRao_of_invariant`: Čencov's theorem for bilinear forms.
* `TauCeti.exists_pos_eq_smul_fisherRao_of_invariant_metric`: the constant is positive for forms
  that are positive definite on the tangent spaces.
* `LinearMap.BilinForm.exists_eq_mul_sum_mul_of_forall_comp_perm`: the permutation-invariant
  bilinear forms on the vectors of coordinate sum `0`.
* `TauCeti.CongruentEmbedding.toLinearMap_split_div_sum`: the splitting embedding maps
  `(kᵢ / N)ᵢ` to the centre of `S_N`.
* `TauCeti.natCast_div_sum_mem_openStdSimplex`,
  `TauCeti.openStdSimplex_subset_closure_natCast_div_sum`: the points `(kᵢ / ∑ⱼ kⱼ)ᵢ` with
  positive integers `kᵢ` lie in the open simplex and are dense in it.

## References

* N. N. Čencov (Chentsov), *Statistical Decision Rules and Optimal Inference*, Translations of
  Mathematical Monographs 53, American Mathematical Society, 1982, Theorem 11.1, p. 159, with
  Lemma 11.1, p. 157, and Lemma 11.2, p. 158.
* S. Amari and H. Nagaoka, *Methods of Information Geometry*, Translations of Mathematical
  Monographs 191, American Mathematical Society, 2000, Theorem 2.6, p. 38.
-/

public section

noncomputable section

open Finset Filter
open scoped Topology

namespace TauCeti

/-! ### Čencov's theorem -/

section Chentsov

variable (h : (m : ℕ) → (Fin m → ℝ) → LinearMap.BilinForm ℝ (Fin m → ℝ))

/-- At the centre of `S_n` an invariant family of bilinear forms is a multiple of the Fisher–Rao
form on tangent vectors: the form at the centre is invariant under the permutations. -/
private theorem exists_eq_mul_fisherRao_const
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = h m p u v)
    (n : ℕ) :
    ∃ a : ℝ, ∀ u ∈ singleParityCheckCode ℝ (Fin n), ∀ v ∈ singleParityCheckCode ℝ (Fin n),
      h n (fun _ ↦ (n : ℝ)⁻¹) u v = a * fisherRao (fun _ ↦ (n : ℝ)⁻¹) u v := by
  rcases n.eq_zero_or_pos with rfl | hn
  · exact ⟨0, fun u hu v _ ↦ by
      have hu0 : u = 0 := by
        simpa only [singleParityCheckCode_eq_bot_of_subsingleton, Submodule.mem_bot] using hu
      rw [hu0, map_zero, LinearMap.zero_apply, zero_mul]⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc : (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ openStdSimplex ℝ (Fin n) :=
    mem_openStdSimplex_iff_sum_eq_one.2 ⟨fun _ ↦ inv_pos.2 (Nat.cast_pos.2 hn), by simp [hn']⟩
  obtain ⟨a, ha⟩ := (h n fun _ ↦ (n : ℝ)⁻¹).exists_eq_mul_sum_mul_of_forall_comp_perm
    fun σ u hu v hv ↦ by
      simpa only [CongruentEmbedding.toLinearMap_ofPerm_apply, Function.comp_def] using
        hinv n n (CongruentEmbedding.ofPerm σ) _ hc u hu v hv
  refine ⟨a / n, fun u hu v hv ↦ ?_⟩
  rw [ha u hu v hv, fisherRao_def]
  simp only [div_inv_eq_mul, ← sum_mul]
  field_simp

/-- If an invariant family of bilinear forms is `a` times the Fisher–Rao form at the centre of
`S_N`, `N = ∑ j, k j`, then it is `a` times the Fisher–Rao form at the point `(k i / N)ᵢ` of
`S_m`: the splitting embedding maps this point to the centre. -/
private theorem eq_mul_fisherRao_natCast_div_sum
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = h m p u v)
    {m : ℕ} {k : Fin m → ℕ} (hk : ∀ i, 0 < k i) {a : ℝ}
    (ha : ∀ u ∈ singleParityCheckCode ℝ (Fin (∑ j, k j)),
      ∀ v ∈ singleParityCheckCode ℝ (Fin (∑ j, k j)),
        h (∑ j, k j) (fun _ ↦ ((∑ j, k j : ℕ) : ℝ)⁻¹) u v =
          a * fisherRao (fun _ ↦ ((∑ j, k j : ℕ) : ℝ)⁻¹) u v)
    {u v : Fin m → ℝ} (hu : u ∈ singleParityCheckCode ℝ (Fin m))
    (hv : v ∈ singleParityCheckCode ℝ (Fin m)) :
    h m (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) u v =
      a * fisherRao (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) u v := by
  rcases m.eq_zero_or_pos with rfl | hm
  · have hu0 : u = 0 := by
      simpa only [singleParityCheckCode_eq_bot_of_subsingleton, Submodule.mem_bot] using hu
    rw [hu0, map_zero, LinearMap.zero_apply,
      fisherRao_zero_left, mul_zero]
  have : NeZero m := ⟨hm.ne'⟩
  rw [← hinv m _ (CongruentEmbedding.split k hk) _ (natCast_div_sum_mem_openStdSimplex hk) u hu
      v hv, CongruentEmbedding.toLinearMap_split_div_sum,
    ha _ (CongruentEmbedding.toLinearMap_mem_singleParityCheckCode _ hu) _
      (CongruentEmbedding.toLinearMap_mem_singleParityCheckCode _ hv),
    ← CongruentEmbedding.toLinearMap_split_div_sum k hk, fisherRao_congruentEmbedding]

/-- The constants of an invariant family of bilinear forms at the centres of `S_m` and of
`S_{m m'}` agree, for `m ≥ 2`: splitting every block into `m'` equal parts maps the one centre
to the other. -/
private theorem eq_of_eq_mul_fisherRao_const
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = h m p u v)
    {a : ℕ → ℝ}
    (ha : ∀ n, ∀ u ∈ singleParityCheckCode ℝ (Fin n),
      ∀ v ∈ singleParityCheckCode ℝ (Fin n),
        h n (fun _ ↦ (n : ℝ)⁻¹) u v = a n * fisherRao (fun _ ↦ (n : ℝ)⁻¹) u v)
    {m m' : ℕ} (hm : 2 ≤ m) (hm' : 0 < m') : a (m * m') = a m := by
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have hm'0 : (m' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm'.ne'
  have hN : ∑ _j : Fin m, m' = m * m' := by simp
  have hp : (fun _ : Fin m ↦ (m' : ℝ) / (∑ _j : Fin m, m' : ℕ)) = fun _ ↦ (m : ℝ)⁻¹ := by
    funext _
    rw [hN, Nat.cast_mul]
    field_simp
  let u : Fin m → ℝ := Pi.single ⟨0, by omega⟩ 1 - Pi.single ⟨1, by omega⟩ 1
  have hu : u ∈ singleParityCheckCode ℝ (Fin m) := single_sub_single_mem_singleParityCheckCode _ _
  have hu0 : u ≠ 0 :=
    sub_ne_zero.mpr ((Pi.single_left_injective one_ne_zero).ne (by simp [Fin.ext_iff]))
  have h1 := eq_mul_fisherRao_natCast_div_sum h hinv (k := fun _ : Fin m ↦ m') (fun _ ↦ hm')
    (ha _) hu hu
  rw [hp, ha m u hu u hu, hN] at h1
  exact (mul_right_cancel₀ (fisherRao_self_pos (fun _ ↦ inv_pos.2 (by positivity)) hu0).ne'
    h1).symm

/-- **Čencov's theorem for bilinear forms.** A family `h m p` of bilinear forms on the spaces
`Fin m → ℝ`, continuous in the base point `p` on the open simplices and invariant under all
congruent embeddings on tangent vectors, is a constant multiple of the Fisher–Rao metric on the
tangent vectors at the points of the open simplices, with one constant for all `m`. (For
`m ≤ 1` there are no nonzero tangent vectors.) No symmetry of the forms is assumed. -/
theorem exists_eq_smul_fisherRao_of_invariant
    (hcont : ∀ m, ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
      ContinuousOn (fun p ↦ h m p u v) (openStdSimplex ℝ (Fin m)))
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = h m p u v) :
    ∃ c : ℝ, ∀ m, ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h m p u v = c * fisherRao p u v := by
  choose a ha using exists_eq_mul_fisherRao_const h hinv
  have hconst (n : ℕ) (hn : 2 ≤ n) : a n = a 2 := by
    rw [← eq_of_eq_mul_fisherRao_const h hinv ha hn two_pos, mul_comm,
      eq_of_eq_mul_fisherRao_const h hinv ha le_rfl (by omega)]
  refine ⟨a 2, fun m p hp u hu v hv ↦ ?_⟩
  rcases lt_or_ge m 2 with hm | hm
  · -- For `m ≤ 1` the only tangent vector is `0`.
    have : Subsingleton (Fin m) := Fin.subsingleton_iff_le_one.2 (by omega)
    have hu0 : u = 0 := by
      simpa only [singleParityCheckCode_eq_bot_of_subsingleton, Submodule.mem_bot] using hu
    simp [hu0]
  have : NeZero m := ⟨by omega⟩
  -- The two sides are continuous in `p` and agree at the points `(k i / ∑ j, k j)ᵢ`.
  refine Set.EqOn.of_subset_closure (f := fun p ↦ h m p u v)
    (g := fun p ↦ a 2 * fisherRao p u v) ?_ (hcont m u hu v hv)
    ((continuousOn_fisherRao u v).const_mul _) ?_
    (openStdSimplex_subset_closure_natCast_div_sum (Fin m)) hp
  · rintro _ ⟨k, hk, rfl⟩
    have hN : 2 ≤ ∑ j, k j := by
      calc 2 ≤ m := hm
        _ = ∑ _j : Fin m, 1 := by simp
        _ ≤ ∑ j, k j := sum_le_sum fun j _ ↦ hk j
    rw [← hconst _ hN]
    exact eq_mul_fisherRao_natCast_div_sum h hinv hk (ha _) hu hv
  · rintro _ ⟨k, hk, rfl⟩
    exact natCast_div_sum_mem_openStdSimplex hk

/-- **Čencov's theorem for metrics.** If moreover each form `h m p` is positive definite on the
tangent space at the points of the open simplices, then the constant is positive: the invariant
continuous Riemannian metrics on the simplices are the positive multiples of the Fisher–Rao
metric. -/
theorem exists_pos_eq_smul_fisherRao_of_invariant_metric
    (hcont : ∀ m, ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
      ContinuousOn (fun p ↦ h m p u v) (openStdSimplex ℝ (Fin m)))
    (hpos : ∀ m, ∀ p ∈ openStdSimplex ℝ (Fin m), ∀ u ∈ singleParityCheckCode ℝ (Fin m),
      u ≠ 0 → 0 < h m p u u)
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = h m p u v) :
    ∃ c > 0, ∀ m, ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h m p u v = c * fisherRao p u v := by
  obtain ⟨c, hc⟩ := exists_eq_smul_fisherRao_of_invariant h hcont hinv
  refine ⟨c, ?_, hc⟩
  have hp : (fun _ : Fin 2 ↦ (2 : ℝ)⁻¹) ∈ openStdSimplex ℝ (Fin 2) :=
    mem_openStdSimplex_iff_sum_eq_one.2 ⟨fun _ ↦ by positivity, by norm_num⟩
  have hu := single_sub_single_mem_singleParityCheckCode (R := ℝ) (0 : Fin 2) 1
  have hu0 : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 :=
    sub_ne_zero.mpr ((Pi.single_left_injective one_ne_zero).ne zero_ne_one)
  have h2 := hpos 2 _ hp _ hu hu0
  rw [hc 2 _ hp _ hu _ hu] at h2
  exact (pos_iff_pos_of_mul_pos h2).2 (fisherRao_self_pos (fun _ ↦ by positivity) hu0)

end Chentsov

end TauCeti
