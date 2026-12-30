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
* The Fisher–Rao form is nonzero on the tangent space at the centre of `S_2`. Splitting
  each of its two coordinates into `N` equal parts therefore gives `a (2 * N) = a 2` for
  every positive `N`. For positive integers `kᵢ` with sum `N`, use
  `TauCeti.CongruentEmbedding.split` to split coordinate `i` into `2 * kᵢ` equal parts.
  This sends `(k₁ / N, …, k_m / N)` to the centre of `S_{2N}`
  (`TauCeti.CongruentEmbedding.toLinearMap_split_div_sum`). By invariance, the form at
  the original point is `a 2` times the Fisher–Rao form.
* The points `(k₁ / N, …, k_m / N)` lie in `S_m`
  (`TauCeti.natCast_div_sum_mem_openStdSimplex`) and are dense in it
  (`TauCeti.openStdSimplex_subset_closure_natCast_div_sum`), and both sides are continuous in the
  base point.

## Main results

* `TauCeti.eq_mul_of_invariant_of_eq_mul_const` proves the splitting, comparison and density
  steps for invariant scalar families on tuples of tangent vectors. Both the Fisher–Rao and
  Amari–Chentsov uniqueness theorems use this result.
* `TauCeti.exists_eq_smul_fisherRao_of_invariant`: Čencov's theorem for bilinear forms.
* `TauCeti.exists_pos_eq_smul_fisherRao_of_invariant_metric`: the constant is positive for forms
  that are positive definite on the tangent spaces.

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

/-- Two continuous scalar families on tuples of tangent vectors, invariant under congruent
embeddings and proportional at each centre with a positive number of coordinates, are proportional
everywhere provided the second family is nonzero on some tangent tuple at one such centre.
The factor at that centre works in every dimension. -/
theorem eq_mul_of_invariant_of_eq_mul_const {κ : Type*}
    (H G : ∀ m : ℕ, (Fin m → ℝ) → (κ → Fin m → ℝ) → ℝ)
    (hH : ∀ m (u : κ → Fin m → ℝ), (∀ i, u i ∈ singleParityCheckCode ℝ (Fin m)) →
      ContinuousOn (fun p ↦ H m p u) (openStdSimplex ℝ (Fin m)))
    (hG : ∀ m (u : κ → Fin m → ℝ), (∀ i, u i ∈ singleParityCheckCode ℝ (Fin m)) →
      ContinuousOn (fun p ↦ G m p u) (openStdSimplex ℝ (Fin m)))
    (hIH : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u : κ → Fin m → ℝ, (∀ i, u i ∈ singleParityCheckCode ℝ (Fin m)) →
        H n (e.toLinearMap p) (fun i ↦ e.toLinearMap (u i)) = H m p u)
    (hIG : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u : κ → Fin m → ℝ, (∀ i, u i ∈ singleParityCheckCode ℝ (Fin m)) →
        G n (e.toLinearMap p) (fun i ↦ e.toLinearMap (u i)) = G m p u)
    {a : ℕ → ℝ} (ha : ∀ n, 0 < n → ∀ u : κ → Fin n → ℝ,
      (∀ i, u i ∈ singleParityCheckCode ℝ (Fin n)) →
      H n (fun _ ↦ (n : ℝ)⁻¹) u = a n * G n (fun _ ↦ (n : ℝ)⁻¹) u)
    {r : ℕ} (hr : 0 < r) {v : κ → Fin r → ℝ} (hv : ∀ i, v i ∈ singleParityCheckCode ℝ (Fin r))
    (hne : G r (fun _ ↦ (r : ℝ)⁻¹) v ≠ 0)
    (m : ℕ) (p : Fin m → ℝ) (hp : p ∈ openStdSimplex ℝ (Fin m))
    (u : κ → Fin m → ℝ) (hu : ∀ i, u i ∈ singleParityCheckCode ℝ (Fin m)) :
    H m p u = a r * G m p u := by
  -- Splitting takes rational points to centres.
  have split {n : ℕ} [NeZero n] (k : Fin n → ℕ) (hk : ∀ i, 0 < k i)
      (x : κ → Fin n → ℝ) (hx : ∀ i, x i ∈ singleParityCheckCode ℝ (Fin n)) :
      H n (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) x =
        a (∑ j, k j) * G n (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) x := by
    let e := CongruentEmbedding.split k hk
    have hq := natCast_div_sum_mem_openStdSimplex (R := ℝ) hk
    rw [← hIH n _ e _ hq x hx, ← hIG n _ e _ hq x hx]
    unfold e
    rw [CongruentEmbedding.toLinearMap_split_div_sum]
    exact ha _ (sum_pos (fun j _ ↦ hk j) univ_nonempty) _ fun i ↦
      e.toLinearMap_mem_singleParityCheckCode (hx i)
  -- Equal blocks compare the centre in dimension r with every multiple of r.
  have : NeZero r := ⟨hr.ne'⟩
  have hc (N : ℕ) (hN : 0 < N) : a (r * N) = a r := by
    have hq : (fun _ : Fin r ↦ (N : ℝ) / (∑ _ : Fin r, N : ℕ)) = fun _ ↦ (r : ℝ)⁻¹ := by
      funext _
      rw [show ∑ _ : Fin r, N = r * N by simp, Nat.cast_mul]
      field_simp
    have he := split (fun _ : Fin r ↦ N) (fun _ ↦ hN) v hv
    rw [hq, ha r hr v hv, show ∑ _ : Fin r, N = r * N by simp] at he
    exact mul_right_cancel₀ hne he.symm
  have : NeZero m := ⟨by
    rintro rfl
    simpa using (mem_openStdSimplex_iff_sum_eq_one.mp hp).2⟩
  refine Set.EqOn.of_subset_closure (f := fun q ↦ H m q u) (g := fun q ↦ a r * G m q u)
    ?_ (hH m u hu) ((hG m u hu).const_mul _) ?_
    (openStdSimplex_subset_closure_natCast_div_sum (Fin m)) hp
  · rintro _ ⟨k, hk, rfl⟩
    have hN : 0 < ∑ j, k j := sum_pos (fun j _ ↦ hk j) univ_nonempty
    have he := split (fun i ↦ r * k i) (fun i ↦ Nat.mul_pos hr (hk i)) u hu
    simpa only [← mul_sum, hc _ hN, Nat.cast_mul,
      mul_div_mul_left _ _ (Nat.cast_ne_zero.2 hr.ne' : (r : ℝ) ≠ 0)] using he
  · rintro _ ⟨k, hk, rfl⟩
    exact natCast_div_sum_mem_openStdSimplex hk

section Chentsov

variable (h : (m : ℕ) → (Fin m → ℝ) → LinearMap.BilinForm ℝ (Fin m → ℝ))

/-- At the centre of `S_n` an invariant family of bilinear forms is a multiple of the Fisher–Rao
form on tangent vectors: the form at the centre is invariant under the permutations. -/
private theorem exists_eq_mul_fisherRao_const
    (hinv : ∀ m n (e : CongruentEmbedding m n), ∀ p ∈ openStdSimplex ℝ (Fin m),
      ∀ u ∈ singleParityCheckCode ℝ (Fin m), ∀ v ∈ singleParityCheckCode ℝ (Fin m),
        h n (e.toLinearMap p) (e.toLinearMap u) (e.toLinearMap v) = h m p u v)
    (n : ℕ) (hn : 0 < n) :
    ∃ a : ℝ, ∀ u ∈ singleParityCheckCode ℝ (Fin n), ∀ v ∈ singleParityCheckCode ℝ (Fin n),
      h n (fun _ ↦ (n : ℝ)⁻¹) u v = a * fisherRao (fun _ ↦ (n : ℝ)⁻¹) u v := by
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have : NeZero n := ⟨hn.ne'⟩
  have hc := inv_natCast_mem_openStdSimplex (R := ℝ) (ι := Fin n)
  rw [Fintype.card_fin] at hc
  obtain ⟨a, ha⟩ := (h n fun _ ↦ (n : ℝ)⁻¹).exists_eq_mul_sum_mul_of_forall_comp_perm
    (fun _ ↦ by simpa only [Fintype.card_fin] using hn'.isUnit) fun σ u hu v hv ↦ by
      simpa only [CongruentEmbedding.toLinearMap_ofPerm_apply, Function.comp_def] using
        hinv n n (CongruentEmbedding.ofPerm σ) _ hc u hu v hv
  refine ⟨a / n, fun u hu v hv ↦ ?_⟩
  rw [ha u hu v hv, fisherRao_def]
  simp only [div_inv_eq_mul, ← sum_mul]
  field_simp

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
  choose! a ha using exists_eq_mul_fisherRao_const h hinv
  have hx := single_sub_single_mem_singleParityCheckCode (R := ℝ) (0 : Fin 2) 1
  have hx0 : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 :=
    sub_ne_zero.mpr ((Pi.single_left_injective one_ne_zero).ne zero_ne_one)
  refine ⟨a 2, fun m p hp u hu v hv ↦ ?_⟩
  exact eq_mul_of_invariant_of_eq_mul_const (κ := Fin 2)
    (fun n q x ↦ h n q (x 0) (x 1)) (fun _ q x ↦ fisherRao q (x 0) (x 1))
    (fun n x hx ↦ hcont n _ (hx 0) _ (hx 1)) (fun _ _ _ ↦ continuousOn_fisherRao _ _)
    (fun n l e q hq x hx ↦ hinv n l e q hq _ (hx 0) _ (hx 1))
    (fun _ _ e _ _ _ _ ↦ fisherRao_congruentEmbedding e _ _ _)
    (a := a) (fun n hn x hx ↦ ha n hn _ (hx 0) _ (hx 1)) two_pos (v := fun _ ↦ _) (fun _ ↦ hx)
    (fisherRao_self_pos (fun _ ↦ by positivity) hx0).ne' m p hp ![u, v]
    (by intro i; fin_cases i <;> assumption)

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
  have hp := inv_natCast_mem_openStdSimplex (R := ℝ) (ι := Fin 2)
  have hu := single_sub_single_mem_singleParityCheckCode (R := ℝ) (0 : Fin 2) 1
  have hu0 : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 :=
    sub_ne_zero.mpr ((Pi.single_left_injective one_ne_zero).ne zero_ne_one)
  have h2 := hpos 2 _ hp _ hu hu0
  rw [hc 2 _ hp _ hu _ hu] at h2
  exact (pos_iff_pos_of_mul_pos h2).2 (fisherRao_self_pos (fun _ ↦ by positivity) hu0)

end Chentsov

end TauCeti
