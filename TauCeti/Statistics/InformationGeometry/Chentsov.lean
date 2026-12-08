/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Statistics.InformationGeometry.Simplex
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Floor.Semifield
import Mathlib.Analysis.SpecificLimits.Basic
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
  (`TauCeti.exists_eq_mul_sum_mul_of_forall_comp_perm`): its matrix in the projected coordinate
  vectors `eᵢ - (1 / n, …, 1 / n)` has one value on the diagonal and one off the diagonal. So the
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
* `TauCeti.exists_eq_mul_sum_mul_of_forall_comp_perm`: the permutation-invariant bilinear forms
  on the vectors of coordinate sum `0`.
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

/-! ### Permutation-invariant bilinear forms on the vectors of coordinate sum zero -/

/-- The permutations of a type act transitively on the ordered pairs of distinct elements. -/
private theorem exists_perm_apply_eq_and_apply_eq {ι : Type*} {i j k l : ι}
    (hij : i ≠ j) (hkl : k ≠ l) : ∃ σ : Equiv.Perm ι, σ i = k ∧ σ j = l := by
  classical
  refine ⟨Equiv.swap (Equiv.swap i k j) l * Equiv.swap i k, ?_, ?_⟩
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ?_ hkl]
    exact fun h ↦ hij ((Equiv.swap i k).injective ((Equiv.swap_apply_left i k).trans h))
  · rw [Equiv.Perm.mul_apply, Equiv.swap_apply_left]

/-- The difference of two coordinate vectors has coordinate sum `0`. -/
private theorem single_sub_single_mem_singleParityCheckCode {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i j : ι) :
    (Pi.single i 1 - Pi.single j 1 : ι → ℝ) ∈ singleParityCheckCode ℝ ι := by
  simp [mem_singleParityCheckCode, sum_sub_distrib]

/-- The difference of two distinct coordinate vectors is not `0`. -/
private theorem single_sub_single_ne_zero {ι : Type*} [DecidableEq ι] {i j : ι} (hij : i ≠ j) :
    (Pi.single i 1 - Pi.single j 1 : ι → ℝ) ≠ 0 := fun h ↦ by
  simpa [Pi.single_apply, hij] using congrFun h i

/-- With at most one coordinate, a vector of coordinate sum `0` is `0`. -/
private theorem eq_zero_of_mem_singleParityCheckCode {ι : Type*} [Fintype ι] [Subsingleton ι]
    {u : ι → ℝ} (hu : u ∈ singleParityCheckCode ℝ ι) : u = 0 := by
  ext i
  rwa [mem_singleParityCheckCode, Fintype.sum_subsingleton _ i] at hu

section Perm

variable {ι : Type*} [Fintype ι]

/-- A double sum against a matrix with the value `α` on the diagonal and `β` off the diagonal:
if `v` has coordinate sum `0`, only the multiple `α - β` of the identity contributes. -/
private theorem sum_sum_mul_mul_eq_sub_mul_sum {u v : ι → ℝ}
    (hv : ∑ i, v i = 0) {g : ι → ι → ℝ} {α β : ℝ} (hdiag : ∀ i, g i i = α)
    (hoff : ∀ i j, i ≠ j → g i j = β) :
    ∑ i, ∑ j, u i * v j * g i j = (α - β) * ∑ i, u i * v i := by
  classical
  have hterm (i j : ι) :
      u i * v j * g i j = u i * v j * β + if i = j then u i * v i * (α - β) else 0 := by
    split_ifs with h
    · subst h
      rw [hdiag]
      ring
    · rw [hoff i j h, add_zero]
  simp only [hterm, sum_add_distrib, sum_ite_eq, mem_univ, ite_true, ← sum_mul, ← mul_sum, hv,
    mul_zero, zero_mul, zero_add]
  ring

/-- **Permutation-invariant bilinear forms on the vectors of coordinate sum zero.** A bilinear
form `B` on `ι → ℝ` with `B (u ∘ σ) (v ∘ σ) = B u v` for every permutation `σ` of `ι` and all
`u`, `v` of coordinate sum `0` is, on these vectors, a multiple of `∑ i, u i * v i`. No symmetry
of `B` is assumed. -/
theorem exists_eq_mul_sum_mul_of_forall_comp_perm (B : LinearMap.BilinForm ℝ (ι → ℝ))
    (hB : ∀ σ : Equiv.Perm ι, ∀ u ∈ singleParityCheckCode ℝ ι, ∀ v ∈ singleParityCheckCode ℝ ι,
      B (u ∘ σ) (v ∘ σ) = B u v) :
    ∃ a : ℝ, ∀ u ∈ singleParityCheckCode ℝ ι, ∀ v ∈ singleParityCheckCode ℝ ι,
      B u v = a * ∑ i, u i * v i := by
  classical
  -- The coordinate vectors, projected to coordinate sum `0`, are permuted by the permutations.
  let f : ι → ι → ℝ := fun i ↦ Pi.single i 1 - fun _ ↦ (Fintype.card ι : ℝ)⁻¹
  have hf (i : ι) : f i ∈ singleParityCheckCode ℝ ι := by
    have : Nonempty ι := ⟨i⟩
    simp [f, mem_singleParityCheckCode, sum_sub_distrib]
  have hfσ (σ : Equiv.Perm ι) (i : ι) : f (σ i) ∘ σ = f i := by
    ext j
    simp [f, Pi.single_apply]
  have hg (σ : Equiv.Perm ι) (i j : ι) : B (f (σ i)) (f (σ j)) = B (f i) (f j) := by
    rw [← hB σ _ (hf _) _ (hf _), hfσ, hfσ]
  have hu (u : ι → ℝ) (hu : u ∈ singleParityCheckCode ℝ ι) : u = ∑ i, u i • f i := by
    ext j
    rw [mem_singleParityCheckCode] at hu
    simp [f, Pi.single_apply, mul_sub, sum_sub_distrib, ← sum_mul, hu]
  have hexp (u v : ι → ℝ) (hu' : u ∈ singleParityCheckCode ℝ ι)
      (hv' : v ∈ singleParityCheckCode ℝ ι) :
      B u v = ∑ i, ∑ j, u i * v j * B (f i) (f j) := by
    conv_lhs => rw [hu u hu', hu v hv']
    simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by ring
  by_cases hne : ∃ i₀ j₀ : ι, i₀ ≠ j₀
  · -- The matrix of `B` in the vectors `f i` has one value on and one value off the diagonal.
    obtain ⟨i₀, j₀, h₀⟩ := hne
    have hdiag (i : ι) : B (f i) (f i) = B (f i₀) (f i₀) := by
      have := hg (Equiv.swap i₀ i) i₀ i₀
      rwa [Equiv.swap_apply_left] at this
    have hoff (i j : ι) (hij : i ≠ j) : B (f i) (f j) = B (f i₀) (f j₀) := by
      obtain ⟨σ, rfl, rfl⟩ := exists_perm_apply_eq_and_apply_eq h₀ hij
      exact hg σ i₀ j₀
    exact ⟨B (f i₀) (f i₀) - B (f i₀) (f j₀), fun u hu' v hv' ↦ by
      rw [hexp u v hu' hv', sum_sum_mul_mul_eq_sub_mul_sum
        ((mem_singleParityCheckCode ℝ ι).1 hv') hdiag hoff]⟩
  · -- With at most one coordinate, a vector of coordinate sum `0` is `0`.
    refine ⟨0, fun u hu' v _ ↦ ?_⟩
    have : Subsingleton ι := ⟨fun i j ↦ by_contra fun h ↦ hne ⟨i, j, h⟩⟩
    simp [eq_zero_of_mem_singleParityCheckCode hu']

end Perm

/-! ### Rational points of the open simplex -/

/-- For positive integers `k i`, the point `(k i / ∑ j, k j)ᵢ` lies in the open simplex. -/
theorem natCast_div_sum_mem_openStdSimplex {ι : Type*} [Fintype ι] [Nonempty ι] {k : ι → ℕ}
    (hk : ∀ i, 0 < k i) : (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) ∈ openStdSimplex ℝ ι := by
  have hN : (0 : ℝ) < (∑ j, k j : ℕ) :=
    Nat.cast_pos.2 (sum_pos (fun i _ ↦ hk i) univ_nonempty)
  refine mem_openStdSimplex_iff_sum_eq_one.2 ⟨fun i ↦ div_pos (Nat.cast_pos.2 (hk i)) hN, ?_⟩
  rw [← sum_div, ← Nat.cast_sum, div_self hN.ne']

/-- **The rational points with positive numerators are dense in the open simplex**: every point
of the open simplex is a limit of points `(k i / ∑ j, k j)ᵢ` with positive integers `k i`. -/
theorem openStdSimplex_subset_closure_natCast_div_sum (ι : Type*) [Fintype ι] :
    openStdSimplex ℝ ι ⊆ closure {p : ι → ℝ | ∃ k : ι → ℕ, (∀ i, 0 < k i) ∧
      p = fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)} := by
  intro p hp
  obtain ⟨hpos, hsum⟩ := mem_openStdSimplex_iff_sum_eq_one.1 hp
  -- Take `k i = ⌊p i * n⌋₊ + 1`; then `k i / n → p i` and `(∑ j, k j) / n → 1`.
  have hy (i : ι) : Tendsto (fun n : ℕ ↦ ((⌊p i * n⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 (p i)) := by
    have h1 := (tendsto_nat_floor_mul_div_atTop (hpos i).le).comp tendsto_natCast_atTop_atTop
    have h2 := h1.add tendsto_one_div_atTop_nhds_zero_nat
    rw [add_zero] at h2
    refine h2.congr fun n ↦ ?_
    simp only [Function.comp_apply]
    push_cast
    ring
  have hs : Tendsto (fun n : ℕ ↦ ∑ j, ((⌊p j * n⌋₊ + 1 : ℕ) : ℝ) / n) atTop (𝓝 1) := by
    rw [← hsum]
    exact tendsto_finsetSum _ fun j _ ↦ hy j
  have hx : Tendsto (fun n : ℕ ↦ fun i ↦
      ((⌊p i * n⌋₊ + 1 : ℕ) : ℝ) / (∑ j, (⌊p j * n⌋₊ + 1) : ℕ)) atTop (𝓝 p) := by
    refine tendsto_pi_nhds.2 fun i ↦ ?_
    have h := (hy i).div hs one_ne_zero
    rw [div_one] at h
    refine h.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn
    simp only [Pi.div_apply]
    rw [← sum_div, div_div_div_cancel_right₀ hn', Nat.cast_sum]
  exact mem_closure_of_tendsto hx
    (Eventually.of_forall fun n : ℕ ↦ ⟨fun i ↦ ⌊p i * n⌋₊ + 1, fun i ↦ Nat.succ_pos _, rfl⟩)

/-! ### The splitting embedding -/

namespace CongruentEmbedding

variable {m : ℕ}

/-- The congruent embedding of `S_m` into `S_N`, `N = ∑ i, k i`, that splits block `i` into
`k i` parts of equal weight `1 / k i`, for positive integers `k i`. -/
def split (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) : CongruentEmbedding m (∑ i, k i) :=
  mk' (fun j ↦ (finSigmaFinEquiv.symm j).1) (fun j ↦ ((k (finSigmaFinEquiv.symm j).1 : ℕ) : ℝ)⁻¹)
    (fun j ↦ inv_pos.2 (Nat.cast_pos.2 (hk _))) fun i ↦ by
      rw [sum_filter, ← Equiv.sum_comp finSigmaFinEquiv, Fintype.sum_sigma]
      have hki : (k i : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk i).ne'
      simp [hki]

/-- The blocks of the splitting embedding. -/
@[simp]
theorem split_block (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) (j : Fin (∑ i, k i)) :
    (split k hk).block j = (finSigmaFinEquiv.symm j).1 :=
  congrFun (mk'_block ..) j

/-- The weights of the splitting embedding. -/
@[simp]
theorem split_q (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) (j : Fin (∑ i, k i)) :
    (split k hk).q j = ((k (finSigmaFinEquiv.symm j).1 : ℕ) : ℝ)⁻¹ :=
  congrFun (mk'_q ..) j

/-- The splitting embedding maps the point `(k i / N)ᵢ` of `S_m`, `N = ∑ j, k j`, to the centre
`(1 / N, …, 1 / N)` of `S_N`. -/
theorem toLinearMap_split_div_sum (k : Fin m → ℕ) (hk : ∀ i, 0 < k i) :
    (split k hk).toLinearMap (fun i ↦ (k i : ℝ) / (∑ j, k j : ℕ)) =
      fun _ ↦ ((∑ j, k j : ℕ) : ℝ)⁻¹ := by
  ext j
  have hkj : (k (finSigmaFinEquiv.symm j).1 : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (hk _).ne'
  rw [toLinearMap_apply, split_block, split_q]
  field_simp

end CongruentEmbedding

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
      rw [eq_zero_of_mem_singleParityCheckCode hu, map_zero, LinearMap.zero_apply, zero_mul]⟩
  have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have hc : (fun _ : Fin n ↦ (n : ℝ)⁻¹) ∈ openStdSimplex ℝ (Fin n) :=
    mem_openStdSimplex_iff_sum_eq_one.2 ⟨fun _ ↦ inv_pos.2 (Nat.cast_pos.2 hn), by simp [hn']⟩
  obtain ⟨a, ha⟩ := exists_eq_mul_sum_mul_of_forall_comp_perm (h n fun _ ↦ (n : ℝ)⁻¹)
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
  · rw [eq_zero_of_mem_singleParityCheckCode hu, map_zero, LinearMap.zero_apply,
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
  have hu0 : u ≠ 0 := single_sub_single_ne_zero (by simp [Fin.ext_iff])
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
    simp [eq_zero_of_mem_singleParityCheckCode hu]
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
  have hu := single_sub_single_mem_singleParityCheckCode (0 : Fin 2) 1
  have hu0 : (Pi.single 0 1 - Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 :=
    single_sub_single_ne_zero zero_ne_one
  have h2 := hpos 2 _ hp _ hu hu0
  rw [hc 2 _ hp _ hu _ hu] at h2
  exact (pos_iff_pos_of_mul_pos h2).2 (fisherRao_self_pos (fun _ ↦ by positivity) hu0)

end Chentsov

end TauCeti
