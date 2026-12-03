/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Grassmannian.StarProjection.Action

/-!
# Orthogonal families of lines in the projection-form Grassmannian

Let `E` be an inner product space over `𝕜 = ℝ` or `ℂ`, with its lines recorded by their
orthogonal projectors, the points of the Grassmannian `G(E, 1)` in projection form
(`Euclidean.grassmannian 𝕜 E 1`). This file studies families `L : ι → G(E, 1)` of pairwise
orthogonal lines (`Euclidean.grassmannian.orthogonalLines 𝕜 E ι`). The unitary group of `E` acts
on them pointwise, `(u • L) i = u • L i`.

When `ι` has as many elements as the dimension of `E`, such a family is an orthogonal
decomposition `E = ⨁ᵢ Lᵢ` into lines. For `ι = Fin n` it is the same as a complete flag
`0 ⊂ V₁ ⊂ ⋯ ⊂ Vₙ = E`, with `Vₖ = L₀ ⊕ ⋯ ⊕ Lₖ₋₁` and `Lₖ = Vₖ₊₁ ⊖ Vₖ`; this is the unitary
model of the full flag manifold `U(n) / Tⁿ`. In that case:

* **Orthonormal frames.** The lines of a family are spanned by the vectors of an orthonormal
  family (`Euclidean.grassmannian.exists_orthonormal_eq_spanLine`), and conversely the lines
  spanned by an orthonormal family are pairwise orthogonal
  (`Euclidean.grassmannian.spanLine_mem_orthogonalLines`).
* **Transitivity.** The unitary group of a finite-dimensional `E` acts transitively on the
  orthogonal decompositions into `dim E` lines
  (`Euclidean.grassmannian.exists_unitary_smul_eq_of_mem_orthogonalLines`): a unitary carries one
  orthonormal basis to another.
* **Spectral determination.** For pairwise distinct scalars `cᵢ`, the operator `∑ᵢ cᵢ Πᵢ` built
  from the projectors `Πᵢ` of the lines determines the decomposition
  (`Euclidean.grassmannian.eq_of_sum_smul_eq_sum_smul`): the line `Lⱼ` is its `cⱼ`-eigenspace.

These are the facts behind the identification of the regular coadjoint orbits of `U(n)` with the
full flag manifold.

## Main definitions

* `Euclidean.grassmannian.orthogonalLines 𝕜 E ι`: the families of pairwise orthogonal lines of `E`
  indexed by `ι`, as a set invariant under the unitary group of `E`.

## Main results

* `Euclidean.grassmannian.exists_unitary_smul_eq_of_mem_orthogonalLines`: transitivity of the
  unitary group on orthogonal decompositions into lines.
* `Euclidean.grassmannian.eq_of_sum_smul_eq_sum_smul`: an orthogonal decomposition into lines is
  determined by any combination of its projectors with distinct coefficients.

## References

* V. Guillemin and S. Sternberg, *Symplectic Techniques in Physics*, Cambridge University Press,
  1984, Section 26 (flag manifolds as coadjoint orbits of `U(n)`).
-/

public section

noncomputable section

open Module Submodule

open scoped InnerProductSpace

namespace Euclidean

namespace grassmannian

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [CompleteSpace E] {ι : Type*}

variable (𝕜 E ι) in
/-- The families `L : ι → G(E, 1)` of pairwise orthogonal lines of `E`, as a set invariant under
the unitary group of `E` acting pointwise. When `ι` has `dim E` elements, these are the orthogonal
decompositions `E = ⨁ᵢ Lᵢ` into lines; for `ι = Fin n` they correspond to the complete flags of `E`
through the partial sums `L₀ ⊕ ⋯ ⊕ Lₖ₋₁`. -/
def orthogonalLines : SubMulAction (unitary (E →L[𝕜] E)) (ι → grassmannian 𝕜 E 1) where
  carrier := {L | Pairwise fun i j ↦ (L i : E →L[𝕜] E).range ⟂ (L j : E →L[𝕜] E).range}
  smul_mem' u L hL i j hij := by
    simp only [Pi.smul_apply, range_coe_smul]
    exact (hL hij).map (Unitary.linearIsometryEquiv u).toLinearIsometry

/-- A family of lines lies in `orthogonalLines 𝕜 E ι` when its lines are pairwise orthogonal. -/
theorem mem_orthogonalLines_iff {L : ι → grassmannian 𝕜 E 1} :
    L ∈ orthogonalLines 𝕜 E ι ↔
      Pairwise fun i j ↦ (L i : E →L[𝕜] E).range ⟂ (L j : E →L[𝕜] E).range :=
  Iff.rfl

/-- **The lines of an orthonormal family are pairwise orthogonal.** -/
theorem spanLine_mem_orthogonalLines {v : ι → E} (hv : Orthonormal 𝕜 v) :
    (fun i ↦ spanLine 𝕜 (v i) (hv.ne_zero i)) ∈ orthogonalLines 𝕜 E ι := by
  intro i j hij
  simp only [range_coe_spanLine]
  exact isOrtho_span.2 fun x hx y hy ↦ by
    rw [Set.mem_singleton_iff] at hx hy
    subst hx hy
    exact hv.2 hij

/-- **The lines of a family of pairwise orthogonal lines are spanned by an orthonormal family.** -/
theorem exists_orthonormal_eq_spanLine {L : ι → grassmannian 𝕜 E 1}
    (hL : L ∈ orthogonalLines 𝕜 E ι) :
    ∃ (v : ι → E) (hv : Orthonormal 𝕜 v), L = fun i ↦ spanLine 𝕜 (v i) (hv.ne_zero i) := by
  choose v hv0 hv1 hvL using fun i ↦ exists_norm_eq_one_eq_spanLine (L i)
  have hv : Orthonormal 𝕜 v := by
    refine ⟨hv1, fun i j hij ↦ ?_⟩
    have h : (L i : E →L[𝕜] E).range ⟂ (L j : E →L[𝕜] E).range := hL hij
    rw [hvL i, hvL j, range_coe_spanLine, range_coe_spanLine] at h
    exact h.inner_eq (mem_span_singleton_self _) (mem_span_singleton_self _)
  exact ⟨v, hv, funext hvL⟩

variable [Fintype ι] [FiniteDimensional 𝕜 E]

/-- **The unitary group acts transitively on the orthogonal decompositions of `E` into `dim E`
lines**: a unitary carries an orthonormal basis spanning the lines of one decomposition onto one
spanning the lines of the other. -/
theorem exists_unitary_smul_eq_of_mem_orthogonalLines (hι : Fintype.card ι = finrank 𝕜 E)
    {L L' : ι → grassmannian 𝕜 E 1} (hL : L ∈ orthogonalLines 𝕜 E ι)
    (hL' : L' ∈ orthogonalLines 𝕜 E ι) : ∃ u : unitary (E →L[𝕜] E), u • L = L' := by
  classical
  obtain ⟨v, hv, rfl⟩ := exists_orthonormal_eq_spanLine hL
  obtain ⟨v', hv', rfl⟩ := exists_orthonormal_eq_spanLine hL'
  -- The orthonormal families `v` and `v'` of `dim E` vectors are orthonormal bases, and the
  -- unitary sending `b i = v i` to `b' i = v' i` moves `L` to `L'`.
  let b := OrthonormalBasis.mk hv (hv.linearIndependent.span_eq_top_of_card_eq_finrank' hι).ge
  let b' := OrthonormalBasis.mk hv' (hv'.linearIndependent.span_eq_top_of_card_eq_finrank' hι).ge
  refine ⟨Unitary.linearIsometryEquiv.symm (b.repr.trans b'.repr.symm), funext fun i ↦ ?_⟩
  rw [Pi.smul_apply, smul_spanLine]
  congr 1
  have hb : ⇑b = v := OrthonormalBasis.coe_mk _ _
  have hb' : ⇑b' = v' := OrthonormalBasis.coe_mk _ _
  rw [Unitary.coe_symm_linearIsometryEquiv_apply, ← hb, ← hb']
  simp [b.repr_self, b'.repr_symm_single]

/-- One inclusion behind `Euclidean.grassmannian.eq_of_sum_smul_eq_sum_smul`: if the
combinations of the projectors of two orthonormal bases with the same distinct coefficients agree,
then each vector of the first basis lies on the corresponding line of the second. -/
private theorem mem_span_singleton_of_sum_smul_eq {v w : ι → E} (hv : Orthonormal 𝕜 v)
    (hw : Orthonormal 𝕜 w) (hι : Fintype.card ι = finrank 𝕜 E) {c : ι → 𝕜}
    (hc : Function.Injective c)
    (h : ∑ i, c i • (spanLine 𝕜 (v i) (hv.ne_zero i) : E →L[𝕜] E) =
      ∑ i, c i • (spanLine 𝕜 (w i) (hw.ne_zero i) : E →L[𝕜] E)) (j : ι) :
    v j ∈ 𝕜 ∙ w j := by
  classical
  -- Pairing `(∑ cᵢ Πᵢ) vⱼ` with `w k` in both forms gives `cⱼ ⟪w k, vⱼ⟫ = c k ⟪w k, vⱼ⟫`.
  have hk (k : ι) (hk : k ≠ j) : ⟪w k, v j⟫_𝕜 = 0 := by
    have h' := congrArg (fun T : E →L[𝕜] E ↦ ⟪w k, T (v j)⟫_𝕜) h
    simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply,
      coe_spanLine_of_norm_eq_one _ (hv.1 _), coe_spanLine_of_norm_eq_one _ (hw.1 _),
      InnerProductSpace.rankOne_apply, inner_sum, inner_smul_right] at h'
    simp only [orthonormal_iff_ite.1 hv, orthonormal_iff_ite.1 hw, ite_mul, one_mul, zero_mul,
      mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ,
      ite_true] at h'
    have : (c j - c k) * ⟪w k, v j⟫_𝕜 = 0 := by linear_combination h'
    exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 (hc.ne hk.symm))
  -- Expanding `vⱼ` in the basis `w`, only the `j`-th coefficient survives.
  let b := OrthonormalBasis.mk hw (hw.linearIndependent.span_eq_top_of_card_eq_finrank' hι).ge
  have hb : ⇑b = w := OrthonormalBasis.coe_mk _ _
  have hexp := b.sum_repr' (v j)
  rw [hb, Finset.sum_eq_single j (fun k _ hkj ↦ by rw [hk k hkj, zero_smul])
    (by simp)] at hexp
  rw [← hexp]
  exact smul_mem _ _ (mem_span_singleton_self _)

/-- **An orthogonal decomposition into lines is determined by a combination of its projectors with
distinct coefficients**: if `∑ᵢ cᵢ Πᵢ = ∑ᵢ cᵢ Πᵢ'` for two orthogonal decompositions of `E` into
`dim E` lines and pairwise distinct `cᵢ`, the decompositions agree. The line `Lⱼ` is the
`cⱼ`-eigenspace of `∑ᵢ cᵢ Πᵢ`. -/
theorem eq_of_sum_smul_eq_sum_smul (hι : Fintype.card ι = finrank 𝕜 E)
    {L L' : ι → grassmannian 𝕜 E 1} (hL : L ∈ orthogonalLines 𝕜 E ι)
    (hL' : L' ∈ orthogonalLines 𝕜 E ι) {c : ι → 𝕜} (hc : Function.Injective c)
    (h : ∑ i, c i • (L i : E →L[𝕜] E) = ∑ i, c i • (L' i : E →L[𝕜] E)) : L = L' := by
  obtain ⟨v, hv, rfl⟩ := exists_orthonormal_eq_spanLine hL
  obtain ⟨w, hw, rfl⟩ := exists_orthonormal_eq_spanLine hL'
  refine funext fun j ↦ ext_range ?_
  simp only [range_coe_spanLine]
  refine le_antisymm ?_ ?_
  · exact (span_singleton_le_iff_mem _ _).2 (mem_span_singleton_of_sum_smul_eq hv hw hι hc h j)
  · exact (span_singleton_le_iff_mem _ _).2
      (mem_span_singleton_of_sum_smul_eq hw hv hι hc h.symm j)

end grassmannian

end Euclidean
