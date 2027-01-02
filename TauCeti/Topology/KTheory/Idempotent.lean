/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Matrix.Kronecker.Idempotents
public import TauCeti.Topology.KTheory.Ring
public import TauCeti.Topology.KTheory.SerreSwan
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Trivial.Matrix
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.IdempotentComplete

/-!
# Topological `K⁰` and idempotent matrices of continuous functions

Let `X` be a compact normal space, for instance a compact Hausdorff space, and let `𝕜` be `ℝ` or
`ℂ`. An idempotent `n × n` matrix `e` of continuous functions on `X` cuts out of the trivial bundle
of rank `n` the bundle whose fibre over `x` is the column range of `e(x)`. Under the isomorphism
`TauCeti.TopologicalKZero.kZeroEquiv 𝕜 X : K⁰(X) ≃+ K₀(C(X, 𝕜))` the class of this bundle
corresponds to the class of the projective module `e C(X, 𝕜)ⁿ`, which is the class of `e` in the
idempotent picture of `K₀` (`TauCeti.IdempotentMonoid.toKZero`).

Hence pullback, rank and product in `K⁰(X)` can be read from matrices: the pullback along `f` of the
class of `e` is the class of `e ∘ f`, the rank at `x` of the class of `e` is the rank of `e(x)`, and
the product of the classes of two idempotent matrices is the class of their Kronecker product.

## Main results

* `TauCeti.TopologicalKZero.kZeroEquiv_of_split`: if a bundle is a direct summand of a trivial
  bundle, with projection given by the idempotent matrix `e`, its class goes to the class of `e`.
* `TauCeti.TopologicalKZero.exists_split_kZeroEquiv_symm_toKZero_mk`: the class of every idempotent
  matrix comes from a direct summand of a trivial bundle.
* `TauCeti.TopologicalKZero.pullback_kZeroEquiv_symm_toKZero_mk`: the pullback of the class of an
  idempotent matrix.
* `TauCeti.TopologicalKZero.rankHom_kZeroEquiv_symm_toKZero_mk`: the rank of the class of an
  idempotent matrix.
* `TauCeti.TopologicalKZero.kZeroEquiv_symm_toKZero_mk_mul_kZeroEquiv_symm_toKZero_mk`:
  products of classes of idempotent matrices.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4 and Chapter II, §2.1.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter I, §6.
-/

public section

open CategoryTheory Matrix
open scoped Kronecker

namespace TauCeti.TopologicalKZero

open FiniteRankAtlas

universe u v w

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X]
  [NormalSpace X]

/-- If a bundle `B` is a direct summand of the trivial bundle of rank `n`, with projection `r ≫ i`
given by the idempotent matrix `e`, then `TauCeti.TopologicalKZero.kZeroEquiv` sends the class of
`B` to the class of `e`. -/
theorem kZeroEquiv_of_split {n : ℕ} {B : FiniteRankAtlas 𝕜 X} {i : B ⟶ trivial 𝕜 X (.const X n)}
    {r : trivial 𝕜 X (.const X n) ⟶ B} {e : Matrix (Fin n) (Fin n) C(X, 𝕜)}
    (he : IsIdempotentElem e) (hir : i ≫ r = 𝟙 B) (hri : r ≫ i = trivialMatrixHom e) :
    kZeroEquiv 𝕜 X (SplitK0.of B) = IdempotentMonoid.toKZero _ (.mk e he) := by
  rw [kZeroEquiv_of, AddEquiv.symm_apply_eq]
  let θ := eqToIso (finiteProjectiveSectionFunctor_obj_obj 𝕜 X B)
  exact (KZero.splitK0Equiv_toKZero_mk he _
    (θ.toLinearEquiv.trans (Section.equivRangeMulVecLin hir hri))).symm

/-- The class of an idempotent matrix `e` of continuous functions is the class of a direct summand
of a trivial bundle, with projection given by `e`. -/
theorem exists_split_kZeroEquiv_symm_toKZero_mk {n : ℕ} {e : Matrix (Fin n) (Fin n) C(X, 𝕜)}
    (he : IsIdempotentElem e) : ∃ (B : FiniteRankAtlas 𝕜 X) (i : B ⟶ trivial 𝕜 X (.const X n))
      (r : trivial 𝕜 X (.const X n) ⟶ B), i ≫ r = 𝟙 B ∧ r ≫ i = trivialMatrixHom e ∧
        (kZeroEquiv 𝕜 X).symm (IdempotentMonoid.toKZero _ (.mk e he)) = SplitK0.of B := by
  obtain ⟨B, i, r, hir, hri⟩ := exists_split_trivial (trivialMatrixHom e)
    (by rw [← trivialMatrixHom_mul, he.eq])
  exact ⟨B, i, r, hir, hri, (AddEquiv.symm_apply_eq _).2 (kZeroEquiv_of_split he hir hri).symm⟩

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

-- Not `@[simp]`: `TauCeti.IdempotentMonoid.toKZero_mk` rewrites the left-hand side.
/-- The pullback along `f : X → Y` of the class in `K⁰(Y)` of an idempotent matrix `e` of continuous
functions is the class of the matrix of the composites of the entries of `e` with `f`. -/
theorem pullback_kZeroEquiv_symm_toKZero_mk {Y : Type w} [TopologicalSpace Y] [CompactSpace Y]
    [NormalSpace Y] (f : C(X, Y)) {e : Matrix ι ι C(Y, 𝕜)} (he : IsIdempotentElem e) :
    pullback 𝕜 f ((kZeroEquiv 𝕜 Y).symm (IdempotentMonoid.toKZero _ (.mk e he))) =
      (kZeroEquiv 𝕜 X).symm (IdempotentMonoid.toKZero _
        (.mk _ (he.matrix_map (NonUnitalStarRingHom.ofClass
          (ContinuousMap.compStarAlgHom' 𝕜 𝕜 f)).toNonUnitalRingHom))) := by
  let φ := (NonUnitalStarRingHom.ofClass (ContinuousMap.compStarAlgHom' 𝕜 𝕜 f)).toNonUnitalRingHom
  let σ := (Fintype.equivFin ι).symm
  obtain ⟨B, i, r, hir, hri, hB⟩ := exists_split_kZeroEquiv_symm_toKZero_mk
    (idempotentEquivalent_submatrix he σ).isIdempotentElem_right
  have hir' : pullbackMap f i ≫ pullbackMap f r = 𝟙 (B.pullback f) := by
    rw [← pullbackMap_comp, hir, pullbackMap_id]
  have hri' : pullbackMap f r ≫ pullbackMap f i =
      trivialMatrixHom ((e.map φ).submatrix σ σ) := by
    rw [← pullbackMap_comp, hri, pullbackMap_trivialMatrixHom]
    exact congrArg trivialMatrixHom (by ext; simp [φ])
  rw [← IdempotentMonoid.mk_submatrix_equiv e he σ, hB, pullback_of, AddEquiv.eq_symm_apply,
    ← IdempotentMonoid.mk_submatrix_equiv _ (he.matrix_map φ) σ]
  -- The pullback of a trivial bundle is a trivial bundle by unfolding, see `trivialMatrixHom`.
  exact kZeroEquiv_of_split _ hir' hri'

-- Not `@[simp]`: `TauCeti.IdempotentMonoid.toKZero_mk` rewrites the left-hand side.
/-- The rank at `x` of the class in `K⁰(X)` of an idempotent matrix `e` of continuous functions is
the rank of the matrix `e(x)`. -/
theorem rankHom_kZeroEquiv_symm_toKZero_mk {e : Matrix ι ι C(X, 𝕜)} (he : IsIdempotentElem e)
    (x : X) :
    rankHom 𝕜 X ((kZeroEquiv 𝕜 X).symm (IdempotentMonoid.toKZero _ (.mk e he))) x =
      Matrix.rank (e.map (· x)) := by
  let σ := (Fintype.equivFin ι).symm
  obtain ⟨B, i, r, hir, hri, hB⟩ := exists_split_kZeroEquiv_symm_toKZero_mk
    (idempotentEquivalent_submatrix he σ).isIdempotentElem_right
  rw [← IdempotentMonoid.mk_submatrix_equiv e he σ, hB, rankHom_of_apply,
    rank_eq_rank_map_of_split hir hri, ← submatrix_map, Matrix.rank_submatrix]

-- Not `@[simp]`: `TauCeti.IdempotentMonoid.toKZero_mk` rewrites the left-hand side.
/-- The product in `K⁰(X)` of the classes of two idempotent matrices of continuous functions is the
class of their Kronecker product. -/
theorem kZeroEquiv_symm_toKZero_mk_mul_kZeroEquiv_symm_toKZero_mk {e : Matrix ι ι C(X, 𝕜)}
    {f : Matrix κ κ C(X, 𝕜)} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    (kZeroEquiv 𝕜 X).symm (IdempotentMonoid.toKZero _ (.mk e he)) *
        (kZeroEquiv 𝕜 X).symm (IdempotentMonoid.toKZero _ (.mk f hf)) =
      (kZeroEquiv 𝕜 X).symm (IdempotentMonoid.toKZero _ (.mk (e ⊗ₖ f) (he.kronecker hf))) := by
  let σ := (Fintype.equivFin ι).symm
  let τ := (Fintype.equivFin κ).symm
  obtain ⟨B, i, r, hir, hri, hB⟩ := exists_split_kZeroEquiv_symm_toKZero_mk
    (idempotentEquivalent_submatrix he σ).isIdempotentElem_right
  obtain ⟨D, j, s, hjs, hsj, hD⟩ := exists_split_kZeroEquiv_symm_toKZero_mk
    (idempotentEquivalent_submatrix hf τ).isIdempotentElem_right
  obtain ⟨k, t, hkt, htk⟩ := exists_split_tensor hir hri hjs hsj
  let ρ := finProdFinEquiv.symm.trans (σ.prodCongr τ)
  have hρ : reindex finProdFinEquiv finProdFinEquiv (e.submatrix σ σ ⊗ₖ f.submatrix τ τ) =
      (e ⊗ₖ f).submatrix ρ ρ := by
    rw [reindex_apply, kroneckerMap_submatrix_submatrix, submatrix_submatrix, Equiv.coe_trans,
      Equiv.prodCongr_apply]
  rw [← IdempotentMonoid.mk_submatrix_equiv e he σ, ← IdempotentMonoid.mk_submatrix_equiv f hf τ,
    hB, hD, ← of_tensor, AddEquiv.eq_symm_apply,
    ← IdempotentMonoid.mk_submatrix_equiv _ (he.kronecker hf) ρ]
  exact kZeroEquiv_of_split _ hkt (htk.trans (congrArg trivialMatrixHom hρ))

end TauCeti.TopologicalKZero
