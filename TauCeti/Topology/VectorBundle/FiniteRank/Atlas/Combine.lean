/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Basic
public import TauCeti.Topology.VectorBundle.FiniteRank.Pullback
public import TauCeti.Topology.VectorBundle.Core.Congr
public import TauCeti.Topology.VectorBundle.Core.LocallyConstant

/-!
# Combining variable-rank bundle atlases stratum by stratum

A construction `combine` of finite-rank bundle cores over a common base, whose rank is `op` of the
ranks of its two inputs, extends to variable-rank bundle atlases `A` and `D`: the Whitney sum
(`op = (· + ·)`) and the tensor product (`op = (· * ·)`) arise this way. The combined atlas has a
locally constant rank `r` with `r x = op (A.rank x) (D.rank x)`. On the stratum of `X` where `r`
takes the value `n`, the ranks of `A` and `D` may still vary, but only between clopen pieces,
recorded by the locally constant map `FiniteRankAtlas.rankSplit`. On the piece where they are
`(p, q)`, `FiniteRankAtlas.combinePieceCore` applies `combine` to the pullbacks of the stratum cores
`A.stratumCore p` and `D.stratumCore q` along `FiniteRankAtlas.rankInclusionLeft` and
`FiniteRankAtlas.rankInclusionRight`. `FiniteRankAtlas.combineStratumCore` transports the model of
every piece to `Fin n → 𝕜` and glues the pieces by `IsLocallyConstant.pointIndexedVectorBundleCore`.
Every point of the stratum is its own preferred chart index
(`FiniteRankAtlas.indexAt_combineStratumCore`), so these cores are the charts of a variable-rank
atlas.

## Main definitions

* `FiniteRankAtlas.rankSplit`: the pair of ranks of `A` and `D` on a stratum of `r`.
* `FiniteRankAtlas.combinePieceCore`: the construction `combine` on the piece of a stratum where
  the pair of ranks is fixed.
* `FiniteRankAtlas.combineStratumCore`: the glued core on a stratum of `r`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), §1.2.
-/

public section

open Bundle

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]
  {op : ℕ → ℕ → ℕ} {A D : FiniteRankAtlas 𝕜 X} {r : LocallyConstant X ℕ}
  (hr : ∀ x, r x = op (A.rank x) (D.rank x))

/-- On the rank-`n` stratum of `r`, the pair of ranks of `A` and `D`, where
`r x = op (A.rank x) (D.rank x)`. -/
-- The definitions of this file are exposed: the continuity criteria and chart computations of the
-- combined atlases read the pieces of the glued cores.
@[expose] def rankSplit (n : ℕ) (x : {x : X // r x = n}) : {pq : ℕ × ℕ // op pq.1 pq.2 = n} :=
  ⟨(A.rank x.val, D.rank x.val), (hr x.val).symm.trans x.property⟩

/-- The pair of ranks of `A` and `D` is locally constant on every stratum of `r`. -/
theorem isLocallyConstant_rankSplit (n : ℕ) : IsLocallyConstant (rankSplit hr n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [((A.rank.isLocallyConstant.comp_continuous continuous_subtypeVal).prodMk
    (D.rank.isLocallyConstant.comp_continuous continuous_subtypeVal)).eventually_eq x] with y hy
  exact Subtype.ext hy

/-- The inclusion of the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are
`pq` into the stratum of `A` of rank `pq.1`. -/
@[expose] def rankInclusionLeft (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    C({x : {x : X // r x = n} // rankSplit hr n x = pq}, {z : X // A.rank z = pq.val.1}) :=
  ⟨fun x ↦ ⟨x.val.val, congrArg (fun u : {pq : ℕ × ℕ // op pq.1 pq.2 = n} ↦ u.val.1) x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

/-- The inclusion of the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are
`pq` into the stratum of `D` of rank `pq.2`. -/
@[expose] def rankInclusionRight (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    C({x : {x : X // r x = n} // rankSplit hr n x = pq}, {z : X // D.rank z = pq.val.2}) :=
  ⟨fun x ↦ ⟨x.val.val, congrArg (fun u : {pq : ℕ × ℕ // op pq.1 pq.2 = n} ↦ u.val.2) x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

variable (combine : ∀ {S : Type u} [TopologicalSpace S],
  FiniteRankBundleCore 𝕜 S → FiniteRankBundleCore 𝕜 S → FiniteRankBundleCore 𝕜 S)

/-- On the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are `pq`, the
construction `combine` applied to the pullbacks of the stratum cores of `A` and `D` of these
ranks. -/
@[expose] def combinePieceCore (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    FiniteRankBundleCore 𝕜 {x : {x : X // r x = n} // rankSplit hr n x = pq} :=
  combine ((A.stratumCore pq.val.1).pullback (rankInclusionLeft hr n pq))
    ((D.stratumCore pq.val.2).pullback (rankInclusionRight hr n pq))

/-- When `combine` has rank `op` of the ranks of its inputs, every piece of the rank-`n` stratum of
`r` has rank `n`. -/
theorem rank_combinePieceCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    (combinePieceCore hr combine n pq).rank = n :=
  (rank_combine _ _).trans pq.property

/-- The core of the combination of `A` and `D` on the rank-`n` stratum of `r`: the pieces
`FiniteRankAtlas.combinePieceCore`, with their models transported to `Fin n → 𝕜`, glued along the
locally constant pair of ranks. -/
@[expose] noncomputable def combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) : VectorBundleCore 𝕜 {x : X // r x = n} (Fin n → 𝕜) {x : X // r x = n} :=
  (isLocallyConstant_rankSplit hr n).pointIndexedVectorBundleCore fun pq ↦
    (combinePieceCore hr combine n pq).core.congrModel
      (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin n ↦ 𝕜)
        (finCongr (rank_combinePieceCore hr combine rank_combine n pq)))

/-- Every point of a stratum of `r` is its own preferred chart index in
`FiniteRankAtlas.combineStratumCore`. -/
@[simp] theorem indexAt_combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (x : {x : X // r x = n}) :
    (combineStratumCore hr combine rank_combine n).indexAt x = x :=
  (isLocallyConstant_rankSplit hr n).indexAt_pointIndexedVectorBundleCore _
    (fun pq y ↦ ((combinePieceCore hr combine n pq).core.indexAt_congrModel _ y).trans
      ((combinePieceCore hr combine n pq).indexAt_eq y)) x

end TauCeti.FiniteRankAtlas
