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

## Main results

* `FiniteRankAtlas.coordChange_combineStratumCore`: on a piece, the transitions of the glued core
  are those of `combine` of the pulled-back stratum cores, transported along `finCongr`.
* `FiniteRankAtlas.continuous_mk_combineStratumCore_iff`: a map into the glued core is continuous
  if and only if it is continuous into `combine` of the pulled-back stratum cores on every piece.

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
def rankSplit (n : ℕ) (x : {x : X // r x = n}) : {pq : ℕ × ℕ // op pq.1 pq.2 = n} :=
  ⟨(A.rank x.val, D.rank x.val), (hr x.val).symm.trans x.property⟩

/-- The pair `FiniteRankAtlas.rankSplit` at a point is the pair of ranks of `A` and `D` there. -/
@[simp] theorem coe_rankSplit (n : ℕ) (x : {x : X // r x = n}) :
    (rankSplit hr n x : ℕ × ℕ) = (A.rank x.val, D.rank x.val) := (rfl)

/-- The pair of ranks of `A` and `D` is locally constant on every stratum of `r`. -/
theorem isLocallyConstant_rankSplit (n : ℕ) : IsLocallyConstant (rankSplit hr n) := by
  refine (IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ ?_
  filter_upwards [((A.rank.isLocallyConstant.comp_continuous continuous_subtypeVal).prodMk
    (D.rank.isLocallyConstant.comp_continuous continuous_subtypeVal)).eventually_eq x] with y hy
  exact Subtype.ext hy

/-- The inclusion of the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are
`pq` into the stratum of `A` of rank `pq.1`. -/
def rankInclusionLeft (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    C({x : {x : X // r x = n} // rankSplit hr n x = pq}, {z : X // A.rank z = pq.val.1}) :=
  ⟨fun x ↦ ⟨x.val.val, congrArg (fun u : {pq : ℕ × ℕ // op pq.1 pq.2 = n} ↦ u.val.1) x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

/-- `FiniteRankAtlas.rankInclusionLeft` does not move the underlying point of `X`. -/
@[simp] theorem coe_rankInclusionLeft_apply (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n})
    (x : {x : {x : X // r x = n} // rankSplit hr n x = pq}) :
    (rankInclusionLeft hr n pq x : X) = x.val.val := (rfl)

/-- The inclusion of the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are
`pq` into the stratum of `D` of rank `pq.2`. -/
def rankInclusionRight (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    C({x : {x : X // r x = n} // rankSplit hr n x = pq}, {z : X // D.rank z = pq.val.2}) :=
  ⟨fun x ↦ ⟨x.val.val, congrArg (fun u : {pq : ℕ × ℕ // op pq.1 pq.2 = n} ↦ u.val.2) x.property⟩,
    (continuous_subtypeVal.comp continuous_subtypeVal).subtype_mk _⟩

/-- `FiniteRankAtlas.rankInclusionRight` does not move the underlying point of `X`. -/
@[simp] theorem coe_rankInclusionRight_apply (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n})
    (x : {x : {x : X // r x = n} // rankSplit hr n x = pq}) :
    (rankInclusionRight hr n pq x : X) = x.val.val := (rfl)

variable (combine : ∀ {S : Type u} [TopologicalSpace S],
  FiniteRankBundleCore 𝕜 S → FiniteRankBundleCore 𝕜 S → FiniteRankBundleCore 𝕜 S)

/-- On the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are `pq`, the
construction `combine` applied to the pullbacks of the stratum cores of `A` and `D` of these
ranks. -/
def combinePieceCore (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    FiniteRankBundleCore 𝕜 {x : {x : X // r x = n} // rankSplit hr n x = pq} :=
  combine ((A.stratumCore pq.val.1).pullback (rankInclusionLeft hr n pq))
    ((D.stratumCore pq.val.2).pullback (rankInclusionRight hr n pq))

/-- `FiniteRankAtlas.combinePieceCore` is `combine` applied to the pulled-back stratum cores. -/
theorem combinePieceCore_def (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n}) :
    combinePieceCore hr combine n pq =
      combine ((A.stratumCore pq.val.1).pullback (rankInclusionLeft hr n pq))
        ((D.stratumCore pq.val.2).pullback (rankInclusionRight hr n pq)) := (rfl)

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
noncomputable def combineStratumCore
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

/-- On the piece of the rank-`n` stratum of `r` where the ranks of `A` and `D` are `pq`, the
transitions of `FiniteRankAtlas.combineStratumCore` are those of `combine` applied to the
pulled-back stratum cores of `A` and `D`, transported to `Fin n → 𝕜` along `finCongr`. -/
theorem coordChange_combineStratumCore
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) (pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n})
    (i j x : {x : {x : X // r x = n} // rankSplit hr n x = pq}) :
    (combineStratumCore hr combine rank_combine n).coordChange i.val j.val x.val =
      (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin n ↦ 𝕜)
          (finCongr ((rank_combine _ _).trans pq.property))).arrowCongr
        (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin n ↦ 𝕜)
          (finCongr ((rank_combine _ _).trans pq.property)))
        ((combine ((A.stratumCore pq.val.1).pullback (rankInclusionLeft hr n pq))
          ((D.stratumCore pq.val.2).pullback (rankInclusionRight hr n pq))).core.coordChange
            i j x) :=
  ((isLocallyConstant_rankSplit hr n).coordChange_pointIndexedVectorBundleCore_same _ pq i j
    x).trans (VectorBundleCore.coordChange_congrModel _ _ i j x)

/-- **Continuity into a glued stratum core.** Over a continuous map `b` into the rank-`n` stratum
of `r`, a map into the total space of `FiniteRankAtlas.combineStratumCore` is continuous if and
only if, over the preimage of every piece, the map into the total space of `combine` applied to the
pulled-back stratum cores, with coordinates transported back along `finCongr`, is continuous. -/
theorem continuous_mk_combineStratumCore_iff {Y : Type*} [TopologicalSpace Y]
    (rank_combine : ∀ {S : Type u} [TopologicalSpace S] (P Q : FiniteRankBundleCore 𝕜 S),
      (combine P Q).rank = op P.rank Q.rank)
    (n : ℕ) {b : Y → {x : X // r x = n}} (hb : Continuous b) (s : Y → Fin n → 𝕜) :
    Continuous (fun y ↦
        (⟨b y, s y⟩ : (combineStratumCore hr combine rank_combine n).TotalSpace)) ↔
      ∀ pq : {pq : ℕ × ℕ // op pq.1 pq.2 = n},
        Continuous (fun y : {y : Y // rankSplit hr n (b y) = pq} ↦
          (⟨⟨b y.val, y.property⟩, (ContinuousLinearEquiv.piCongrLeft 𝕜 (fun _ : Fin n ↦ 𝕜)
              (finCongr ((rank_combine _ _).trans pq.property))).symm (s y.val)⟩ :
            (combine ((A.stratumCore pq.val.1).pullback (rankInclusionLeft hr n pq))
              ((D.stratumCore pq.val.2).pullback
                (rankInclusionRight hr n pq))).core.TotalSpace)) :=
  ((isLocallyConstant_rankSplit hr n).continuous_mk_pointIndexedVectorBundleCore_iff _ hb s).trans
    (forall_congr' fun _ ↦ VectorBundleCore.continuous_mk_congrModel_iff _ _)

end TauCeti.FiniteRankAtlas
