/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.CategoryTheory.Functor.SummandDense
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.CategoryTheory.Retract

import TauCeti.Topology.LocallyConstant.Fiber
import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Sigma
import TauCeti.Topology.VectorBundle.FiniteRank.Complement

/-!
# Variable-rank bundles over a compact normal base are summands of trivial bundles

Over a compact normal base, in particular a compact Hausdorff base, every real or complex bundle
atlas `A`, of locally constant rank, has a complement: there are an atlas `D` and a natural number
`N` with `A ⊞ D` isomorphic to the trivial atlas of constant rank `N`
(`TauCeti.FiniteRankAtlas.exists_biprod_iso_trivial`). For bundles of constant rank this is
`TauCeti.FiniteRankBundleCore.exists_biprod_iso_trivial`, proved with orthogonal complements. In
general the base is the disjoint union of its rank strata, of which only finitely many are
nonempty. The complements over the strata are enlarged to a common total rank and pasted together.

A trivial atlas of constant rank is the pullback of one along any map, so for a continuous map
`f : X → Y` out of a compact normal space every atlas over `X` is a direct summand of a pullback
along `f`. In categorical terms the pullback functor along `f` is summand-dense, which is the
hypothesis of the exact sequence of relative Grothendieck groups. For the inclusion of a compact
normal subspace, in particular a compact Hausdorff one, this uses no hypothesis on the ambient
space.

## Main results

* `TauCeti.FiniteRankAtlas.exists_biprod_iso_trivial`: over a compact normal base every atlas is a
  direct summand of a trivial atlas of constant rank.
* `TauCeti.FiniteRankAtlas.exists_retract_trivial`: the same statement in terms of retracts.
* `TauCeti.FiniteRankAtlas.isSummandDense_pullbackFunctor`: pullback along a map out of a compact
  normal space is summand-dense.

## References

* A. Hatcher, *Vector Bundles and K-Theory*, version 2.2 (2017), Proposition 1.4.
* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open CategoryTheory CategoryTheory.Limits

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X]

/-- A complement of `A` in a trivial atlas of rank `M` can be enlarged to a complement in a
trivial atlas of any larger rank. -/
private theorem exists_biprod_iso_trivial_of_le {A D : FiniteRankAtlas 𝕜 X} {M N : ℕ}
    (e : A ⊞ D ≅ trivial 𝕜 X (.const X M)) (h : M ≤ N) :
    ∃ D' : FiniteRankAtlas 𝕜 X, Nonempty (A ⊞ D' ≅ trivial 𝕜 X (.const X N)) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  -- The sum of the constant ranks `M` and `k` is literally the constant rank `M + k`.
  exact ⟨D ⊞ trivial 𝕜 X (.const X k), ⟨(biprod.associator _ _ _).symm ≪≫
    biprod.mapIso e (Iso.refl _) ≪≫ biprodIsoWhitneySum _ _ ≪≫
      trivialAddIso (.const X M) (.const X k)⟩⟩

/-- The case of constant rank, transported from constant-rank cores. -/
private theorem exists_biprod_iso_trivial_of_rank_eq [CompactSpace X] [NormalSpace X]
    (A : FiniteRankAtlas 𝕜 X) {n : ℕ} (hn : ∀ x, A.rank x = n) :
    ∃ (N : ℕ) (D : FiniteRankAtlas 𝕜 X), Nonempty (A ⊞ D ≅ trivial 𝕜 X (.const X N)) := by
  obtain ⟨C, ⟨e⟩⟩ := (essImage_ofCoreFunctor_iff A).2 ⟨n, hn⟩
  obtain ⟨N, D, ⟨f⟩⟩ := C.exists_biprod_iso_trivial
  let F := ofCoreFunctor 𝕜 X
  have : PreservesBinaryBiproducts F := preservesBinaryBiproducts_of_preservesBiproducts F
  exact ⟨N, F.obj D, ⟨biprod.mapIso e.symm (Iso.refl _) ≪≫ (F.mapBiprod C D).symm ≪≫
    F.mapIso f ≪≫ eqToIso (ofCoreFunctor_obj _) ≪≫ ofCoreTrivialIso 𝕜 X N⟩⟩

/-- **Complements over a compact normal base.** Over a compact normal base, in particular a compact
Hausdorff base, every real or complex bundle atlas of locally constant rank is a direct summand of
a trivial atlas of constant rank. -/
theorem exists_biprod_iso_trivial [CompactSpace X] [NormalSpace X] (A : FiniteRankAtlas 𝕜 X) :
    ∃ (N : ℕ) (D : FiniteRankAtlas 𝕜 X), Nonempty (A ⊞ D ≅ trivial 𝕜 X (.const X N)) := by
  -- `X` is the disjoint union of the rank strata `Y n`, through `p` and its inverse `s`.
  let Y (n : ℕ) : Type u := {x : X // A.rank x = n}
  let ι (n : ℕ) : C(Y n, X) := .subtypeVal {x | A.rank x = n}
  let p : C((Σ n, Y n), X) := .sigma ι
  let s : C(X, Σ n, Y n) := ⟨fun x ↦ ⟨A.rank x, x, rfl⟩,
    (A.rank.isLocallyConstant.continuous_iff_of_eq_sigmaMk (fun _ x ↦ x)
      (by rintro _ ⟨x, rfl⟩; rfl)).2 fun _ ↦ continuous_id⟩
  have hY (n : ℕ) : ∃ (N : ℕ) (D : FiniteRankAtlas 𝕜 (Y n)),
      Nonempty (A.pullback (ι n) ⊞ D ≅ trivial 𝕜 (Y n) (.const _ N)) := by
    have hc : IsClosed {x | A.rank x = n} := A.rank.isLocallyConstant.isClosed_fiber n
    have : CompactSpace (Y n) := isCompact_iff_compactSpace.1 hc.isCompact
    have : NormalSpace (Y n) := hc.isClosedEmbedding_subtypeVal.normalSpace
    exact exists_biprod_iso_trivial_of_rank_eq _ fun y ↦ y.property
  choose N D e using hY
  -- Only finitely many strata are nonempty, so the total ranks can be made equal.
  obtain ⟨M, hM⟩ := (A.rank.range_finite.image N).bddAbove
  have hD (n : ℕ) : ∃ D : FiniteRankAtlas 𝕜 (Y n),
      Nonempty (A.pullback (ι n) ⊞ D ≅ trivial 𝕜 (Y n) (.const _ M)) := by
    rcases isEmpty_or_nonempty (Y n) with h | ⟨x, rfl⟩
    · exact ⟨trivial 𝕜 (Y n) 0, ⟨(isZero_of_isEmpty _).iso (isZero_of_isEmpty _)⟩⟩
    · exact exists_biprod_iso_trivial_of_le (e _).some (hM ⟨_, ⟨x, rfl⟩, rfl⟩)
  choose D' e' using hD
  -- Paste the complements over the disjoint union, and pull the result back along `s`. As `p` is
  -- `ι n` on the stratum `Y n` and `p ∘ s = id`, the pullbacks of `A.pullback p` to `Y n` and along
  -- `s` are literally `A.pullback (ι n)` and `A.pullback (.id X)` (`pullback_comp`), and trivial
  -- atlases pull back literally to trivial atlases (`pullback_trivial`).
  let G (n : ℕ) := pullbackFunctor 𝕜 (ContinuousMap.sigmaMk (X := Y) n)
  have hG (n : ℕ) : PreservesBinaryBiproducts (G n) :=
    preservesBinaryBiproducts_of_preservesBiproducts _
  let E : A.pullback p ⊞ sigma D' ≅ trivial 𝕜 (Σ n, Y n) (.const _ M) :=
    fullyFaithfulSigmaRestrictFunctor.preimageIso (Pi.isoMk fun n ↦
      (G n).mapBiprod (A.pullback p) (sigma D') ≪≫
        biprod.mapIso (Iso.refl (A.pullback (ι n))) (eqToIso (pullback_sigma D' n)) ≪≫ (e' n).some)
  let S := pullbackFunctor 𝕜 s
  have : PreservesBinaryBiproducts S := preservesBinaryBiproducts_of_preservesBiproducts _
  exact ⟨M, S.obj (sigma D'), ⟨biprod.mapIso (pullbackIdIso A).symm (Iso.refl _) ≪≫
    (S.mapBiprod (A.pullback p) (sigma D')).symm ≪≫ S.mapIso E⟩⟩

/-- Over a compact normal base every real or complex bundle atlas is a retract of a trivial atlas of
constant rank. -/
theorem exists_retract_trivial [CompactSpace X] [NormalSpace X] (A : FiniteRankAtlas 𝕜 X) :
    ∃ N : ℕ, Nonempty (Retract A (trivial 𝕜 X (.const X N))) := by
  obtain ⟨N, D, ⟨e⟩⟩ := A.exists_biprod_iso_trivial
  exact ⟨N, ⟨biprod.inl ≫ e.hom, e.inv ≫ biprod.fst, by simp⟩⟩

/-- Pullback along a continuous map out of a compact normal space is summand-dense: every atlas
over the source is a direct summand of a trivial atlas of constant rank, which is a pullback. In
particular restriction to a compact Hausdorff subspace of any space is summand-dense. -/
instance isSummandDense_pullbackFunctor [CompactSpace X] [NormalSpace X] {Y : Type*}
    [TopologicalSpace Y] (f : C(X, Y)) : (pullbackFunctor 𝕜 f).IsSummandDense where
  exists_biprod_mem_essImage A := by
    obtain ⟨N, D, ⟨e⟩⟩ := A.exists_biprod_iso_trivial
    -- The trivial atlas over `X` is literally the pullback of the one over `Y`
    -- (`pullback_trivial`).
    exact ⟨D, trivial 𝕜 Y (.const Y N), ⟨e.symm⟩⟩

end TauCeti.FiniteRankAtlas
