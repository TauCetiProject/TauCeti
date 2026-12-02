/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Basic
public import TauCeti.Topology.ImplicitAtlas.Shrinking
import TauCeti.AlgebraicTopology.Singular.LocalHomology.OpenEmbedding

/-!
# Local orientability of shrinkings

Local orientability of an implicit atlas (`TauCeti.ImplicitAtlas.IsLocallyOrientable`) is a
condition at each regular zero `x` of each thickening `X_I`: every element of `Γ_I` fixing `x` acts
on the local orientation line `Hₙ(X_I, X_I ∖ {x}; ℤ)` by the sign of its determinant on `E_I`.
Both kinds of shrinking (`TauCeti.Topology.ImplicitAtlas.Shrinking`) preserve it. A shrinking of
the regular loci only removes regular zeros. For a shrinking of the thickenings to open
subthickenings `O_I`, the inclusion `O_I → X_I` is an open embedding, so it identifies the local
homology of `O_I` at `x` with that of `X_I` (`TauCeti.localHomologyIsoOfIsOpenEmbedding`),
compatibly with the action of the stabilizer.

## Main results

* `TauCeti.ImplicitAtlas.IsLocallyOrientable.restrictRegLocus`: shrinking the regular loci of a
  locally orientable atlas keeps it locally orientable.
* `TauCeti.ImplicitAtlas.IsLocallyOrientable.restrictThickening`: shrinking the thickenings of a
  locally orientable atlas to open subthickenings keeps it locally orientable.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.1.2 (local
  orientability) and Section 5.2 (shrinkings, Lemma 5.2.3).
-/

public section

open CategoryTheory Set Topology

universe w

namespace TauCeti.ImplicitAtlas

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type w} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} {𝒜 : ImplicitAtlas Γ E ρ T act X d}

/-- **Local orientability of shrinkings of the regular loci.** Shrinking the regular loci of a
locally orientable implicit atlas keeps it locally orientable (Pardon, Lemma 5.2.3): it only
removes regular zeros. -/
theorem IsLocallyOrientable.restrictRegLocus (h : 𝒜.IsLocallyOrientable)
    {R : ∀ I : Finset A, Set (T I)} (hR : 𝒜.toCore.IsRegLocusShrinking R) :
    (𝒜.restrictRegLocus hR).IsLocallyOrientable :=
  isLocallyOrientable_iff.2 fun I _ hx hx₀ _ hg _ hn ↦ by
    rw [toCore_restrictRegLocus, Core.regLocus_restrictRegLocus] at hx
    rw [toCore_restrictRegLocus, Core.mem_kuranishiZeroSet_restrictRegLocus] at hx₀
    exact h.localHomologyMap_eq (hR.subset_regLocus I hx) hx₀ hg hn

/-- **Local orientability of shrinkings of the thickenings.** Shrinking the thickenings of a
locally orientable implicit atlas to open subthickenings keeps it locally orientable (Pardon,
Lemma 5.2.3): the inclusion `O_I → X_I` is an open embedding, which identifies the local homology
of `O_I` at a point with that of `X_I`, compatibly with the action of the stabilizer. -/
theorem IsLocallyOrientable.restrictThickening (h : 𝒜.IsLocallyOrientable)
    {O : ∀ I : Finset A, Set (T I)} (hO : 𝒜.toCore.IsSubthickening O) (hO' : ∀ I, IsOpen (O I))
    (Y : Set X) (hY : O ∅ = 𝒜.baseHomeomorph ⁻¹' Y) :
    (𝒜.restrictThickening hO hO' Y hY).IsLocallyOrientable := by
  refine isLocallyOrientable_iff.2 fun I x hx hx₀ g hg n hn ↦ ?_
  rw [toCore_restrictThickening, Core.regLocus_restrictThickening, mem_preimage] at hx
  rw [toCore_restrictThickening, Core.mem_kuranishiZeroSet_restrictThickening] at hx₀
  have hgx : act I g x = x := by simpa using congrArg Subtype.val hg
  -- The inclusion `ι : O_I → X_I` identifies the local homology groups at `x`, and it intertwines
  -- the actions of `g` on `O_I` and on `X_I`.
  have hι := (hO' I).isOpenEmbedding_subtypeVal
  let φ := localHomologyIsoOfIsOpenEmbedding (ModuleCat.of ℤ (ULift.{w} ℤ)) hι x n
  have hcomm : (⟨Subtype.val, continuous_subtypeVal⟩ : C(O I, T I)).comp
      (restrictAct act O hO.act_mem I g).toContinuousMap =
      (act I g).toContinuousMap.comp ⟨Subtype.val, continuous_subtypeVal⟩ :=
    ContinuousMap.ext fun _ ↦ coe_restrictAct_apply _ _
  refine (cancel_mono φ.hom).1 ?_
  rw [localHomologyIsoOfIsOpenEmbedding_hom, localHomologyMap_comp,
    localHomologyMap_congr _ hcomm,
    ← localHomologyMap_comp (h' := act_preimage_singleton_subset hgx),
    h.localHomologyMap_eq hx hx₀ hgx hn]
  · simp
  · exact fun _ hy ↦ Subtype.ext hy

end TauCeti.ImplicitAtlas
