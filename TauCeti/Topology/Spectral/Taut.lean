/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.QuasiSeparated
import TauCeti.Topology.Sets.CompactOpens
import TauCeti.Topology.Spectral.Prespectral

/-!
# Taut spaces

A topological space is *taut* if it is quasiseparated and the closure of every quasi-compact open
subset is quasi-compact. The condition is meant for locally spectral spaces, such as the underlying
spaces of adic spaces. There, more generally on prespectral spaces, the closure of every
quasi-compact subset of a taut space is quasi-compact. Tautness excludes the gluing of two copies of
a quasi-compact space along an open subset that is not quasi-compact.

## Main definitions

* `TauCeti.TautSpace`: quasiseparated spaces whose quasi-compact open subsets have quasi-compact
  closure.

## Main results

* `IsCompact.closure_of_tautSpace`, `TauCeti.tautSpace_iff_isCompact_closure`: on a prespectral
  space, tautness controls the closures of all quasi-compact subsets.
* `IsCompact.closure_of_locallyFinite_cover`: in a space with a locally finite cover by
  quasi-compact open subsets, every quasi-compact subset has quasi-compact closure.
* `LocallyFinite.tautSpace_of_cover`: under the same cover hypothesis, a quasiseparated space
  is taut.
* Quasi-compact quasiseparated spaces, Hausdorff spaces, and products of two taut spaces are taut.

## References

* K. Kedlaya and R. Liu, *Relative p-adic Hodge theory: Foundations*, Definition 8.1.10.
* R. Huber, *Étale Cohomology of Rigid Analytic Varieties and Adic Spaces*, Definition 5.1.2.
-/

public section

open Set TopologicalSpace

namespace TauCeti

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- A space is **taut** if it is quasiseparated and the closure of every quasi-compact open subset
is quasi-compact. -/
class TautSpace (X : Type*) [TopologicalSpace X] : Prop extends QuasiSeparatedSpace X where
  /-- In a taut space, the closure of a quasi-compact open subset is quasi-compact. -/
  isCompact_closure_of_isOpen {U : Set X} : IsOpen U → IsCompact U → IsCompact (closure U)

/-- In a taut prespectral space, the closure of every quasi-compact subset is quasi-compact. -/
theorem _root_.IsCompact.closure_of_tautSpace [PrespectralSpace X] [TautSpace X] {K : Set X}
    (hK : IsCompact K) : IsCompact (closure K) := by
  obtain ⟨U, hKU, hU⟩ := hK.exists_isCompact_open_superset
  exact (TautSpace.isCompact_closure_of_isOpen U.isOpen hU).of_isClosed_subset isClosed_closure
    (closure_mono hKU)

/-- A quasiseparated prespectral space is taut if and only if all its quasi-compact subsets have
quasi-compact closure. -/
theorem tautSpace_iff_isCompact_closure [PrespectralSpace X] [QuasiSeparatedSpace X] :
    TautSpace X ↔ ∀ K : Set X, IsCompact K → IsCompact (closure K) :=
  ⟨fun _ _ hK ↦ hK.closure_of_tautSpace, fun h ↦ ⟨fun _ hU ↦ h _ hU⟩⟩

/-- In a space with a locally finite cover by quasi-compact open subsets, the closure of
every quasi-compact subset is quasi-compact. -/
theorem _root_.IsCompact.closure_of_locallyFinite_cover {K : Set X} (hK : IsCompact K)
    {ι : Type*} {U : ι → Set X} (hfin : LocallyFinite U) (ho : ∀ i, IsOpen (U i))
    (hc : ∀ i, IsCompact (U i)) (hcover : ⋃ i, U i = univ) : IsCompact (closure K) := by
  refine ((hfin.finite_nonempty_inter_compact hK).isCompact_biUnion
    (fun i _ ↦ hc i)).of_isClosed_subset isClosed_closure ?_
  intro x hx
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover.symm ▸ mem_univ x)
  exact mem_biUnion (mem_closure_iff.mp hx (U i) (ho i) hi) hi

/-- A quasiseparated space with a locally finite cover by quasi-compact open subsets is taut. -/
theorem _root_.LocallyFinite.tautSpace_of_cover [QuasiSeparatedSpace X] {ι : Type*} {U : ι → Set X}
    (hfin : LocallyFinite U) (ho : ∀ i, IsOpen (U i)) (hc : ∀ i, IsCompact (U i))
    (hcover : ⋃ i, U i = univ) : TautSpace X where
  isCompact_closure_of_isOpen _ hK := hK.closure_of_locallyFinite_cover hfin ho hc hcover

/-- A quasi-compact quasiseparated space is taut. -/
instance (priority := 100) [CompactSpace X] [QuasiSeparatedSpace X] : TautSpace X :=
  ⟨fun _ _ ↦ isClosed_closure.isCompact⟩

/-- A Hausdorff space is taut. -/
instance (priority := 100) [T2Space X] : TautSpace X :=
  ⟨fun _ hU ↦ hU.closure⟩

/-- The product of two taut spaces is taut. -/
instance [TautSpace X] [TautSpace Y] : TautSpace (X × Y) where
  isCompact_closure_of_isOpen {W} hWo hW := by
    refine ((TautSpace.isCompact_closure_of_isOpen (isOpenMap_fst W hWo)
      (hW.image continuous_fst)).prod (TautSpace.isCompact_closure_of_isOpen
        (isOpenMap_snd W hWo) (hW.image continuous_snd))).of_isClosed_subset isClosed_closure ?_
    rw [← closure_prod_eq]
    exact closure_mono subset_fst_image_prod_snd_image

end TauCeti
