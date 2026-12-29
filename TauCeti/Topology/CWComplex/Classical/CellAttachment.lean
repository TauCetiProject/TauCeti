/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Abstract.TwoCellAttachment
public import TauCeti.Topology.CWComplex.Classical.CWType
import TauCeti.Topology.CWComplex.Classical.AdjunctionModel
import TauCeti.Topology.CWComplex.Comparison

/-!
# Attaching cells preserves CW type

If a space `Z` has the homotopy type of a CW complex, then so does every space obtained from `Z` by
attaching a family of `n`-disks along arbitrary continuous maps `∂Dⁿ → Z`
(`TauCeti.cwType_cellAttachment`), and in particular the space obtained by attaching 2-cells along
loops (`TauCeti.TwoCellAttachment.instCWType`). The attaching maps are deformed into the skeleta of
a CW model of `Z`, by `ContinuousMap.HomotopyEquiv.exists_homotopyEquiv_sigmaDiskAdjunction`.

## Main results

* `TauCeti.cwType_cellAttachment`: attaching `n`-cells preserves CW type.
* `TauCeti.TwoCellAttachment.instCWType`: attaching 2-cells along loops preserves CW type.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0, Proposition 0.18, and Section 4.1, Theorem 4.8.
-/

public section

open CategoryTheory Topology

universe u

namespace TauCeti

/-- **Attaching cells preserves CW type.** If `Z` is homotopy equivalent to a CW complex, then so is
the space obtained from `Z` by attaching `n`-disks along any family of maps `∂Dⁿ → Z`. -/
instance cwType_cellAttachment {Z : TopCat.{u}} [h : CWType Z] {ι : Type u} {n : ℕ}
    (φ : ι → (TopCat.diskBoundary n ⟶ Z)) : CWType (cellAttachment φ) := by
  obtain ⟨W, _, _, C, _, ⟨e⟩⟩ := h.exists_homotopyEquiv
  let := cwComplexUniv C
  obtain ⟨b, hb, -, Φ, -⟩ := e.symm.exists_homotopyEquiv_sigmaDiskAdjunction (D := ∅)
    (n := fun _ : ι ↦ n) fun i ↦ (φ i).hom
  let := sigmaDiskAdjunctionCWComplex (fun _ : ι ↦ n) b hb
  have := Φ.symm.cwType
  exact (TopCat.homeoOfIso (sigmaDiskAdjunctionIsoPushout φ)).symm.cwType

/-- Attaching 2-cells along loops preserves CW type. -/
instance TwoCellAttachment.instCWType {X ι : Type u} [TopologicalSpace X] [CWType X] {x : X}
    (γ : ι → Path x x) : CWType (TwoCellAttachment γ) :=
  have : CWType (TopCat.of X) := ‹CWType X›
  have := cwType_cellAttachment (attachingMap γ)
  (TopCat.homeoOfIso (isoCellAttachment γ)).symm.cwType

end TauCeti
