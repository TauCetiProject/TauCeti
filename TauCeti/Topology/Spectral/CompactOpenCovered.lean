/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Sets.CompactOpenCovered
public import TauCeti.Topology.Spectral.LocallySpectral
import TauCeti.Topology.Spectral.LocallyProConstructible

/-!
# Covers of locally spectral spaces by quasicompact opens are quotient maps

Let `f i : Y i → X` be a family of generalizing locally spectral maps between locally spectral
spaces. If each quasicompact open of `X` is a finite union of images of quasicompact opens of the
`Y i`, then `X` has the quotient topology of the disjoint union of the `Y i`. The covers of the
v-topology satisfy this condition, so continuous maps descend along them.

## Main results

* `TauCeti.isQuotientMap_sigma_of_isCompactOpenCovered`: under the hypotheses above, the map
  `(Σ i, Y i) → X` is a quotient map.

## References

* P. Scholze, *Étale cohomology of diamonds*, §2, Lemma 2.5, for a single map of spectral spaces.
-/

public section

open Set Topology TopologicalSpace

namespace TauCeti

/-- Let `f i : Y i → X` be generalizing locally spectral maps between locally spectral spaces. If
each quasicompact open of `X` is a finite union of images of quasicompact opens of the `Y i`, then
the map from the disjoint union of the `Y i` to `X` is a quotient map. -/
theorem isQuotientMap_sigma_of_isCompactOpenCovered {X ι : Type*} {Y : ι → Type*}
    [TopologicalSpace X] [∀ i, TopologicalSpace (Y i)] {f : ∀ i, Y i → X}
    (hX : IsLocallySpectralSpace X) (hY : ∀ i, IsLocallySpectralSpace (Y i))
    (hf : ∀ i, IsLocallySpectralMap (f i)) (hgen : ∀ i, GeneralizingMap (f i))
    (hcov : ∀ U : Set X, IsOpen U → IsCompact U → IsCompactOpenCovered f U) :
    IsQuotientMap (fun y : Σ i, Y i ↦ f y.1 y.2) := by
  -- Each spectral open of `X` is a finite union of images of spectral opens of the `Y i`.
  have hcov' (U : Set X) (hUo : IsOpen U) (hUs : SpectralSpace U) :
      ∃ (n : ℕ) (a : Fin n → ι) (V : ∀ j, Opens (Y (a j))),
        (∀ j, SpectralSpace (V j)) ∧ ⋃ j, f (a j) '' V j = U :=
    (hcov U hUo (isCompact_iff_compactSpace.2 hUs.toCompactSpace)).exists_mem_of_isBasis
      (B := fun i ↦ {V : Opens (Y i) | SpectralSpace V})
      (fun i ↦ by
        rw [Opens.IsBasis]
        convert (hY i).isTopologicalBasis using 1
        ext V
        exact ⟨fun ⟨W, hW, hWV⟩ ↦ hWV ▸ ⟨W.isOpen, hW⟩, fun hV ↦ ⟨⟨V, hV.1⟩, hV.2, rfl⟩⟩)
      fun i V hV ↦ isCompact_iff_compactSpace.2 (SpectralSpace.toCompactSpace (self := hV))
  have hsurj (x : X) : ∃ (i : ι) (y : Y i), f i y = x := by
    obtain ⟨U, hUo, hxU, hUs⟩ := isLocallySpectralSpace_iff.1 hX x
    obtain ⟨n, a, V, -, hVU⟩ := hcov' U hUo hUs
    obtain ⟨j, y, -, hy⟩ := mem_iUnion.1 (hVU.symm.subset hxU)
    exact ⟨a j, y, hy⟩
  rw [isQuotientMap_iff_isClosed]
  refine ⟨fun x ↦ let ⟨i, y, hy⟩ := hsurj x; ⟨⟨i, y⟩, hy⟩, fun t ↦
    ⟨fun ht ↦ ht.preimage (continuous_sigma fun i ↦ (hf i).continuous), fun ht ↦ ?_⟩⟩
  have ht' (i : ι) : IsClosed (f i ⁻¹' t) := isClosed_sigma_iff.1 ht i
  -- `t` is locally pro-constructible, because its trace on a spectral open is a finite union of
  -- images of closed subsets of spectral spaces.
  have hpro : IsLocallyProConstructible t := .of_forall fun U hUo hUs ↦ by
    obtain ⟨n, a, V, hVs, hVU⟩ := hcov' U hUo hUs
    have hmaps (j : Fin n) : MapsTo (f (a j)) (V j) U := fun _ hy ↦
      hVU.subset (mem_iUnion.2 ⟨_, _, hy, rfl⟩)
    have heq : (Subtype.val : U → X) ⁻¹' t =
        ⋃ j, (hmaps j).restrict (f (a j)) (V j) U '' (Subtype.val ⁻¹' (f (a j) ⁻¹' t)) := by
      ext u
      simp only [mem_preimage, mem_iUnion, mem_image, Subtype.ext_iff, MapsTo.val_restrict_apply]
      refine ⟨fun hu ↦ ?_, fun ⟨_, _, hy, hyu⟩ ↦ hyu ▸ hy⟩
      obtain ⟨j, y, hy, hyu⟩ := mem_iUnion.1 (hVU.symm.subset u.property)
      exact ⟨j, ⟨y, hy⟩, by rwa [hyu], hyu⟩
    rw [heq]
    exact .iUnion fun j ↦ ((ht' (a j)).preimage continuous_subtypeVal).isProConstructible.image
      ((hf (a j)).isSpectralMap_restrict (hmaps j) (V j).isOpen hUo)
  -- `t` is stable under specialization, because the `f i` lift generalizations.
  refine (hpro.isClosed_iff_stableUnderSpecialization hX).2 fun x x' hxx' hx ↦ ?_
  obtain ⟨i, y', rfl⟩ := hsurj x'
  obtain ⟨y, hyy', rfl⟩ := hgen i hxx'
  exact hyy'.mem_closed (ht' i) hx

end TauCeti
