/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.ResolutionIntertwiner.Basic
public import TauCeti.RepresentationTheory.KLR.Concatenation.Basic

/-!
# Locality of cyclotomic resolution intertwiners

A resolution intertwiner on two consecutive strands is the image of the two-strand
intertwiner under the block map. Consequently it commutes with the entire algebra on
a disjoint block, with distant crossings, and with other distant resolution intertwiners.
The same commutation holds for products of intertwiners supported away from a crossing.

These identities move a crossing past the distant factors in the reverse cyclotomic
resolution word `g_n ⋯ g_1`. The adjacent identity
`ψ_r g_(r+1) g_r = g_(r+1) g_r ψ_(r+1)` is a separate calculation.
All statements hold over arbitrary commutative coefficient rings and for all parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4.3, (4.14) and Proposition 4.13.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open BraidGroup

variable {I k : Type*} [Fintype I] [DecidableEq I] [CommRing k]
  {A : SymmetrizableDatum I} {P : Parameters A k} {n m : ℕ}

/-- Block placement shifts the index of a resolution intertwiner. -/
@[simp]
theorem blockMap_resolutionIntertwiner (a : ℕ) (h : a + n ≤ m) (r : Fin (n - 1)) :
    blockMap P a n m h (resolutionIntertwiner P r) =
      resolutionIntertwiner P ⟨a + r, by omega⟩ := by
  simp only [resolutionIntertwiner_def, map_add, map_mul, map_sub, map_one, map_pow,
    blockMap_psi, blockMap_y, blockMap_sameColorIdempotent]
  simp only [val_strand, val_strandSucc, ← Nat.add_assoc]
  rw [← mk_eq_strand (⟨a + r, by omega⟩ : Fin (m - 1)) (by omega),
    ← mk_eq_strandSucc (⟨a + r, by omega⟩ : Fin (m - 1)) (by omega)]

/-- A resolution intertwiner commutes with every element placed on a block disjoint from its
two strands. -/
theorem commute_resolutionIntertwiner_blockMap (r : Fin (m - 1)) (a : ℕ)
    (h : a + n ≤ m) (hr : (r : ℕ) + 2 ≤ a ∨ a + n ≤ r)
    (z : QuiverHeckeAlgebra P n) :
    Commute (resolutionIntertwiner P r) (blockMap P a n m h z) := by
  have hlocal : blockMap P r 2 m (by omega) (resolutionIntertwiner P 0) =
      resolutionIntertwiner P r := by simp
  rw [← hlocal]
  rcases hr with hr | hr
  · exact commute_blockMap (by omega) h hr _ z
  · exact (commute_blockMap h (by omega) hr z _).symm

/-- A crossing commutes with a resolution intertwiner on disjoint strands. -/
theorem commute_psi_resolutionIntertwiner {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    Commute (psi (P := P) r) (resolutionIntertwiner P s) := by
  have hlocal : blockMap P r 2 n (by omega) (psi 0) = psi r := by simp
  rw [← hlocal]
  exact (commute_resolutionIntertwiner_blockMap s r (by omega) h.symm (psi 0)).symm

/-- Resolution intertwiners on disjoint pairs of strands commute. -/
theorem commute_resolutionIntertwiner {r s : Fin (n - 1)}
    (h : (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    Commute (resolutionIntertwiner P r) (resolutionIntertwiner P s) := by
  have hlocal : blockMap P s 2 n (by omega) (resolutionIntertwiner P 0) =
      resolutionIntertwiner P s := by simp
  rw [← hlocal]
  exact commute_resolutionIntertwiner_blockMap r s (by omega) h (resolutionIntertwiner P 0)

/-- A crossing commutes with a word of resolution intertwiners if every factor is on
strands disjoint from that crossing. No reducedness hypothesis is needed. -/
theorem commute_psi_resolutionIntertwiner_prod (r : Fin (n - 1))
    (ω : List (Fin (n - 1)))
    (h : ∀ s ∈ ω, (r : ℕ) + 2 ≤ s ∨ (s : ℕ) + 2 ≤ r) :
    Commute (psi (P := P) r) (ω.map (resolutionIntertwiner P)).prod := by
  apply Commute.list_prod_right
  intro z hz
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hz
  exact commute_psi_resolutionIntertwiner (h s hs)

end TauCeti.KLR.QuiverHeckeAlgebra
