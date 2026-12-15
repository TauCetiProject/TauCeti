/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.CWComplex.Classical.ComplexProjective
public import TauCeti.Topology.CWComplex.Classical.Image

/-!
# Finite CW structures with cells in even dimensions

A space **has a connected even finite CW structure** (`TauCeti.HasConnectedEvenFiniteCWStructure`)
when the whole space carries a finite CW structure with a single zero-cell and no cells of odd
dimension. Without cells of dimension one, the connected components of a CW complex correspond to
its zero-cells, so the single zero-cell is what makes the space connected. Over such a base, a
fibration whose fibres have no odd cohomology has no odd cohomology either, and every class of the
fibre over the zero-cell extends to the total space
(`TauCeti.TopCat.epi_singularCohomologyMap_fiberι_of_evenCells`): the relative cohomology of
consecutive stages of the skeletal filtration vanishes in odd degrees.

Connected even finite CW structures transport along homeomorphisms
(`TauCeti.HasConnectedEvenFiniteCWStructure.of_homeomorph`) and pass to products
(`TauCeti.HasConnectedEvenFiniteCWStructure.prod`), because an `n`-cell of a product is a pair of a
`p`-cell and a `q`-cell with `p + q = n` (`TauCeti.cellProdEquiv`), and one of `p` and `q` is odd
when `n` is. Hence they pass to finite powers
(`TauCeti.HasConnectedEvenFiniteCWStructure.pi`). Complex projective space `CPⁿ` has one, with one
cell in each even dimension up to `2n`
(`TauCeti.ComplexProjectiveSpace.hasConnectedEvenFiniteCWStructure`), and so has every finite
power `(CPⁿ)^ι`, the base of the finite torus model `(S²ⁿ⁺¹)^ι → (CPⁿ)^ι`.

## References

* A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
  Chapter 0 (products of CW complexes) and Example 0.6 (the CW structure of `CPⁿ`).
-/

public section

noncomputable section

open Set Topology Topology.RelCWComplex

universe u v

namespace TauCeti

/-- A space `X` **has a connected even finite CW structure** when `univ` carries a finite CW
structure with a single zero-cell and no cells of odd dimension, as `CPⁿ` does. Use
`TauCeti.hasConnectedEvenFiniteCWStructure_iff` to build or unpack it. -/
def HasConnectedEvenFiniteCWStructure (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X) ∧
    Nat.card (cell (univ : Set X) 0) = 1 ∧ ∀ n, Odd n → IsEmpty (cell (univ : Set X) n)

/-- A space has a connected even finite CW structure exactly when `univ` carries a finite CW
structure with a single zero-cell and no cells of odd dimension. -/
theorem hasConnectedEvenFiniteCWStructure_iff {X : Type*} [TopologicalSpace X] :
    HasConnectedEvenFiniteCWStructure X ↔
      ∃ _ : CWComplex (univ : Set X), RelCWComplex.Finite (univ : Set X) ∧
        Nat.card (cell (univ : Set X) 0) = 1 ∧ ∀ n, Odd n → IsEmpty (cell (univ : Set X) n) :=
  Iff.rfl

namespace HasConnectedEvenFiniteCWStructure

variable {X : Type u} [TopologicalSpace X]

/-- A connected even finite CW structure transports along a homeomorphism, with the same
cells. -/
theorem of_homeomorph {Y : Type u} [TopologicalSpace Y] (h : HasConnectedEvenFiniteCWStructure X)
    (e : X ≃ₜ Y) : HasConnectedEvenFiniteCWStructure Y := by
  obtain ⟨_, _, h₀, hodd⟩ := hasConnectedEvenFiniteCWStructure_iff.1 h
  let := e.isClosedEmbedding.relCWComplex (C := (univ : Set X)) (D := ∅) (C' := univ) (D' := ∅)
    (image_univ_of_surjective e.surjective) (image_empty _)
  refine hasConnectedEvenFiniteCWStructure_iff.2
    ⟨RelCWComplex.toCWComplex (univ : Set Y), e.isClosedEmbedding.finite_relCWComplex _ _,
    (Nat.card_congr (e.isClosedEmbedding.relCWComplexCellEquiv _ _ 0)).trans h₀,
    fun n hn ↦ ?_⟩
  have := hodd n hn
  exact (e.isClosedEmbedding.relCWComplexCellEquiv _ _ n).isEmpty

/-- The product of two connected even finite CW structures is a connected even finite CW
structure: its `n`-cells are the pairs of a `p`-cell and a `q`-cell with `p + q = n`, and one of
`p` and `q` is odd when `n` is. -/
theorem prod {Y : Type v} [TopologicalSpace Y] (hX : HasConnectedEvenFiniteCWStructure X)
    (hY : HasConnectedEvenFiniteCWStructure Y) :
    HasConnectedEvenFiniteCWStructure (X × Y) := by
  obtain ⟨_, _, hX₀, hXodd⟩ := hasConnectedEvenFiniteCWStructure_iff.1 hX
  obtain ⟨_, _, hY₀, hYodd⟩ := hasConnectedEvenFiniteCWStructure_iff.1 hY
  let := IsClosedEmbedding.id.relCWComplex (C := (univ : Set X) ×ˢ (univ : Set Y)) (D := ∅)
    (C' := univ) (D' := ∅) (by rw [image_id, univ_prod_univ]) (image_empty _)
  refine hasConnectedEvenFiniteCWStructure_iff.2 ⟨RelCWComplex.toCWComplex (univ : Set (X × Y)),
    IsClosedEmbedding.id.finite_relCWComplex _ _, ?_, fun n hn ↦ ?_⟩
  · rw [Nat.card_congr (IsClosedEmbedding.id.relCWComplexCellEquiv _ _ 0), nat_card_cell_prod]
    simp [hX₀, hY₀]
  · refine (IsClosedEmbedding.id.relCWComplexCellEquiv _ _ n).trans (cellProdEquiv n)
      |>.isEmpty_congr.2 ⟨fun ⟨⟨⟨p, q⟩, hpq⟩, i, j⟩ ↦ ?_⟩
    rw [Finset.mem_antidiagonal] at hpq
    rcases Nat.even_or_odd p with hp | hp
    · exact (hYodd q (by subst hpq; exact (Nat.odd_add'.1 hn).2 hp)).false j
    · exact (hXodd p hp).false i

/-- A finite power of a space with a connected even finite CW structure has a connected even
finite CW structure. -/
theorem pi (hX : HasConnectedEvenFiniteCWStructure X) (ι : Type v) [Finite ι] :
    HasConnectedEvenFiniteCWStructure (ι → X) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => exact ih.of_homeomorph (Homeomorph.piCongrLeft (Y := fun _ ↦ X) e)
  | h_empty =>
    refine hasConnectedEvenFiniteCWStructure_iff.2 ⟨inferInstance, inferInstance, ?_, fun n hn ↦ ?_⟩
    · rw [nat_card_cell_univ_zero, Nat.card_unique]
    · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn.pos
      infer_instance
  | h_option ih =>
    exact (hX.prod ih).of_homeomorph (piOptionEquivProdHomeomorph fun _ ↦ X).symm

end HasConnectedEvenFiniteCWStructure

namespace ComplexProjectiveSpace

variable {n : ℕ}

/-- **`CPⁿ` has a connected even finite CW structure**: one cell in each even dimension `m ≤ 2n`,
and no cells of odd dimension. -/
theorem hasConnectedEvenFiniteCWStructure :
    HasConnectedEvenFiniteCWStructure (ComplexProjectiveSpace n) := by
  let := cwComplex n
  have := finite_cwComplex (n := n)
  refine hasConnectedEvenFiniteCWStructure_iff.2
    ⟨cwComplex n, this, by simp [nat_card_cell_cwComplex], fun m hm ↦ ?_⟩
  have := this.finite_cell m
  exact Finite.card_eq_zero_iff.1 (by simp [nat_card_cell_cwComplex, Nat.not_even_iff_odd.2 hm])

end ComplexProjectiveSpace

end TauCeti
