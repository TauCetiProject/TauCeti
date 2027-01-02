/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AffineGrassmannian.Lattice.IwahoriChain.SimpleReflection

/-!
# Neighbouring lattices in rank two

Let `ξ` be an element of a ring `B` which is invertible in `K`, and consider lattices in `K²`. Two
lattices `Λ` and `Λ'` are in relative position `(1, 0)`, in any order of the entries, when `Λ` has a
basis `e₀, e₁` such that `ξ e₀, e₁` is a basis of `Λ'`. Up to homothety this is a symmetric
relation: then `Λ'` and `ξ Λ` are in relative position `(1, 0)` as well. If `ξ` is a uniformizer of
a discrete valuation ring, it is the relation of being neighbours in the Bruhat–Tits tree of `PGL₂`.

That this graph is a tree is `TauCeti.LatticeClass.graph_isTree`. This file describes the neighbours
of a lattice by explicit matrices, over more general rings.

## Main results

* `TauCeti.ProjectiveLattice.HasRelativePosition.single_scalar_smul`: neighbours up to homothety are
  a symmetric relation.
* `TauCeti.ProjectiveLattice.hasRelativePosition_single_smul_standard_transvectionUnit_smul` and
  `TauCeti.ProjectiveLattice.smul_standardChain_zero_eq_iff`: the lattices `g ⟨ξ e₀, e₁ + c e₀⟩` for
  `c ∈ B` are neighbours of `g B²`, and two of them are equal if and only if the parameters `c` are
  congruent modulo `ξ`.
* `TauCeti.ProjectiveLattice.infinite_setOf_hasRelativePosition_single`: if `B ⧸ (ξ)` is
  infinite, the lattices `g B²` have infinitely many neighbours.

## References

* J.-P. Serre, *Trees*, Springer (1980), Chapter II, §1.
-/

public section

open Equiv Matrix SemidirectProduct

namespace TauCeti.ProjectiveLattice

variable {B K : Type*} [CommRing B] [CommRing K] [Algebra B K] [FaithfulSMul B K]
  {ξ : B} {hξ : IsUnit (algebraMap B K ξ)} {Λ Λ' : ProjectiveLattice B K (Fin 2 → K)}

/-- In rank two, if `Λ` and `Λ'` are in relative position `(1, 0)`, then so are `Λ'` and `ξ Λ`. -/
theorem HasRelativePosition.single_scalar_smul
    (h : HasRelativePosition hξ (Pi.single 0 1) Λ Λ') :
    HasRelativePosition hξ (Pi.single 0 1) Λ'
      (GeneralLinearGroup.scalar (Fin 2) (hξ.unit ^ (1 : ℤ)) • Λ) := by
  rw [← hasRelativePosition_comp_perm_iff (swap 0 1)]
  convert (hasRelativePosition_scalar_smul_iff 1).2 h.symm using 2 with i
  fin_cases i <;> simp

/-- The chains `g (1 + c E₀₁) s L` are in relative position `s` to `g L`, for the standard chain `L`
and the transposition `s`. -/
private theorem hasChainPosition_swap_transvectionUnit_smul (g : GL (Fin 2) K) (c : B) :
    HasChainPosition hξ (inr (swap 0 1)) (fun i : Fin 2 ↦ g • standardChain hξ i) fun i ↦
      (g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1)) •
        standardChain hξ i :=
  (hasChainPosition_swap_smul_standardChain_iff
    (Fin.covBy_iff.2 (Nat.covBy_iff_add_one_eq.2 rfl))).2 ⟨c, rfl⟩

/-- The lattices `g B²` and `g ⟨ξ e₀, e₁ + c e₀⟩` are neighbours. Here `⟨e₀, ξ e₁⟩` is the first
member of the standard chain, and `⟨ξ e₀, e₁ + c e₀⟩` is its image under `(1 + c E₀₁) s`, where `s`
exchanges the coordinates. -/
theorem hasRelativePosition_single_smul_standard_transvectionUnit_smul (g : GL (Fin 2) K) (c : B) :
    HasRelativePosition hξ (Pi.single 0 1) (g • standard B K (Fin 2))
      ((g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1)) •
        standardChain hξ 0) := by
  have h := (hasChainPosition_swap_transvectionUnit_smul (hξ := hξ) g c).hasRelativePosition 1 0
  rw [standardChain_of_isMax (i := 1) fun j _ ↦ by omega] at h
  convert h using 1
  ext k
  fin_cases k <;> simp [chainPosition_apply]

/-- The lattices `g ⟨ξ e₀, e₁ + c e₀⟩` and `g ⟨ξ e₀, e₁ + c' e₀⟩` are equal exactly when `ξ` divides
`c' - c`. -/
theorem smul_standardChain_zero_eq_iff {g : GL (Fin 2) K} {c c' : B} :
    (g * transvectionUnit zero_ne_one (algebraMap B K c) * permutationGL (swap 0 1)) •
        standardChain hξ (0 : Fin 2) =
      (g * transvectionUnit zero_ne_one (algebraMap B K c') * permutationGL (swap 0 1)) •
        standardChain hξ (0 : Fin 2) ↔ ξ ∣ c' - c := by
  rw [← smul_standardChain_swap_eq_iff (K := K) (hξ := hξ) (g := g) (zero_lt_one' (Fin 2)),
    funext_iff, Fin.forall_fin_two]
  -- The other member of both chains is `g B²`.
  have h (c : B) :=
    (hasChainPosition_swap_transvectionUnit_smul (hξ := hξ) g c).hasRelativePosition 1 1
  simp only [chainPosition_of_isMax _ (i := (1 : Fin 2)) fun j _ ↦ by omega, left_inr,
    Pi.one_apply, toAdd_one, neg_zero] at h
  exact (and_iff_left ((h c).eq.symm.trans (h c').eq)).symm

/-- If the residue ring `B ⧸ (ξ)` is infinite, the lattice `g B²` has infinitely many neighbours. -/
theorem infinite_setOf_hasRelativePosition_single [Infinite (B ⧸ Ideal.span {ξ})]
    (g : GL (Fin 2) K) :
    {Λ | HasRelativePosition hξ (Pi.single 0 1) (g • standard B K (Fin 2)) Λ}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (α := B ⧸ Ideal.span {ξ})
    (f := fun c ↦ (g * transvectionUnit zero_ne_one (algebraMap B K c.out) *
      permutationGL (swap 0 1)) • standardChain hξ 0) (fun c c' h ↦ ?_)
    fun c ↦ hasRelativePosition_single_smul_standard_transvectionUnit_smul g _
  have h' : Ideal.Quotient.mk (Ideal.span {ξ}) c'.out = Ideal.Quotient.mk _ c.out :=
    Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 (smul_standardChain_zero_eq_iff.1 h))
  simpa only [Ideal.Quotient.mk_out] using h'.symm

end TauCeti.ProjectiveLattice
