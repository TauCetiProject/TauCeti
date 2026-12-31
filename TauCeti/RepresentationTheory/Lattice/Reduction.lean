/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Charpoly.Basic
public import TauCeti.RepresentationTheory.Lattice
import TauCeti.LinearAlgebra.Charpoly.Degree
import TauCeti.RepresentationTheory.BrauerNesbitt

/-!
# Reductions of stable lattices in the non-modular case

Let `ρ` be a representation of a group `G` on a module `V` over a ring `K`, for instance the
fraction field of a local domain `O`, and let `L` and `L'` be two `G`-stable free full
`O`-lattices in `V`. If the order of `G` is nonzero in a field `k` which is an `O`-algebra, such as
the residue field of `O` when `|G|` is a unit in `O`, then the reductions `k ⊗_O L` and `k ⊗_O L'`
are equivalent representations of `G`
(`Subrepresentation.nonempty_equiv_baseChange_of_isFullLattice`): the reduction of a stable
lattice depends only on `ρ`. For an Artin representation realised over a number field, this is the
independence of its reduction at a place whose residue characteristic does not divide the order of
the image from the choice of stable lattice.

The proof compares characteristic polynomials. Both lattices recover `ρ` after scalar extension
to `K` (`Subrepresentation.rationalizationEquiv`), so they carry the same characteristic
polynomials (`Subrepresentation.charpoly_toRepresentation_apply_eq_of_isFullLattice`, through
`Representation.charpoly_apply_eq_of_baseChange_equiv`), and hence so do their reductions. By
Maschke's theorem the reductions are semisimple, and semisimple representations with the same
characteristic polynomials are equivalent by the Brauer–Nesbitt theorem
(`Representation.nonempty_equiv_baseChange_of_charpoly_eq`).

Without the hypothesis on `|G|` the reductions can differ: in `ℚ₂²`, on which `ℤ/2` acts by
`diag(1, -1)`, the stable lattices `ℤ₂²` and `ℤ₂ (e₁ + e₂) + ℤ₂ (e₁ - e₂)` carry the diagonal
action and the swap, which reduce modulo `2` to the trivial representation and to a non-split
unipotent one. What survives in general, over a discrete valuation ring, is the class of the
reduction in the Grothendieck group of `k[G]`
(`TauCeti.reductionK0_residueField_eq_of_isFullLattice`). Freeness of the lattices is
needed too: for the trivial group, the ideal `(x, y)` and the ring `𝕜[x, y]` are full
`𝕜[x, y]`-lattices in its fraction field whose reductions modulo `(x, y)` have dimensions two and
one.

## Main results

* `Subrepresentation.charpoly_toRepresentation_apply_eq_of_isFullLattice`: two stable free full
  lattices in one representation have the same characteristic polynomials.
* `Subrepresentation.nonempty_equiv_baseChange_of_isFullLattice`: in the non-modular case the
  reduction of a stable free full lattice does not depend on the lattice.

## References

* J.-P. Serre, *Linear representations of finite groups*, GTM 42, Springer (1977), Part III,
  §15.2 (reduction of a lattice modulo the maximal ideal).
* C. W. Curtis and I. Reiner, *Representation theory of finite groups and associative algebras*,
  Theorem 30.16 (the Brauer–Nesbitt theorem).
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (I)*, Invent. Math. 178 (2009),
  proof of Theorem 10.1(ii) and Corollary 10.2(ii).
-/

public section

namespace Subrepresentation

open Representation

variable {O K G V : Type*} [CommRing O] [CommRing K] [Algebra O K]
  [AddCommGroup V] [Module K V] [Module O V] [IsScalarTower O K V]

/-- **Stable lattices have the same characteristic polynomials.** Two `G`-stable free full
`O`-lattices in a representation over `K` carry representations of `G` with the same
characteristic polynomial at every element. -/
theorem charpoly_toRepresentation_apply_eq_of_isFullLattice [Monoid G]
    {ρ : Representation K G V} (L L' : Subrepresentation (ρ.restrictScalars O))
    [Module.Free O L.toSubmodule] [Module.Finite O L.toSubmodule] [L.toSubmodule.IsFullLattice K]
    [Module.Free O L'.toSubmodule] [Module.Finite O L'.toSubmodule]
    [L'.toSubmodule.IsFullLattice K] (g : G) :
    (L.toRepresentation g).charpoly = (L'.toRepresentation g).charpoly := by
  rcases subsingleton_or_nontrivial L.toSubmodule with hL | hL
  · -- A full lattice which is zero spans the zero space, so both lattices are zero, and the
    -- endomorphisms of the zero module have characteristic polynomial `1`.
    have hbot : L.toSubmodule = ⊥ := (Submodule.eq_bot_iff _).2 fun x hx ↦
      congrArg Subtype.val (Subsingleton.elim (⟨x, hx⟩ : L.toSubmodule) 0)
    have htop := Submodule.IsFullLattice.span_eq_top (A := K) (M := L.toSubmodule)
    rw [hbot, Submodule.bot_coe, Submodule.span_zero_singleton] at htop
    have := (Submodule.subsingleton_iff K).1 (subsingleton_of_bot_eq_top htop)
    rw [LinearMap.charpoly_eq_one_of_subsingleton, LinearMap.charpoly_eq_one_of_subsingleton]
  · -- `O` acts faithfully on the nonzero free module `L`, and it acts through `K`, so `O → K` is
    -- injective and both lattices recover `ρ` after scalar extension to `K`.
    have hK : Function.Injective (algebraMap O K) := fun a b hab ↦
      eq_of_smul_eq_smul (α := L.toSubmodule) fun x ↦ Subtype.ext <| by
        rw [Submodule.coe_smul, Submodule.coe_smul, ← algebraMap_smul K a (x : V),
          ← algebraMap_smul K b (x : V), hab]
    exact charpoly_apply_eq_of_baseChange_equiv hK
      (L.rationalizationEquiv.trans L'.rationalizationEquiv.symm) g

/-- **The reduction does not depend on the lattice in the non-modular case.** For two `G`-stable
free full `O`-lattices `L` and `L'` in a representation of a group `G` over `K`, the scalar
extensions `k ⊗_O L` and `k ⊗_O L'` to any field `k` in which the order of `G` is nonzero, such as
the residue field of `O` when `O` is local and `|G|` is a unit in `O`, are equivalent. -/
theorem nonempty_equiv_baseChange_of_isFullLattice [Group G] {ρ : Representation K G V}
    (L L' : Subrepresentation (ρ.restrictScalars O))
    [Module.Free O L.toSubmodule] [L.toSubmodule.IsFullLattice K]
    [Module.Free O L'.toSubmodule] [L'.toSubmodule.IsFullLattice K]
    (k : Type*) [Field k] [Algebra O k] [NeZero (Nat.card G : k)] :
    Nonempty ((baseChange k L.toRepresentation).Equiv (baseChange k L'.toRepresentation)) :=
  have := Submodule.IsLattice.finite K L.toSubmodule
  have := Submodule.IsLattice.finite K L'.toSubmodule
  nonempty_equiv_baseChange_of_charpoly_eq k
    (charpoly_toRepresentation_apply_eq_of_isFullLattice L L')

end Subrepresentation
