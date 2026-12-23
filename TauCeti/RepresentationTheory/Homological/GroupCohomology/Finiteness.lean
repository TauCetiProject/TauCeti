/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RepresentationTheory.Homological.GroupCohomology.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import TauCeti.Algebra.Homology.ShortComplex.ModuleCat
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction

/-!
# Finiteness of the cohomology of a finite group

Let `G` be a finite group and `A` a `k`-linear representation of `G`. If `A` is a noetherian
`k`-module, then each cohomology module `Hⁿ(G, A)` is a finitely generated `k`-module
(`groupCohomology.moduleFinite`). For `k = ℤ` and a finitely generated abelian group `A`, the
cohomology in each positive degree is finite (`groupCohomology.finite_succ`), because the order
of `G` kills it. These finite groups are the cohomology of a splitting group of a lattice, to
which inflation reduces the finiteness of the first Galois cohomology of the lattice. The two
results are the cohomological counterparts of `groupHomology.moduleFinite` and
`groupHomology.finite_succ`, and their proofs follow those.

## References

* J. S. Milne, *Arithmetic Duality Theorems*, 2nd ed., Chapter I, Lemma 4.13.
-/

public section

-- `groupCohomology` takes a representation `Rep k G` with `k` and `G` in one universe.
universe u

namespace groupCohomology

/-- The cohomology of a finite group with coefficients in a representation that is a noetherian
module is a finitely generated module, in every degree. -/
instance moduleFinite {k G : Type u} [CommRing k] [Group G] [Finite G] (A : Rep k G)
    [IsNoetherian k A] (n : ℕ) : Module.Finite k (groupCohomology A n) :=
  -- The degree-`n` cochains are the functions `(Fin n → G) → A`.
  have : IsNoetherian k ((inhomogeneousCochains A).sc n).X₂ :=
    inferInstanceAs (IsNoetherian k ((Fin n → G) → A))
  ((inhomogeneousCochains A).sc n).finite_homology

/-- The cohomology of a finite group with coefficients in a finitely generated abelian group is
finite in every positive degree. -/
instance finite_succ {G : Type} [Group G] [Finite G] (A : Rep ℤ G) [Module.Finite ℤ A]
    (n : ℕ) : Finite (groupCohomology A (n + 1)) :=
  Module.finite_of_fg_torsion _ fun x ↦
    ⟨⟨Nat.card G, mem_nonZeroDivisors_of_ne_zero (Nat.cast_ne_zero.2 Nat.card_pos.ne')⟩,
      (Nat.cast_smul_eq_nsmul ℤ _ x).trans (natCard_nsmul_eq_zero x)⟩

end groupCohomology
