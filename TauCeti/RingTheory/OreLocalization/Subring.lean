/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.GroupTheory.OreLocalization.OreSet

/-!
# Left Ore sets in subrings

For a submonoid `M` of a ring `R` and a subring `S`, the elements of `M` lying in `S` form the
submonoid `M.comap S.subtype` of `S`. This file shows that the left Ore condition for these
submonoids passes to suprema of directed families of subrings
(`Subring.nonempty_oreSet_comap_sSup`), and that it holds in `⊤` exactly when `M` is a left Ore
set of `R` (`Subring.nonempty_oreSet_comap_top_iff`). Both follow from the statements for submonoids
in `TauCeti.GroupTheory.OreLocalization.OreSet`. Together they let the left Ore condition be
proved by transfinite induction along an increasing union of subrings, as for Jategaonkar's
iterated twisted polynomial extensions.

## References

* A. V. Jategaonkar, *A counter-example in ring theory and homological algebra*, J. Algebra 12
  (1969), 418–440, §2, Theorems 2.7 and 2.8, p. 424.
-/

public section

open OreLocalization

namespace Subring

variable {R : Type*} [Ring R] {c : Set (Subring R)}

/-- **Left Ore sets in a directed union of subrings.** If a submonoid `M` of `R` meets every
member `S` of a directed family `c` of subrings in a left Ore set of `S`, then it meets the
supremum of the family, which is its union when `c` is nonempty, in a left Ore set. -/
theorem nonempty_oreSet_comap_sSup (hc : DirectedOn (· ≤ ·) c)
    {M : Submonoid R} (hM : ∀ S ∈ c, Nonempty (OreSet (M.comap S.subtype))) :
    Nonempty (OreSet (M.comap (sSup c).subtype)) := by
  rcases c.eq_empty_or_nonempty with rfl | hne
  · -- The supremum of the empty family is the image of `ℤ`, which is commutative.
    have hcomm (a b : ↥(sSup ∅ : Subring R)) : a * b = b * a := by
      obtain ⟨n, hn⟩ : ∃ n : ℤ, (n : R) = a := by
        rw [← mem_bot, ← sSup_empty]
        exact a.property
      exact Subtype.ext (hn ▸ (Int.cast_commute n (b : R)).eq :)
    let : CommMonoid ↥(sSup ∅ : Subring R) := { mul_comm := hcomm }
    exact ⟨oreSetComm _⟩
  · exact SubmonoidClass.nonempty_oreSet_comap_subtype_of_directedOn hc
      (fun _ ↦ mem_sSup_of_directedOn hne hc) hM

/-- A submonoid `M` of `R` meets `⊤ : Subring R` in a left Ore set exactly when it is a left Ore
set of `R`. -/
theorem nonempty_oreSet_comap_top_iff {M : Submonoid R} :
    Nonempty (OreSet (M.comap (⊤ : Subring R).subtype)) ↔ Nonempty (OreSet M) :=
  SubmonoidClass.nonempty_oreSet_comap_subtype_iff_of_forall_mem mem_top

end Subring
