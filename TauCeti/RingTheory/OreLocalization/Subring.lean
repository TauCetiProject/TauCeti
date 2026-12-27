/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Subring.Basic
public import TauCeti.GroupTheory.OreLocalization.OreSet
import Mathlib.RingTheory.OreLocalization.OreSet

/-!
# Left Ore sets in subrings

For a submonoid `M` of a ring `R` and a subring `S`, the elements of `M` lying in `S` form the
submonoid `M.comap S.subtype` of `S`. This file shows that the left Ore condition for these
submonoids passes to unions of nonempty directed families of subrings
(`Subring.nonempty_oreSet_comap_sSup`), and that it holds in `⊤` exactly when `M` is a left Ore
set of `R` (`Subring.nonempty_oreSet_comap_top_iff`). Together they let the left Ore condition be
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
member `S` of a nonempty directed family `c` of subrings in a left Ore set of `S`, then it meets
the union of the family in a left Ore set. -/
theorem nonempty_oreSet_comap_sSup (hne : c.Nonempty) (hc : DirectedOn (· ≤ ·) c)
    {M : Submonoid R} (hM : ∀ S ∈ c, Nonempty (OreSet (M.comap S.subtype))) :
    Nonempty (OreSet (M.comap (sSup c).subtype)) := by
  -- Both Ore conditions involve finitely many elements, which lie in a common member `S` of the
  -- family; the condition in `S` is read in `sSup c`, the products being computed in `R`.
  have key {a b d : R} (ha : a ∈ sSup c) (hb : b ∈ sSup c) (hd : d ∈ sSup c) :
      ∃ S ∈ c, a ∈ S ∧ b ∈ S ∧ d ∈ S := by
    rw [mem_sSup_of_directedOn hne hc] at ha hb hd
    obtain ⟨S₁, h₁, ha⟩ := ha
    obtain ⟨S₂, h₂, hb⟩ := hb
    obtain ⟨S₃, h₃, hd⟩ := hd
    obtain ⟨T, hT, h₁T, h₂T⟩ := hc S₁ h₁ S₂ h₂
    obtain ⟨S, hS, hTS, h₃S⟩ := hc T hT S₃ h₃
    exact ⟨S, hS, hTS (h₁T ha), hTS (h₂T hb), h₃S hd⟩
  refine nonempty_oreSet_iff.2 ⟨fun r₁ r₂ s h ↦ ?_, fun r s ↦ ?_⟩
  · obtain ⟨S, hS, h₁, h₂, h₃⟩ := key r₁.property r₂.property (s : ↥(sSup c)).property
    obtain ⟨_⟩ := hM S hS
    let t : M.comap S.subtype := ⟨⟨s, h₃⟩, s.property⟩
    obtain ⟨u, hu⟩ := ore_right_cancel (⟨r₁, h₁⟩ : S) ⟨r₂, h₂⟩ t
      (Subtype.ext (congrArg Subtype.val h :))
    exact ⟨⟨⟨u, le_sSup hS (u : S).property⟩, u.property⟩, Subtype.ext (congrArg Subtype.val hu :)⟩
  · obtain ⟨S, hS, h₁, h₂, -⟩ := key r.property (s : ↥(sSup c)).property r.property
    obtain ⟨_⟩ := hM S hS
    let a : S := ⟨r, h₁⟩
    let t : M.comap S.subtype := ⟨⟨s, h₂⟩, s.property⟩
    let n : S := oreNum a t
    let d : M.comap S.subtype := oreDenom a t
    exact ⟨⟨n, le_sSup hS n.property⟩, ⟨⟨d, le_sSup hS (d : S).property⟩, d.property⟩,
      Subtype.ext (congrArg Subtype.val (ore_eq a t) :)⟩

/-- A submonoid `M` of `R` meets `⊤ : Subring R` in a left Ore set exactly when it is a left Ore
set of `R`. -/
theorem nonempty_oreSet_comap_top_iff {M : Submonoid R} :
    Nonempty (OreSet (M.comap (⊤ : Subring R).subtype)) ↔ Nonempty (OreSet M) := by
  refine ⟨fun ⟨_⟩ ↦ ?_, fun ⟨_⟩ ↦ ?_⟩
  · convert topEquiv.toMulEquiv.nonempty_oreSet_map (M.comap (⊤ : Subring R).subtype)
    ext r
    exact ⟨fun hr ↦ ⟨⟨r, mem_top r⟩, hr, rfl⟩, fun ⟨_, hr, h⟩ ↦ h ▸ hr⟩
  · convert topEquiv.symm.toMulEquiv.nonempty_oreSet_map M
    ext r
    exact ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨_, hr, h⟩ ↦ h ▸ hr⟩

end Subring
