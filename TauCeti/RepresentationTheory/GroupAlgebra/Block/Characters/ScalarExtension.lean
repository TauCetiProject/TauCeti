/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.CharacterTable.BaseChange
import Mathlib.RingTheory.Flat.Basic
import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange

/-!
# Ordinary block characters under scalar extension

Over an extension of a splitting field of characteristic zero, the ordinary characters in a
block are obtained by mapping the values of the original characters into the larger field. This
refines the bijection on all irreducible characters to the sets attached to individual blocks
when the maps on coefficient rings and fields commute.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

variable {O O' K L G : Type*} [CommSemiring O] [CommSemiring O'] [Field K] [Field L]
  [CharZero K] [Algebra O K] [Algebra O' L] [Algebra K L] [Group G] [Finite G]
  {f : O →+* O'} (hf : (algebraMap O' L).comp f = (algebraMap K L).comp (algebraMap O K))
  (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
  {b : O[G]}

include hf hK

/-- Reading a class function in an extension of a splitting field preserves and reflects
membership in the ordinary characters of the corresponding block. -/
theorem algebraMap_comp_mem_blockCharacters_iff {χ : G → K} :
    algebraMap K L ∘ χ ∈ blockCharacters L (mapRingHom G f b) ↔
      χ ∈ blockCharacters K b := by
  by_cases hχ : χ ∈ irreducibleCharacters K G
  · obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
    let : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
    let : (ρ.baseChange L).IsIrreducible :=
      ((Representation.isAbsolutelyIrreducible_baseChange_iff (K := L)).mpr
        (Representation.IsIrreducible.isAbsolutelyIrreducible_of_scalarSchur hK hρ)).isIrreducible
    have hchar : algebraMap K L ∘ ρ.character = (ρ.baseChange L).character :=
      funext fun g ↦ (ρ.character_baseChange g).symm
    rw [hchar, character_mem_blockCharacters_iff, character_mem_blockCharacters_iff]
    rw [← RingHom.comp_apply, ← mapRingHom_comp, hf, mapRingHom_comp, RingHom.comp_apply,
      Representation.asAlgebraHom_baseChange_mapRingHom]
    rw [← LinearMap.baseChange_one (A := L) K (Fin n → K), LinearMap.baseChange_inj]
  · refine iff_of_false (fun h ↦ hχ ?_)
      (fun h ↦ hχ (blockCharacters_subset_irreducibleCharacters K b h))
    exact (algebraMap_comp_mem_irreducibleCharacters_iff L hK).mp
      (blockCharacters_subset_irreducibleCharacters L (mapRingHom G f b) h)

/-- Every ordinary character of the extended block is obtained from a unique ordinary character
of the original block by extending its values. -/
theorem bijOn_algebraMap_comp_blockCharacters :
    Set.BijOn (fun χ : G → K ↦ algebraMap K L ∘ χ) (blockCharacters K b)
      (blockCharacters L (mapRingHom G f b)) := by
  refine ⟨fun _ hχ ↦ (algebraMap_comp_mem_blockCharacters_iff hf hK).mpr hχ,
    (algebraMap K L).injective.comp_left.injOn, ?_⟩
  intro χ hχ
  obtain ⟨ψ, -, rfl⟩ := (bijOn_algebraMap_comp_irreducibleCharacters L hK).surjOn
    (blockCharacters_subset_irreducibleCharacters L (mapRingHom G f b) hχ)
  exact ⟨ψ, (algebraMap_comp_mem_blockCharacters_iff hf hK).mp hχ, rfl⟩

end TauCeti
