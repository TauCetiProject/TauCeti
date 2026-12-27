/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters
public import TauCeti.RepresentationTheory.CharacterTable.BaseChange
import TauCeti.RepresentationTheory.AsAlgebraHom
import TauCeti.RepresentationTheory.GroupAlgebra.Split
import TauCeti.RepresentationTheory.Irreducible.Absolute.BaseChange
import TauCeti.RepresentationTheory.Irreducible.Absolute.Independence

/-!
# Ordinary block characters under scalar extension

Over an extension of a splitting field, the block characters are obtained by mapping the
values of the original characters into the larger field. This refines the bijection on all
irreducible characters to the sets attached to individual blocks
when the maps on coefficient rings and fields commute.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

/-- An absolutely irreducible character belongs to a block exactly when the block acts as the
identity on its representation. -/
private theorem character_mem_blockCharacters_iff_of_isAbsolutelyIrreducible
    {O K G V : Type*} [CommSemiring O] [Field K] [Group G] [Algebra O K]
    [AddCommGroup V] [Module K V] {b : O[G]} {ρ : Representation K G V}
    (hρ : ρ.IsAbsolutelyIrreducible) :
    ρ.character ∈ blockCharacters K b ↔
      ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
  have := hρ.isIrreducible
  have := hρ.finiteDimensional
  rw [mem_blockCharacters_iff]
  have key {n : ℕ} (σ : Representation K G (Fin n → K)) [σ.IsIrreducible]
      (h : σ.character = ρ.character) :
      σ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 ↔
        ρ.asAlgebraHom (mapRingHom G (algebraMap O K) b) = 1 := by
    obtain ⟨φ⟩ := Representation.nonempty_equiv_of_character_eq_of_isAbsolutelyIrreducible hρ h.symm
    rw [← φ.conjAlgEquiv_asAlgebraHom, map_eq_one_iff _ (φ.toLinearEquiv.conjAlgEquiv K).injective]
  refine ⟨fun ⟨n, σ, hσ, h, hb⟩ ↦ (key σ h).mp hb, fun hb ↦ ?_⟩
  obtain ⟨n, σ, hσ, h⟩ := mem_irreducibleCharacters_iff.mp (character_mem_irreducibleCharacters ρ)
  exact ⟨n, σ, hσ, h, (key σ h).mpr hb⟩

variable {O O' K L G : Type*} [CommSemiring O] [CommSemiring O'] [Field K] [Field L]
  [Algebra O K] [Algebra O' L] [Algebra K L] [Group G] [Finite G]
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
    have habs := hρ.isAbsolutelyIrreducible_of_scalarSchur hK
    have habsL := (Representation.isAbsolutelyIrreducible_baseChange_iff (K := L)).mpr habs
    have hchar : algebraMap K L ∘ ρ.character = (ρ.baseChange L).character :=
      funext fun g ↦ (ρ.character_baseChange g).symm
    rw [hchar, character_mem_blockCharacters_iff_of_isAbsolutelyIrreducible habsL,
      character_mem_blockCharacters_iff_of_isAbsolutelyIrreducible habs]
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
  have h := (bijOn_algebraMap_comp_irreducibleCharacters L hK).subset_right
    (blockCharacters_subset_irreducibleCharacters L (mapRingHom G f b))
  have hpre : (fun χ : G → K ↦ algebraMap K L ∘ χ) ⁻¹'
      blockCharacters L (mapRingHom G f b) = blockCharacters K b :=
    Set.ext fun _ ↦ algebraMap_comp_mem_blockCharacters_iff hf hK
  rwa [hpre, Set.inter_eq_right.mpr (blockCharacters_subset_irreducibleCharacters K b)] at h

end TauCeti
