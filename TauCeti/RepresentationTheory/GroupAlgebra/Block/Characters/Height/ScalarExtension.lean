/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.ScalarExtension

/-!
# Height-zero characters under scalar extension

A compatible extension of the coefficient ring, the splitting field and the
residue field preserves the subset of ordinary block characters of height zero. Thus the
comparison of ordinary block characters also compares the sets counted in the Alperin–McKay
property.
-/

public section

open CategoryTheory MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

variable {O O' K L k k' G : Type*} [CommSemiring O] [CommSemiring O'] [Field K] [Field L]
  [Algebra O K] [Algebra O' L] [Algebra K L] [CommSemiring k] [CommSemiring k']
  [Group G] [Finite G] {f : O →+* O'} {g : k →+* k'} {π : O →+* k} {π' : O' →+* k'}
  {p : ℕ} {b : O[G]}
  (hf : (algebraMap O' L).comp f = (algebraMap K L).comp (algebraMap O K))
  (hK : ∀ V : FDRep K G, Simple V → Module.finrank K (V ⟶ V) = 1)
  (hg : Function.Injective g) (hπ : π'.comp f = g.comp π)

include hf hK hg hπ

/-- Under compatible extensions of the coefficient rings and fields, a character belongs to the
height-zero set of the extended block exactly when it belongs to that of the original block. -/
theorem algebraMap_comp_mem_heightZeroCharacters_iff {χ : G → K} :
    algebraMap K L ∘ χ ∈ heightZeroCharacters L p π' (mapRingHom G f b) ↔
      χ ∈ heightZeroCharacters K p π b := by
  rw [mem_heightZeroCharacters_iff, mem_heightZeroCharacters_iff,
    algebraMap_comp_mem_blockCharacters_iff hf hK, characterHeight_ringHom_comp,
    ← RingHom.comp_apply, ← mapRingHom_comp, hπ, mapRingHom_comp, RingHom.comp_apply,
    characterHeight_mapRingHom hg]

/-- Extension of character values maps the height-zero characters of a block bijectively onto
the height-zero characters of the extended block. -/
theorem bijOn_algebraMap_comp_heightZeroCharacters :
    Set.BijOn (fun χ : G → K ↦ algebraMap K L ∘ χ) (heightZeroCharacters K p π b)
      (heightZeroCharacters L p π' (mapRingHom G f b)) := by
  have h := (bijOn_algebraMap_comp_blockCharacters hf hK).subset_right
    (heightZeroCharacters_subset_blockCharacters L p π' (mapRingHom G f b))
  have hpre : (fun χ : G → K ↦ algebraMap K L ∘ χ) ⁻¹'
      heightZeroCharacters L p π' (mapRingHom G f b) = heightZeroCharacters K p π b :=
    Set.ext fun _ ↦ algebraMap_comp_mem_heightZeroCharacters_iff hf hK hg hπ
  rwa [hpre, Set.inter_eq_right.mpr (heightZeroCharacters_subset_blockCharacters K p π b)] at h

end TauCeti
