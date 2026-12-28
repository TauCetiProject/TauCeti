/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Cyclotomic.Completion
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Characters.Height.ScalarExtension
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift.ScalarExtension
import TauCeti.RepresentationTheory.Induction.Cyclotomic.SplittingField
import TauCeti.RepresentationTheory.Modular.Splitting.ResidueField

/-!
# Block characters under a change of modular system

If a complete DVR has residue characteristic `p` and its characteristic zero fraction field
contains a primitive `e`-th root of unity, its blocks and their ordinary and height-zero
characters can be read over a finite place of the `e`-th cyclotomic field. This applies to every
finite group whose exponent divides `e`.
-/

public section

open CategoryTheory IsDedekindDomain IsLocalRing NumberField MonoidAlgebra
open scoped MonoidAlgebra

namespace IsPrimitiveRoot

open TauCeti TauCeti.Cyclotomic

variable {e : ℕ} [NeZero e] {O K : Type*} [CommRing O] [IsDomain O]
  [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O]
  [Field K] [CharZero K] [Algebra O K] [IsFractionRing O K]

local notation "F" => complexField e

/-- Changing from a complete modular system with a primitive `e`-th root of unity to the
cyclotomic system below it gives a bijection on block idempotents. Extension of values gives
bijections on the ordinary and height-zero characters of corresponding blocks. The same maps
work for every finite group whose exponent divides `e`. -/
theorem exists_bijOn_blocks_and_characters {p : ℕ} [Fact p.Prime]
    [CharP (ResidueField O) p] {ζ : K} (hζ : IsPrimitiveRoot ζ e) :
    ∃ v : HeightOneSpectrum (𝓞 F), (p : 𝓞 F) ∈ v.asIdeal ∧
      ∃ (f : v.adicCompletion F →+* K) (fO : v.adicCompletionIntegers F →+* O),
        IsLocalHom fO ∧
        (algebraMap O K).comp fO = f.comp (algebraMap (v.adicCompletionIntegers F) _) ∧
        f (algebraMap F (v.adicCompletion F) (complexField.zeta e)) = ζ ∧
        ∀ {G : Type*} [Group G] [Finite G], Monoid.exponent G ∣ e →
          Set.BijOn (centerMapRingHom G fO) {b | IsBlockIdempotent b}
            {b | IsBlockIdempotent b} ∧
          ∀ b : Subalgebra.center (v.adicCompletionIntegers F) (v.adicCompletionIntegers F)[G],
            Set.BijOn (fun χ ↦ f ∘ χ)
              (blockCharacters (v.adicCompletion F) (b : (v.adicCompletionIntegers F)[G]))
              (blockCharacters K (centerMapRingHom G fO b : O[G])) ∧
            Set.BijOn (fun χ ↦ f ∘ χ)
              (heightZeroCharacters (v.adicCompletion F) p (residue _)
                (b : (v.adicCompletionIntegers F)[G]))
              (heightZeroCharacters K p (residue O) (centerMapRingHom G fO b : O[G])) := by
  obtain ⟨v, hv, f, fO, hlocal, hroot, hcomm⟩ :=
    hζ.exists_modularSystemEmbedding (O := O) (p := p)
  refine ⟨v, hv, f, fO, hlocal, hcomm, hroot, ?_⟩
  intro G _ _ hG
  have hk := finrank_end_eq_one_residueField_adicCompletionIntegers_of_isPrimitiveRoot (G := G)
    (complexField.isPrimitiveRoot_zeta e) hG v hv
  refine ⟨fO.bijOn_centerMapRingHom_isBlockIdempotent_of_scalarSchur hk, ?_⟩
  let : Algebra (v.adicCompletion F) K := f.toAlgebra
  have hK (V : FDRep (v.adicCompletion F) G) (hV : CategoryTheory.Simple V) :
      Module.finrank (v.adicCompletion F) (V ⟶ V) = 1 :=
    finrank_end_eq_one_of_isPrimitiveRoot (isPrimitiveRoot_embedding_zeta v) hG V
  intro b
  rw [coe_centerMapRingHom]
  exact ⟨bijOn_algebraMap_comp_blockCharacters hcomm hK,
    bijOn_algebraMap_comp_heightZeroCharacters hcomm hK (ResidueField.map fO).injective
      (ResidueField.map_comp_residue fO).symm⟩

end IsPrimitiveRoot
