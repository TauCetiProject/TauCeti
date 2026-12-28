/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.MonoidAlgebra.Center.ResidueField
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.CentralCharacter.Split
public import TauCeti.RepresentationTheory.GroupAlgebra.Block.Lift

/-!
# Scalar extension of lifted block idempotents

For a local homomorphism between Henselian local rings, coefficient extension on the centres of
the group algebras commutes with reduction. If the source residue field splits the group, this
gives a bijection on block idempotents over the local rings. In particular the lift of a residue
block extends to the lift of its image in the larger residue field.
-/

public section

open CategoryTheory IsLocalRing MonoidAlgebra
open scoped MonoidAlgebra

namespace TauCeti

variable {O O' G : Type*} [CommRing O] [CommRing O'] [IsLocalRing O] [IsLocalRing O']
  [Group G] (f : O →+* O') [IsLocalHom f]

/-- Extending coefficients along a local homomorphism between Henselian local rings induces a
bijection on block idempotents when the source residue field splits the finite group. -/
theorem _root_.RingHom.bijOn_centerMapRingHom_isBlockIdempotent_of_scalarSchur [Finite G]
    [HenselianRing O (maximalIdeal O)] [HenselianRing O' (maximalIdeal O')]
    (hk : ∀ V : FDRep (ResidueField O) G, Simple V →
      Module.finrank (ResidueField O) (V ⟶ V) = 1) :
    Set.BijOn (centerMapRingHom G f) {b | IsBlockIdempotent b} {b' | IsBlockIdempotent b'} := by
  have hO := bijOn_centerMapRingHom_isBlockIdempotent (G := G) (maximalIdeal O)
    residue_surjective (ker_residue (R := O))
  have hO' := bijOn_centerMapRingHom_isBlockIdempotent (G := G) (maximalIdeal O')
    residue_surjective (ker_residue (R := O'))
  let fk := ResidueField.map f
  have hmaps : Set.MapsTo (centerMapRingHom G f)
      {b | IsBlockIdempotent b} {b' | IsBlockIdempotent b'} := by
    intro b hb
    refine (isBlockIdempotent_centerMapRingHom_iff (maximalIdeal O') residue_surjective
      ker_residue (hb.isIdempotentElem.map _)).mp ?_
    rw [f.centerMapRingHom_residue_centerMapRingHom]
    exact (hO.mapsTo hb).centerMapRingHom_of_scalarSchur hk fk
  refine ⟨hmaps, ?_, ?_⟩
  · intro b hb c hc heq
    apply hO.injOn hb hc
    apply centerMapRingHom_injective G fk.injective
    simpa only [f.centerMapRingHom_residue_centerMapRingHom] using
      congrArg (centerMapRingHom G (residue O')) heq
  · intro b' hb'
    obtain ⟨c, hc, heq⟩ := exists_isBlockIdempotent_centerMapRingHom_eq_of_scalarSchur hk fk
      (hO'.mapsTo hb')
    obtain ⟨b, hb, rfl⟩ := hO.surjOn hc
    refine ⟨b, hb, hO'.injOn (hmaps hb) hb' ?_⟩
    simpa only [f.centerMapRingHom_residue_centerMapRingHom] using heq

end TauCeti
