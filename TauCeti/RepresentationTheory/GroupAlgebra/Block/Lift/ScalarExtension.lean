/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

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

/-- Extending the coefficients of a central group algebra element and then reducing is the same
as reducing and then extending along the induced homomorphism of residue fields. -/
@[simp]
theorem _root_.MonoidAlgebra.centerMapRingHom_residue_centerMapRingHom
    (b : Subalgebra.center O O[G]) :
    centerMapRingHom G (residue O') (centerMapRingHom G f b) =
      centerMapRingHom G (ResidueField.map f) (centerMapRingHom G (residue O) b) := by
  apply Subtype.ext
  simp only [coe_centerMapRingHom]
  rw [← RingHom.comp_apply, ← mapRingHom_comp, ← RingHom.comp_apply, ← mapRingHom_comp,
    IsLocalRing.ResidueField.map_comp_residue]

/-- Extending coefficients along a local homomorphism between Henselian local rings induces a
bijection on block idempotents when the source residue field splits the finite group. -/
theorem bijOn_centerMapRingHom_isBlockIdempotent_of_scalarSchur [Finite G]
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
    rw [centerMapRingHom_residue_centerMapRingHom]
    exact (hO.mapsTo hb).centerMapRingHom_of_scalarSchur hk fk
  refine ⟨hmaps, ?_, ?_⟩
  · intro b hb c hc heq
    apply hO.injOn hb hc
    apply centerMapRingHom_injective G fk.injective
    simpa only [centerMapRingHom_residue_centerMapRingHom] using
      congrArg (centerMapRingHom G (residue O')) heq
  · intro b' hb'
    obtain ⟨c, hc, heq⟩ := exists_isBlockIdempotent_centerMapRingHom_eq_of_scalarSchur hk fk
      (hO'.mapsTo hb')
    obtain ⟨b, hb, rfl⟩ := hO.surjOn hc
    refine ⟨b, hb, hO'.injOn (hmaps hb) hb' ?_⟩
    simpa only [centerMapRingHom_residue_centerMapRingHom] using heq

end TauCeti
