/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.RepresentationRing.Basic
public import TauCeti.RepresentationTheory.BaseChange

/-!
# Scalar extension of the Green ring

Scalar extension on finite-dimensional representations induces a ring homomorphism on their
split Grothendieck rings. The additive map is the existing `SplitK0.map` of `baseChangeFDRep`;
the existing unit and tensor comparison isomorphisms make it a ring homomorphism. No
semisimplicity or finiteness assumption on the monoid is required.

The character of the extended class is its original character read in the extension field.
The comparison with the exact group-algebra Grothendieck ring is proved in
`TauCeti/RepresentationTheory/GrothendieckGroup/GroupAlgebra/GreenRing/BaseChange.lean`.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Springer GTM 42 (1977),
  Part III, §14.1 and §15.5.
-/

public section

open CategoryTheory MonoidalCategory

namespace TauCeti

universe u v

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K]
  {G : Type v} [Monoid G]

private noncomputable def greenBaseChangeInvariant :
    SplitK0.AdditiveInvariant (FDRep k G) (repRing K G) :=
  (SplitK0.lift (C := FDRep k G) (G := repRing K G)).symm
    (SplitK0.map (baseChangeFDRep K))

/-- Scalar extension on the Green ring, sending `[V]` to `[K ⊗[k] V]`. -/
noncomputable def repRingBaseChange : repRing k G →+* repRing K G :=
  SplitK0.liftRingHom (greenBaseChangeInvariant K)
    (by
      change SplitK0.map (baseChangeFDRep K) (SplitK0.of (𝟙_ (FDRep k G))) = 1
      rw [SplitK0.map_of, baseChangeFDRep_obj, SplitK0.one_def]
      exact SplitK0.of_congr (baseChangeFDRepUnitIso K))
    (by
      intro V W
      change SplitK0.map (baseChangeFDRep K) (SplitK0.of (V ⊗ W)) =
        SplitK0.map (baseChangeFDRep K) (SplitK0.of V) *
          SplitK0.map (baseChangeFDRep K) (SplitK0.of W)
      simp only [SplitK0.map_of, baseChangeFDRep_obj, SplitK0.of_mul_of]
      exact SplitK0.of_congr (baseChangeFDRepTensorIso K V W))

/-- Scalar extension sends the split class of a representation to its extended split class. -/
@[simp]
theorem repRingBaseChange_of (V : FDRep k G) :
    repRingBaseChange K (SplitK0.of V) =
      SplitK0.of (FDRep.of (Representation.baseChange K V.ρ)) := by
  rw [repRingBaseChange, SplitK0.liftRingHom_of]
  change SplitK0.map (baseChangeFDRep K) (SplitK0.of V) = _
  rw [SplitK0.map_of, baseChangeFDRep_obj]

/-- The character of an extended Green-ring class is its character in the extension field. -/
theorem repRingCharacter_repRingBaseChange (x : repRing k G) (g : G) :
    repRingCharacter K G (repRingBaseChange K x) g =
      algebraMap k K (repRingCharacter k G x g) := by
  induction x using SplitK0.induction_on with
  | zero => simp
  | of V =>
    rw [repRingBaseChange_of, repRingCharacter_of, repRingCharacter_of,
      FDRep.character_baseChange, Function.comp_apply]
  | add a b ha hb =>
    simpa only [map_add, Pi.add_apply] using congrArg₂ (· + ·) ha hb
  | neg a ha =>
    simpa only [map_neg, Pi.neg_apply] using congrArg Neg.neg ha

end TauCeti
