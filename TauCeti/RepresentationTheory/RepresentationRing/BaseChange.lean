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

open CategoryTheory MonoidalCategory TensorProduct

namespace TauCeti

universe u v

variable {k : Type u} (K : Type u) [Field k] [Field K] [Algebra k K]
  {G : Type v} [Monoid G]

/-- Scalar extension on the Green ring, sending `[V]` to `[K ⊗[k] V]`. -/
noncomputable def repRingBaseChange : repRing k G →+* repRing K G :=
  letI := baseChangeFDRepMonoidal (k := k) (G := G) K
  SplitK0.mapRingHom (baseChangeFDRep K)

/-- Scalar extension sends the split class of a representation to its extended split class. -/
@[simp]
theorem repRingBaseChange_of (V : FDRep k G) :
    repRingBaseChange K (SplitK0.of V) =
      SplitK0.of (FDRep.of (Representation.baseChange K V.ρ)) := by
  rw [repRingBaseChange, SplitK0.mapRingHom_of, baseChangeFDRep_obj]

/-- The character of an extended Green-ring class is its character in the extension field. -/
theorem repRingCharacter_repRingBaseChange (x : repRing k G) (g : G) :
    repRingCharacter K G (repRingBaseChange K x) g =
      algebraMap k K (repRingCharacter k G x g) := by
  have h : (repRingCharacter K G).comp (repRingBaseChange K) =
      ((algebraMap k K).compLeft G).comp (repRingCharacter k G) := by
    apply SplitK0.ringHom_ext
    intro V
    ext g
    simp only [RingHom.comp_apply, repRingBaseChange_of, repRingCharacter_of,
      FDRep.character_baseChange, Function.comp_apply, RingHom.compLeft_apply]
  exact congrFun (DFunLike.congr_fun h x) g

end TauCeti
