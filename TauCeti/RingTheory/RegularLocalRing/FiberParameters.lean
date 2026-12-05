/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

import TauCeti.RingTheory.LocalRing.MaximalIdeal.Quotient

/-!
# Lifting regular parameters from the closed fibre

The images of base parameters together with lifts of parameters of the closed fibre
generate the target maximal ideal. With going down and regularity of the base and closed
fibre, these chosen generators have minimal length and form a regular sequence.

The construction is adapted from [Axiom Math's `MMP`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/RegularLocalRing/FlatRegularParameters.lean#L59-L112),
using the native dimension formula and ascent of regularity.
-/

public section

namespace TauCeti.IsRegularLocalRing

open _root_.IsLocalRing _root_.Ideal RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing S]

local notation "J" => Ideal.map (algebraMap R S) (maximalIdeal R)
local notation "F" => S ⧸ J

/-- The concatenation of the chosen base parameters and lifts of closed-fibre parameters
is a minimal generating regular sequence for the target maximal ideal. -/
theorem isRegular_map_append_of_fiber [IsRegularLocalRing R]
    [IsNoetherianRing S] [Algebra.HasGoingDown R S]
    [IsRegularLocalRing F] {a : List R} {b : List S}
    (ha : ofList a = maximalIdeal R)
    (ha_length : a.length = (maximalIdeal R).spanFinrank)
    (hb : ofList (b.map (Ideal.Quotient.mk J)) = maximalIdeal F)
    (hb_length : b.length = (maximalIdeal F).spanFinrank) :
    ofList (a.map (algebraMap R S) ++ b) = maximalIdeal S ∧
      (a.map (algebraMap R S) ++ b).length = (maximalIdeal S).spanFinrank ∧
      IsRegular S (a.map (algebraMap R S) ++ b) := by
  have : IsLocalHom (algebraMap R S) :=
    (algebraMap R S).isLocalHom_of_nontrivial_quotient_map_maximalIdeal
  have hS : IsRegularLocalRing S := of_hasGoingDown_of_quotient_map_maximalIdeal (R := R)
  have hspan : ofList (a.map (algebraMap R S) ++ b) = maximalIdeal S :=
    IsLocalRing.ofList_map_append_eq_maximalIdeal_of_quotient ha
      (hb.trans (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm)
  have hlength : (a.map (algebraMap R S) ++ b).length = (maximalIdeal S).spanFinrank := by
    rw [List.length_append, List.length_map, ha_length, hb_length]
    have h := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal R (S := S)
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
      ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
      ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := F)] at h
    exact_mod_cast h.symm
  exact ⟨hspan, hlength, isRegular_of_ofList_eq_maximalIdeal hspan hlength.le⟩

end TauCeti.IsRegularLocalRing
