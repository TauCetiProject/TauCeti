/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.RegularLocalRing.Flat
public import TauCeti.RingTheory.RegularLocalRing.CohenMacaulay

/-!
# Lifting regular parameters from the closed fibre

The images of base parameters together with lifts of parameters of the closed fibre
generate the target maximal ideal. With going down and regularity of the base and closed
fibre, these chosen generators have minimal length and form a regular sequence.

The construction is adapted from [Axiom Math's `MMP`](https://github.com/AxiomMath/MMP/blob/53e5ba1a99cff54a19cae10b910942ef991710e2/MMP/RingTheory/RegularLocalRing/FlatRegularParameters.lean#L59-L112),
using the native dimension formula and ascent of regularity.
-/

public section

namespace TauCeti

open _root_.IsLocalRing _root_.Ideal RingTheory.Sequence

variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] [IsLocalRing S]

local notation "J" => Ideal.map (algebraMap R S) (maximalIdeal R)
local notation "F" => S ⧸ J

/-- Base maximal-ideal generators followed by lifts of generators of its closed-fibre
quotient generate the target maximal ideal. -/
theorem ofList_map_append_eq_maximalIdeal_of_quotient [IsLocalRing R] [IsLocalHom (algebraMap R S)]
    {a : List R} {b : List S}
    (ha : ofList a = maximalIdeal R)
    (hb : ofList (b.map (Ideal.Quotient.mk J)) = (maximalIdeal S).map (Ideal.Quotient.mk J)) :
    ofList (a.map (algebraMap R S) ++ b) = maximalIdeal S := by
  rw [← Ideal.map_ofList] at hb
  have h := congrArg (Ideal.comap (Ideal.Quotient.mk J)) hb
  simp only [Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
    ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left (map_maximalIdeal_le (algebraMap R S))]
    at h
  rw [Ideal.ofList_append, ← Ideal.map_ofList, ha, sup_comm]
  exact h

/-- The concatenation of the chosen base parameters and lifts of closed-fibre parameters
is a minimal generating regular sequence for the target maximal ideal. -/
theorem regularParameters_map_append_of_fibre [IsRegularLocalRing R]
    [IsNoetherianRing S] [Algebra.HasGoingDown R S]
    [IsRegularLocalRing F] {a : List R} {b : List S}
    (ha : ofList a = maximalIdeal R)
    (ha_length : a.length = (maximalIdeal R).spanFinrank)
    (hb : ofList (b.map (Ideal.Quotient.mk J)) = maximalIdeal F)
    (hb_length : b.length = (maximalIdeal F).spanFinrank) :
    ofList (a.map (algebraMap R S) ++ b) = maximalIdeal S ∧
      (a.map (algebraMap R S) ++ b).length = (maximalIdeal S).spanFinrank ∧
      IsRegular S (a.map (algebraMap R S) ++ b) := by
  have hJ : J ≠ ⊤ := Ideal.Quotient.nontrivial_iff.mp inferInstance
  have : IsLocalHom (algebraMap R S) :=
    ((local_hom_tfae (algebraMap R S)).out 1 3).mpr (le_maximalIdeal hJ)
  have hS : IsRegularLocalRing S :=
    TauCeti.IsRegularLocalRing.of_hasGoingDown_of_quotient_map_maximalIdeal (R := R)
  have hspan : ofList (a.map (algebraMap R S) ++ b) = maximalIdeal S :=
    ofList_map_append_eq_maximalIdeal_of_quotient ha
      (hb.trans (map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective).symm)
  have hlength : (a.map (algebraMap R S) ++ b).length = (maximalIdeal S).spanFinrank := by
    rw [List.length_append, List.length_map, ha_length, hb_length]
    have h := ringKrullDim_eq_ringKrullDim_add_ringKrullDim_quotient_map_maximalIdeal R (S := S)
    rw [← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := S),
      ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := R),
      ← _root_.IsRegularLocalRing.spanFinrank_maximalIdeal (R := F)] at h
    exact_mod_cast h.symm
  exact ⟨hspan, hlength,
    TauCeti.IsRegularLocalRing.isRegular_of_ofList_eq_maximalIdeal hspan hlength.le⟩

end TauCeti
