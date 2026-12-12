/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer

/-!
# Weil reciprocity on the projective line

Let `F` be a field. The places of `F(t) / F` are the places `P_π` of the monic irreducible
polynomials `π`, with residue field `F[t]/(π)`, and the place at infinity, with residue field `F`
(`TauCeti.Place.ratFuncEquivMonicIrreducible`). At each place `v` the residue of Milnor K-theory
followed by a transfer to `F` is an additive map `N_v ∂_v : K_{n+1}ᴹ(F(t)) → K_nᴹ(F)`
(`TauCeti.MilnorK.ratFuncTransferResidue`). At `P_π` it is the residue `∂_π` followed by the
transfer `N_π` of `F[t]/(π)`; at infinity it is the residue `∂_∞` itself, the transfer `N_∞` of the
residue field `F` being the identity.

**Weil reciprocity** says that these terms add up to zero: `Σ_v N_v ∂_v(y) = 0` for every
`y ∈ K_{n+1}ᴹ(F(t))`, a sum in which only finitely many terms are nonzero. This is Weil's formula
`-∂_∞(y) = Σ_π N_π(∂_π y)` (`TauCeti.MilnorK.neg_ratFuncInftyResidue_eq_finsum`) with the place at
infinity moved into the sum, which is now over all places of `F(t) / F`.

In degree two the corresponding product formula for the tame symbol and the field norms,
`∏_v N_{k(v)/F}(tameValue_v(f, g)) = 1`, is `TauCeti.Place.finprod_normUnits_tameValue_ratFunc`.

## Main definitions

* `TauCeti.MilnorK.ratFuncTransferResidue F n v`: the term `N_v ∂_v : K_{n+1}ᴹ(F(t)) → K_nᴹ(F)`
  of Weil reciprocity at a place `v` of `F(t) / F`.

## Main results

* `TauCeti.MilnorK.ratFuncTransferResidue_infty`,
  `TauCeti.MilnorK.ratFuncTransferResidue_adicOfIrreducible`: the term at infinity is `∂_∞`, and the
  term at `P_π` is `N_π ∂_π`.
* `TauCeti.MilnorK.hasFiniteSupport_ratFuncTransferResidue`: for a fixed class, only finitely many
  terms are nonzero.
* `TauCeti.MilnorK.finsum_ratFuncTransferResidue`: **Weil reciprocity on the projective line**,
  `Σ_v N_v ∂_v(y) = 0`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), §III.7.5, Weil Reciprocity Formula 7.5.1, and §III.6.5, Weil
  Reciprocity Formula 6.5.3.
-/

public section

open Polynomial TauCeti.Place

namespace TauCeti.MilnorK

variable {F : Type*} [Field F]

variable (F) in
/-- **The term of Weil reciprocity at a place** `v` of `F(t) / F`: the additive map
`N_v ∂_v : K_{n+1}ᴹ(F(t)) → K_nᴹ(F)`. At the place of a monic irreducible polynomial `π`, whose
residue field is `F[t]/(π)`, it is the residue `∂_π` followed by the transfer `N_π`
(`TauCeti.MilnorK.ratFuncTransferResidue_adicOfIrreducible`); at the place at infinity, whose
residue field is `F`, it is the residue `∂_∞` (`TauCeti.MilnorK.ratFuncTransferResidue_infty`). -/
noncomputable def ratFuncTransferResidue (n : ℕ) (v : Place F (RatFunc F)) :
    degree (RatFunc F) (n + 1) →ₗ[ℤ] degree F n :=
  ((ratFuncEquivMonicIrreducible F).symm v).elim (degreeRatFuncInftyResidue F n) fun π ↦
    ratFuncPlaceTransfer F n π ∘ₗ DirectSum.component ℤ _ _ π ∘ₗ ratFuncTotalResidue F n

/-- The term of Weil reciprocity at infinity is the residue `∂_∞`. -/
@[simp]
theorem ratFuncTransferResidue_infty (n : ℕ) :
    ratFuncTransferResidue F n (infty F) = degreeRatFuncInftyResidue F n := by
  simp [ratFuncTransferResidue]

/-- The term of Weil reciprocity at the place of a monic irreducible polynomial `π` is `N_π ∂_π`. -/
@[simp]
theorem ratFuncTransferResidue_adicOfIrreducible {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (y : degree (RatFunc F) (n + 1)) :
    ratFuncTransferResidue F n (adicOfIrreducible π.property.2) y =
      ratFuncPlaceTransfer F n π (ratFuncTotalResidue F n y π) := by
  simp [ratFuncTransferResidue, DirectSum.apply_eq_component ℤ]

/-- At the finite places only finitely many terms of Weil reciprocity are nonzero: `N_π ∂_π(y)`
vanishes whenever `∂_π(y)` does. -/
private theorem hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue {n : ℕ}
    (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun π : {π : F[X] // π.Monic ∧ Irreducible π} ↦
      ratFuncPlaceTransfer F n π (ratFuncTotalResidue F n y π) := by
  classical
  refine (ratFuncTotalResidue F n y).support.finite_toSet.subset fun π hπ ↦ ?_
  refine DFinsupp.mem_support_iff.2 fun h ↦ hπ ?_
  simp [h]

/-- For fixed `y`, the term `N_v ∂_v(y)` of Weil reciprocity vanishes at all but finitely many
places `v`. -/
theorem hasFiniteSupport_ratFuncTransferResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun v ↦ ratFuncTransferResidue F n v y := by
  -- Every nonzero term is at infinity or at a finite place where `N_π ∂_π(y) ≠ 0`.
  refine Set.Finite.subset (((hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue y).image
    fun π ↦ adicOfIrreducible π.property.2).insert (infty F)) fun v hv ↦ ?_
  obtain ⟨_ | π, rfl⟩ := (ratFuncEquivMonicIrreducible F).surjective v
  · simp
  · exact Set.mem_insert_of_mem _ ⟨π, by simpa using hv, by simp⟩

/-- **Weil reciprocity on the projective line**: for `y ∈ K_{n+1}ᴹ(F(t))`,
`Σ_v N_v ∂_v(y) = 0` in `K_nᴹ(F)`, the sum over all places `v` of `F(t) / F`, of which only
finitely many contribute (`TauCeti.MilnorK.hasFiniteSupport_ratFuncTransferResidue`). Here `N_π`
is the transfer of `F[t]/(π)` and `N_∞` is the identity. -/
theorem finsum_ratFuncTransferResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    ∑ᶠ v : Place F (RatFunc F), ratFuncTransferResidue F n v y = 0 := by
  have hfin := hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue y
  -- Split the sum into the place at infinity and the finite places, then use Weil's formula.
  rw [← finsum_comp_equiv (ratFuncEquivMonicIrreducible F),
    finsum_option (by simpa [Function.comp_def] using hfin)]
  have hcoe := (degree F n).subtype.toAddMonoidHom.map_finsum hfin
  simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] at hcoe
  apply Subtype.ext
  simp only [ratFuncEquivMonicIrreducible_none, ratFuncTransferResidue_infty,
    ratFuncEquivMonicIrreducible_some, ratFuncTransferResidue_adicOfIrreducible, Submodule.coe_add,
    coe_degreeRatFuncInftyResidue_apply, hcoe, ZeroMemClass.coe_zero]
  rw [← neg_ratFuncInftyResidue_eq_finsum, add_neg_cancel]

end TauCeti.MilnorK
