/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.Transfer
import Mathlib.Algebra.FiniteSupport.Basic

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

For `x ∈ K_nᴹ(F)` and a unit `f` of `F(t)`, the term of the class `x {f}` at `v` is
`ord_v(f) deg(v) x`: its residue at `v` is `ord_v(f)` times the image of `x` in the Milnor K-group
of the residue field, and the transfer of that image is `deg(v) x`. In degree one, for the class
`{f}`, Weil reciprocity is therefore `Σ_v ord_v(f) deg(v) = 0`, the statement that the principal
divisor of `f` has degree zero.

In degree two the corresponding product formula for the tame symbol and the field norms,
`∏_v N_{k(v)/F}(tameValue_v(f, g)) = 1`, is `TauCeti.Place.finprod_normUnits_tameValue_ratFunc`.

## Main definitions

* `TauCeti.MilnorK.ratFuncTransferResidue F n v`: the term `N_v ∂_v : K_{n+1}ᴹ(F(t)) → K_nᴹ(F)`
  of Weil reciprocity at a place `v` of `F(t) / F`.

## Main results

* `TauCeti.MilnorK.ratFuncTransferResidue_infty`,
  `TauCeti.MilnorK.ratFuncTransferResidue_adicOfIrreducible`: the term at infinity is `∂_∞`, and the
  term at `P_π` is `N_π ∂_π`.
* `TauCeti.MilnorK.ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some`: the term at the
  finite place indexed by `π` is `N_π ∂_π`.
* `TauCeti.MilnorK.ratFuncTransferResidue_map_C_mul_ofUnit`,
  `TauCeti.MilnorK.ratFuncTransferResidue_degreeOneEquiv`: the term of `x {f}` at `v` is
  `ord_v(f) deg(v) x`, and the term of `{f}` is `ord_v(f) deg(v)` in `K_0ᴹ(F) = ℤ`.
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

/-- The term of Weil reciprocity at the finite place indexed by a monic irreducible polynomial `π`
is `N_π ∂_π`. This is not a simp lemma: main's simp lemma
`TauCeti.Place.ratFuncEquivMonicIrreducible_some` rewrites its left-hand side first. -/
theorem ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some {n : ℕ}
    (π : {π : F[X] // π.Monic ∧ Irreducible π}) (y : degree (RatFunc F) (n + 1)) :
    ratFuncTransferResidue F n (ratFuncEquivMonicIrreducible F (some π)) y =
      ratFuncPlaceTransfer F n π (ratFuncTotalResidue F n y π) := by
  simp [ratFuncTransferResidue, DirectSum.apply_eq_component ℤ]

/-- The term of Weil reciprocity at the place of a monic irreducible polynomial `π` is `N_π ∂_π`. -/
@[simp]
theorem ratFuncTransferResidue_adicOfIrreducible {n : ℕ} {π : F[X]} (hm : π.Monic)
    (hπ : Irreducible π) (y : degree (RatFunc F) (n + 1)) :
    ratFuncTransferResidue F n (adicOfIrreducible hπ) y =
      ratFuncPlaceTransfer F n ⟨π, hm, hπ⟩ (ratFuncTotalResidue F n y ⟨π, hm, hπ⟩) := by
  rw [← ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some, ratFuncEquivMonicIrreducible_some]

/-- **The term of Weil reciprocity on `x {f}`**: for `x ∈ K_nᴹ(F)` and a unit `f` of `F(t)`, the
term at a place `v` of the class `x {f}` of `K_{n+1}ᴹ(F(t))` is `ord_v(f) deg(v) x`. Here `y` is
`x {f}`, as an element of degree `n + 1`. -/
theorem ratFuncTransferResidue_map_C_mul_ofUnit {n : ℕ} (v : Place F (RatFunc F))
    (x : degree F n) (f : (RatFunc F)ˣ) (y : degree (RatFunc F) (n + 1))
    (hy : (y : MilnorK (RatFunc F)) = map RatFunc.C (x : MilnorK F) * ofUnit f) :
    ratFuncTransferResidue F n v y = (v.ord (f : RatFunc F) * v.degree) • x := by
  obtain ⟨_ | π, rfl⟩ := (ratFuncEquivMonicIrreducible F).surjective v
  · -- At infinity `∂_∞(x {f}) = x ∂_∞{f} = -deg(f) x`, with `ord_∞ f = -deg f` and `deg ∞ = 1`.
    apply Subtype.ext
    simp only [ratFuncEquivMonicIrreducible_none, ratFuncTransferResidue_infty,
      coe_degreeRatFuncInftyResidue_apply, hy, ratFuncInftyResidue_map_C_mul,
      ratFuncInftyResidue_ofUnit, ord_infty, degree_infty, Nat.cast_one, mul_one,
      NegMemClass.coe_neg, SetLike.val_smul, neg_smul, mul_neg, zsmul_eq_mul']
  · -- At `π` the residue is `ord_π(f) res_π(x)`, and `N_π(res_π x) = deg(π) x`.
    have h : ratFuncTotalResidue F n y π =
        (adicOfIrreducible π.property.2).ord (f : RatFunc F) • degreeMap (algebraMap F _) n x :=
      Subtype.ext (by
        rw [coe_ratFuncTotalResidue_apply, hy, ratFuncResidue_map_C_mul, ratFuncResidue_ofUnit,
          SetLike.val_smul, coe_degreeMap, zsmul_eq_mul'])
    rw [ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some, h,
      ratFuncEquivMonicIrreducible_some, map_zsmul, ratFuncPlaceTransfer_degreeMap_algebraMap,
      degree_adicOfIrreducible, mul_smul, natCast_zsmul]

/-- **The terms in degree one**: for a unit `f` of `F(t)`, the term at a place `v` of the class
`{f}` of `K_1ᴹ(F(t))` is `ord_v(f) deg(v)` in `K_0ᴹ(F) = ℤ`. -/
theorem ratFuncTransferResidue_degreeOneEquiv (v : Place F (RatFunc F)) (f : (RatFunc F)ˣ) :
    ratFuncTransferResidue F 0 v (degreeOneEquiv (Additive.ofMul f)) =
      degreeZeroEquiv (v.ord (f : RatFunc F) * v.degree) := by
  rw [ratFuncTransferResidue_map_C_mul_ofUnit v (degreeZeroEquiv 1) f _
    (by simp [coe_degreeZeroEquiv]), ← map_zsmul, smul_eq_mul, mul_one]

/-- The terms of Weil reciprocity at the finite places, indexed by the monic irreducible
polynomials, are those of Weil's formula, so only finitely many of them are nonzero. -/
private theorem hasFiniteSupport_ratFuncTransferResidue_some {n : ℕ}
    (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun π ↦
      ratFuncTransferResidue F n (ratFuncEquivMonicIrreducible F (some π)) y := by
  simpa only [ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some] using
    hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue y

/-- For fixed `y`, the term `N_v ∂_v(y)` of Weil reciprocity vanishes at all but finitely many
places `v`. -/
theorem hasFiniteSupport_ratFuncTransferResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    Function.HasFiniteSupport fun v ↦ ratFuncTransferResidue F n v y := by
  -- Indexed by `Option` of the monic irreducible polynomials, the support is that of the finite
  -- places together with possibly the place at infinity.
  have h : Function.HasFiniteSupport fun o ↦
      ratFuncTransferResidue F n (ratFuncEquivMonicIrreducible F o) y :=
    Set.finite_option.2 (hasFiniteSupport_ratFuncTransferResidue_some y)
  simpa using h.fun_comp_of_injective (ratFuncEquivMonicIrreducible F).symm.injective

/-- **Weil reciprocity on the projective line**: for `y ∈ K_{n+1}ᴹ(F(t))`,
`Σ_v N_v ∂_v(y) = 0` in `K_nᴹ(F)`, the sum over all places `v` of `F(t) / F`, of which only
finitely many contribute (`TauCeti.MilnorK.hasFiniteSupport_ratFuncTransferResidue`). Here `N_π`
is the transfer of `F[t]/(π)` and `N_∞` is the identity. -/
theorem finsum_ratFuncTransferResidue {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    ∑ᶠ v : Place F (RatFunc F), ratFuncTransferResidue F n v y = 0 := by
  have hfin := hasFiniteSupport_ratFuncPlaceTransfer_ratFuncTotalResidue y
  -- Split the sum into the place at infinity and the finite places, then use Weil's formula.
  rw [← finsum_comp_equiv (ratFuncEquivMonicIrreducible F),
    finsum_option (hasFiniteSupport_ratFuncTransferResidue_some y)]
  have hcoe := (degree F n).subtype.toAddMonoidHom.map_finsum hfin
  simp only [LinearMap.toAddMonoidHom_coe, Submodule.coe_subtype] at hcoe
  apply Subtype.ext
  simp only [ratFuncEquivMonicIrreducible_none, ratFuncTransferResidue_infty,
    ratFuncTransferResidue_ratFuncEquivMonicIrreducible_some, Submodule.coe_add,
    coe_degreeRatFuncInftyResidue_apply, hcoe, ZeroMemClass.coe_zero]
  rw [← neg_ratFuncInftyResidue_eq_finsum, add_neg_cancel]

end TauCeti.MilnorK
