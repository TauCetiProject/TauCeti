/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorK.RatFunc
public import TauCeti.RingTheory.MilnorK.Transfer.Residue.Place
import TauCeti.FieldTheory.FunctionField.ConstantExtension.RatFunc
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fibre
import TauCeti.FieldTheory.FunctionField.Place.Extension.Fundamental
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop

/-!
# The residue formula for a constant extension of `F(t)`

Let `E / F` be a normal extension of prime degree. Then `E(t) / F(t)` is normal of the same degree,
and for every place `P` of `F(t) / F` the residues and transfers of Milnor K-theory satisfy

`∂_P ∘ N_{E(t)/F(t)} = Σ_{Q ∣ P} N_{κ(Q)/κ(P)} ∘ ∂_Q : K_{n+1}ᴹ(E(t)) → K_nᴹ(κ(P))`,

the sum over the places `Q` of `E(t) / E` over `P`
(`TauCeti.MilnorK.degreeMilnorResidue_towerTransfer_eq_sum_ratFunc`). There is a single place over
the place at infinity, and both residue fields at infinity are the constants, so that

`∂_∞ ∘ N_{E(t)/F(t)} = N_{E/F} ∘ ∂_∞ : K_{n+1}ᴹ(E(t)) → K_nᴹ(F)`

(`TauCeti.MilnorK.degreeRatFuncInftyResidue_towerTransfer`). The field `E(t)` carries any structure
of `F(t)`-algebra that sends `t` to `t` and is compatible with the constants, and the transfers are
taken along any generating lists.

## Main results

* `TauCeti.MilnorK.degreeMilnorResidue_towerTransfer_eq_sum_ratFunc`: the formula at a place of
  `F(t)`.
* `TauCeti.MilnorK.degreeRatFuncInftyResidue_towerTransfer`: the formula at infinity, for the
  residue `TauCeti.MilnorK.degreeRatFuncInftyResidue` with values in the Milnor K-theory of the
  constants.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.9 and Proposition III.7.6.4.
-/

public section

open Module TauCeti.Place

open scoped WithZero

universe u

namespace TauCeti.MilnorK

/-! ### The residue field at infinity -/

section Infinity

variable {F E : Type u} [Field F] [Field E]

variable (F) in
/-- The identification of `F` with the residue field at infinity of `F(t)`, in the form on which the
residues of the valuation of `P_∞` take values. -/
private noncomputable def constEquivInfty :
    F ≃+* IsLocalRing.ResidueField (infty F).valuation.valuationSubring :=
  (inftyResidueFieldEquiv F).toRingEquiv.trans (infty F).residueFieldEquivValuationSubring

/-- A constant is sent to the residue of the constant function. -/
private theorem constEquivInfty_apply (c : F) :
    constEquivInfty F c = IsLocalRing.residue _ ⟨algebraMap F (RatFunc F) c,
      integers_def (infty F) ▸ (infty F).algebraMap_mem_integers c⟩ := by
  rw [constEquivInfty, RingEquiv.trans_apply, AlgEquiv.coe_toRingEquiv,
    inftyResidueFieldEquiv_apply, algebraMap_residueField,
    residueFieldEquivValuationSubring_residue]
  rfl -- the algebra map from `F` to the valuation ring is `algebraMap F (RatFunc F)` by definition

/-- The identifications of the residue fields at infinity with the constants are compatible with
`F → E`. -/
private theorem constEquivInfty_algebraMap [Algebra F E] [Algebra (RatFunc F) (RatFunc E)]
    [IsScalarTower F (RatFunc F) (RatFunc E)] [(infty F).valuation.HasExtension (infty E).valuation]
    (c : F) :
    constEquivInfty E (algebraMap F E c) = algebraMap _ _ (constEquivInfty F c) := by
  rw [constEquivInfty_apply, constEquivInfty_apply, IsLocalRing.ResidueField.algebraMap_residue]
  refine congrArg _ (Subtype.ext ?_)
  rw [Valuation.HasExtension.coe_algebraMap_valuationSubring_eq]
  exact (IsScalarTower.algebraMap_apply F E (RatFunc E) c).symm.trans
    (IsScalarTower.algebraMap_apply F (RatFunc F) (RatFunc E) c)

/-- The residue of the valuation at infinity is the image of `∂_∞`. -/
private theorem degreeMap_constEquivInfty_degreeRatFuncInftyResidue (t : (RatFunc F)ˣ)
    (ht : (infty F).valuation.ord (t : RatFunc F) = 1) {n : ℕ} (x : degree (RatFunc F) (n + 1)) :
    degreeMap (constEquivInfty F).toRingHom n (degreeRatFuncInftyResidue F n x) =
      (infty F).valuation.degreeMilnorResidue t ht n x := by
  have he : (constEquivInfty F).toRingHom =
      ((infty F).residueFieldEquivValuationSubring : (infty F).ResidueField →+* _).comp
        (algebraMap F (infty F).ResidueField) := by
    ext c
    simp [constEquivInfty]
  refine Subtype.ext ?_
  rw [coe_degreeMap, he, coe_degreeRatFuncInftyResidue_apply, map_ratFuncInftyResidue t ht,
    Valuation.coe_degreeMilnorResidue_apply]

end Infinity

/-! ### The residue formulas -/

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [Normal F E]
  [Algebra (RatFunc F) (RatFunc E)] [IsScalarTower F (RatFunc F) (RatFunc E)]
  [FiniteDimensional (RatFunc F) (RatFunc E)]
  (hX : algebraMap (RatFunc F) (RatFunc E) RatFunc.X = RatFunc.X) (hp : (finrank F E).Prime)
  {l : List (RatFunc E)} (h : IntermediateField.adjoin (RatFunc F) {b | b ∈ l} = ⊤)

include hX hp

/-- **The residue formula for a constant extension of prime degree** (Weibel, *K-book*,
Exercise III.7.9). Let `E / F` be normal of prime degree and let `P` be a place of `F(t) / F`. Then
`∂_P(N_{E(t)/F(t)} x) = Σ_{Q ∣ P} N_{κ(Q)/κ(P)}(∂_Q x)` for every `x ∈ K_{n+1}ᴹ(E(t))`, where the
sum runs over the places of `E(t) / E` over `P`. -/
theorem degreeMilnorResidue_towerTransfer_eq_sum_ratFunc (P : Place F (RatFunc F))
    [Fintype {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = P}]
    (t : (RatFunc F)ˣ) (ht : P.valuation.ord (t : RatFunc F) = 1)
    (s : {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = P} → (RatFunc E)ˣ)
    (hs : ∀ Q, Q.val.valuation.ord (s Q : RatFunc E) = 1)
    {l' : ∀ Q : {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = P},
      List (IsLocalRing.ResidueField Q.val.valuation.valuationSubring)}
    (h' : ∀ Q, IntermediateField.adjoin (IsLocalRing.ResidueField P.valuation.valuationSubring)
      {b | b ∈ l' Q} = ⊤) {n : ℕ} (x : degree (RatFunc E) (n + 1)) :
    P.valuation.degreeMilnorResidue t ht n (towerTransfer h (n + 1) x) =
      ∑ Q, towerTransfer (h' Q) n (Q.val.valuation.degreeMilnorResidue (s Q) (hs Q) n x) := by
  have := normal_ratFunc hX
  exact degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime (.ratFunc F)
    (by rwa [finrank_ratFunc_eq_finrank hX]) P t ht s hs h h' x

omit [Normal F E] hp in
/-- The place at infinity of `E(t)` is the unique extension of the place at infinity of `F(t)`. -/
private theorem existsUnique_integers_infty_eq [FiniteDimensional F E]
    (A : ValuationSubring (RatFunc E))
    (hA : A.comap (algebraMap (RatFunc F) (RatFunc E)) = (infty F).valuation.valuationSubring) :
    ∃! _ : Unit, (infty E).valuation.valuationSubring = A := by
  obtain ⟨Q, hQ, -⟩ := existsUnique_restrict_eq_and_integers_eq (k' := E)
    (F' := RatFunc E) (infty F) (hA.trans (integers_def _).symm)
  rw [(restrict_ratFunc_eq_infty_iff hX Q.val).1 Q.property, integers_def] at hQ
  exact ⟨(), hQ, fun _ _ ↦ rfl⟩

/-- **The residue formula at infinity for a constant extension of prime degree** (Weibel, *K-book*,
Proposition III.7.6.4). If `E / F` is normal of prime degree, then
`∂_∞(N_{E(t)/F(t)} x) = N_{E/F}(∂_∞ x)` in `K_nᴹ(F)` for every `x ∈ K_{n+1}ᴹ(E(t))`. -/
theorem degreeRatFuncInftyResidue_towerTransfer [FiniteDimensional F E] {l₀ : List E}
    (h₀ : IntermediateField.adjoin F {b | b ∈ l₀} = ⊤) {n : ℕ} (x : degree (RatFunc E) (n + 1)) :
    degreeRatFuncInftyResidue F n (towerTransfer h (n + 1) x) =
      towerTransfer h₀ n (degreeRatFuncInftyResidue E n x) := by
  have := normal_ratFunc hX
  have : (infty F).valuation.HasExtension (infty E).valuation :=
    hasExtension_valuation_of_restrict_eq (infty F)
      ⟨infty E, (restrict_ratFunc_eq_infty_iff hX _).2 rfl⟩
  have : Module.Finite (infty F).valuation.valuationSubring
      (integralClosure (infty F).valuation.valuationSubring (RatFunc E)) :=
    integers_def (infty F) ▸
      moduleFinite_integralClosure_of_isFunctionField (RatFunc E) (infty F) (.ratFunc F)
  -- Regard the residue fields at infinity as extensions of `F` and `E`.
  let := (constEquivInfty F).toRingHom.toAlgebra
  let := (constEquivInfty E).toRingHom.toAlgebra
  let := ((constEquivInfty E).toRingHom.comp (algebraMap F E)).toAlgebra
  have : IsScalarTower F E (IsLocalRing.ResidueField (infty E).valuation.valuationSubring) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F (IsLocalRing.ResidueField (infty F).valuation.valuationSubring)
      (IsLocalRing.ResidueField (infty E).valuation.valuationSubring) :=
    .of_algebraMap_eq constEquivInfty_algebraMap
  have h' : IntermediateField.adjoin (IsLocalRing.ResidueField (infty F).valuation.valuationSubring)
      {b | b ∈ l₀.map (algebraMap E
        (IsLocalRing.ResidueField (infty E).valuation.valuationSubring))} = ⊤ := by
    simpa [Set.image, RingHom.algebraMap_toAlgebra] using
      IntermediateField.adjoin_image_eq_top_of_ringEquiv (constEquivInfty F).toRingHom
        (constEquivInfty E) constEquivInfty_algebraMap h₀
  have hd := Algebra.finrank_eq_of_equiv_equiv (constEquivInfty F) (constEquivInfty E)
    (RingHom.ext fun c ↦ (constEquivInfty_algebraMap (E := E) c).symm)
  have ht (K : Type u) [Field K] : (infty K).valuation.ord
      (((Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ : (RatFunc K)ˣ) : RatFunc K) = 1 := by
    simp [ord_valuation]
  refine degreeMap_injective_of_comp_eq_id (f := (constEquivInfty F).toRingHom)
    (g := (constEquivInfty F).symm.toRingHom) (RingHom.ext (constEquivInfty F).symm_apply_apply)
    n ?_
  rw [degreeMap_constEquivInfty_degreeRatFuncInftyResidue _ (ht F),
    Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime (infty F).valuation
      (fun _ : Unit ↦ (infty E).valuation) (existsUnique_integers_infty_eq hX) _ (ht F)
      (fun _ ↦ _) (fun _ ↦ ht E) h (fun _ ↦ h') (by rwa [finrank_ratFunc_eq_finrank hX]) x,
    Fintype.sum_unique, ← degreeMap_constEquivInfty_degreeRatFuncInftyResidue _ (ht E)]
  exact (degreeMap_algebraMap_towerTransfer_of_finrank_eq h₀ h' hd.symm _).symm

end TauCeti.MilnorK
