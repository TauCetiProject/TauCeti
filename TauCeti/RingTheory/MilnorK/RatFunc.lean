/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Basic
public import TauCeti.FieldTheory.RatFunc.LeadingCoeff
public import TauCeti.RingTheory.MilnorK.Residue
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Order
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.Support
import TauCeti.RingTheory.MilnorK.Ramification
import TauCeti.RingTheory.MilnorK.TotalResidue

/-!
# The leading-coefficient specialization and the residues of `K_*ᴹ(F(t))`

Let `F` be a field. The place at infinity `P_∞` of the rational function field `F(t)` has order
`ord_∞ f = -deg f`, uniformizer `t⁻¹` and residue field `F`. The specialization of Milnor
K-theory at `P_∞` with respect to `t⁻¹`, read through the identification of the residue field
with `F`, is a ring homomorphism

`λ : K_*ᴹ(F(t)) → K_*ᴹ(F)`, `λ{f₁, …, fₙ} = {lc f₁, …, lc fₙ}`,

where `lc f` is the leading coefficient `RatFunc.leadingCoeffHom f`, the quotient of the leading
coefficients of the numerator and denominator of `f`. Indeed the unit part of `f` relative to
`t⁻¹` is `f t^{-deg f}`, a function of degree `0` whose value at infinity is `lc f`.

Since `λ` sends the symbol of constants `{c₁, …, cₙ}` to itself, it retracts the map
`K_*ᴹ(F) → K_*ᴹ(F(t))` induced by the inclusion of constants. So this map is a split injection,
in every degree since both maps preserve degrees. This splitting is the first step of the
computation of `K_nᴹ(F(t))` by the Bass–Tate (Milnor) exact sequence.

The specialization depends on the uniformizer: with `c t⁻¹` in place of `t⁻¹` the degree-one
class `{t}` would specialize to `{c}` rather than to `0`.

The finite places of `F(t)` are those of the irreducible polynomials `π`, with residue field
`F[t]/(π)`. The residue of Milnor K-theory at such a place, read through this identification, is
the additive map

`∂_π : K_*ᴹ(F(t)) → K_*ᴹ(F[t]/(π))`, `∂_π{a₁, …, aₙ, π} = {ā₁, …, āₙ}`

for polynomials `aᵢ` prime to `π`. These are the components of the boundary map of the Bass–Tate
sequence `0 → K_nᴹ(F) → K_nᴹ(F(t)) → ⊕_π K_{n-1}ᴹ(F[t]/(π)) → 0`.

The residue at the place at infinity, read through the same identification of its residue field
with `F`, is the additive map `∂_∞ : K_*ᴹ(F(t)) → K_*ᴹ(F)`, with `∂_∞{f} = -deg f`. Since a nonzero
constant has order zero at every place, all these residues are linear over `K_*ᴹ(F)`: for `x` in
the image of `K_*ᴹ(F)`, `∂_π(x y) = res_π(x) ∂_π(y)`, with `res_π(x)` the image of `x` in
`K_*ᴹ(F[t]/(π))`, and `∂_∞(x y) = x ∂_∞(y)`; in particular `∂_∞` kills that image.

## Main definitions

* `TauCeti.MilnorK.leadingCoeffSpecialization F`: the ring homomorphism
  `λ : K_*ᴹ(F(t)) → K_*ᴹ(F)`.
* `TauCeti.MilnorK.ratFuncResidue F hi`: the residue `∂_π : K_*ᴹ(F(t)) → K_*ᴹ(F[t]/(π))` at the
  finite place of an irreducible polynomial `π`.
* `TauCeti.MilnorK.ratFuncInftyResidue F`: the residue `∂_∞ : K_*ᴹ(F(t)) → K_*ᴹ(F)` at the place
  at infinity.
* `TauCeti.MilnorK.degreeRatFuncInftyResidue F n`: its restriction
  `∂_∞ : K_{n+1}ᴹ(F(t)) → K_nᴹ(F)` to the graded pieces.

## Main results

* `TauCeti.MilnorK.map_comp_leadingCoeffSpecialization`: the specialization
  `Valuation.milnorSpecialization` at the place at infinity with respect to `t⁻¹` is `λ` followed
  by the inclusion of `F` in the residue field at infinity.
* `TauCeti.MilnorK.leadingCoeffSpecialization_ofUnit`,
  `TauCeti.MilnorK.leadingCoeffSpecialization_symbol`: `λ{f₁, …, fₙ} = {lc f₁, …, lc fₙ}`.
* `TauCeti.MilnorK.leadingCoeffSpecialization_map_C`: `λ` retracts
  `K_*ᴹ(F) → K_*ᴹ(F(t))`, which is therefore injective
  (`TauCeti.MilnorK.map_ratFunc_C_injective`), and `λ` is surjective
  (`TauCeti.MilnorK.leadingCoeffSpecialization_surjective`).
* `TauCeti.MilnorK.leadingCoeffSpecialization_mem_degree`: `λ` preserves degrees.
* `TauCeti.MilnorK.ratFuncResidue_symbol_ofFn_append`,
  `TauCeti.MilnorK.ratFuncResidue_symbol_of_forall_ord_eq_zero`: `∂_π{a₁, …, aₙ, π} = {ā₁, …, āₙ}`,
  and `∂_π` kills the symbols of units at `π`.
* `TauCeti.MilnorK.ratFuncResidue_mem_degree`: `∂_π` lowers degrees by one.
* `TauCeti.MilnorK.finite_setOf_ratFuncResidue_ne_zero`: every class of `K_*ᴹ(F(t))` has nonzero
  residue at only finitely many monic irreducible polynomials.
* `TauCeti.MilnorK.ratFuncResidue_ofUnit`, `TauCeti.MilnorK.ratFuncInftyResidue_ofUnit`: in degree
  one the residues are the orders, `∂_π{f} = ord_π f` and `∂_∞{f} = -deg f`.
* `TauCeti.MilnorK.ratFuncInftyResidue_ofUnit_mul_ofUnit`: in degree two `∂_∞` is the tame symbol
  at infinity, read through the degrees and leading coefficients.
* `TauCeti.MilnorK.ratFuncResidue_map_C_mul`, `TauCeti.MilnorK.ratFuncInftyResidue_map_C_mul`,
  `TauCeti.MilnorK.ratFuncInftyResidue_map_C`: the residues are linear over `K_*ᴹ(F)`, and `∂_∞`
  kills the image of `K_*ᴹ(F)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Example III.7.3.2, Example III.6.1.2 and Theorem III.7.4.
* J. Milnor, *Algebraic K-theory and quadratic forms*, Invent. Math. 9 (1970), 318–344, §2.
-/

public section

open Polynomial TauCeti.Place

namespace TauCeti.MilnorK

variable (F : Type*) [Field F]

/-- The order of `t⁻¹` at the place at infinity of `F(t)` is one. -/
private theorem ord_infty_inv_mk0_X :
    (infty F).valuation.ord (((Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ : (RatFunc F)ˣ) :
      RatFunc F) = 1 := by
  rw [Units.val_inv_eq_inv_val, Units.val_mk0, Place.ord_valuation, ord_infty_inv_X]

/-- The identification of the residue field at infinity, in the form on which the residue
constructions for the valuation of `P_∞` take values, with `F`. -/
private noncomputable def inftyResidueFieldToConst :
    IsLocalRing.ResidueField (infty F).valuation.valuationSubring →+* F :=
  ((inftyResidueFieldEquiv F).symm : (infty F).ResidueField →+* F).comp
    ((infty F).residueFieldEquivValuationSubring.symm :
      IsLocalRing.ResidueField (infty F).valuation.valuationSubring →+* (infty F).ResidueField)

/-- The **leading-coefficient specialization** `λ : K_*ᴹ(F(t)) → K_*ᴹ(F)`: the ring homomorphism
with `λ{f₁, …, fₙ} = {lc f₁, …, lc fₙ}` (`TauCeti.MilnorK.leadingCoeffSpecialization_symbol`),
where `lc` is the leading coefficient `RatFunc.leadingCoeffHom`. It is the specialization of
Milnor K-theory at the place at infinity of `F(t)` with respect to the uniformizer `t⁻¹`, read
through the identification of the residue field at infinity with `F`
(`TauCeti.MilnorK.map_comp_leadingCoeffSpecialization`), and it retracts the map induced by the
inclusion of constants (`TauCeti.MilnorK.leadingCoeffSpecialization_map_C`). -/
noncomputable def leadingCoeffSpecialization : MilnorK (RatFunc F) →+* MilnorK F :=
  (map (inftyResidueFieldToConst F)).comp
    ((infty F).valuation.milnorSpecialization _ (ord_infty_inv_mk0_X F))

variable {F}

/-- The reduced unit part at infinity of `f`, relative to `t⁻¹`, is the leading coefficient of
`f`: the unit part is `f t^{-deg f}`, a function of degree `0` with the same leading
coefficient. -/
private theorem inftyResidueFieldToConst_unitPartResidue (f : (RatFunc F)ˣ) :
    inftyResidueFieldToConst F
        ((infty F).valuation.unitPartResidue _ (ord_infty_inv_mk0_X F) f) =
      RatFunc.leadingCoeffHom (f : RatFunc F) := by
  set u := (infty F).valuation.unitPart _ (ord_infty_inv_mk0_X F) f
  have hu : ((u : (RatFunc F)ˣ) : RatFunc F).intDegree = 0 := by
    have h := ((infty F).valuation.mem_unitGroup_iff_ord_eq_zero _).1 u.property
    rwa [Place.ord_valuation, ord_infty, neg_eq_zero] at h
  have hlc : RatFunc.leadingCoeffHom ((u : (RatFunc F)ˣ) : RatFunc F) =
      RatFunc.leadingCoeffHom (f : RatFunc F) := by
    simp [u, Units.val_zpow_eq_zpow_val]
  have hmem : ((u : (RatFunc F)ˣ) : RatFunc F) ∈ (infty F).integers :=
    (infty F).mem_integers_iff_ord_nonneg.2 (by rw [ord_infty, hu, neg_zero])
  rw [Valuation.coe_unitPartResidue_eq_residue _ _ _
    (x := ⟨_, (Valuation.mem_valuationSubring_iff _ _).2 ((infty F).mem_integers_iff.1 hmem)⟩) rfl]
  simpa [inftyResidueFieldToConst, residue_infty_eq_algebraMap_leadingCoeff (x := ⟨_, hmem⟩) hu,
    ← inftyResidueFieldEquiv_apply, RatFunc.leadingCoeffHom_apply] using hlc

/-- `λ{f} = {lc f}`. -/
@[simp]
theorem leadingCoeffSpecialization_ofUnit (f : (RatFunc F)ˣ) :
    leadingCoeffSpecialization F (ofUnit f) =
      ofUnit (Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) f) := by
  rw [leadingCoeffSpecialization, RingHom.comp_apply, Valuation.milnorSpecialization_ofUnit,
    map_ofUnit]
  congr 1
  ext
  exact inftyResidueFieldToConst_unitPartResidue f

/-- `λ{f₁, …, fₙ} = {lc f₁, …, lc fₙ}`. -/
@[simp]
theorem leadingCoeffSpecialization_symbol (l : List (RatFunc F)ˣ) :
    leadingCoeffSpecialization F (symbol l) =
      symbol (l.map (Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F))) := by
  induction l with
  | nil => simp
  | cons a l ih => simp [symbol_cons, ih]

/-- The leading-coefficient specialization retracts the map `K_*ᴹ(F) → K_*ᴹ(F(t))` induced by
the inclusion of constants. -/
theorem leadingCoeffSpecialization_comp_map_C :
    (leadingCoeffSpecialization F).comp (map (RatFunc.C : F →+* RatFunc F)) = RingHom.id _ :=
  ringHom_ext fun c ↦ by
    rw [RingHom.comp_apply, map_ofUnit, leadingCoeffSpecialization_ofUnit, RingHom.id_apply]
    congr 1
    ext
    simp

/-- `λ` is the identity on the image of `K_*ᴹ(F)`: `λ (map C x) = x`. -/
@[simp]
theorem leadingCoeffSpecialization_map_C (x : MilnorK F) :
    leadingCoeffSpecialization F (map (RatFunc.C : F →+* RatFunc F) x) = x :=
  RingHom.congr_fun leadingCoeffSpecialization_comp_map_C x

/-- The specialization at the place at infinity with respect to the uniformizer `t⁻¹` is the
leading-coefficient specialization followed by the inclusion of `F` in the residue field at
infinity. -/
theorem map_comp_leadingCoeffSpecialization {t : (RatFunc F)ˣ}
    (ht : (infty F).valuation.ord (t : RatFunc F) = 1) (htX : (t : RatFunc F) = RatFunc.X⁻¹) :
    (map (((infty F).residueFieldEquivValuationSubring : (infty F).ResidueField →+* _).comp
      (algebraMap F (infty F).ResidueField))).comp (leadingCoeffSpecialization F) =
        (infty F).valuation.milnorSpecialization t ht := by
  obtain rfl : t = (Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ :=
    Units.ext (by rw [htX, Units.val_inv_eq_inv_val, Units.val_mk0])
  have h : (((infty F).residueFieldEquivValuationSubring : (infty F).ResidueField →+* _).comp
      (algebraMap F (infty F).ResidueField)).comp (inftyResidueFieldToConst F) = RingHom.id _ := by
    ext y
    simp [inftyResidueFieldToConst, ← inftyResidueFieldEquiv_apply]
  rw [leadingCoeffSpecialization, ← RingHom.comp_assoc, ← map_comp, h, map_id, RingHom.id_comp]

/-- **`K_*ᴹ(F)` embeds in `K_*ᴹ(F(t))`**: the map induced by the inclusion of constants is a
split injection, split by `TauCeti.MilnorK.leadingCoeffSpecialization`. -/
theorem map_ratFunc_C_injective :
    Function.Injective (map (RatFunc.C : F →+* RatFunc F)) :=
  Function.LeftInverse.injective leadingCoeffSpecialization_map_C

/-- The leading-coefficient specialization is surjective, with section the map induced by the
inclusion of constants. -/
theorem leadingCoeffSpecialization_surjective :
    Function.Surjective (leadingCoeffSpecialization F) :=
  Function.LeftInverse.surjective leadingCoeffSpecialization_map_C

/-- The leading-coefficient specialization preserves degrees. -/
theorem leadingCoeffSpecialization_mem_degree {n : ℕ} {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) n) : leadingCoeffSpecialization F x ∈ degree F n :=
  map_mem_degree _ (Valuation.milnorSpecialization_mem_degree _ _ _ hx)

/-! ### Residues at the finite places -/

variable {π : F[X]}

/-- An irreducible polynomial has order one at its own place. -/
private theorem ord_polyUnit_self (hi : Irreducible π) :
    (adicOfIrreducible hi).valuation.ord (RatFunc.polyUnit π hi.ne_zero : RatFunc F) = 1 := by
  rw [Place.ord_valuation, RatFunc.coe_polyUnit, ord_adicOfIrreducible_algebraMap_irreducible hi hi]
  simp

/-- The identification of `F[t]/(π)` with the residue field at `π`, in the form on which the
residue constructions for the valuation of the place of `π` take values. -/
private noncomputable def residueFieldToQuotient (hi : Irreducible π) :
    IsLocalRing.ResidueField (adicOfIrreducible hi).valuation.valuationSubring ≃+*
      F[X] ⧸ Ideal.span {π} :=
  (adicOfIrreducible hi).residueFieldEquivValuationSubring.symm.trans
    (adicOfIrreducibleResidueFieldEquiv hi).symm.toRingEquiv

/-- Reduction at a place equal to `P` is reduction at `P` followed by the cast between the residue
fields. -/
private theorem residue_eq_cast {P Q : Place F (RatFunc F)} (h : P = Q) (x : P.integers)
    (hx : (x : RatFunc F) ∈ Q.integers) :
    IsLocalRing.residue Q.integers ⟨x, hx⟩ =
      cast (congrArg Place.ResidueField h) (IsLocalRing.residue P.integers x) := by
  subst h
  rfl

/-- The residue at `π` of a polynomial regular at `π` is its class modulo `π`. -/
private theorem residueFieldToQuotient_residue (hi : Irreducible π) (a : F[X])
    (ha : algebraMap F[X] (RatFunc F) a ∈ (adicOfIrreducible hi).valuation.valuationSubring) :
    residueFieldToQuotient hi (IsLocalRing.residue _ ⟨algebraMap F[X] (RatFunc F) a, ha⟩) =
      Ideal.Quotient.mk _ a := by
  -- The only step not handled by `simp`: the place of `π` is `ofPrime` of its height-one prime,
  -- so reduction at it is reduction at `ofPrime` followed by a cast of residue fields.
  have hx : ((algebraMap F[X] (ofPrime F (RatFunc F)
      (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hi)).integers a : RatFunc F)) =
      algebraMap F[X] (RatFunc F) a :=
    (IsScalarTower.algebraMap_apply F[X] _ (RatFunc F) a).symm
  have key : IsLocalRing.residue (adicOfIrreducible hi).integers
      ⟨algebraMap F[X] (RatFunc F) a, by rw [integers_def]; exact ha⟩ =
      cast (congrArg Place.ResidueField (adicOfIrreducible_def hi).symm)
        (algebraMap F[X] (ofPrime F (RatFunc F)
          (IsDedekindDomain.HeightOneSpectrum.ofIrreducible hi)).ResidueField a) := by
    rw [algebraMap_residueField, ← residue_eq_cast (adicOfIrreducible_def hi).symm _
      (by rw [hx, integers_def]; exact ha)]
    exact congrArg _ (Subtype.ext hx.symm)
  simpa [residueFieldToQuotient, AlgEquiv.symm_apply_eq] using key

/-- The reduced unit part at `π` of a polynomial `a` prime to `π` is the class of `a` modulo
`π`. -/
private theorem residueFieldToQuotient_unitPartResidue (hi : Irreducible π) {a : F[X]}
    {u : (RatFunc F)ˣ} (hu : algebraMap F[X] (RatFunc F) a = u)
    (hord : (adicOfIrreducible hi).valuation.ord (u : RatFunc F) = 0) :
    residueFieldToQuotient hi ((adicOfIrreducible hi).valuation.unitPartResidue
      (RatFunc.polyUnit π hi.ne_zero) (ord_polyUnit_self hi) u : IsLocalRing.ResidueField _) =
      Ideal.Quotient.mk _ a := by
  rw [Valuation.unitPartResidue_of_ord_eq_zero _ _ _ hord,
    ValuationSubring.coe_unitGroupToResidueFieldUnits_apply, ← IsLocalRing.residue_def,
    ← residueFieldToQuotient_residue hi a (by
      rw [Valuation.mem_valuationSubring_iff_ord_nonneg, hu, hord])]
  congr 2
  ext
  simp [hu]

variable (F) in
/-- **The residue at a finite place of `F(t)`.** For an irreducible polynomial `π`, the residue
`∂_π : K_*ᴹ(F(t)) → K_*ᴹ(F[t]/(π))` of Milnor K-theory (`Valuation.milnorResidue`) at the place
of `π`, read through the identification `TauCeti.Place.adicOfIrreducibleResidueFieldEquiv` of its
residue field with `F[t]/(π)`. It sends `{a₁, …, aₙ, π}` to `{ā₁, …, āₙ}` for polynomials `aᵢ`
prime to `π` (`TauCeti.MilnorK.ratFuncResidue_symbol_ofFn_append`). -/
noncomputable def ratFuncResidue (hi : Irreducible π) :
    MilnorK (RatFunc F) →+ MilnorK (F[X] ⧸ Ideal.span {π}) :=
  (map (residueFieldToQuotient hi).toRingHom).toAddMonoidHom.comp
    ((adicOfIrreducible hi).valuation.milnorResidue (RatFunc.polyUnit π hi.ne_zero)
      (ord_polyUnit_self hi))

/-- The residue at `π` kills the symbols of units at `π`. -/
theorem ratFuncResidue_symbol_of_forall_ord_eq_zero (hi : Irreducible π) {l : List (RatFunc F)ˣ}
    (hl : ∀ f ∈ l, (adicOfIrreducible hi).ord (f : RatFunc F) = 0) :
    ratFuncResidue F hi (symbol l) = 0 := by
  simp only [ratFuncResidue, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [Valuation.milnorResidue_symbol_of_forall_ord_eq_zero _ _ _
    fun f hf ↦ (Place.ord_valuation _ _).trans (hl f hf)]
  simp

/-- `∂_π{a₁, …, aₙ, π} = {ā₁, …, āₙ}` for polynomials `aᵢ` whose classes `āᵢ` modulo `π` are
units. -/
theorem ratFuncResidue_symbol_ofFn_append (hi : Irreducible π) {n : ℕ}
    (g : Fin n → (F[X] ⧸ Ideal.span {π})ˣ) (a : Fin n → F[X])
    (hag : ∀ i, Ideal.Quotient.mk _ (a i) = (g i : F[X] ⧸ Ideal.span {π}))
    (u : Fin n → (RatFunc F)ˣ) (hu : ∀ i, algebraMap F[X] (RatFunc F) (a i) = u i)
    (t : (RatFunc F)ˣ) (ht : algebraMap F[X] (RatFunc F) π = t) :
    ratFuncResidue F hi (symbol (List.ofFn u ++ [t])) = symbol (List.ofFn g) := by
  have : Nontrivial (F[X] ⧸ Ideal.span {π}) :=
    Ideal.Quotient.nontrivial_iff.2 (Ideal.span_singleton_ne_top hi.not_isUnit)
  have hord (i : Fin n) : (adicOfIrreducible hi).valuation.ord (u i : RatFunc F) = 0 := by
    rw [Place.ord_valuation, ← hu]
    refine ord_adicOfIrreducible_algebraMap_eq_zero_of_not_dvd hi fun h ↦ (g i).ne_zero ?_
    rw [← hag, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    exact h
  have hl : ∀ f ∈ List.ofFn u, (adicOfIrreducible hi).valuation.ord (f : RatFunc F) = 0 := by
    simp only [List.mem_ofFn]
    rintro _ ⟨i, rfl⟩
    exact hord i
  obtain rfl : t = RatFunc.polyUnit π hi.ne_zero :=
    Units.ext (ht.symm.trans (RatFunc.coe_polyUnit π hi.ne_zero).symm)
  simp only [ratFuncResidue, AddMonoidHom.coe_comp, Function.comp_apply]
  rw [Valuation.milnorResidue_symbol_append_singleton _ _ _ hl]
  simp only [RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_symbol, List.map_ofFn]
  congr 2
  funext i
  ext
  exact (residueFieldToQuotient_unitPartResidue hi (hu i) (hord i)).trans (hag i)

/-- The residue at `π` lowers degrees by one: it sends `K_{n+1}ᴹ(F(t))` into
`K_nᴹ(F[t]/(π))`. -/
theorem ratFuncResidue_mem_degree (hi : Irreducible π) {n : ℕ} {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) (n + 1)) : ratFuncResidue F hi x ∈ degree _ n :=
  map_mem_degree _ (Valuation.milnorResidue_mem_degree _ _ _ hx)

/-- **Finite support of the residues at the finite places of `F(t)`.** Every class of `K_*ᴹ(F(t))`
has nonzero residue `∂_π` at only finitely many monic irreducible polynomials `π`. -/
theorem finite_setOf_ratFuncResidue_ne_zero (x : MilnorK (RatFunc F)) :
    {π : {π : F[X] // π.Monic ∧ Irreducible π} | ratFuncResidue F π.property.2 x ≠ 0}.Finite :=
  (finite_setOf_milnorResidue_ne_zero (fun π ↦ (adicOfIrreducible π.property.2).valuation)
    (fun π ↦ RatFunc.polyUnit π.val π.property.2.ne_zero) (fun π ↦ ord_polyUnit_self π.property.2)
    (fun f ↦ by simpa only [Place.ord_valuation] using
      finite_setOf_ord_adicOfIrreducible_ne_zero (f : RatFunc F)) x).subset
    fun π hπ h ↦ hπ (by simp [ratFuncResidue, h])

/-- In degree one the residue at `π` is the order at `π`: `∂_π{f} = ord_π f`. -/
@[simp]
theorem ratFuncResidue_ofUnit (hi : Irreducible π) (f : (RatFunc F)ˣ) :
    ratFuncResidue F hi (ofUnit f) = ((adicOfIrreducible hi).ord (f : RatFunc F) : MilnorK _) := by
  simp [ratFuncResidue, Place.ord_valuation, -valuation_adicOfIrreducible]

/-- A nonzero constant has order zero at the place of an irreducible polynomial. -/
private theorem ord_adicOfIrreducible_C (hi : Irreducible π) (c : Fˣ) :
    (adicOfIrreducible hi).valuation.ord (RatFunc.C (c : F)) = 0 := by
  rw [Place.ord_valuation, ← RatFunc.algebraMap_eq_C]
  exact Place.ord_algebraMap _ _

/-- The specialization at `π` sends the image of `x ∈ K_*ᴹ(F)` to its image in
`K_*ᴹ(F[t]/(π))`. -/
private theorem map_milnorSpecialization_map_C (hi : Irreducible π) (x : MilnorK F) :
    map (residueFieldToQuotient hi).toRingHom ((adicOfIrreducible hi).valuation.milnorSpecialization
        (RatFunc.polyUnit π hi.ne_zero) (ord_polyUnit_self hi)
        (map (RatFunc.C : F →+* RatFunc F) x)) =
      map (algebraMap F (F[X] ⧸ Ideal.span {π})) x := by
  suffices H : ((map (residueFieldToQuotient hi).toRingHom).comp
      ((adicOfIrreducible hi).valuation.milnorSpecialization (RatFunc.polyUnit π hi.ne_zero)
        (ord_polyUnit_self hi))).comp (map (RatFunc.C : F →+* RatFunc F)) =
      map (algebraMap F (F[X] ⧸ Ideal.span {π})) from RingHom.congr_fun H x
  refine ringHom_ext fun c ↦ ?_
  simp only [RingHom.comp_apply, map_ofUnit, Valuation.milnorSpecialization_ofUnit]
  congr 1
  ext
  simp only [Units.coe_map, MonoidHom.coe_ofClass, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
  refine (residueFieldToQuotient_unitPartResidue hi (a := Polynomial.C (c : F))
    (u := Units.map ((RatFunc.C : F →+* RatFunc F) : F →* RatFunc F) c)
    (by simp [RatFunc.algebraMap_C]) (by simpa using ord_adicOfIrreducible_C hi c)).trans ?_
  rw [← Polynomial.algebraMap_eq, Ideal.Quotient.mk_algebraMap]

/-- **The residue at `π` is linear over `K_*ᴹ(F)`**: `∂_π(x y) = res_π(x) ∂_π(y)` for `x` in the
image of `K_*ᴹ(F)`, where `res_π(x)` is the image of `x` in `K_*ᴹ(F[t]/(π))`. -/
@[simp]
theorem ratFuncResidue_map_C_mul (hi : Irreducible π) (x : MilnorK F) (y : MilnorK (RatFunc F)) :
    ratFuncResidue F hi (map (RatFunc.C : F →+* RatFunc F) x * y) =
      map (algebraMap F (F[X] ⧸ Ideal.span {π})) x * ratFuncResidue F hi y := by
  have h0 := Valuation.milnorResidue_map_of_forall_ord_eq_zero (RatFunc.C : F →+* RatFunc F)
    (adicOfIrreducible hi).valuation _ (ord_polyUnit_self hi) (ord_adicOfIrreducible_C hi) x
  rw [← map_milnorSpecialization_map_C hi x]
  simp [ratFuncResidue, Valuation.milnorResidue_mul, h0]

/-! ### The residue at infinity -/

variable (F) in
/-- **The residue at infinity** `∂_∞ : K_*ᴹ(F(t)) → K_*ᴹ(F)`: the residue of Milnor K-theory
(`Valuation.milnorResidue`) at the place at infinity of `F(t)`, read through the identification
of its residue field with `F`. It lowers degrees by one
(`TauCeti.MilnorK.ratFuncInftyResidue_mem_degree`), sends `{f}` to the order `-deg f` of `f` at
infinity (`TauCeti.MilnorK.ratFuncInftyResidue_ofUnit`) and is linear over `K_*ᴹ(F)`
(`TauCeti.MilnorK.ratFuncInftyResidue_map_C_mul`). -/
noncomputable def ratFuncInftyResidue : MilnorK (RatFunc F) →+ MilnorK F :=
  (map (inftyResidueFieldToConst F)).toAddMonoidHom.comp
    ((infty F).valuation.milnorResidue _ (ord_infty_inv_mk0_X F))

/-- The residue at infinity lowers degrees by one: it sends `K_{n+1}ᴹ(F(t))` into `K_nᴹ(F)`. -/
theorem ratFuncInftyResidue_mem_degree {n : ℕ} {x : MilnorK (RatFunc F)}
    (hx : x ∈ degree (RatFunc F) (n + 1)) : ratFuncInftyResidue F x ∈ degree F n :=
  map_mem_degree _ (Valuation.milnorResidue_mem_degree _ _ _ hx)

variable (F) in
/-- The residue at infinity `∂_∞ : K_{n+1}ᴹ(F(t)) → K_nᴹ(F)` in degree `n + 1`: the restriction of
`TauCeti.MilnorK.ratFuncInftyResidue` to the graded pieces
(`TauCeti.MilnorK.coe_degreeRatFuncInftyResidue_apply`). -/
noncomputable def degreeRatFuncInftyResidue (n : ℕ) :
    degree (RatFunc F) (n + 1) →ₗ[ℤ] degree F n :=
  (ratFuncInftyResidue F).toIntLinearMap.restrict fun _ hx ↦ ratFuncInftyResidue_mem_degree hx

/-- Read in `K_*ᴹ(F)`, the residue at infinity in degree `n + 1` is `∂_∞`. -/
@[simp]
theorem coe_degreeRatFuncInftyResidue_apply {n : ℕ} (y : degree (RatFunc F) (n + 1)) :
    (degreeRatFuncInftyResidue F n y : MilnorK F) = ratFuncInftyResidue F y :=
  LinearMap.coe_restrict_apply _ y

/-- In degree one the residue at infinity is the order at infinity: `∂_∞{f} = -deg f`. -/
@[simp]
theorem ratFuncInftyResidue_ofUnit (f : (RatFunc F)ˣ) :
    ratFuncInftyResidue F (ofUnit f) = -((f : RatFunc F).intDegree : MilnorK F) := by
  simp [ratFuncInftyResidue, Place.ord_valuation, ord_infty]

/-- **The residue at infinity in degree two** is the tame symbol at infinity, read through the
leading coefficients: `∂_∞{f, g} = {(-1) ^ (deg f deg g) lc(f) ^ (-deg g) lc(g) ^ (deg f)}`, where
`deg` is `RatFunc.intDegree` and `lc` is `RatFunc.leadingCoeffHom`. -/
@[simp]
theorem ratFuncInftyResidue_ofUnit_mul_ofUnit (f g : (RatFunc F)ˣ) :
    ratFuncInftyResidue F (ofUnit f * ofUnit g) =
      ofUnit ((-1) ^ ((f : RatFunc F).intDegree * (g : RatFunc F).intDegree) *
        Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) f ^
          (-(g : RatFunc F).intDegree) *
        Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) g ^
          (f : RatFunc F).intDegree) := by
  -- The reduced unit parts relative to `t⁻¹` are the leading coefficients.
  have hlc (h : (RatFunc F)ˣ) : Units.map (inftyResidueFieldToConst F : _ →* F)
      ((infty F).valuation.unitPartResidue _ (ord_infty_inv_mk0_X F) h) =
        Units.map (RatFunc.leadingCoeffHom (K := F) : RatFunc F →* F) h :=
    Units.ext (inftyResidueFieldToConst_unitPartResidue h)
  simp only [ratFuncInftyResidue, AddMonoidHom.coe_comp, Function.comp_apply,
    Valuation.milnorResidue_ofUnit_mul_ofUnit, RingHom.toAddMonoidHom_eq_coe,
    AddMonoidHom.coe_ofClass, map_ofUnit]
  -- The tame symbol through the reduced unit parts, with `ord_∞ = -deg`.
  rw [Valuation.tameSymbol_eq_unitPart _ _ (ord_infty_inv_mk0_X F), map_mul, map_mul, map_zpow,
    map_zpow, map_zpow, Units.map_neg_one, hlc, hlc]
  simp only [Place.ord_valuation, ord_infty, neg_mul_neg, neg_neg]

/-- A nonzero constant has order zero at infinity. -/
private theorem ord_infty_C (c : Fˣ) : (infty F).valuation.ord (RatFunc.C (c : F)) = 0 := by
  simp [Place.ord_valuation]

/-- **The residue at infinity is linear over `K_*ᴹ(F)`**: `∂_∞(x y) = x ∂_∞(y)` for `x` in the
image of `K_*ᴹ(F)`. -/
@[simp]
theorem ratFuncInftyResidue_map_C_mul (x : MilnorK F) (y : MilnorK (RatFunc F)) :
    ratFuncInftyResidue F (map (RatFunc.C : F →+* RatFunc F) x * y) =
      x * ratFuncInftyResidue F y := by
  have h0 := Valuation.milnorResidue_map_of_forall_ord_eq_zero (RatFunc.C : F →+* RatFunc F)
    (infty F).valuation _ (ord_infty_inv_mk0_X F) ord_infty_C x
  -- The specialization at infinity is `λ`, which is the identity on the image of `K_*ᴹ(F)`.
  have hspec : map (inftyResidueFieldToConst F) ((infty F).valuation.milnorSpecialization _
      (ord_infty_inv_mk0_X F) (map (RatFunc.C : F →+* RatFunc F) x)) = x := by
    simpa [leadingCoeffSpecialization] using leadingCoeffSpecialization_map_C x
  simp [ratFuncInftyResidue, Valuation.milnorResidue_mul, h0, hspec]

/-- The residue at infinity kills the image of `K_*ᴹ(F)`. -/
@[simp]
theorem ratFuncInftyResidue_map_C (x : MilnorK F) :
    ratFuncInftyResidue F (map (RatFunc.C : F →+* RatFunc F) x) = 0 := by
  have h1 : ratFuncInftyResidue F 1 = 0 := by
    simp [ratFuncInftyResidue, Valuation.milnorResidue_of_mem_degree_zero, SetLike.one_mem_graded]
  simpa [h1] using ratFuncInftyResidue_map_C_mul x 1

end TauCeti.MilnorK
