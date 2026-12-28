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
import TauCeti.FieldTheory.FunctionField.Place.RatFunc.CoefficientMap
import TauCeti.FieldTheory.IntermediateField.Adjoin.EqTop
import TauCeti.FieldTheory.RatFunc.Map

/-!
# The residue formula for a constant extension of `F(t)`

Let `E / F` be a normal extension of prime degree. Then `E(t) / F(t)` is normal of the same degree,
and for every place `P` of `F(t) / F` the residues and transfers of Milnor K-theory satisfy

`∂_P ∘ N_{E(t)/F(t)} = Σ_{Q ∣ P} N_{κ(Q)/κ(P)} ∘ ∂_Q : K_{n+1}ᴹ(E(t)) → K_nᴹ(κ(P))`,

the sum over the places `Q` of `E(t) / E` over `P`
(`TauCeti.MilnorK.degreeMilnorResidue_towerTransfer_eq_sum_ratFunc_of_finrank_prime`). There is a
single place over the place at infinity, and both residue fields at infinity are the constants, so
that

`∂_∞ ∘ N_{E(t)/F(t)} = N_{E/F} ∘ ∂_∞ : K_{n+1}ᴹ(E(t)) → K_nᴹ(F)`

(`TauCeti.MilnorK.degreeRatFuncInftyResidue_towerTransfer_of_finrank_prime`). The field `E(t)`
carries any structure of `F(t)`-algebra that sends `t` to `t` and is compatible with the constants,
and the transfers are taken along any generating lists.

## Main results

* `TauCeti.MilnorK.degreeMilnorResidue_towerTransfer_eq_sum_ratFunc_of_finrank_prime`: the formula
  at a place of `F(t)`.
* `TauCeti.MilnorK.map_ratFuncResidue_towerTransfer_of_finrank_prime` and
  `TauCeti.MilnorK.ratFuncResidue_towerTransfer_eq_zero_of_finrank_prime`: the formula at a monic
  irreducible polynomial over `F`, for the residues `TauCeti.MilnorK.ratFuncResidue` with values in
  the Milnor K-theory of `F[t]/(π)`, for a class with at most one nonzero residue over `π`.
* `TauCeti.MilnorK.degreeRatFuncInftyResidue_towerTransfer_of_finrank_prime`: the formula at
  infinity, for the residue `TauCeti.MilnorK.degreeRatFuncInftyResidue` with values in the Milnor
  K-theory of the constants.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-Theory*, Graduate Studies in
  Mathematics 145 (2013), Exercise III.7.9. The formula at infinity is the case `v = v_∞`
  of the exercise; it is used in the proof of Proposition III.7.6.4.
-/

public section

open Module Polynomial TauCeti.Place

open scoped WithZero

universe u

namespace TauCeti.MilnorK

variable {F E : Type u} [Field F] [Field E] [Algebra F E] [Normal F E]
  [Algebra (RatFunc F) (RatFunc E)] [IsScalarTower F (RatFunc F) (RatFunc E)]
  [FiniteDimensional (RatFunc F) (RatFunc E)]
  (hX : algebraMap (RatFunc F) (RatFunc E) RatFunc.X = RatFunc.X) (hp : (finrank F E).Prime)
  {l : List (RatFunc E)} (h : IntermediateField.adjoin (RatFunc F) {b | b ∈ l} = ⊤)

include hX hp

/-- **The residue formula for a constant extension of prime degree** (Weibel, *K-book*,
Exercise III.7.9). Let `E / F` be normal of prime degree and let `P` be a place of `F(t) / F`. Then
`∂_P(N_{E(t)/F(t)} x) = Σ_{Q ∣ P} N_{κ(Q)/κ(P)}(∂_Q x)` for every `x ∈ K_{n+1}ᴹ(E(t))`, where the
sum runs over the places of `E(t) / E` over `P`. The `F(t)`-algebra structure of `E(t)` is any that
is compatible with `F → E` and sends `t` to `t`. -/
theorem degreeMilnorResidue_towerTransfer_eq_sum_ratFunc_of_finrank_prime (P : Place F (RatFunc F))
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

/-! ### The residues at the finite places -/

omit [Normal F E] hp in
/-- Let `Q` be a place of `E(t)` over the place of `q`, so that `Q` is the place of an irreducible
factor of `q` over `E`. If `∂_{q'} y = 0` for the monic irreducible factors `q'` of `q` with
place `Q`, then the residue of `y` at `Q` vanishes. -/
private theorem degreeMilnorResidue_eq_zero_of_ratFuncResidue_eq_zero {q : F[X]}
    (hq : Irreducible q) {n : ℕ} {y : degree (RatFunc E) (n + 1)} (Q : Place E (RatFunc E))
    (hQ : Q.restrict F (RatFunc F) = adicOfIrreducible hq)
    (hy : ∀ q' : {q' : E[X] // q'.Monic ∧ Irreducible q'},
      (q' : E[X]) ∣ q.map (algebraMap F E) → Q = adicOfIrreducible q'.property.2 →
        ratFuncResidue E q'.property.2 y = 0)
    (s : (RatFunc E)ˣ) (hs : Q.valuation.ord (s : RatFunc E) = 1) :
    Q.valuation.degreeMilnorResidue s hs n y = 0 := by
  classical
  obtain ⟨q', hq', hdvd, rfl⟩ := (restrict_eq_adicOfIrreducible_iff hX hq Q).1 hQ
  -- The monic associate of `q'` defines the same place.
  have ha : Associated (normalize q') q' := normalize_associated q'
  have hn : Irreducible (normalize q') := ha.symm.irreducible hq'
  have hpl : adicOfIrreducible hq' = adicOfIrreducible hn :=
    (adicOfIrreducible_eq_adicOfIrreducible_iff hq' hn).2 ha.symm
  have h0 := hy ⟨_, monic_normalize hq'.ne_zero, hn⟩ (ha.dvd.trans hdvd) hpl
  revert s
  rw [hpl]
  intro s hs
  apply Subtype.ext
  rw [Valuation.coe_degreeMilnorResidue_apply, ← map_ratFuncResidue hn s hs, h0, map_zero,
    ZeroMemClass.coe_zero]

/-- If the residues of `y ∈ K_{n+1}ᴹ(E(t))` vanish at every place over `P` other than `Q₀`, then
`∂_P(N y) = N(∂_{Q₀} y)`, where the residue fields at `P` and `Q₀` are read in fields `K` and `K'`
through isomorphisms `ε` and `ε'` and the transfer of `K' / K` is along any generating list. -/
private theorem degreeMap_degreeMilnorResidue_towerTransfer_eq {P : Place F (RatFunc F)}
    {t : (RatFunc F)ˣ} (ht : P.valuation.ord (t : RatFunc F) = 1)
    (Q₀ : {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = P})
    {s₀ : (RatFunc E)ˣ} (hs₀ : Q₀.val.valuation.ord (s₀ : RatFunc E) = 1)
    {K K' : Type u} [Field K] [Field K'] [Algebra K K'] [FiniteDimensional K K']
    (ε : IsLocalRing.ResidueField P.valuation.valuationSubring ≃+* K)
    (ε' : IsLocalRing.ResidueField Q₀.val.valuation.valuationSubring ≃+* K')
    (hε : (ε' : _ →+* K').comp
      (algebraMap (IsLocalRing.ResidueField P.valuation.valuationSubring)
        (IsLocalRing.ResidueField Q₀.val.valuation.valuationSubring)) =
      (algebraMap K K').comp (ε : _ →+* K))
    {l' : List K'} (h' : IntermediateField.adjoin K {b | b ∈ l'} = ⊤) {n : ℕ}
    (y : degree (RatFunc E) (n + 1))
    (hy : ∀ Q : Place E (RatFunc E), Q.restrict F (RatFunc F) = P → Q ≠ Q₀ →
      ∀ (s : (RatFunc E)ˣ) (hs : Q.valuation.ord (s : RatFunc E) = 1),
        Q.valuation.degreeMilnorResidue s hs n y = 0) :
    degreeMap (ε : _ →+* K) n
        (P.valuation.degreeMilnorResidue t ht n (towerTransfer h (n + 1) y)) =
      towerTransfer h' n
        (degreeMap (ε' : _ →+* K') n (Q₀.val.valuation.degreeMilnorResidue s₀ hs₀ n y)) := by
  have := normal_ratFunc hX
  have hs (Q : {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = P}) :
      ∃ s : (RatFunc E)ˣ, Q.val.valuation.ord (s : RatFunc E) = 1 :=
    Q.val.valuation.surjective_iff_exists_ord_eq_one.1 Q.val.valuation_surjective
  choose s hs using hs
  -- The transfer of the residue fields along the list corresponding to `l'`.
  have hl : IntermediateField.adjoin (IsLocalRing.ResidueField P.valuation.valuationSubring)
      {b | b ∈ l'.map ε'.symm} = ⊤ := by
    simpa [Set.image] using IntermediateField.adjoin_image_eq_top_of_ringEquiv
      (ε.symm : K →+* IsLocalRing.ResidueField P.valuation.valuationSubring) ε'.symm (fun c ↦ by
        obtain ⟨c, rfl⟩ := ε.surjective c
        exact ε'.injective (by simpa using (congr($hε c)).symm)) h'
  have h₀ : IntermediateField.adjoin K {b | b ∈ (l'.map ε'.symm).map (ε' : _ →+* K')} = ⊤ := by
    simpa using h'
  have hs' : Q₀.val.valuation.degreeMilnorResidue (s Q₀) (hs Q₀) n y =
      Q₀.val.valuation.degreeMilnorResidue s₀ hs₀ n y := Subtype.ext (by
    rw [Valuation.coe_degreeMilnorResidue_apply, Valuation.coe_degreeMilnorResidue_apply,
      Valuation.milnorResidue_eq_milnorResidue _ s₀ hs₀])
  have hll : (l'.map ε'.symm).map (ε' : _ →+* K') = l' := by simp [Function.comp_def]
  rw [degreeMilnorResidue_towerTransfer_eq_of_forall_ne_of_finrank_prime (k := F) (k' := E)
      (.ratFunc F) (by rwa [finrank_ratFunc_eq_finrank hX]) P t ht s hs h Q₀ hl y
      (fun Q hQ ↦ hy Q.val Q.property (fun h ↦ hQ (Subtype.ext h)) _ (hs Q)),
    degreeMap_towerTransfer_of_comp_algebraMap_eq hε hl h₀
      (Algebra.finrank_eq_of_equiv_equiv ε ε' hε.symm).symm, hs']
  congr!

/-- **The residue of a transfer at a finite place, with a single contribution.** Let `E / F` be
normal of prime degree, `π` irreducible over `F` and `π'` an irreducible factor of `π` over `E`, and
let `e : F[t]/(π) ≃ K` and `e' : E[t]/(π') ≃ K'` be isomorphisms with fields `K ⊆ K'`, compatible
with the map `F[t]/(π) → E[t]/(π')`. If `y ∈ K_{n+1}ᴹ(E(t))` has residue `x ∈ K_nᴹ(K')` at `π'` and
residue zero at every other monic irreducible polynomial, then the residue of `N_{E(t)/F(t)} y` at
`π` is `N_{K'/K} x`, the transfer being taken along any generating list. -/
theorem map_ratFuncResidue_towerTransfer_of_finrank_prime
    {K K' : Type u} [Field K] [Field K'] [Algebra K K'] [FiniteDimensional K K']
    {π : F[X]} {π' : E[X]} (hπ : Irreducible π) (hπ' : Irreducible π')
    (hdvd : π' ∣ π.map (algebraMap F E))
    (e : (F[X] ⧸ Ideal.span {π}) ≃+* K) (e' : (E[X] ⧸ Ideal.span {π'}) ≃+* K')
    (he : (e' : _ →+* K').comp
      (Ideal.quotientMap (Ideal.span {π'}) (mapRingHom (algebraMap F E))
        (Ideal.span_singleton_le_comap_span_singleton_iff.2 hdvd)) =
      (algebraMap K K').comp (e : _ →+* K))
    {l' : List K'} (h' : IntermediateField.adjoin K {b | b ∈ l'} = ⊤) {n : ℕ}
    {y : degree (RatFunc E) (n + 1)} {x : degree K' n}
    (hx : map (e' : _ →+* K') (ratFuncResidue E hπ' y) = x)
    (hy : ∀ q' : {q' : E[X] // q'.Monic ∧ Irreducible q'}, (q' : E[X]) ≠ π' →
      ratFuncResidue E q'.property.2 y = 0) :
    map (e : _ →+* K) (ratFuncResidue F hπ (towerTransfer h (n + 1) y)) =
      towerTransfer h' n x := by
  have hQ₀ := (restrict_adicOfIrreducible_eq_iff hX hπ' hπ).2 hdvd
  have : (adicOfIrreducible hπ).valuation.HasExtension (adicOfIrreducible hπ').valuation :=
    hasExtension_valuation_of_restrict_eq _ ⟨_, hQ₀⟩
  have hε := adicOfIrreducibleResidueFieldEquivQuotient_comp_algebraMap (algebraMap F E)
    (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _
      (Polynomial.map_injective _ (algebraMap F E).injective))
    (by
      rw [← ratFuncMapRingHom_eq_mapRingHom]
      exact RingHom.ext fun r ↦ (algebraMap_ratFuncMapRingHom (F := RatFunc F) (L := E)
        (Q := RatFunc E) hX r).symm) hπ hπ' hdvd
  have key := degreeMap_degreeMilnorResidue_towerTransfer_eq hX hp h
    (ord_valuation_adicOfIrreducible_polyUnit_self hπ) ⟨_, hQ₀⟩
    (ord_valuation_adicOfIrreducible_polyUnit_self hπ')
    ((adicOfIrreducibleResidueFieldEquivQuotient hπ).trans e)
    ((adicOfIrreducibleResidueFieldEquivQuotient hπ').trans e')
    (RingHom.ext fun z ↦ congr(e' ($hε z)).trans
      congr($he (adicOfIrreducibleResidueFieldEquivQuotient hπ z))) h' y
    (fun Q hQ hne ↦ degreeMilnorResidue_eq_zero_of_ratFuncResidue_eq_zero hX hπ Q hQ
      fun q' _ hq' ↦ hy q' fun hq ↦ hne (by
        obtain ⟨q', hm', hi⟩ := q'
        obtain rfl : q' = π' := hq
        exact hq'))
  have hx' : degreeMap ((adicOfIrreducibleResidueFieldEquivQuotient hπ').trans e' : _ →+* K') n
      ((adicOfIrreducible hπ').valuation.degreeMilnorResidue _
        (ord_valuation_adicOfIrreducible_polyUnit_self hπ') n y) = x := by
    apply Subtype.ext
    rw [← hx, ratFuncResidue_eq_map_milnorResidue _
      (ord_valuation_adicOfIrreducible_polyUnit_self hπ'), map_map, coe_degreeMap,
      Valuation.coe_degreeMilnorResidue_apply]
    -- Both sides are induced by the composite `e' ∘ (κ(Q₀) ≃ E[t]/(π'))`.
    rfl
  rw [ratFuncResidue_eq_map_milnorResidue _ (ord_valuation_adicOfIrreducible_polyUnit_self hπ),
    map_map, ← hx', ← key, coe_degreeMap, Valuation.coe_degreeMilnorResidue_apply]
  -- Both sides are induced by the composite `e ∘ (κ(P) ≃ F[t]/(π))`.
  rfl

/-- **The residue of a transfer at a finite place without contributions.** Let `E / F` be normal of
prime degree and `q` irreducible over `F`. If the residues of `y ∈ K_{n+1}ᴹ(E(t))` vanish at all
the monic irreducible factors of `q` over `E`, then the residue of `N_{E(t)/F(t)} y` at `q`
vanishes. -/
theorem ratFuncResidue_towerTransfer_eq_zero_of_finrank_prime {q : F[X]} (hq : Irreducible q)
    {n : ℕ} {y : degree (RatFunc E) (n + 1)}
    (hy : ∀ q' : {q' : E[X] // q'.Monic ∧ Irreducible q'},
      (q' : E[X]) ∣ q.map (algebraMap F E) → ratFuncResidue E q'.property.2 y = 0) :
    ratFuncResidue F hq (towerTransfer h (n + 1) y) = 0 := by
  have := finite_setOf_restrict_eq (k' := E) (F' := RatFunc E) F (RatFunc F) (adicOfIrreducible hq)
  let := Fintype.ofFinite
    {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = adicOfIrreducible hq}
  have hs (Q : {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = adicOfIrreducible hq}) :
      ∃ s : (RatFunc E)ˣ, Q.val.valuation.ord (s : RatFunc E) = 1 :=
    Q.val.valuation.surjective_iff_exists_ord_eq_one.1 Q.val.valuation_surjective
  choose s hs using hs
  have hl (Q : {Q : Place E (RatFunc E) // Q.restrict F (RatFunc F) = adicOfIrreducible hq}) :=
    IntermediateField.fg_top
      (IsLocalRing.ResidueField (adicOfIrreducible hq).valuation.valuationSubring)
      (IsLocalRing.ResidueField Q.val.valuation.valuationSubring)
  choose m hm using hl
  have key := degreeMilnorResidue_towerTransfer_eq_sum_ratFunc_of_finrank_prime hX hp h
    (adicOfIrreducible hq) _ (ord_valuation_adicOfIrreducible_polyUnit_self hq) s hs
    (l' := fun Q ↦ (m Q).toList) (fun Q ↦ by simpa using hm Q) y
  rw [Finset.sum_eq_zero fun Q _ ↦ by
    rw [degreeMilnorResidue_eq_zero_of_ratFuncResidue_eq_zero hX hq Q.val Q.property
      (fun q' hq' _ ↦ hy q' hq'), map_zero]] at key
  rw [ratFuncResidue_eq_map_milnorResidue _ (ord_valuation_adicOfIrreducible_polyUnit_self hq),
    ← Valuation.coe_degreeMilnorResidue_apply, key, ZeroMemClass.coe_zero, map_zero]

/-! ### The residue at infinity -/

/-- **The residue formula at infinity for a constant extension of prime degree** (Weibel, *K-book*,
Exercise III.7.9 for the valuation at infinity; it is used in the proof of Proposition III.7.6.4
there). If `E / F` is normal of prime degree, then
`∂_∞(N_{E(t)/F(t)} x) = N_{E/F}(∂_∞ x)` in `K_nᴹ(F)` for every `x ∈ K_{n+1}ᴹ(E(t))`. The
`F(t)`-algebra structure of `E(t)` is any that is compatible with `F → E` and sends `t` to `t`. -/
theorem degreeRatFuncInftyResidue_towerTransfer_of_finrank_prime [FiniteDimensional F E]
    {l₀ : List E} (h₀ : IntermediateField.adjoin F {b | b ∈ l₀} = ⊤) {n : ℕ}
    (x : degree (RatFunc E) (n + 1)) :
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
  have hc := inftyResidueFieldEquivValuationSubring_algebraMap (k := F) (k' := E)
  -- Regard the residue fields at infinity as extensions of `F` and `E`.
  let := (RingHomClass.toRingHom (inftyResidueFieldEquivValuationSubring F)).toAlgebra
  let := (RingHomClass.toRingHom (inftyResidueFieldEquivValuationSubring E)).toAlgebra
  let := ((RingHomClass.toRingHom (inftyResidueFieldEquivValuationSubring E)).comp
    (algebraMap F E)).toAlgebra
  have : IsScalarTower F E (IsLocalRing.ResidueField (infty E).valuation.valuationSubring) :=
    .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower F (IsLocalRing.ResidueField (infty F).valuation.valuationSubring)
      (IsLocalRing.ResidueField (infty E).valuation.valuationSubring) :=
    .of_algebraMap_eq hc
  have h' : IntermediateField.adjoin (IsLocalRing.ResidueField (infty F).valuation.valuationSubring)
      {b | b ∈ l₀.map (algebraMap E
        (IsLocalRing.ResidueField (infty E).valuation.valuationSubring))} = ⊤ := by
    simpa [Set.image, RingHom.algebraMap_toAlgebra] using
      IntermediateField.adjoin_image_eq_top_of_ringEquiv
        (RingHomClass.toRingHom (inftyResidueFieldEquivValuationSubring F))
        (inftyResidueFieldEquivValuationSubring E) hc h₀
  have hd := Algebra.finrank_eq_of_equiv_equiv (inftyResidueFieldEquivValuationSubring F)
    (inftyResidueFieldEquivValuationSubring E) (RingHom.ext fun c ↦ (hc c).symm)
  have ht (K : Type u) [Field K] : (infty K).valuation.ord
      (((Units.mk0 RatFunc.X RatFunc.X_ne_zero)⁻¹ : (RatFunc K)ˣ) : RatFunc K) = 1 := by
    simp [ord_valuation]
  -- The place at infinity of `E(t)` is the only one over the place at infinity of `F(t)`.
  have hw (A : ValuationSubring (RatFunc E))
      (hA : A.comap (algebraMap (RatFunc F) (RatFunc E)) = (infty F).valuation.valuationSubring) :
      ∃! _ : Unit, (infty E).valuation.valuationSubring = A :=
    ⟨(), integers_def (infty E) ▸ integers_infty_eq_of_comap_eq hX (integers_def (infty F) ▸ hA),
      fun _ _ ↦ rfl⟩
  refine degreeMap_injective_of_comp_eq_id
    (RingEquiv.symm_comp (inftyResidueFieldEquivValuationSubring F)) n ?_
  rw [degreeMap_degreeRatFuncInftyResidue _ (ht F),
    Valuation.degreeMilnorResidue_towerTransfer_eq_sum_of_finrank_prime (infty F).valuation
      (fun _ : Unit ↦ (infty E).valuation) hw _ (ht F)
      (fun _ ↦ _) (fun _ ↦ ht E) h (fun _ ↦ h') (by rwa [finrank_ratFunc_eq_finrank hX]) x,
    Fintype.sum_unique, ← degreeMap_degreeRatFuncInftyResidue _ (ht E)]
  -- The structure maps of the residue fields over `F` and `E` are these isomorphisms.
  simpa only [RingHom.algebraMap_toAlgebra] using
    (degreeMap_algebraMap_towerTransfer_of_finrank_eq h₀ h' hd.symm _).symm

end TauCeti.MilnorK
