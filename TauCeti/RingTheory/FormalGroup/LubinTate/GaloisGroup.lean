/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.Galois.Abelian
public import TauCeti.RingTheory.FormalGroup.LubinTate.DivisionField
import TauCeti.RingTheory.Ideal.Quotient.Totient

/-!
# The Galois group of a Lubin–Tate division field

Let `O` be a complete discrete valuation ring with fraction field `K`, uniformizer `π` and residue
field of cardinality `q`, and let `f` be a Lubin–Tate polynomial for `π`. Let `t` be a root of the
iterate `f^{∘m}` in a field `L` containing `K` which is not a root of `f^{∘(m-1)}`. Then:

* `K(t)` is a splitting field of `f^{∘m}` over `K`, which is separable, so `K(t)/K` is Galois.
* For each `σ ∈ Gal(K(t)/K)` the root `σ(t)` is `[a]_f(t)` for some `a ∈ O`, unique modulo
  `𝔪 ^ m` and a unit there, and `σ ↦ a` is an isomorphism `Gal(K(t)/K) ≃* (O ⧸ 𝔪 ^ m)ˣ`. Its
  inverse sends the class of `u` to the automorphism acting by `[u]_f` on all roots of `f^{∘m}`.
  In particular `K(t)/K` is abelian.

The map is a homomorphism because the automorphisms commute with the `O`-linear series `[a]_f`
and `[a]_f ∘ [b]_f = [a b]_f`; it is injective because `t` generates `K(t)` and `[a]_f(t)`
determines `a` modulo `𝔪 ^ m`. Both groups have `(q - 1) q ^ (m - 1)` elements: the Galois group
since `K(t)/K` is Galois of that degree, the units by counting
(`Ideal.card_units_quotient_pow_mul_card_quotient`). Separability of
`f^{∘m}` is proved by counting roots (`TauCeti.IsLubinTatePolynomial.separable_map_iterate`), with
no assumption on the characteristic of `K`, so this applies to local fields of characteristic `p`
as well as to finite extensions of `ℚ_p`.

## Main definitions

* `TauCeti.IsLubinTatePolynomial.autAdjoinEquivUnits`: the isomorphism
  `Gal(K(t)/K) ≃* (O ⧸ 𝔪 ^ m)ˣ`.

## Main results

* `TauCeti.IsLubinTatePolynomial.isSplittingField_adjoin`: `K(t)` is a splitting field of
  `f^{∘m}`.
* `TauCeti.IsLubinTatePolynomial.isGalois_adjoin`,
  `TauCeti.IsLubinTatePolynomial.isAbelianGalois_adjoin`: `K(t)/K` is an abelian Galois
  extension.
* `TauCeti.IsLubinTatePolynomial.coe_autAdjoinEquivUnits_eq_mk_iff`: `σ` corresponds to the class
  of `a` exactly when `σ(t) = [a]_f(t)`.
* `TauCeti.IsLubinTatePolynomial.autAdjoinEquivUnits_symm_apply`: the automorphism attached to the
  class of `a` acts by `[a]_f` on every root of `f^{∘m}`.

## References

* J. Lubin and J. Tate, *Formal complex multiplication in local fields*, Ann. of Math. 81
  (1965), 380–387, Theorem 2.
* T. Yoshida, *Local class field theory via Lubin–Tate theory*, Ann. Fac. Sci. Toulouse Math.
  (6) 17 (2008), 411–438, Proposition 3.5 and Corollary 3.7.
-/

public section

noncomputable section

open Polynomial IsLocalRing IntermediateField
open scoped IntermediateField

namespace TauCeti.IsLubinTatePolynomial

section Evaluation

variable {O : Type*} [CommRing O] {K L : Type*} [Field K] [Algebra O K] [Field L] [Algebra O L]
  [Algebra K L] [IsScalarTower O K L] {t : L}

/-- Polynomial evaluation over `O` commutes with automorphisms of `K(t)/K`. -/
private theorem aeval_algEquiv_apply (σ : Gal(K⟮t⟯/K)) (s : K⟮t⟯) (p : O[X]) :
    aeval (σ s) p = σ (aeval s p) :=
  aeval_algHom_apply (σ.toAlgHom.restrictScalars O) s p

end Evaluation

variable {O : Type*} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  [IsAdicComplete (maximalIdeal O) O] {π : O} {f : O[X]} (K : Type*) {L : Type*} [Field K]
  [Algebra O K] [Field L] [Algebra O L] [Algebra K L] [IsScalarTower O K L]

variable (hπ : Irreducible π) (hf : IsLubinTatePolynomial π (Nat.card (ResidueField O)) f)
  {m : ℕ} {t : L} (ht : aeval t (f.comp^[m] X) = 0) (ht' : aeval t (f.comp^[m - 1] X) ≠ 0)
include hπ hf ht ht'

/-- **A Lubin–Tate division field is a splitting field.** If `t` is a root of the `m`-th iterate
of a Lubin–Tate polynomial `f` but not of the `(m - 1)`-st, then `K(t)` is a splitting field of the
`m`-th iterate over `K`. -/
theorem isSplittingField_adjoin :
    ((f.comp^[m] X).map (algebraMap O K)).IsSplittingField K K⟮t⟯ := by
  set P := (f.comp^[m] X).map (algebraMap O K)
  have hP : P ≠ 0 := ((hf.isMonicOfDegree_iterate m).monic.map _).ne_zero
  have hsplit : (P.map (algebraMap K L)).Splits := by
    rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
    exact splits_map_iterate hπ hf ht ht'
  have hroot {s : L} : s ∈ P.rootSet L ↔ aeval s (f.comp^[m] X) = 0 := by
    rw [mem_rootSet_of_ne hP, aeval_map_algebraMap]
  have hadj : adjoin K (P.rootSet L) = K⟮t⟯ :=
    le_antisymm (adjoin_le_iff.mpr fun s hs ↦
      hf.mem_adjoin_simple_of_aeval_iterate_eq_zero hπ ht ht' (hroot.mp hs))
      (adjoin_simple_le_iff.mpr (subset_adjoin K _ (hroot.mpr ht)))
  rw [← hadj]
  exact adjoin_rootSet_isSplittingField hsplit

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] hπ hf ht' in
/-- The generator of `K(t)` is a root of the `m`-th iterate. -/
private theorem aeval_gen_iterate_eq_zero :
    aeval (AdjoinSimple.gen K t) (f.comp^[m] X) = 0 :=
  Subtype.val_injective <| by
    rw [← IntermediateField.aeval_coe, AdjoinSimple.coe_gen, ht, ZeroMemClass.coe_zero]

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] hπ hf ht in
/-- The generator of `K(t)` is not a root of the `(m - 1)`-st iterate. -/
private theorem aeval_gen_iterate_ne_zero :
    aeval (AdjoinSimple.gen K t) (f.comp^[m - 1] X) ≠ 0 := fun h ↦ ht' <| by
  rw [← AdjoinSimple.coe_gen K t, IntermediateField.aeval_coe, h, ZeroMemClass.coe_zero]

omit ht ht' in
/-- An `O`-algebra homomorphism `ψ` commutes with `[a]_f`: `ψ([a]_f(s)) = [a]_f(ψ(s))`. -/
private theorem map_aevalRoot_act {B C : Type*} [CommRing B] [Algebra O B] [CommRing C]
    [Algebra O C] (ψ : B →ₐ[O] C) {s : B} (hs : aeval s (f.comp^[m] X) = 0)
    (a : O) :
    ψ ((hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries) =
      (hf.isDistinguishedAt_iterate m).aevalRoot (s := ψ s)
        (by rw [aeval_algHom_apply ψ, hs, map_zero])
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries :=
  (hf.isDistinguishedAt_iterate m).map_aevalRoot hs ψ _

omit ht ht' in
/-- An automorphism `σ` of `K(t)/K` commutes with `[a]_f`: `σ([a]_f(s)) = [a]_f(σ(s))`. -/
private theorem algEquiv_apply_aevalRoot_act (σ : Gal(K⟮t⟯/K)) {s : K⟮t⟯}
    (hs : aeval s (f.comp^[m] X) = 0) (a : O) :
    σ ((hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries) =
      (hf.isDistinguishedAt_iterate m).aevalRoot (s := σ s)
        (by rw [aeval_algEquiv_apply, hs, map_zero])
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries :=
  map_aevalRoot_act hπ hf (σ.toAlgHom.restrictScalars O) hs a

omit ht ht' in
/-- The value of `[a]_f` at a root depends only on the root, not on the proof that it is one. -/
private theorem aevalRoot_act_congr {B : Type*} [CommRing B] [Algebra O B] {s s' : B}
    (hs : aeval s (f.comp^[m] X) = 0) (hs' : aeval s' (f.comp^[m] X) = 0) (h : s = s') (a : O) :
    (hf.isDistinguishedAt_iterate m).aevalRoot hs
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries =
      (hf.isDistinguishedAt_iterate m).aevalRoot hs'
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  subst h
  rfl

omit ht' in
/-- Values of `[a]_f` at the generator of `K(t)` are computed in `L`. -/
private theorem coe_aevalRoot_act_gen (a : O) :
    ((hf.isDistinguishedAt_iterate m).aevalRoot (aeval_gen_iterate_eq_zero K ht)
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries : L) =
        (hf.isDistinguishedAt_iterate m).aevalRoot ht
          ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries :=
  (map_aevalRoot_act hπ hf (K⟮t⟯.val.restrictScalars O) (aeval_gen_iterate_eq_zero K ht)
    a).trans (aevalRoot_act_congr hπ hf _ ht (AdjoinSimple.coe_gen K t) a)

omit [IsDomain O] [IsDiscreteValuationRing O] [IsAdicComplete (maximalIdeal O) O] hπ hf ht' in
/-- The image of the generator under an automorphism is a root of the iterate. -/
private theorem aeval_algEquiv_gen_iterate_eq_zero (σ : Gal(K⟮t⟯/K)) :
    aeval (σ (AdjoinSimple.gen K t)) (f.comp^[m] X) = 0 :=
  (aeval_algEquiv_apply σ _ _).trans <| by
    rw [aeval_gen_iterate_eq_zero K ht, map_zero]

/-- An exponent of an automorphism `σ` of `K(t)/K`: an element `a ∈ O` with `σ(t) = [a]_f(t)`. -/
private def exponent (σ : Gal(K⟮t⟯/K)) : O :=
  (exists_aevalRoot_formalModule_act_eq hπ hf (aeval_gen_iterate_eq_zero K ht)
    (aeval_gen_iterate_ne_zero K ht') (aeval_algEquiv_gen_iterate_eq_zero K ht σ)).choose

private theorem aevalRoot_act_exponent (σ : Gal(K⟮t⟯/K)) :
    (hf.isDistinguishedAt_iterate m).aevalRoot (aeval_gen_iterate_eq_zero K ht)
      ((hf.isLubinTateSeries.formalModule hπ).act (exponent K hπ hf ht ht' σ)).toPowerSeries =
        σ (AdjoinSimple.gen K t) :=
  (exists_aevalRoot_formalModule_act_eq hπ hf (aeval_gen_iterate_eq_zero K ht)
    (aeval_gen_iterate_ne_zero K ht') (aeval_algEquiv_gen_iterate_eq_zero K ht σ)).choose_spec

/-- If an automorphism `σ` of `K(t)/K` sends `t` to `[a]_f(t)`, then it acts by `[a]_f` on every
root of the `m`-th iterate in `K(t)`. -/
private theorem apply_eq_aevalRoot_act (σ : Gal(K⟮t⟯/K)) {a : O}
    (ha : (hf.isDistinguishedAt_iterate m).aevalRoot (aeval_gen_iterate_eq_zero K ht)
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries = σ (AdjoinSimple.gen K t))
    {s : K⟮t⟯} (hs : aeval s (f.comp^[m] X) = 0) :
    σ s = (hf.isDistinguishedAt_iterate m).aevalRoot hs
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  have hgen := aeval_gen_iterate_eq_zero K ht
  -- Write `s = [b]_f(t)`; then `σ(s) = [b]_f(σ t) = [b]_f([a]_f(t)) = [a]_f([b]_f(t))`.
  obtain ⟨b, rfl⟩ := exists_aevalRoot_formalModule_act_eq hπ hf hgen
    (aeval_gen_iterate_ne_zero K ht') hs
  have hσ := aeval_algEquiv_gen_iterate_eq_zero K ht σ
  rw [algEquiv_apply_aevalRoot_act K hπ hf σ hgen b,
    aevalRoot_act_congr hπ hf hσ (aeval_aevalRoot_formalModule_act hπ hf hgen a) ha.symm,
    ← aevalRoot_formalModule_act_mul hπ hf, mul_comm, aevalRoot_formalModule_act_mul hπ hf]

/-- The class modulo `𝔪 ^ m` of the exponent of an automorphism, as a monoid homomorphism. -/
private def autAdjoinToQuotient : Gal(K⟮t⟯/K) →* O ⧸ maximalIdeal O ^ m where
  toFun σ := Ideal.Quotient.mk _ (exponent K hπ hf ht ht' σ)
  map_one' := by
    rw [← map_one (Ideal.Quotient.mk (maximalIdeal O ^ m)), Ideal.Quotient.eq,
      ← hπ.span_pow_eq_maximalIdeal_pow m]
    refine sub_mem_of_aevalRoot_formalModule_act_eq hπ hf (aeval_gen_iterate_eq_zero K ht)
      (aeval_gen_iterate_ne_zero K ht') ?_
    rw [aevalRoot_act_exponent, AlgEquiv.one_apply, FormalModule.act_one,
      FormalGroupHom.id_toPowerSeries, Polynomial.IsDistinguishedAt.aevalRoot_X]
  map_mul' σ τ := by
    rw [← map_mul, Ideal.Quotient.eq, ← hπ.span_pow_eq_maximalIdeal_pow m]
    refine sub_mem_of_aevalRoot_formalModule_act_eq hπ hf (aeval_gen_iterate_eq_zero K ht)
      (aeval_gen_iterate_ne_zero K ht') ?_
    have hgen := aeval_gen_iterate_eq_zero K ht
    have hτ := aevalRoot_act_exponent K hπ hf ht ht' τ
    have hτ' := aeval_algEquiv_gen_iterate_eq_zero K ht τ
    rw [aevalRoot_act_exponent, AlgEquiv.mul_apply,
      apply_eq_aevalRoot_act K hπ hf ht ht' σ (aevalRoot_act_exponent K hπ hf ht ht' σ) hτ',
      aevalRoot_act_congr hπ hf hτ' (aeval_aevalRoot_formalModule_act hπ hf hgen _) hτ.symm,
      aevalRoot_formalModule_act_mul hπ hf]

private theorem autAdjoinToQuotient_injective :
    Function.Injective (autAdjoinToQuotient K hπ hf ht ht') := fun σ τ hστ ↦ by
  have h := aevalRoot_formalModule_act_eq_of_sub_mem hπ hf (aeval_gen_iterate_eq_zero K ht)
    (hπ.span_pow_eq_maximalIdeal_pow m ▸ Ideal.Quotient.eq.mp hστ)
  rw [aevalRoot_act_exponent, aevalRoot_act_exponent] at h
  exact AlgEquiv.coe_toAlgHom_injective <| adjoin_algHom_ext K fun x hx ↦ by
    obtain rfl := Set.mem_singleton_iff.mp hx
    exact h

/-- **A Lubin–Tate division field is Galois.** If `t` is a root of the `m`-th iterate of a
Lubin–Tate polynomial but not of the `(m - 1)`-st, then `K(t)/K` is Galois. -/
theorem isGalois_adjoin [FaithfulSMul O K] : IsGalois K K⟮t⟯ :=
  have := isSplittingField_adjoin K hπ hf ht ht'
  IsGalois.of_separable_splitting_field (separable_map_iterate (m := m) hπ hf K)

/-- **A Lubin–Tate division field is abelian.** If `t` is a root of the `m`-th iterate of a
Lubin–Tate polynomial but not of the `(m - 1)`-st, then `K(t)/K` is an abelian Galois extension. -/
theorem isAbelianGalois_adjoin [FaithfulSMul O K] : IsAbelianGalois K K⟮t⟯ where
  toIsGalois := isGalois_adjoin K hπ hf ht ht'
  is_comm := ⟨fun σ τ ↦ autAdjoinToQuotient_injective K hπ hf ht ht' <| by
    rw [map_mul, map_mul, mul_comm]⟩

variable [IsFractionRing O K]

/-- **The Galois group of a Lubin–Tate division field.** Let `O` be a complete discrete
valuation ring with fraction field `K`, uniformizer `π` and residue field of cardinality `q`, and
`f` a Lubin–Tate polynomial for `π`. If `t` is a root of the `m`-th iterate of `f` but not of the
`(m - 1)`-st, then `σ ↦ a`, where `σ(t) = [a]_f(t)`, is an isomorphism
`Gal(K(t)/K) ≃* (O ⧸ 𝔪 ^ m)ˣ`; see
`TauCeti.IsLubinTatePolynomial.coe_autAdjoinEquivUnits_eq_mk_iff`. -/
def autAdjoinEquivUnits : Gal(K⟮t⟯/K) ≃* (O ⧸ maximalIdeal O ^ m)ˣ :=
  MulEquiv.ofBijective (autAdjoinToQuotient K hπ hf ht ht').toHomUnits <| by
    obtain _ | n := m
    · exact absurd ht ht'
    have hq : Nat.card (ResidueField O) ≠ 0 := hf.isLubinTateSeries.exponent_ne_zero
    have : Finite (O ⧸ maximalIdeal O ^ (n + 1)) :=
      hπ.span_pow_eq_maximalIdeal_pow (n + 1) ▸ finite_quotient_span_pow hπ hf (n + 1)
    have := isSplittingField_adjoin K hπ hf ht ht'
    have := isGalois_adjoin K hπ hf ht ht'
    have := IsSplittingField.finiteDimensional K⟮t⟯ ((f.comp^[n + 1] X).map (algebraMap O K))
    refine Function.Injective.bijective_of_nat_card_le
      (fun σ τ h ↦ autAdjoinToQuotient_injective K hπ hf ht ht' (congrArg Units.val h)) ?_
    have hcard : Nat.card (O ⧸ maximalIdeal O ^ (n + 1))ˣ =
        (Nat.card (ResidueField O) - 1) * Nat.card (ResidueField O) ^ n := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hq)
      have h := Ideal.card_units_quotient_pow_mul_card_quotient
        (maximalIdeal O) (e := n + 1) n.succ_ne_zero
      -- `ResidueField O` is defined as `O ⧸ maximalIdeal O`.
      have hres : Nat.card (O ⧸ maximalIdeal O) = Nat.card (ResidueField O) := rfl
      rw [TauCeti.IsDiscreteValuationRing.natCard_quotient_maximalIdeal_pow, hres] at h
      rw [h, pow_succ]
      ring
    rw [hcard, IsGalois.card_aut_eq_finrank, hf.finrank_adjoin_eq hπ ht ht', Nat.add_sub_cancel]

/-- The underlying residue class of the isomorphism is the chosen exponent. -/
private theorem coe_autAdjoinEquivUnits_apply (σ : Gal(K⟮t⟯/K)) :
    (autAdjoinEquivUnits K hπ hf ht ht' σ : O ⧸ maximalIdeal O ^ m) =
      Ideal.Quotient.mk _ (exponent K hπ hf ht ht' σ) :=
  rfl

/-- `σ ∈ Gal(K(t)/K)` corresponds to the class of `a` modulo `𝔪 ^ m` exactly when
`σ(t) = [a]_f(t)`. -/
theorem coe_autAdjoinEquivUnits_eq_mk_iff (σ : Gal(K⟮t⟯/K)) (a : O) :
    (autAdjoinEquivUnits K hπ hf ht ht' σ : O ⧸ maximalIdeal O ^ m) = Ideal.Quotient.mk _ a ↔
      (σ (AdjoinSimple.gen K t) : L) = (hf.isDistinguishedAt_iterate m).aevalRoot ht
        ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  have hgen := aeval_gen_iterate_eq_zero K ht
  rw [coe_autAdjoinEquivUnits_apply]
  rw [← coe_aevalRoot_act_gen K hπ hf ht, Subtype.coe_inj, Ideal.Quotient.eq,
    ← hπ.span_pow_eq_maximalIdeal_pow m, ← aevalRoot_act_exponent K hπ hf ht ht' σ]
  exact ⟨fun h ↦ aevalRoot_formalModule_act_eq_of_sub_mem hπ hf hgen h,
    sub_mem_of_aevalRoot_formalModule_act_eq hπ hf hgen (aeval_gen_iterate_ne_zero K ht')⟩

/-- The automorphism of `K(t)/K` attached to the class of `a` modulo `𝔪 ^ m` acts by `[a]_f` on
every root of the `m`-th iterate. -/
theorem autAdjoinEquivUnits_symm_apply (u : (O ⧸ maximalIdeal O ^ m)ˣ) {a : O}
    (ha : Ideal.Quotient.mk _ a = (u : O ⧸ maximalIdeal O ^ m)) {s : K⟮t⟯}
    (hs : aeval s (f.comp^[m] X) = 0) :
    (autAdjoinEquivUnits K hπ hf ht ht').symm u s = (hf.isDistinguishedAt_iterate m).aevalRoot hs
      ((hf.isLubinTateSeries.formalModule hπ).act a).toPowerSeries := by
  set σ := (autAdjoinEquivUnits K hπ hf ht ht').symm u
  have hσ : (autAdjoinEquivUnits K hπ hf ht ht' σ : O ⧸ maximalIdeal O ^ m) =
      Ideal.Quotient.mk _ a := by
    rw [MulEquiv.apply_symm_apply, ha]
  refine apply_eq_aevalRoot_act K hπ hf ht ht' σ (Subtype.val_injective ?_) hs
  rw [(coe_autAdjoinEquivUnits_eq_mk_iff K hπ hf ht ht' σ a).mp hσ,
    coe_aevalRoot_act_gen K hπ hf ht]

end TauCeti.IsLubinTatePolynomial
