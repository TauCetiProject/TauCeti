/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.Localization.Integral
import Mathlib.RingTheory.PolynomialAlgebra
import TauCeti.FieldTheory.IntermediateField.Adjoin.Transcendental
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Quotient

/-!
# The dimension inequality

Let `A ⊆ B` be an extension of domains with `A` Noetherian and `B` of finite type over `A`, and let
`Q` be a prime of `B` lying over the prime `p` of `A`. The *dimension inequality* says

`ht Q + trdeg_{κ(p)} κ(Q) ≤ ht p + trdeg_A B`,

where `trdeg_A B` is the transcendence degree of the fraction field of `B` over that of `A`
(Mathlib's `Algebra.trdeg A B`). No catenarity is assumed; equality holds over universally
catenary rings (the dimension formula). For a Noetherian local domain `A` with maximal ideal `p`
and a finitely generated `A`-subalgebra `B` of its fraction field, `trdeg_A B = 0`, so every prime
`Q` of `B` over `p` satisfies `ht Q + trdeg_{κ(p)} κ(Q) ≤ dim A`. Applied to the centre on `B` of a
valuation dominating `A`, this is how the residual transcendence degree of the valuation enters
the Abhyankar inequality for Noetherian local domains.

For the polynomial ring `A[X]` over a Noetherian ring `A`, equality holds at every prime:
`ht Q + trdeg_{κ(p)} κ(Q) = ht p + 1`. Going down for the flat extension `A[X]` gives
`ht Q = ht p + ht (Q / p A[X])`, and in the fibre `κ(p)[X]` either `Q = p A[X]`, where `κ(Q)` is
the rational function field over `κ(p)`, or the image of `Q` has height one and `κ(Q)` is algebraic
over `κ(p)`. Mathlib's `Polynomial.height_eq_height_add_one` is the case of a maximal ideal `Q`.

The general inequality reduces to one generator by induction, transcendence degrees being additive
in towers. If `B = A[x]`, lift `Q` to `Q'` along `A[X] → B`. If `x` is transcendental, `B ≅ A[X]`.
Otherwise the kernel is a nonzero prime of the domain `A[X]`, so `ht Q + 1 ≤ ht Q'`, while
`trdeg_A B = 0` and `κ(Q') ≅ κ(Q)`.

The residue fields are related by a `κ(p)`-algebra structure on `κ(Q)` compatible with `A`, such as
the one given by `Ideal.ResidueField.map`; any two such structures agree.

## Main results

* `Polynomial.height_add_trdeg_residueField_eq`: for a prime `Q` of `A[X]` over `p`, with `A`
  Noetherian, `ht Q + trdeg_{κ(p)} κ(Q) = ht p + 1`.
* `Ideal.height_add_trdeg_residueField_le`: the dimension inequality
  `ht Q + trdeg_{κ(p)} κ(Q) ≤ ht p + trdeg_A B`.

## References

* [Stacks Project, Lemma 10.113.1](https://stacks.math.columbia.edu/tag/02IJ)
* C. Huneke, I. Swanson, *Integral Closure of Ideals, Rings, and Modules*, Theorem B.2.5
* H. Matsumura, *Commutative Ring Theory*, Theorem 15.5
-/

public section

open Polynomial

namespace Polynomial

variable {A : Type*} [CommRing A] (p : Ideal A) [p.IsPrime] (Q : Ideal A[X]) [Q.IsPrime]
  [Algebra p.ResidueField Q.ResidueField]
  [IsScalarTower A p.ResidueField Q.ResidueField]

/-- The residue field of a prime of `A[X]` lying over `p` is generated over `κ(p)` by the image
of `X`. -/
private theorem adjoin_algebraMap_X_eq_top :
    IntermediateField.adjoin p.ResidueField {algebraMap A[X] Q.ResidueField X} = ⊤ := by
  set E := IntermediateField.adjoin p.ResidueField {algebraMap A[X] Q.ResidueField X}
  have hmem (f : A[X]) : algebraMap A[X] Q.ResidueField f ∈ E := by
    induction f using Polynomial.induction_on with
    | C a =>
      rw [← Polynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply,
        IsScalarTower.algebraMap_apply A p.ResidueField]
      exact E.algebraMap_mem _
    | add f g hf hg => rw [map_add]; exact add_mem hf hg
    | monomial n a h =>
      rw [pow_succ, ← mul_assoc, map_mul]
      exact mul_mem h (IntermediateField.mem_adjoin_simple_self _ _)
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := A[X] ⧸ Q) z
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
  rw [Ideal.algebraMap_quotient_residueField_mk, Ideal.algebraMap_quotient_residueField_mk]
  exact div_mem (hmem a) (hmem b)

variable {p Q}

/-- If a prime `Q` of `A[X]` lying over `p` is larger than `p A[X]`, the image of `X` in `κ(Q)` is
algebraic over `κ(p)`: an element of `Q` outside `p A[X]` gives a nonzero polynomial over `κ(p)`
vanishing at it. -/
private theorem isAlgebraic_algebraMap_X_of_ne [Q.LiesOver p] (hQ : Q ≠ p.map C) :
    IsAlgebraic p.ResidueField (algebraMap A[X] Q.ResidueField X) := by
  have hle : p.map C ≤ Q := Ideal.map_le_iff_le_comap.mpr (Ideal.over_def Q p).le
  obtain ⟨f, hfQ, hfp⟩ := exists_mem_notMem_of_lt (lt_of_le_of_ne hle (Ne.symm hQ))
  obtain ⟨n, hn⟩ : ∃ n, f.coeff n ∉ p := by simpa [Ideal.mem_map_C_iff] using hfp
  refine ⟨f.map (algebraMap A p.ResidueField), fun h ↦ hn ?_, ?_⟩
  · rw [← Ideal.algebraMap_residueField_eq_zero, ← coeff_map, h, coeff_zero]
  · rw [aeval_map_algebraMap, aeval_algebraMap_apply, aeval_X_left_apply,
      Ideal.algebraMap_residueField_eq_zero]
    exact hfQ

/-- The image of `X` in the residue field of `p A[X]` is transcendental over `κ(p)`. -/
private theorem transcendental_algebraMap_X_of_eq (hQ : Q = p.map C) :
    Transcendental p.ResidueField (algebraMap A[X] Q.ResidueField X) := by
  let : Algebra (A ⧸ p) Q.ResidueField :=
    ((algebraMap p.ResidueField Q.ResidueField).comp (algebraMap (A ⧸ p) p.ResidueField)).toAlgebra
  have : IsScalarTower (A ⧸ p) p.ResidueField Q.ResidueField := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A (A ⧸ p) Q.ResidueField := .of_algebraMap_eq fun a ↦ by
    rw [IsScalarTower.algebraMap_apply A p.ResidueField Q.ResidueField,
      IsScalarTower.algebraMap_apply A (A ⧸ p) p.ResidueField]
    rfl
  rw [Transcendental, ← IsFractionRing.isAlgebraic_iff (A ⧸ p) p.ResidueField]
  rintro ⟨g, hg0, hg⟩
  obtain ⟨f, rfl⟩ := Polynomial.map_surjective (Ideal.Quotient.mk p) Ideal.Quotient.mk_surjective g
  refine hg0 ?_
  ext n
  have hf : f ∈ Q := by
    rw [← Ideal.algebraMap_residueField_eq_zero, ← aeval_X_left_apply f, ← aeval_algebraMap_apply,
      ← aeval_map_algebraMap (A ⧸ p)]
    exact hg
  rw [hQ, Ideal.mem_map_C_iff] at hf
  rw [coeff_map, coeff_zero, Ideal.Quotient.eq_zero_iff_mem]
  exact hf n

variable (p Q) in
/-- **The dimension formula for a polynomial ring.** Let `A` be a Noetherian ring and `Q` a prime
of `A[X]` lying over a prime `p` of `A`. Then `ht Q + trdeg_{κ(p)} κ(Q) = ht p + 1`. -/
theorem height_add_trdeg_residueField_eq [IsNoetherianRing A] [Q.LiesOver p] :
    Q.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat = p.height + 1 := by
  have hgd := Ideal.height_eq_height_add_height_map_quotientMk_of_hasGoingDown p Q
  rw [algebraMap_eq] at hgd
  have htr : Algebra.trdeg p.ResidueField Q.ResidueField = Algebra.trdeg p.ResidueField
      (IntermediateField.adjoin p.ResidueField {algebraMap A[X] Q.ResidueField X}) :=
    ((IntermediateField.equivOfEq (adjoin_algebraMap_X_eq_top p Q)).trans
      IntermediateField.topEquiv).trdeg_eq.symm
  have hle : p.map C ≤ Q := Ideal.map_le_iff_le_comap.mpr (Ideal.over_def Q p).le
  by_cases hQ : Q = p.map C
  · have hbot : Q.map (Ideal.Quotient.mk (p.map C)) = ⊥ := by
      rw [hQ]
      exact Ideal.map_quotient_self _
    rw [htr, (transcendental_algebraMap_X_of_eq hQ).trdeg_adjoin_eq_one, hgd, hbot,
      Ideal.height_bot]
    simp
  · have := IntermediateField.isAlgebraic_adjoin_simple
      (isAlgebraic_algebraMap_X_of_ne hQ).isIntegral
    have : (Q.map (Ideal.Quotient.mk (p.map C))).IsPrime :=
      Ideal.isPrime_map_quotientMk_of_isPrime hle
    have h1 : (Q.map (Ideal.Quotient.mk (p.map C))).height = 1 := by
      refine le_antisymm ?_ (Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr ?_))
      · -- The fibre `κ(p) ⊗[A] A[X] ≅ κ(p)[X]` has Krull dimension one.
        have h := Ideal.height_map_quotientMk_le_ringKrullDim_fiber p Q
        rw [← ringKrullDim_eq_of_ringEquiv (polyEquivTensor A p.ResidueField).toRingEquiv,
          Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
          algebraMap_eq] at h
        exact_mod_cast h
      · rw [Ne, Ideal.height_eq_zero_iff_eq_bot, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
        exact fun h ↦ hQ (le_antisymm h hle)
    rw [htr, trdeg_eq_zero, hgd, h1]
    simp

end Polynomial

namespace Ideal

universe u v

variable {A : Type u} {B : Type v} [CommRing A] [CommRing B] [Algebra A B]

/-- Let `B` be generated over a Noetherian ring `A` by one element `x`, and `Q` a prime of `B` over
`p`. The prime `Q'` of `A[X]` above `Q` along `X ↦ x` satisfies
`ht Q' + trdeg_{κ(p)} κ(Q) = ht p + 1`: this is the dimension formula for `A[X]`, as
`κ(Q') ≅ κ(Q)`. -/
private theorem height_comap_aeval_add_trdeg_residueField_eq [IsNoetherianRing A] {x : B}
    (hx : Function.Surjective (aeval (R := A) x)) (p : Ideal A) [p.IsPrime] (Q : Ideal B)
    [Q.IsPrime] [Q.LiesOver p] [Algebra p.ResidueField Q.ResidueField]
    (hcomp : ∀ a : A, algebraMap p.ResidueField Q.ResidueField (algebraMap A p.ResidueField a) =
      algebraMap B Q.ResidueField (algebraMap A B a)) :
    (Q.comap (aeval x : A[X] →ₐ[A] B).toRingHom).height +
      (Algebra.trdeg p.ResidueField Q.ResidueField).toENat = p.height + 1 := by
  set φ : A[X] →+* B := (aeval x : A[X] →ₐ[A] B).toRingHom
  set Q' := Q.comap φ
  have hφ : φ.comp (algebraMap A A[X]) = algebraMap A B := (aeval x).comp_algebraMap
  have : Q'.LiesOver p := ⟨by rw [over_def Q p, under, under, comap_comap, hφ]⟩
  -- The residue fields of `Q'` and `Q` agree, since `φ` is surjective.
  let e : Q'.ResidueField ≃+* Q.ResidueField := RingEquiv.ofBijective _
    ((RingHom.surjectiveOnStalks_of_surjective hx).residueFieldMap_bijective Q' Q rfl)
  let : Algebra p.ResidueField Q'.ResidueField :=
    (e.symm.toRingHom.comp (algebraMap p.ResidueField Q.ResidueField)).toAlgebra
  have : IsScalarTower A p.ResidueField Q'.ResidueField := .of_algebraMap_eq fun a ↦ by
    apply e.injective
    simp only [RingHom.algebraMap_toAlgebra, RingHom.coe_comp, RingEquiv.toRingHom_eq_coe,
      RingHom.coe_coe, Function.comp_apply, RingEquiv.apply_symm_apply, e,
      RingEquiv.ofBijective_apply]
    rw [IsScalarTower.algebraMap_apply A A[X] Q'.ResidueField, ResidueField.map_algebraMap, hcomp]
    exact congrArg _ ((aeval x : A[X] →ₐ[A] B).commutes a)
  have h := (AlgEquiv.ofCommutes (R := p.ResidueField) e fun y ↦
    e.apply_symm_apply (algebraMap p.ResidueField Q.ResidueField y)).lift_trdeg_eq
  rw [← Cardinal.toENat_lift.{v, u}, ← h, Cardinal.toENat_lift]
  exact Polynomial.height_add_trdeg_residueField_eq p Q'

/-- The dimension inequality for a domain `B` generated over `A` by one element `x`. Lift `Q` to
`Q'` in `A[X]` along `X ↦ x`. If `x` is transcendental, `B ≅ A[X]`; otherwise `ht Q + 1 ≤ ht Q'`,
since `ker (A[X] → B) ≠ 0`, and `B` is algebraic over `A`. -/
private theorem height_add_trdeg_residueField_le_of_adjoin_singleton_eq_top [IsNoetherianRing A]
    [IsDomain B] [FaithfulSMul A B] {x : B} (hx : Algebra.adjoin A {x} = ⊤) (p : Ideal A)
    [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] [Algebra p.ResidueField Q.ResidueField]
    (hcomp : ∀ a : A, algebraMap p.ResidueField Q.ResidueField (algebraMap A p.ResidueField a) =
      algebraMap B Q.ResidueField (algebraMap A B a)) :
    Q.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat ≤
      p.height + (Algebra.trdeg A B).toENat := by
  have : IsDomain A := IsDomain.of_faithfulSMul A B
  set ψ : A[X] →ₐ[A] B := aeval x
  have hψ : Function.Surjective ψ := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_singleton_eq_range_aeval, hx]
  have hpoly := height_comap_aeval_add_trdeg_residueField_eq hψ p Q hcomp
  set Q' := Q.comap ψ.toRingHom
  by_cases hker : RingHom.ker ψ.toRingHom = ⊥
  · -- `x` is transcendental and `ψ` is an isomorphism.
    let eψ := AlgEquiv.ofBijective ψ ⟨(RingHom.injective_iff_ker_eq_bot _).mpr hker, hψ⟩
    have hQ : Q.height = Q'.height :=
      (eψ.toRingEquiv.height_comap Q).symm.trans (congrArg height (Ideal.ext fun _ ↦ Iff.rfl))
    have hdeg : Algebra.trdeg A B = 1 := by
      have h := eψ.lift_trdeg_eq
      rw [Polynomial.trdeg_of_isDomain, Cardinal.lift_one] at h
      exact Cardinal.lift_eq_one.mp h.symm
    rw [hQ, hpoly, hdeg, map_one]
  · -- `x` is algebraic: `B = A[X] ⧸ ker ψ` with `ker ψ` not in the minimal prime `0` of `A[X]`.
    have hQ : Q.height + 1 ≤ Q'.height := by
      let e : B ≃+* B ⧸ (⊥ : Ideal B) := RingEquiv.ofBijective (Quotient.mk ⊥)
        ⟨(RingHom.injective_iff_ker_eq_bot _).mpr mk_ker, Quotient.mk_surjective⟩
      have h : (Q'.map (Quotient.mk (RingHom.ker ψ.toRingHom))).height = Q.height :=
        (height_comap_map_quotientMk_of_surjective hψ ⊥ Q).trans (e.height_map Q)
      rw [← h]
      refine height_map_quotientMk_add_one_le (comap_mono bot_le) fun m hm hle ↦ hker ?_
      rw [IsDomain.minimalPrimes_eq_singleton_bot, Set.mem_singleton_iff] at hm
      exact le_bot_iff.mp (hm ▸ hle)
    have hdeg : Algebra.trdeg A B = 0 := by
      obtain ⟨f, hf, hf0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hker
      have halg := Algebra.isAlgebraic_adjoin_singleton_iff.mpr ⟨f, hf0, hf⟩
      rw [hx] at halg
      exact trdeg_eq_zero_iff.mpr ⟨fun y ↦ halg y Algebra.mem_top⟩
    rw [hdeg, map_zero, add_zero]
    refine (WithTop.add_le_add_iff_right ENat.one_ne_top).mp ?_
    calc Q.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat + 1
        = Q.height + 1 + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat := add_right_comm ..
      _ ≤ Q'.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat := by gcongr
      _ = p.height + 1 := hpoly

/-- The dimension inequality composes along a tower of domains `A ⊆ C ⊆ B`: if it holds for
`A ⊆ C` at `Q ∩ C` and for `C ⊆ B` at `Q`, it holds for `A ⊆ B` at `Q`, transcendence degrees
being additive in towers. -/
private theorem height_add_trdeg_residueField_le_of_tower {C : Type v} [CommRing C] [Algebra A C]
    [Algebra C B] [IsScalarTower A C B] [IsDomain B] [FaithfulSMul A C] [FaithfulSMul C B]
    (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
    [Algebra p.ResidueField Q.ResidueField]
    (hcomp : ∀ a : A, algebraMap p.ResidueField Q.ResidueField (algebraMap A p.ResidueField a) =
      algebraMap B Q.ResidueField (algebraMap A B a))
    (hAC : ∀ [Algebra p.ResidueField (Q.under C).ResidueField],
      (∀ a : A, algebraMap p.ResidueField (Q.under C).ResidueField (algebraMap A _ a) =
        algebraMap C (Q.under C).ResidueField (algebraMap A C a)) →
      (Q.under C).height + (Algebra.trdeg p.ResidueField (Q.under C).ResidueField).toENat ≤
        p.height + (Algebra.trdeg A C).toENat)
    (hCB : ∀ [Algebra (Q.under C).ResidueField Q.ResidueField],
      (∀ c : C, algebraMap (Q.under C).ResidueField Q.ResidueField (algebraMap C _ c) =
        algebraMap B Q.ResidueField (algebraMap C B c)) →
      Q.height + (Algebra.trdeg (Q.under C).ResidueField Q.ResidueField).toENat ≤
        (Q.under C).height + (Algebra.trdeg C B).toENat) :
    Q.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat ≤
      p.height + (Algebra.trdeg A B).toENat := by
  have : IsDomain C := IsDomain.of_faithfulSMul C B
  have : IsDomain A := IsDomain.of_faithfulSMul A C
  set QC := Q.under C
  let : Algebra p.ResidueField QC.ResidueField :=
    (ResidueField.map p QC (algebraMap A C) (over_def QC p)).toAlgebra
  let : Algebra QC.ResidueField Q.ResidueField :=
    (ResidueField.map QC Q (algebraMap C B) rfl).toAlgebra
  have hA (a : A) : algebraMap p.ResidueField QC.ResidueField (algebraMap A p.ResidueField a) =
      algebraMap C QC.ResidueField (algebraMap A C a) :=
    ResidueField.map_algebraMap _ _ _ _ _
  have hC (c : C) : algebraMap QC.ResidueField Q.ResidueField (algebraMap C QC.ResidueField c) =
      algebraMap B Q.ResidueField (algebraMap C B c) :=
    ResidueField.map_algebraMap _ _ _ _ _
  have : IsScalarTower p.ResidueField QC.ResidueField Q.ResidueField := by
    refine .of_algebraMap_eq fun z ↦ DFunLike.congr_fun (ResidueField.ringHom_ext
      (f := algebraMap p.ResidueField Q.ResidueField)
      (g := (algebraMap QC.ResidueField Q.ResidueField).comp
        (algebraMap p.ResidueField QC.ResidueField)) (RingHom.ext fun a ↦ ?_)) z
    simp only [RingHom.coe_comp, Function.comp_apply]
    rw [hcomp, hA, hC, ← IsScalarTower.algebraMap_apply A C B]
  have h1 := hAC hA
  have h2 := hCB hC
  rw [← trdeg_add_eq A C (A := B),
    ← trdeg_add_eq p.ResidueField QC.ResidueField (A := Q.ResidueField), map_add, map_add]
  calc Q.height + ((Algebra.trdeg p.ResidueField QC.ResidueField).toENat +
        (Algebra.trdeg QC.ResidueField Q.ResidueField).toENat)
      = Q.height + (Algebra.trdeg QC.ResidueField Q.ResidueField).toENat +
        (Algebra.trdeg p.ResidueField QC.ResidueField).toENat := by ring
    _ ≤ QC.height + (Algebra.trdeg C B).toENat +
        (Algebra.trdeg p.ResidueField QC.ResidueField).toENat := by gcongr
    _ = QC.height + (Algebra.trdeg p.ResidueField QC.ResidueField).toENat +
        (Algebra.trdeg C B).toENat := by ring
    _ ≤ p.height + (Algebra.trdeg A C).toENat + (Algebra.trdeg C B).toENat := by gcongr
    _ = _ := by ring

/-- The dimension inequality for a domain generated over `A` by `n` elements, by induction on `n`:
the domain is generated by one element over the subalgebra generated by the first `n - 1`. -/
private theorem height_add_trdeg_residueField_le_of_adjoin_range_eq_top [IsNoetherianRing A]
    (n : ℕ) {B : Type v} [CommRing B] [IsDomain B] [Algebra A B] [FaithfulSMul A B]
    (x : Fin n → B) (hx : Algebra.adjoin A (Set.range x) = ⊤) (p : Ideal A) [p.IsPrime]
    (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p] [Algebra p.ResidueField Q.ResidueField]
    (hcomp : ∀ a : A, algebraMap p.ResidueField Q.ResidueField (algebraMap A p.ResidueField a) =
      algebraMap B Q.ResidueField (algebraMap A B a)) :
    Q.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat ≤
      p.height + (Algebra.trdeg A B).toENat := by
  induction n generalizing B with
  | zero =>
    -- `B` is generated by no element, hence also by `0`.
    refine height_add_trdeg_residueField_le_of_adjoin_singleton_eq_top (x := 0)
      (eq_top_iff.mpr ?_) p Q hcomp
    rw [← hx, Set.range_eq_empty]
    exact Algebra.adjoin_mono (Set.empty_subset _)
  | succ n ih =>
    let C : Subalgebra A B := Algebra.adjoin A (Set.range (x ∘ Fin.castSucc))
    have : FaithfulSMul A C := (faithfulSMul_iff_algebraMap_injective A C).mpr fun a b h ↦
      FaithfulSMul.algebraMap_injective A B (congrArg ((↑) : C → B) h)
    have : Algebra.FiniteType A C :=
      (Subalgebra.fg_iff_finiteType C).mp (Subalgebra.fg_def.mpr ⟨_, Set.finite_range _, rfl⟩)
    have : IsNoetherianRing C := Algebra.FiniteType.isNoetherianRing A C
    -- `C` is generated over `A` by `n` elements.
    let y : Fin n → C := fun i ↦ ⟨x i.castSucc, Algebra.subset_adjoin ⟨i, rfl⟩⟩
    have hy : Algebra.adjoin A (Set.range y) = ⊤ := by
      have : Set.range y = ((↑) : C → B) ⁻¹' Set.range (x ∘ Fin.castSucc) := by
        ext z
        simp [y, Subtype.ext_iff, eq_comm]
      rw [this]
      exact Algebra.adjoin_adjoin_coe_preimage
    -- `B` is generated over `C` by the last element.
    have hrange : Set.range x = Set.range (x ∘ Fin.castSucc) ∪ {x (Fin.last n)} := by
      ext z
      constructor
      · rintro ⟨i, rfl⟩
        induction i using Fin.lastCases with
        | last => exact Or.inr rfl
        | cast i => exact Or.inl ⟨i, rfl⟩
      · rintro (⟨i, rfl⟩ | rfl) <;> exact ⟨_, rfl⟩
    have hxC : Algebra.adjoin C {x (Fin.last n)} = ⊤ := by
      have h := Algebra.adjoin_union_eq_adjoin_adjoin (R := A) (s := Set.range (x ∘ Fin.castSucc))
        (t := {x (Fin.last n)})
      rw [← hrange, hx, ← Subalgebra.restrictScalars_top A (S := C)] at h
      exact (Subalgebra.restrictScalars_injective A h).symm
    exact height_add_trdeg_residueField_le_of_tower p Q hcomp (fun hA ↦ ih y hy _ hA)
      (fun hC ↦ height_add_trdeg_residueField_le_of_adjoin_singleton_eq_top hxC _ Q hC)

/-- **The dimension inequality** (Stacks, Lemma 10.113.1). Let `A ⊆ B` be an extension of domains
with `A` Noetherian and `B` of finite type over `A`, and let `Q` be a prime of `B` lying over the
prime `p` of `A`. Then `ht Q + trdeg_{κ(p)} κ(Q) ≤ ht p + trdeg_A B`. -/
@[stacks 02IJ]
theorem height_add_trdeg_residueField_le [IsNoetherianRing A] [IsDomain B] [FaithfulSMul A B]
    [Algebra.FiniteType A B] (p : Ideal A) [p.IsPrime] (Q : Ideal B) [Q.IsPrime] [Q.LiesOver p]
    [Algebra p.ResidueField Q.ResidueField] [IsScalarTower A p.ResidueField Q.ResidueField] :
    Q.height + (Algebra.trdeg p.ResidueField Q.ResidueField).toENat ≤
      p.height + (Algebra.trdeg A B).toENat := by
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := A) (A := B)
  refine height_add_trdeg_residueField_le_of_adjoin_range_eq_top s.card
    (fun i ↦ (s.equivFin.symm i : B)) ?_ p Q fun a ↦ ?_
  · convert hs
    ext y
    refine ⟨?_, fun hy ↦ ⟨s.equivFin ⟨y, hy⟩, by simp⟩⟩
    rintro ⟨i, rfl⟩
    exact (s.equivFin.symm i).property
  · rw [← IsScalarTower.algebraMap_apply, ← IsScalarTower.algebraMap_apply]

end Ideal
