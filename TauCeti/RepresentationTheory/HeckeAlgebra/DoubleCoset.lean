/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra
import TauCeti.Data.List.ProdOfFn
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.GroupTheory.DoubleCoset.Inv

/-!
# Double coset indicators and powers in the Hecke function algebra

Let `G` be a group, `K : Subgroup G`, `A` a commutative semiring, and `g : G` an element whose
double coset `K g K` is a finite union of left cosets of `K`, i.e. `[K : K ∩ g K g⁻¹]` is finite
(`(ConjAct.toConjAct g • K).IsFiniteRelIndex K`). This file bundles the indicator function of
`K g K` as an element `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset` of
`K.HeckeFunctionAlgebra A` (without assuming `[FiniteStabilizerOrbits G (G ⧸ K)]`), and computes
the exact values and support of powers of `indicatorDoubleCoset` in terms of any coset system
`b : κ → G` of `K g K / K`.

In `K.HeckeFunctionAlgebra A`, the `m`-th power of `1_{K g K}` evaluates at `x : G` to the
natural-number cast of the number of tuples `c : Fin m → κ` with
`x ∈ (b (c 0) * ⋯ * b (c (m - 1))) K`
(`Subgroup.HeckeFunctionAlgebra.pow_indicatorDoubleCoset_apply_of_isCosetSystem`). Over a
characteristic-zero semiring `A`, its support is therefore the union of the left cosets
`(b (c 0) * ⋯ * b (c (m - 1))) K`
(`Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_of_isCosetSystem`), which for
`m ≠ 0` equals the `m`-fold pointwise product `(K g K) ^ m`
(`Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_eq_doubleCoset_pow`).

The quadratic relation below computes the two coefficients for the double coset of a simple
reflection once the finite index and square inclusion are known.

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset`: the indicator function of a double coset
  `K g K` as an element of `K.HeckeFunctionAlgebra A`, when `K ∩ g K g⁻¹` has finite index in `K`.

## Main results

* `Subgroup.isHeckeFunction_indicator_doubleCoset`: the indicator of `K g K` is a Hecke function
  whenever `K ∩ g K g⁻¹` has finite index in `K`.
* `Subgroup.IsHeckeFunction.isFiniteRelIndex_of_ne_zero` shows that if a Hecke function is
  nonzero at `g`, then `K ∩ g K g⁻¹` has finite index in `K`.
* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset_one`: the indicator of `K 1 K` is the unit.
* `Subgroup.HeckeFunctionAlgebra.finsum_indicatorDoubleCoset_out`: the sum of `1_{K g K}` over
  `G ⧸ K` is the number of left cosets of `K` in `K g K`.
* `Subgroup.HeckeFunctionAlgebra.support_indicatorDoubleCoset_subset`,
  `Subgroup.HeckeFunctionAlgebra.support_indicatorDoubleCoset`: the support of `1_{K g K}` is
  contained in `K g K`, and equals `K g K` when `A` is nontrivial.
* `Subgroup.HeckeFunctionAlgebra.sq_indicatorDoubleCoset`: for a double coset
  `D = K g K` with `D² ⊆ K ∪ D`, the indicator satisfies
  `T² = (q - 1) • T + q • 1`, where `q` is the finite number of left cosets in `D`.
* `Subgroup.HeckeFunctionAlgebra.isUnit_indicatorDoubleCoset_of_sq_subset` and
  `Representation.isUnit_invariantsDoubleCosetOperator_of_sq_subset`: if moreover `q` is a unit,
  then the indicator of `D` is invertible in the Hecke algebra, and the double coset operator of `D`
  is invertible on the `K`-invariants of every representation.
* `Subgroup.HeckeFunctionAlgebra.pow_indicatorDoubleCoset_apply_of_isCosetSystem`: exact formula
  for `(1_{K g K}) ^ m` at `x : G` via a coset system of `K g K / K`.
* `Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_of_isCosetSystem`,
  `Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_eq_doubleCoset_pow`: exact support
  of `(1_{K g K}) ^ m` over a characteristic-zero commutative semiring.
* `Representation.isUnit_invariantsDoubleCosetOperator_of_isUnit_indicatorDoubleCoset`: if
  `1_{K g K}` is invertible in the Hecke algebra, then `[K g K]` is invertible on the
  `K`-invariants of every representation.

## References

For the simple reflection case of the quadratic relation, see N. Iwahori and H. Matsumoto,
*On some Bruhat decomposition and the structure of the Hecke rings of p-adic Chevalley groups*,
Publ. Math. IHÉS 25 (1965), §3.

The statements on the support of powers of double coset indicators follow grh-lean
(<https://github.com/lsernau/grh-lean>, Apache 2.0, Copyright 2026 Anthropic PBC),
`Lib/Adelic/TraceFormula/LineStabiliser.lean` (`New.lineHecke_pow_mem_spanOn`).
-/

public section

noncomputable section

open DoubleCoset
open scoped Pointwise

namespace Subgroup

variable {G A : Type*} [Group G] [CommSemiring A] {K : Subgroup G}

/-- The indicator function of a double coset `K g K` is a Hecke function whenever `K ∩ g K g⁻¹`
has finite index in `K` (equivalently, `K g K` is a finite union of left cosets of `K`). -/
theorem isHeckeFunction_indicator_doubleCoset (K : Subgroup G) {A : Type*} [CommSemiring A]
    (g : G) [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    K.IsHeckeFunction ((doubleCoset g (K : Set G) K).indicator (1 : G → A)) := by
  have hcoset := isCosetSystem_out_mul K K g
  refine isHeckeFunction_iff.mpr
    ⟨hcoset.finite_support_indicator (1 : G → A), fun x k hk ↦
      ⟨indicator_doubleCoset_mul_left g x hk, indicator_doubleCoset_mul_right g x hk⟩⟩

/-- At a nonzero value of a Hecke function, the double coset contains finitely many left cosets. -/
theorem IsHeckeFunction.isFiniteRelIndex_of_ne_zero {f : G → A}
    (hf : K.IsHeckeFunction f) {g : G} (hg : f g ≠ 0) :
    (ConjAct.toConjAct g • K).IsFiniteRelIndex K := by
  have hfin : (QuotientGroup.mk '' doubleCoset g K K : Set (G ⧸ K)).Finite := by
    refine hf.finite_support.subset ?_
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨a, ha, b, hb, rfl⟩ := mem_doubleCoset.mp hx
    rw [Set.mem_ofPred_eq, QuotientGroup.apply_out_mk (f := f) (fun y _ hk ↦ hf.mul_right y hk),
      hf.mul_right _ hb, hf.mul_left _ ha]
    exact hg
  have hs := isCosetSystem_out_mul K K g
  have := hs.finite_iff.mpr hfin
  exact hs.isFiniteRelIndex

/-- The double coset `K · 1 · K = K` satisfies the finiteness condition for every subgroup `K`. -/
instance isFiniteRelIndex_toConjAct_one_smul (K : Subgroup G) :
    (ConjAct.toConjAct (1 : G) • K).IsFiniteRelIndex K := by
  rw [map_one, one_smul]
  infer_instance

namespace HeckeFunctionAlgebra

/-- The indicator function of a double coset `K g K` in `K.HeckeFunctionAlgebra A`, assuming
`K ∩ g K g⁻¹` has finite index in `K`. -/
def indicatorDoubleCoset (K : Subgroup G) (A : Type*) [CommSemiring A] (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] : K.HeckeFunctionAlgebra A :=
  ⟨(doubleCoset g (K : Set G) K).indicator 1, K.isHeckeFunction_indicator_doubleCoset g⟩

@[simp]
theorem coe_indicatorDoubleCoset (K : Subgroup G) (A : Type*) [CommSemiring A] (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    ⇑(indicatorDoubleCoset K A g) = (doubleCoset g (K : Set G) K).indicator 1 :=
  (rfl)

/-- The indicator of the double coset `K · 1 · K = K` is the unit of the Hecke algebra. -/
@[simp]
theorem indicatorDoubleCoset_one (K : Subgroup G) (A : Type*) [CommSemiring A] :
    indicatorDoubleCoset K A 1 = 1 :=
  DFunLike.coe_injective <| by
    rw [coe_indicatorDoubleCoset, TauCeti.doubleCoset_one_self, coe_one]

/-- The indicator function of `K g K` depends only on the double coset. -/
theorem indicatorDoubleCoset_eq_of_mem {g g' : G} [(ConjAct.toConjAct g • K).IsFiniteRelIndex K]
    [(ConjAct.toConjAct g' • K).IsFiniteRelIndex K] (h : g' ∈ doubleCoset g K K) :
    indicatorDoubleCoset K A g' = indicatorDoubleCoset K A g :=
  DFunLike.coe_injective <| by
    rw [coe_indicatorDoubleCoset, coe_indicatorDoubleCoset, doubleCoset_eq_of_mem h]

/-- The support of `indicatorDoubleCoset K A g` is contained in the double coset `K g K`. -/
theorem support_indicatorDoubleCoset_subset (K : Subgroup G) (A : Type*) [CommSemiring A] (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    Function.support (⇑(indicatorDoubleCoset K A g) : G → A) ⊆ doubleCoset g (K : Set G) K :=
  fun _ hx ↦ Set.mem_of_indicator_ne_zero (by rwa [coe_indicatorDoubleCoset] at hx)

/-- Over a nontrivial semiring `A`, the support of `indicatorDoubleCoset K A g` is `K g K`. -/
theorem support_indicatorDoubleCoset (K : Subgroup G) (A : Type*) [CommSemiring A] [Nontrivial A]
    (g : G) [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    Function.support (⇑(indicatorDoubleCoset K A g) : G → A) = doubleCoset g (K : Set G) K := by
  ext x
  simp [coe_indicatorDoubleCoset]

/-- Left multiplication by `indicatorDoubleCoset K A g` sums `f ((b c)⁻¹ * x)` over any coset
system `b : κ → G` of `K g K / K`. -/
theorem indicatorDoubleCoset_mul_apply_of_isCosetSystem {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {κ : Type*} {b : κ → G}
    (hb : IsCosetSystem K K g b) (f : K.HeckeFunctionAlgebra A) (x : G) :
    (indicatorDoubleCoset K A g * f) x = ∑ᶠ c : κ, f ((b c)⁻¹ * x) := by
  classical
  have : Finite κ := hb.finite_of_isFiniteRelIndex
  have : Fintype κ := Fintype.ofFinite κ
  have hsub : (Function.support fun q : G ⧸ K ↦
      (indicatorDoubleCoset K A g) q.out * f (q.out⁻¹ * x)) ⊆
      (Finset.univ.image (fun c : κ ↦ (b c : G ⧸ K)) : Set (G ⧸ K)) := by
    intro q hq
    have hmem : q.out ∈ doubleCoset g (K : Set G) K :=
      Set.mem_of_indicator_ne_zero (left_ne_zero_of_mul hq)
    obtain ⟨c, hc⟩ := Set.mem_iUnion.mp (hb.doubleCoset_subset_iUnion hmem)
    rw [Finset.coe_image, Finset.coe_univ, Set.image_univ]
    exact ⟨c, (QuotientGroup.eq.mpr ((mem_leftCoset_iff _).mp hc)).trans (QuotientGroup.out_eq' q)⟩
  rw [mul_apply, finsum_eq_sum_of_support_subset _ hsub,
    Finset.sum_image (fun c₁ _ c₂ _ h ↦ hb.injective h), finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  obtain ⟨⟨k, hk⟩, hbk⟩ := QuotientGroup.mk_out_eq_mul K (b c)
  have hmem : b c * k ∈ doubleCoset g (K : Set G) K :=
    (mul_mem_doubleCoset_iff_right hk).mpr (hb.mem_doubleCoset c)
  simp [coe_indicatorDoubleCoset, hbk, hmem, mul_assoc, f.isHeckeFunction.mul_left _ (K.inv_mem hk)]

/-- For a finite coset system of `D = K g K`, assume `D` is disjoint from `K` and
`D² ⊆ K ∪ D`. At any `x ∈ D`, the sum of the indicator on the inverse translates of `x`
counts all left cosets except `x K`. -/
private theorem sum_indicatorDoubleCoset_inv_mul_of_mem {A : Type*} [AddCommMonoid A] [One A]
    {g : G} {ι : Type*} [Fintype ι] {b : ι → G} (hb : IsCosetSystem K K g b)
    (hdisj : Disjoint (doubleCoset g K K) (K : Set G))
    (hmul : doubleCoset g K K * doubleCoset g K K ⊆ (K : Set G) ∪ doubleCoset g K K)
    {x : G} (hx : x ∈ doubleCoset g K K) :
    ∑ i, (doubleCoset g K K).indicator (1 : G → A) ((b i)⁻¹ * x) =
      (Fintype.card ι - 1) • (1 : A) := by
  classical
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb.doubleCoset_subset_iUnion hx)
  have hiK := (mem_leftCoset_iff _).mp hi
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    Set.indicator_of_notMem (Set.disjoint_right.mp hdisj hiK), zero_add]
  rw [← Finset.card_univ, ← Finset.card_erase_of_mem (Finset.mem_univ i)]
  refine Finset.sum_eq_card_nsmul fun j hj ↦ ?_
  have hnot : (b j)⁻¹ * x ∉ K := fun hjK ↦ Finset.ne_of_mem_erase hj
    (hb.injective ((QuotientGroup.eq.mpr hjK).trans (QuotientGroup.eq.mpr hiK).symm))
  have hjinv := inv_mem_doubleCoset_of_mul_subset (hb.finite_iff.mp inferInstance) hmul
    (hb.mem_doubleCoset j)
  rw [Set.indicator_of_mem ((hmul (Set.mul_mem_mul hjinv hx)).resolve_left hnot),
    Pi.one_apply]

/-- **Quadratic relation for a double coset indicator.** Suppose `D = K g K` is a finite
union of left cosets of `K` and satisfies
`D² ⊆ K ∪ D`. For `q = [K : K ∩ g K g⁻¹]`, its indicator `T` over a commutative semiring
satisfies `T² = (q - 1) • T + q • 1`. -/
theorem sq_indicatorDoubleCoset (K : Subgroup G) (A : Type*) [CommSemiring A] (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K]
    (hsq : doubleCoset g K K ^ 2 ⊆ (K : Set G) ∪ doubleCoset g K K) :
    indicatorDoubleCoset K A g ^ 2 =
      ((ConjAct.toConjAct g • K).relIndex K - 1) • indicatorDoubleCoset K A g +
      (ConjAct.toConjAct g • K).relIndex K • (1 : K.HeckeFunctionAlgebra A) := by
  classical
  by_cases hdisj : ¬Disjoint (doubleCoset g K K) (K : Set G)
  · obtain ⟨x, hx, hk⟩ := Set.not_disjoint_iff.mp hdisj
    have hD : doubleCoset g K K = (K : Set G) := by
      rw [← doubleCoset_eq_of_mem hx, doubleCoset, subgroup_mul_singleton hk, coe_mul_coe]
    have hg : g ∈ K := hD.le (mem_doubleCoset_self K K g)
    have hq : (ConjAct.toConjAct g • K).relIndex K = 1 := by
      rw [conjAct_pointwise_smul_eq_self (K.le_normalizer hg), relIndex_self]
    have hT : indicatorDoubleCoset K A g = 1 := by
      ext y
      rw [coe_indicatorDoubleCoset, coe_one, hD]
    simp only [hq, hT, Nat.sub_self, zero_smul, zero_add, one_smul, one_pow]
  have hdisj := not_not.mp hdisj
  let b := fun i : DecompQuotient K K g ↦ (i.out : G) * g
  have hb : IsCosetSystem K K g b := isCosetSystem_out_mul K K g
  have : Finite (DecompQuotient K K g) := hb.finite_of_isFiniteRelIndex
  let : Fintype (DecompQuotient K K g) := Fintype.ofFinite _
  rw [sq] at hsq ⊢
  -- Evaluate the same coset sum on the double coset, on the subgroup and off their union.
  ext x
  rw [indicatorDoubleCoset_mul_apply_of_isCosetSystem hb, finsum_eq_sum_of_fintype,
    ← hb.natCard_eq_relIndex, Nat.card_eq_fintype_card]
  simp only [FunLike.coe_add, FunLike.coe_smul, Pi.add_apply, Pi.smul_apply,
    coe_indicatorDoubleCoset, coe_one]
  by_cases hx : x ∈ doubleCoset g K K
  · rw [Set.indicator_of_mem hx, Set.indicator_of_notMem (Set.disjoint_left.mp hdisj hx),
      smul_zero, add_zero, Pi.one_apply]
    exact sum_indicatorDoubleCoset_inv_mul_of_mem hb hdisj hsq hx
  rw [Set.indicator_of_notMem hx, smul_zero, zero_add, ← Finset.card_univ]
  refine Finset.sum_eq_card_nsmul fun i _ ↦ ?_
  by_cases hk : x ∈ K
  · have hbinv := inv_mem_doubleCoset_of_mul_subset (hb.finite_iff.mp inferInstance) hsq
      (hb.mem_doubleCoset i)
    rw [Set.indicator_of_mem (mul_mem_doubleCoset_of_mem_right hbinv hk),
      Set.indicator_of_mem hk, Pi.one_apply, Pi.one_apply]
  have h : (b i)⁻¹ * x ∉ doubleCoset g K K := by
    intro hi
    have hu := hsq (Set.mul_mem_mul (hb.mem_doubleCoset i) hi)
    rw [mul_inv_cancel_left] at hu
    exact hx (hu.resolve_left hk)
  rw [Set.indicator_of_notMem h, Set.indicator_of_notMem hk]

/-- **Exact value of powers of a double coset indicator**: for a coset system `b : κ → G` of
`K g K / K`, `(1_{K g K}) ^ m` at `x : G` is the natural-number cast of the number of tuples
`c : Fin m → κ` with `x ∈ (b (c 0) * ⋯ * b (c (m - 1))) K`. -/
theorem pow_indicatorDoubleCoset_apply_of_isCosetSystem {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {κ : Type*} {b : κ → G}
    (hb : IsCosetSystem K K g b) (m : ℕ) (x : G) :
    (indicatorDoubleCoset K A g ^ m) x =
      (Nat.card {c : Fin m → κ // x ∈ (List.ofFn (b ∘ c)).prod • (K : Set G)} : A) := by
  classical
  have : Finite κ := hb.finite_of_isFiniteRelIndex
  have : Fintype κ := Fintype.ofFinite κ
  induction m generalizing x with
  | zero =>
    have hcard : Nat.card {c : Fin 0 → κ // x ∈ (List.ofFn (b ∘ c)).prod • (K : Set G)} =
        if x ∈ K then 1 else 0 := by
      simp only [List.ofFn_zero, List.prod_nil, one_smul, SetLike.mem_coe, Nat.card_eq_fintype_card,
        Fintype.card_subtype]
      split_ifs with hx <;> simp [hx]
    rw [pow_zero, coe_one, hcard, Set.indicator_apply, Pi.one_apply, SetLike.mem_coe]
    split_ifs <;> simp
  | succ m ih =>
    rw [pow_succ', indicatorDoubleCoset_mul_apply_of_isCosetSystem hb, finsum_eq_sum_of_fintype]
    simp_rw [ih, ← Nat.cast_sum]
    congr 1
    let e : (Σ i : κ, {c : Fin m → κ // (b i)⁻¹ * x ∈ (List.ofFn (b ∘ c)).prod • (K : Set G)}) ≃
        {c : Fin (m + 1) → κ // x ∈ (List.ofFn (b ∘ c)).prod • (K : Set G)} :=
      { toFun := fun ⟨i, ⟨c, hc⟩⟩ ↦ ⟨Fin.cons i c, by
          rw [Fin.comp_cons, List.prod_ofFn_cons, mul_smul]
          exact Set.mem_smul_set_iff_inv_smul_mem.mpr hc⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c 0, ⟨c ∘ Fin.succ, by
          rw [List.prod_ofFn_succ, Function.comp_apply, mul_smul] at hc
          exact Set.mem_smul_set_iff_inv_smul_mem.mp hc⟩⟩
        left_inv := fun ⟨i, ⟨c, _⟩⟩ ↦
          Sigma.ext rfl (heq_of_eq (Subtype.ext (by ext j; simp)))
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (Fin.cons_self_tail c) }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.card_eq_fintype_card

/-- **Support of powers via coset representatives**: over a characteristic-zero commutative semiring
`A`, for any coset system `b : κ → G` of `K g K / K`, the support of `(1_{K g K}) ^ m` is the union
of the left cosets `(b (c 0) * ⋯ * b (c (m - 1))) K`. -/
theorem support_pow_indicatorDoubleCoset_of_isCosetSystem [CharZero A] {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {κ : Type*} {b : κ → G}
    (hb : IsCosetSystem K K g b) (m : ℕ) :
    Function.support (⇑(indicatorDoubleCoset K A g ^ m) : G → A) =
      ⋃ c : Fin m → κ, (List.ofFn (b ∘ c)).prod • (K : Set G) := by
  have : Finite κ := hb.finite_of_isFiniteRelIndex
  ext x
  rw [Function.mem_support, pow_indicatorDoubleCoset_apply_of_isCosetSystem hb,
    Nat.cast_ne_zero, Nat.card_ne_zero, Set.mem_iUnion]
  exact ⟨fun ⟨⟨c, hc⟩, _⟩ ↦ ⟨c, hc⟩, fun ⟨c, hc⟩ ↦ ⟨⟨⟨c, hc⟩⟩, inferInstance⟩⟩

/-- **Support of positive powers as a set power**: over a characteristic-zero commutative semiring
`A`, for `m ≠ 0`, the support of `(1_{K g K}) ^ m` is the `m`-fold pointwise product
`(K g K) ^ m`. -/
theorem support_pow_indicatorDoubleCoset_eq_doubleCoset_pow [CharZero A] {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {m : ℕ} (hm : m ≠ 0) :
    Function.support (⇑(indicatorDoubleCoset K A g ^ m) : G → A) =
      (doubleCoset g (K : Set G) K) ^ m := by
  have hb := isCosetSystem_out_mul K K g
  rw [support_pow_indicatorDoubleCoset_of_isCosetSystem hb m,
    hb.iUnion_prod_smul_eq_doubleCoset_pow hm]

end HeckeFunctionAlgebra

end Subgroup

open Subgroup.HeckeFunctionAlgebra in
/-- The Hecke operator of the indicator of a single double coset is the double coset
operator, on every vector of the representation. Simplify before the coercion of the
indicator expands into a set indicator. -/
@[simp↓]
theorem Representation.heckeOp_indicatorDoubleCoset {G A V : Type*} [Group G] [CommSemiring A]
    [AddCommMonoid V] [Module A V] (π : Representation A G V) (K : Subgroup G) (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] (v : V) :
    π.heckeOp K (indicatorDoubleCoset K A g) v = π.doubleCosetOperator K g v := by
  rw [← π.heckeOperator_apply_eq_heckeOp
    (indicatorDoubleCoset K A g).isHeckeFunction.finite_support, coe_indicatorDoubleCoset,
    Representation.doubleCosetOperator_def]

open Subgroup.HeckeFunctionAlgebra in
/-- The sum of the indicator function of `K g K` over `G ⧸ K` is the number `[K : K ∩ g K g⁻¹]` of
left cosets of `K` in `K g K`. Simplify before the coercion of the indicator expands into a set
indicator. -/
@[simp↓]
theorem Subgroup.HeckeFunctionAlgebra.finsum_indicatorDoubleCoset_out {G A : Type*} [Group G]
    [CommSemiring A] {K : Subgroup G} (g : G) [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    ∑ᶠ q : G ⧸ K, indicatorDoubleCoset K A g q.out = (ConjAct.toConjAct g • K).relIndex K := by
  -- both sides are the value of the double coset operator on the trivial representation
  have h := (Representation.trivial A G A).map_doubleCosetOperator_apply
    (.id A) (g := g) (v := 1) (K := K) (by simp)
    (Representation.mem_weightSpace_comp_subgroup_subtype_one_iff.2 (by simp))
  rw [← Representation.heckeOp_indicatorDoubleCoset, Representation.heckeOp_def] at h
  simpa using h

open Subgroup.HeckeFunctionAlgebra in
/-- If the indicator of `K g K` is invertible in the Hecke algebra of `(G, K)`, then the double
coset operator `[K g K]` is invertible on the `K`-invariants of every representation. -/
theorem Representation.isUnit_invariantsDoubleCosetOperator_of_isUnit_indicatorDoubleCoset
    {G A V : Type*} [Group G] [CommRing A] [AddCommGroup V] [Module A V]
    (π : Representation A G V) {K : Subgroup G} {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] (hg : IsUnit (indicatorDoubleCoset K A g)) :
    IsUnit (π.invariantsDoubleCosetOperator K g) := by
  convert (hg.map (π.heckeAction K)).map
    (LinearEquiv.ofEq _ _ (weightSpace_one (π.comp K.subtype))).conjRingEquiv
  ext v
  simp [heckeOp_indicatorDoubleCoset]

/-- **The indicator of a quadratic double coset is invertible.** Let `D = K g K` satisfy
`D² ⊆ K ∪ D`, for instance because `K ∪ D` is a group. If the number of left cosets of `K` in `D` is
a unit of `A`, then the indicator of `D` is invertible in the Hecke algebra of `(G, K)` over `A`. -/
theorem Subgroup.HeckeFunctionAlgebra.isUnit_indicatorDoubleCoset_of_sq_subset {A G : Type*}
    [CommRing A] [Group G] {K : Subgroup G} {g : G} [(ConjAct.toConjAct g • K).IsFiniteRelIndex K]
    (hsq : doubleCoset g K K ^ 2 ⊆ (K : Set G) ∪ doubleCoset g K K)
    (hq : IsUnit ((ConjAct.toConjAct g • K).relIndex K : A)) :
    IsUnit (indicatorDoubleCoset K A g) := by
  set T := indicatorDoubleCoset K A g
  set q := (ConjAct.toConjAct g • K).relIndex K
  -- The quadratic relation gives `T (T - (q - 1)) = q`.
  have h : T * (T + algebraMap A _ (-(q - 1 : ℕ))) = algebraMap A _ q := by
    rw [mul_add, ← sq, sq_indicatorDoubleCoset K A g hsq, ← Algebra.commutes, ← Algebra.smul_def,
      ← Nat.cast_smul_eq_nsmul A (q - 1), add_right_comm, ← add_smul, add_neg_cancel, zero_smul,
      zero_add, map_natCast, nsmul_one]
  have hc : Commute T (T + algebraMap A _ (-(q - 1 : ℕ))) :=
    (Commute.refl T).add_right (Algebra.commutes _ T).symm
  exact (hc.isUnit_mul_iff.1 (h ▸ hq.map (algebraMap A _))).1

open Subgroup.HeckeFunctionAlgebra in
/-- **The operator of a quadratic double coset is invertible.** Let `D = K g K` satisfy
`D² ⊆ K ∪ D`, for instance because `K ∪ D` is a group. If the number of left cosets of `K` in `D` is
a unit of `A`, then the double coset operator `[K g K]` is invertible on the `K`-invariants of every
representation over `A`. -/
theorem Representation.isUnit_invariantsDoubleCosetOperator_of_sq_subset {A G W : Type*}
    [CommRing A] [Group G] [AddCommGroup W] [Module A W] (ρ : Representation A G W) {K : Subgroup G}
    {g : G} (hsq : doubleCoset g K K ^ 2 ⊆ (K : Set G) ∪ doubleCoset g K K)
    (hq : IsUnit ((ConjAct.toConjAct g • K).relIndex K : A)) :
    IsUnit (ρ.invariantsDoubleCosetOperator K g) := by
  by_cases h₀ : (ConjAct.toConjAct g • K).relIndex K = 0
  · have := subsingleton_of_zero_eq_one (isUnit_zero_iff.1 (by simpa [h₀] using hq))
    have := Module.subsingleton A (Module.End A (invariants (ρ.comp K.subtype)))
    exact isUnit_of_subsingleton _
  have : (ConjAct.toConjAct g • K).IsFiniteRelIndex K := ⟨h₀⟩
  exact ρ.isUnit_invariantsDoubleCosetOperator_of_isUnit_indicatorDoubleCoset
    (isUnit_indicatorDoubleCoset_of_sq_subset hsq hq)
