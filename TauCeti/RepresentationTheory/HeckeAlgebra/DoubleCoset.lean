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

## Main definitions

* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset`: the indicator function of a double coset
  `K g K` as an element of `K.HeckeFunctionAlgebra A`, when `K ∩ g K g⁻¹` has finite index in `K`.

## Main results

* `Subgroup.isHeckeFunction_indicator_doubleCoset`: the indicator of `K g K` is a Hecke function
  whenever `K ∩ g K g⁻¹` has finite index in `K`.
* `Subgroup.IsHeckeFunction.isFiniteRelIndex_of_ne_zero` shows that if a Hecke function is
  nonzero at `g`, then `K ∩ g K g⁻¹` has finite index in `K`.
* `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset_one`: the indicator of `K 1 K` is the unit.
* `Subgroup.HeckeFunctionAlgebra.support_indicatorDoubleCoset_subset`,
  `Subgroup.HeckeFunctionAlgebra.support_indicatorDoubleCoset`: the support of `1_{K g K}` is
  contained in `K g K`, and equals `K g K` when `A` is nontrivial.
* `Subgroup.HeckeFunctionAlgebra.pow_indicatorDoubleCoset_apply_of_isCosetSystem`: exact formula
  for `(1_{K g K}) ^ m` at `x : G` via a coset system of `K g K / K`.
* `Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_of_isCosetSystem`,
  `Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_eq_doubleCoset_pow`: exact support
  of `(1_{K g K}) ^ m` over a characteristic-zero commutative semiring.

## References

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
