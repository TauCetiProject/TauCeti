/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.HeckeRing.CosetSystem.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.FunctionAlgebra

/-!
# Double coset indicators and powers in the Hecke function algebra

Let `G` be a group, `K : Subgroup G`, `A` a commutative semiring, and `g : G` an element whose
double coset `K g K` is a finite union of left cosets of `K`, i.e. `[K : K ∩ g K g⁻¹]` is finite
(`(ConjAct.toConjAct g • K).IsFiniteRelIndex K`). This file bundles the indicator function of
`K g K` as an element `Subgroup.HeckeFunctionAlgebra.indicatorDoubleCoset` of
`K.HeckeFunctionAlgebra A` (without assuming `[FiniteStabilizerOrbits G (G ⧸ K)]`), bounds the
support of products and positive powers in `K.HeckeFunctionAlgebra A`, and computes the exact
values and support of powers of `indicatorDoubleCoset` in terms of any coset system `b : κ → G` of
`K g K / K`.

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

* `Subgroup.isHeckeFunction_indicator_doubleCoset_of_isFiniteRelIndex`: the indicator of `K g K` is
  a Hecke function whenever `K ∩ g K g⁻¹` has finite index in `K`.
* `Subgroup.IsCosetSystem.iUnion_prod_smul_eq_doubleCoset_pow`: for a coset system `b` of
  `K g K / K` and `m ≠ 0`, the union of `(b (c 0) * ⋯ * b (c (m - 1))) K` equals `(K g K) ^ m`.
* `Subgroup.HeckeFunctionAlgebra.support_mul_subset`,
  `Subgroup.HeckeFunctionAlgebra.support_pow_subset`: support of a product and of a positive power
  in `K.HeckeFunctionAlgebra A`.
* `Subgroup.HeckeFunctionAlgebra.pow_indicatorDoubleCoset_apply_of_isCosetSystem`: exact formula
  for `(1_{K g K}) ^ m` at `x : G` via a coset system of `K g K / K`.
* `Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_of_isCosetSystem`,
  `Subgroup.HeckeFunctionAlgebra.support_pow_indicatorDoubleCoset_eq_doubleCoset_pow`: exact support
  of `(1_{K g K}) ^ m` over a characteristic-zero commutative semiring.
-/

public section

noncomputable section

open DoubleCoset
open scoped Pointwise

namespace Subgroup

variable {G A : Type*} [Group G] [CommSemiring A] {K : Subgroup G}

/-- The indicator function of a double coset `K g K` is a Hecke function whenever `K ∩ g K g⁻¹`
has finite index in `K` (equivalently, `K g K` is a finite union of left cosets of `K`). -/
theorem isHeckeFunction_indicator_doubleCoset_of_isFiniteRelIndex (K : Subgroup G) (A : Type*)
    [CommSemiring A] (g : G) [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    K.IsHeckeFunction ((doubleCoset g (K : Set G) K).indicator (1 : G → A)) := by
  have hcoset := isCosetSystem_out_mul K K g
  have : ((ConjAct.toConjAct g • K).subgroupOf K).FiniteIndex :=
    ⟨Subgroup.IsFiniteRelIndex.relIndex_ne_zero⟩
  refine isHeckeFunction_iff.mpr
    ⟨hcoset.finite_support_indicator (1 : G → A), fun x k hk ↦
      ⟨indicator_doubleCoset_mul_left g x hk, indicator_doubleCoset_mul_right g x hk⟩⟩

/-- For a coset system `b : κ → G` of `K g K / K` and `m ≠ 0`, the union of the left cosets
`(b (c 0) * ⋯ * b (c (m - 1))) K` is the `m`-fold pointwise product `(K g K) ^ m`. -/
theorem IsCosetSystem.iUnion_prod_smul_eq_doubleCoset_pow {g : G} {κ : Type*} {b : κ → G}
    (hb : IsCosetSystem K K g b) {m : ℕ} (hm : m ≠ 0) :
    (⋃ c : Fin m → κ, (List.ofFn (b ∘ c)).prod • (K : Set G)) =
      (doubleCoset g (K : Set G) K) ^ m := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n with
    | zero =>
      rw [pow_one, ← hb.iUnion_smul_eq]
      refine Set.ext fun x ↦ ?_
      simp only [Set.mem_iUnion, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
        mul_one, Function.comp_apply]
      exact ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, hc⟩, fun ⟨i, hi⟩ ↦ ⟨fun _ ↦ i, hi⟩⟩
    | succ n ih =>
      rw [pow_succ']
      ext x
      simp only [Set.mem_iUnion]
      constructor
      · rintro ⟨c, hc⟩
        rw [List.ofFn_succ, List.prod_cons, mul_smul] at hc
        obtain ⟨y, hy, rfl⟩ := Set.mem_smul_set.mp hc
        exact Set.mul_mem_mul (hb.mem_doubleCoset (c 0))
          (ih ▸ Set.mem_iUnion.mpr ⟨c ∘ Fin.succ, hy⟩)
      · intro hx
        obtain ⟨u, hu, y, hy, rfl⟩ := Set.mem_mul.mp hx
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (hb.doubleCoset_subset_iUnion hu)
        obtain ⟨k, hk, rfl⟩ := Set.mem_smul_set.mp hi
        have hky : k * y ∈ (doubleCoset g (K : Set G) K) ^ (n + 1) := by
          rw [pow_succ'] at hy ⊢
          obtain ⟨v, hv, z, hz, rfl⟩ := Set.mem_mul.mp hy
          exact ⟨k * v, (mul_mem_doubleCoset_iff hk).mpr hv, z, hz, mul_assoc _ _ _⟩
        obtain ⟨c', hc'⟩ := Set.mem_iUnion.mp (ih.symm ▸ hky)
        refine ⟨Fin.cons i c', ?_⟩
        rw [List.ofFn_succ, List.prod_cons, mul_smul]
        simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
        exact Set.mem_smul_set.mpr ⟨k * y, hc', (mul_assoc _ _ _).symm⟩

namespace HeckeFunctionAlgebra

/-- The indicator function of a double coset `K g K` in `K.HeckeFunctionAlgebra A`, assuming
`K ∩ g K g⁻¹` has finite index in `K`. -/
def indicatorDoubleCoset (K : Subgroup G) (A : Type*) [CommSemiring A] (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] : K.HeckeFunctionAlgebra A :=
  ⟨(doubleCoset g (K : Set G) K).indicator 1,
    K.isHeckeFunction_indicator_doubleCoset_of_isFiniteRelIndex A g⟩

@[simp]
theorem coe_indicatorDoubleCoset (K : Subgroup G) (A : Type*) [CommSemiring A] (g : G)
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] :
    ⇑(indicatorDoubleCoset K A g) = (doubleCoset g (K : Set G) K).indicator 1 :=
  (rfl)

/-- The support of a Hecke product `f * f'` is contained in the pointwise product of the supports
of `f` and `f'`. -/
theorem support_mul_subset (f f' : K.HeckeFunctionAlgebra A) :
    Function.support (⇑(f * f') : G → A) ⊆
      Function.support (f : G → A) * Function.support (f' : G → A) := by
  intro x hx
  rw [Function.mem_support, mul_apply] at hx
  by_contra hnot
  refine hx ?_
  have hzero : ∀ q : G ⧸ K, f q.out * f' (q.out⁻¹ * x) = 0 := fun q ↦ by
    by_contra hq
    exact hnot (Set.mem_mul.mpr ⟨q.out, left_ne_zero_of_mul hq, q.out⁻¹ * x,
      right_ne_zero_of_mul hq, mul_inv_cancel_left _ _⟩)
  simp [hzero]

/-- For `m ≠ 0`, the support of `f ^ m` in `K.HeckeFunctionAlgebra A` is contained in the `m`-fold
pointwise product of the support of `f`. -/
theorem support_pow_subset (f : K.HeckeFunctionAlgebra A) {m : ℕ} (hm : m ≠ 0) :
    Function.support (⇑(f ^ m) : G → A) ⊆ (Function.support (f : G → A)) ^ m := by
  cases m with
  | zero => exact (hm rfl).elim
  | succ n =>
    clear hm
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' f, pow_succ' (Function.support (f : G → A))]
      exact (support_mul_subset f (f ^ (n + 1))).trans (Set.mul_subset_mul_left ih)

/-- Left multiplication by `indicatorDoubleCoset K A g` sums `f ((b c)⁻¹ * x)` over any finite
coset system `b : κ → G` of `K g K / K`. -/
theorem indicatorDoubleCoset_mul_apply_of_isCosetSystem {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {κ : Type*} [Finite κ] {b : κ → G}
    (hb : IsCosetSystem K K g b) (f : K.HeckeFunctionAlgebra A) (x : G) :
    (indicatorDoubleCoset K A g * f) x = ∑ᶠ c : κ, f ((b c)⁻¹ * x) := by
  classical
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
  have hmem : ((b c : G ⧸ K).out) ∈ doubleCoset g (K : Set G) K :=
    hbk ▸ (mul_mem_doubleCoset_iff_right hk).mpr (hb.mem_doubleCoset c)
  rw [coe_indicatorDoubleCoset, Set.indicator_of_mem hmem, Pi.one_apply, one_mul, hbk,
    mul_inv_rev, mul_assoc, f.isHeckeFunction.mul_left _ (K.inv_mem hk)]

/-- **Exact value of powers of a double coset indicator**: for a finite coset system `b : κ → G`
of `K g K / K`, `(1_{K g K}) ^ m` at `x : G` is the natural-number cast of the number of tuples
`c : Fin m → κ` with `x ∈ (b (c 0) * ⋯ * b (c (m - 1))) K`. -/
theorem pow_indicatorDoubleCoset_apply_of_isCosetSystem {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {κ : Type*} [Finite κ] {b : κ → G}
    (hb : IsCosetSystem K K g b) (m : ℕ) (x : G) :
    (indicatorDoubleCoset K A g ^ m) x =
      (Nat.card {c : Fin m → κ // x ∈ (List.ofFn (b ∘ c)).prod • (K : Set G)} : A) := by
  classical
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
          rw [List.ofFn_succ, List.prod_cons, mul_smul]
          simp only [Function.comp_apply, Fin.cons_zero, Fin.cons_succ]
          exact Set.mem_smul_set_iff_inv_smul_mem.mpr hc⟩
        invFun := fun ⟨c, hc⟩ ↦ ⟨c 0, ⟨c ∘ Fin.succ, by
          rw [List.ofFn_succ, List.prod_cons, Function.comp_apply, mul_smul] at hc
          exact Set.mem_smul_set_iff_inv_smul_mem.mp hc⟩⟩
        left_inv := fun ⟨i, ⟨c, _⟩⟩ ↦
          Sigma.ext rfl (heq_of_eq (Subtype.ext (by ext j; simp)))
        right_inv := fun ⟨c, _⟩ ↦ Subtype.ext (Fin.cons_self_tail c) }
    rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_sigma]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.card_eq_fintype_card

/-- **Support of powers via coset representatives**: over a characteristic-zero commutative semiring
`A`, for any finite coset system `b : κ → G` of `K g K / K`, the support of `(1_{K g K}) ^ m` is
the union of the left cosets `(b (c 0) * ⋯ * b (c (m - 1))) K`. -/
theorem support_pow_indicatorDoubleCoset_of_isCosetSystem [CharZero A] {g : G}
    [(ConjAct.toConjAct g • K).IsFiniteRelIndex K] {κ : Type*} [Finite κ] {b : κ → G}
    (hb : IsCosetSystem K K g b) (m : ℕ) :
    Function.support (⇑(indicatorDoubleCoset K A g ^ m) : G → A) =
      ⋃ c : Fin m → κ, (List.ofFn (b ∘ c)).prod • (K : Set G) := by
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
  have : ((ConjAct.toConjAct g • K).subgroupOf K).FiniteIndex :=
    ⟨Subgroup.IsFiniteRelIndex.relIndex_ne_zero⟩
  rw [support_pow_indicatorDoubleCoset_of_isCosetSystem hb m,
    hb.iUnion_prod_smul_eq_doubleCoset_pow hm]

end HeckeFunctionAlgebra

end Subgroup
