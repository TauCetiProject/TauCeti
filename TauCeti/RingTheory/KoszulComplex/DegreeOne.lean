/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.KoszulComplex.Presentation
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.LinearAlgebra.TensorProduct.Pi
import TauCeti.LinearAlgebra.TensorProduct.TensorKer
import TauCeti.RingTheory.KoszulComplex.Regular
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Families whose only relations are the Koszul relations

Let `x = (x₁, …, xₙ)` be a finite family in a commutative ring `B`, with functional
`φ : Bⁿ → B`, `φ(y) = ∑ yᵢ xᵢ`. This file studies the condition

`TauCeti.koszulRelations φ = ker φ`,

that every relation `∑ yᵢ xᵢ = 0` is a combination of the Koszul relations `xᵢ eⱼ - xⱼ eᵢ`. It says
that the first Koszul homology `H₁(x; B)` vanishes; Stacks calls such a family `H₁`-regular. A
weakly regular sequence satisfies it (`TauCeti.koszulRelations_eq_ker_of_isWeaklyRegular`), in any
order. It is better behaved than weak regularity under base change:

* if `B` is an algebra over `A` and `B ⧸ (x)` is flat over `A`, the condition is stable under every
  base change `A → T` (`TauCeti.koszulRelations_eq_ker_of_isPushout`). Neither `B` nor `T` has to be
  flat over `A`. The reason is that `Bᵐ → Bⁿ → B` is exact with flat cokernel `B ⧸ (x)`, so it stays
  exact after tensoring with `T`;
* it is stable under flat ring extensions `B → C` (`TauCeti.koszulRelations_eq_ker_of_flat`);
* it passes from `(x₀, …, xₙ)` in `B` to `(x₁, …, xₙ)` in `B ⧸ (x₀)`
  (`TauCeti.koszulRelations_quotient_eq_ker`).

Conversely, over a Noetherian ring and for a family in the Jacobson radical, the condition gives
back weak regularity (`TauCeti.isWeaklyRegular_of_koszulRelations_eq_ker`). The proof removes the
last element `a`: a relation `v` of the shorter family is a relation `(v, 0)` of the whole family,
and expanding it in Koszul relations gives `v + a e` in the Koszul relations of the shorter family,
with `e` again a relation. So the relations of the shorter family are the Koszul relations plus `a`
times themselves, and Nakayama's lemma applies.

## Main results

* `TauCeti.koszulRelations_eq_ker_of_isPushout`: base change when the quotient is flat.
* `TauCeti.koszulRelations_eq_ker_of_flat`: flat extension of the ring.
* `TauCeti.koszulRelations_quotient_eq_ker`: division by the first element.
* `TauCeti.isWeaklyRegular_of_koszulRelations_eq_ker` and
  `TauCeti.isWeaklyRegular_iff_koszulRelations_eq_ker`: weak regularity over a Noetherian ring.

## References

* [The Stacks Project, Section 15.31, Tag 062D](https://stacks.math.columbia.edu/tag/062D), for
  `H₁`-regular sequences, and [Lemma 15.31.7, Tag 09CC](https://stacks.math.columbia.edu/tag/09CC)
  for the Noetherian case.
-/

public section

open TensorProduct

namespace TauCeti

/-! ### Base change -/

section BaseChange

variable {ι B : Type*} [Fintype ι] [CommRing B] {x : ι → B}

/-- The Koszul relations of `x` are all relations over `B'`, when the sequence
`koszulRelations → B^ι → B` stays exact after tensoring with `T`. -/
private theorem koszulRelations_eq_ker_of_exact_lTensor (A T : Type*) {B' : Type*} [CommRing A]
    [CommRing T] [CommRing B'] [Algebra A B] [Algebra A T] [Algebra A B'] [Algebra T B']
    [Algebra B B'] [IsScalarTower A T B'] [IsScalarTower A B B'] [H : Algebra.IsPushout A T B B']
    (hex : Function.Exact
      (((koszulRelations (Fintype.linearCombination B x)).subtype.restrictScalars A).lTensor T)
      (((Fintype.linearCombination B x).restrictScalars A).lTensor T)) :
    koszulRelations (Fintype.linearCombination B' (algebraMap B B' ∘ x)) =
      LinearMap.ker (Fintype.linearCombination B' (algebraMap B B' ∘ x)) := by
  classical
  refine le_antisymm (koszulRelations_le_ker _) fun y hy ↦ ?_
  -- `T ⊗ B^ι` is `B'^ι`, compatibly with the two functionals.
  let e : T ⊗[A] (ι → B) ≃ₗ[T] (ι → B') :=
    piRight A T T (fun _ ↦ B) ≪≫ₗ LinearEquiv.piCongrRight fun _ ↦ H.out.equiv
  have he (t : T) (v : ι → B) : e (t ⊗ₜ v) = t • (algebraMap B B' ∘ v) := by
    ext i
    simp [e, IsBaseChange.equiv_tmul]
  have hφ (z : T ⊗[A] (ι → B)) : Fintype.linearCombination B' (algebraMap B B' ∘ x) (e z) =
      H.out.equiv (((Fintype.linearCombination B x).restrictScalars A).lTensor T z) := by
    induction z with
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul t v =>
      simp [he, IsBaseChange.equiv_tmul, Fintype.linearCombination_apply, Finset.smul_sum]
  obtain ⟨z, rfl⟩ := e.surjective y
  rw [LinearMap.mem_ker, hφ, LinearEquiv.map_eq_zero_iff] at hy
  obtain ⟨w, rfl⟩ := (hex z).mp hy
  induction w with
  | add a b ha hb =>
    rw [map_add] at hy ⊢
    rw [map_add]
    refine add_mem (ha ?_) (hb ?_) <;> exact hex.apply_apply_eq_zero _
  | tmul t k =>
    rw [LinearMap.lTensor_tmul, he]
    refine Submodule.smul_of_tower_mem _ t ?_
    let g : (ι → B) →ₛₗ[algebraMap B B'] (ι → B') :=
      { toFun v i := algebraMap B B' (v i)
        map_add' _ _ := by ext; simp
        map_smul' _ _ := by ext; simp }
    exact map_mem_koszulRelations g
      (fun v ↦ by simp [g, Fintype.linearCombination_apply]) k.property

/-- The module of Koszul relations, included in `B^ι`, is exact with the functional when all
relations are Koszul relations. -/
private theorem exact_subtype_koszulRelations
    (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x)) :
    Function.Exact (koszulRelations (Fintype.linearCombination B x)).subtype
      (Fintype.linearCombination B x) := by
  rw [LinearMap.exact_iff, Submodule.range_subtype, hx]

/-- **Base change of a family whose only relations are the Koszul relations.** Let `B` be an
`A`-algebra and let `x` be a finite family in `B` whose only relations are the Koszul relations. If
`B ⧸ (x)` is flat over `A`, then the same is true for the image of `x` in the base change `B'` of
`B` along any `A → T`. Neither `B` nor `T` has to be flat over `A`. -/
theorem koszulRelations_eq_ker_of_isPushout (A T : Type*) {B' : Type*} [CommRing A]
    [CommRing T] [CommRing B'] [Algebra A B] [Algebra A T] [Algebra A B'] [Algebra T B']
    [Algebra B B'] [IsScalarTower A T B'] [IsScalarTower A B B'] [Algebra.IsPushout A T B B']
    [hflat : Module.Flat A (B ⧸ Ideal.span (Set.range x))]
    (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x)) :
    koszulRelations (Fintype.linearCombination B' (algebraMap B B' ∘ x)) =
      LinearMap.ker (Fintype.linearCombination B' (algebraMap B B' ∘ x)) := by
  have : Module.Flat A (B ⧸ LinearMap.range ((Fintype.linearCombination B x).restrictScalars A)) :=
    .of_linearEquiv <|
      (Submodule.quotEquivOfEq _ ((Ideal.span (Set.range x)).restrictScalars A) <| by
        rw [LinearMap.range_restrictScalars, Fintype.range_linearCombination]).trans
      (Submodule.Quotient.restrictScalarsEquiv A _)
  exact koszulRelations_eq_ker_of_exact_lTensor A T <|
    LinearMap.exact_lTensor_of_flat_quotient_range T <| exact_subtype_koszulRelations hx

/-- **Flat extension of a family whose only relations are the Koszul relations.** The image of such
a family in a flat algebra has the same property. -/
theorem koszulRelations_eq_ker_of_flat (C : Type*) [CommRing C] [Algebra B C] [Module.Flat B C]
    (hx : koszulRelations (Fintype.linearCombination B x) =
      LinearMap.ker (Fintype.linearCombination B x)) :
    koszulRelations (Fintype.linearCombination C (algebraMap B C ∘ x)) =
      LinearMap.ker (Fintype.linearCombination C (algebraMap B C ∘ x)) :=
  koszulRelations_eq_ker_of_exact_lTensor B C <|
    Module.Flat.lTensor_exact C <| exact_subtype_koszulRelations hx

end BaseChange

variable {R : Type*} [CommRing R] {n : ℕ} {x : Fin (n + 1) → R}

/-! ### Removing the first element -/

/-- **Division by the first element.** If the Koszul relations are the only relations of
`(x₀, …, xₙ)` in `R`, then they are the only relations of `(x₁, …, xₙ)` in `R ⧸ (x₀)`. The
element `x₀` does not have to be a nonzerodivisor. -/
theorem koszulRelations_quotient_eq_ker
    (hx : koszulRelations (Fintype.linearCombination R x) =
      LinearMap.ker (Fintype.linearCombination R x)) :
    koszulRelations (Fintype.linearCombination (R ⧸ Ideal.span {x 0})
        fun i : Fin n ↦ Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) =
      LinearMap.ker (Fintype.linearCombination (R ⧸ Ideal.span {x 0})
        fun i : Fin n ↦ Ideal.Quotient.mk (Ideal.span {x 0}) (x i.succ)) := by
  refine le_antisymm (koszulRelations_le_ker _) fun y hy ↦ ?_
  -- Lift `y` to `v` in `Rⁿ`. Then `∑ vᵢ xᵢ₊₁ = c x₀`, so `(-c, v)` is a relation of `x`.
  obtain ⟨v, rfl⟩ := (Ideal.Quotient.mk_surjective (I := Ideal.span {x 0})).comp_left y
  obtain ⟨c, hc⟩ : ∃ c, c * x 0 = ∑ i, v i * x i.succ := by
    rw [← Ideal.mem_span_singleton', ← Ideal.Quotient.eq_zero_iff_mem]
    simpa [Fintype.linearCombination_apply] using hy
  have hv : (Fin.cons (-c) v : Fin (n + 1) → R) ∈
      koszulRelations (Fintype.linearCombination R x) := by
    rw [hx, LinearMap.mem_ker, Fintype.linearCombination_apply, Fin.sum_univ_succ]
    simp [← hc]
  let g : (Fin (n + 1) → R) →ₛₗ[Ideal.Quotient.mk (Ideal.span {x 0})]
      (Fin n → R ⧸ Ideal.span {x 0}) :=
    { toFun w i := Ideal.Quotient.mk _ (w i.succ)
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp }
  have h0 : Ideal.Quotient.mk (Ideal.span {x 0}) (x 0) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self _)
  exact map_mem_koszulRelations g
    (fun w ↦ by simp [g, Fintype.linearCombination_apply, Fin.sum_univ_succ, h0]) hv

/-! ### Noetherian rings -/

/-- Let `x'` be the family `x` without its last element `a`. A Koszul relation `w` of `x` has last
coordinate `φ_{x'}(e)` for some `e` such that `w' + a e` is a Koszul relation of `x'`, where `w'` is
`w` without its last coordinate. -/
private theorem exists_eq_and_add_smul_mem_koszulRelations {w : Fin (n + 1) → R}
    (hw : w ∈ koszulRelations (Fintype.linearCombination R x)) :
    ∃ e : Fin n → R, w (Fin.last n) = Fintype.linearCombination R (Fin.init x) e ∧
      Fin.init w + x (Fin.last n) • e ∈
        koszulRelations (Fintype.linearCombination R (Fin.init x)) := by
  have hφ (u : Fin (n + 1) → R) : Fintype.linearCombination R x u =
      Fintype.linearCombination R (Fin.init x) (Fin.init u) +
        u (Fin.last n) * x (Fin.last n) := by
    simp [Fintype.linearCombination_apply, Fin.sum_univ_castSucc, Fin.init]
  rw [koszulRelations_eq_span] at hw
  induction hw using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨u, v, rfl⟩ := hw
    refine ⟨v (Fin.last n) • Fin.init u - u (Fin.last n) • Fin.init v, ?_, ?_⟩
    · simp only [hφ, map_sub, map_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    · convert smul_sub_smul_mem_koszulRelations (Fintype.linearCombination R (Fin.init x))
        (Fin.init u) (Fin.init v) using 1
      ext i
      simp only [hφ, Fin.init, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
  | zero =>
    refine ⟨0, by simp, ?_⟩
    convert Submodule.zero_mem _ using 1
    ext i
    simp [Fin.init]
  | add w₁ w₂ _ _ h₁ h₂ =>
    obtain ⟨e₁, h₁, h₁'⟩ := h₁
    obtain ⟨e₂, h₂, h₂'⟩ := h₂
    refine ⟨e₁ + e₂, by simp [h₁, h₂], ?_⟩
    convert add_mem h₁' h₂' using 1
    ext i
    simp only [Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  | smul r w _ h =>
    obtain ⟨e, h, h'⟩ := h
    refine ⟨r • e, by simp [h], ?_⟩
    convert Submodule.smul_mem _ r h' using 1
    ext i
    simp only [Fin.init, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- **Weak regularity from the Koszul relations.** Let `x = (x₁, …, xₙ)` be a family in the
Jacobson radical of a Noetherian ring `R`. If every relation `∑ yᵢ xᵢ = 0` is a combination of the
Koszul relations `xᵢ eⱼ - xⱼ eᵢ`, that is, if `H₁(x; R) = 0`, then `x` is a weakly regular
sequence. -/
@[stacks 09CC "(3) ⟹ (1), for the module R"]
theorem isWeaklyRegular_of_koszulRelations_eq_ker [IsNoetherianRing R] {n : ℕ} {x : Fin n → R}
    (hjac : ∀ i, x i ∈ Ring.jacobson R)
    (hx : koszulRelations (Fintype.linearCombination R x) =
      LinearMap.ker (Fintype.linearCombination R x)) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set a := x (Fin.last n)
    set φ := Fintype.linearCombination R (Fin.init x)
    have hsnoc (u : Fin n → R) (r : R) : Fintype.linearCombination R x (Fin.snoc u r) =
        φ u + r * a := by
      simp [φ, a, Fintype.linearCombination_apply, Fin.sum_univ_castSucc, Fin.init]
    have key {u : Fin n → R} {r : R} (h : φ u + r * a = 0) :
        ∃ e, r = φ e ∧ u + a • e ∈ koszulRelations φ := by
      simpa using exists_eq_and_add_smul_mem_koszulRelations (x := x) (w := Fin.snoc u r)
        (by rw [hx, LinearMap.mem_ker, hsnoc, h])
    -- The relations of the shorter family are its Koszul relations plus `a` times themselves.
    have hinit : koszulRelations φ = LinearMap.ker φ := by
      refine le_antisymm (koszulRelations_le_ker _) ?_
      refine Submodule.le_of_le_smul_of_le_jacobson (I := Ideal.span {a})
        (IsNoetherian.noetherian _) ?_ fun v hv ↦ ?_
      · rw [Ideal.span_singleton_le_iff_mem]
        exact hjac _
      · obtain ⟨e, he, hmem⟩ := key (u := v) (r := 0) (by simpa using hv)
        rw [← add_sub_cancel_right v (a • e)]
        exact sub_mem (Submodule.mem_sup_left hmem) <| Submodule.mem_sup_right <|
          Submodule.smul_mem_smul (Ideal.mem_span_singleton_self a) he.symm
    rw [List.ofFn_succ', List.concat_eq_append, RingTheory.Sequence.isWeaklyRegular_append_iff,
      RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨ih (fun i ↦ hjac _) hinit, ?_⟩
    rw [isSMulRegular_quotient_iff_mem_of_smul_mem, smul_eq_mul, Ideal.mul_top, Ideal.ofList_ofFn,
      ← Ideal.submodule_span_eq, ← Fintype.range_linearCombination]
    rintro r ⟨u, hu⟩
    obtain ⟨e, he, -⟩ := key (u := -u) (r := r) (by
      rw [map_neg, neg_add_eq_zero, mul_comm]
      exact hu)
    exact ⟨e, he.symm⟩

/-- Over a Noetherian ring, a family in the Jacobson radical is a weakly regular sequence exactly
when the Koszul relations are its only relations. The second condition does not depend on the order
of the family. -/
@[stacks 09CC "(1) ⟺ (3), for the module R"]
theorem isWeaklyRegular_iff_koszulRelations_eq_ker [IsNoetherianRing R] {n : ℕ} {x : Fin n → R}
    (hjac : ∀ i, x i ∈ Ring.jacobson R) :
    RingTheory.Sequence.IsWeaklyRegular R (List.ofFn x) ↔
      koszulRelations (Fintype.linearCombination R x) =
        LinearMap.ker (Fintype.linearCombination R x) :=
  ⟨koszulRelations_eq_ker_of_isWeaklyRegular x, isWeaklyRegular_of_koszulRelations_eq_ker hjac⟩

end TauCeti
