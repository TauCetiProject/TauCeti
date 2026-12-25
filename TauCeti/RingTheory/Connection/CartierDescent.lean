/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Connection.Evaluation
public import TauCeti.RingTheory.Derivation.Frobenius
public import TauCeti.RingTheory.Kaehler.DualDerivation
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import TauCeti.RingTheory.Derivation.PMonomialOperator

/-!
# Cartier descent in coordinates: injectivity and the converse

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a basis of exact differentials `d (s i)` and that the `s i` generate `A` over
`A'`, as for a polynomial ring. This file proves two parts of Cartier's theorem.

* If `M` has a connection and `P` is an `A'`-submodule of horizontal elements, then `A ⊗[A'] P → M`
  is injective. Neither flatness nor vanishing of the `p`-curvature is needed.
* For an `A'`-module `N`, the map `n ↦ 1 ⊗ n` identifies `N` with the kernel of `d ⊗ 1` on
  `A ⊗[A'] N`. In particular `A'` is the kernel of `d`.

Both follow by induction on the coordinates: an element is a polynomial of degree less than `p` in
one coordinate, and the derivation of that coordinate detects its coefficients.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
-/

public section

open TensorProduct Finset

namespace TauCeti

/-! ### Expansions in one coordinate -/

section OneCoordinate

variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module A M]
  {D : Derivation R A A} {N : M →+ M} {x : A} {w : ℕ → M}

private theorem apply_sum_pow_smul (hN : ∀ (a : A) m, N (a • m) = a • N m + D a • m) (hx : D x = 1)
    (hw : ∀ k, N (w k) = 0) (n : ℕ) :
    N (∑ k ∈ range (n + 1), x ^ k • w k) =
      ∑ k ∈ range n, x ^ k • (((k + 1 : ℕ) : A) • w (k + 1)) := by
  rw [map_sum, sum_range_succ']
  simp only [hN, hw, smul_zero, zero_add, pow_zero, D.map_one_eq_zero, zero_smul, add_zero]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [D.leibniz_pow, hx, smul_smul]
  simp [mul_comm]

/-- An expansion in powers of `x` with horizontal coefficients determines the coefficients. -/
private theorem eq_zero_of_sum_pow_smul_eq_zero
    (hN : ∀ (a : A) m, N (a • m) = a • N m + D a • m) (hx : D x = 1) {n : ℕ}
    (hn : ∀ k, 0 < k → k < n → IsUnit (k : A)) (hw : ∀ k, N (w k) = 0)
    (h : ∑ k ∈ range n, x ^ k • w k = 0) : ∀ k < n, w k = 0 := by
  induction n generalizing w with
  | zero => simp
  | succ n ih =>
    have h' := apply_sum_pow_smul hN hx hw n
    rw [h, map_zero] at h'
    have hs := ih (fun k h₀ h₁ ↦ hn k h₀ (h₁.trans n.lt_succ_self))
      (fun k ↦ by simp [hN, hw]) h'.symm
    have hs' (k : ℕ) (hk : k < n) : w (k + 1) = 0 :=
      (hn (k + 1) k.succ_pos (Nat.succ_lt_succ hk)).smul_eq_zero.1 (hs k hk)
    rintro (_ | k) hk
    · rw [sum_range_succ', sum_eq_zero fun k hk ↦ by rw [hs' k (mem_range.1 hk), smul_zero]] at h
      simpa using h
    · exact hs' k (Nat.lt_of_succ_lt_succ hk)

/-- A horizontal expansion in powers of `x` with horizontal coefficients is constant. -/
private theorem sum_pow_smul_eq_of_apply_eq_zero
    (hN : ∀ (a : A) m, N (a • m) = a • N m + D a • m) (hx : D x = 1) {n : ℕ}
    (hn : ∀ k, 0 < k → k < n + 1 → IsUnit (k : A)) (hw : ∀ k, N (w k) = 0)
    (h : N (∑ k ∈ range (n + 1), x ^ k • w k) = 0) :
    ∑ k ∈ range (n + 1), x ^ k • w k = w 0 := by
  rw [apply_sum_pow_smul hN hx hw] at h
  have hs := eq_zero_of_sum_pow_smul_eq_zero hN hx (fun k h₀ h₁ ↦ hn k h₀ (h₁.trans n.lt_succ_self))
    (fun k ↦ by simp [hN, hw]) h
  rw [sum_range_succ', sum_eq_zero fun k hk ↦ ?_]
  · simp
  · rw [(hn (k + 1) k.succ_pos (Nat.succ_lt_succ (mem_range.1 hk))).smul_eq_zero.1
      (hs k (mem_range.1 hk)), smul_zero]

/-- If `x ^ p` lies in `K`, every element of `K[S, x]` is a polynomial in `x` of degree less than
`p` with coefficients in `K[S]`. -/
private theorem exists_sum_pow_mul_of_mem_adjoin_insert {K : Type*} [CommRing K] [Algebra K A]
    {p : ℕ} (hp : p ≠ 0) {S : Set A} (hx : x ^ p ∈ Algebra.adjoin K S) {a : A}
    (ha : a ∈ Algebra.adjoin K (insert x S)) :
    ∃ u : ℕ → A, (∀ k, u k ∈ Algebra.adjoin K S) ∧ a = ∑ k ∈ range p, x ^ k * u k := by
  nontriviality A
  have : Nontrivial (Algebra.adjoin K S) := inferInstance
  let f : Polynomial (Algebra.adjoin K S) := .X ^ p - .C ⟨x ^ p, hx⟩
  have hf : f.Monic := Polynomial.monic_X_pow_sub_C _ hp
  have hfx : Polynomial.aeval x f = 0 := by simp [f]
  rw [← Set.union_singleton, Algebra.adjoin_union_eq_adjoin_adjoin,
    Subalgebra.mem_restrictScalars, ← Subalgebra.mem_toSubmodule,
    ← Submodule.span_range_natDegree_eq_adjoin hf hfx, Polynomial.natDegree_X_pow_sub_C] at ha
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨k, hk, rfl⟩ := by simpa using hy
    refine ⟨fun j ↦ if j = k then 1 else 0, fun j ↦ ?_, by simp [hk]⟩
    dsimp only
    split_ifs
    exacts [one_mem _, zero_mem _]
  | zero => exact ⟨0, fun _ ↦ zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨u + v, fun k ↦ add_mem (hu k) (hv k), by simp [mul_add, sum_add_distrib]⟩
  | smul r y _ hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    refine ⟨fun k ↦ r * u k, fun k ↦ mul_mem r.property (hu k), ?_⟩
    rw [Algebra.smul_def, Subalgebra.algebraMap_def, mul_sum]
    exact sum_congr rfl fun k _ ↦ mul_left_comm ..

end OneCoordinate

/-! ### Derivations as linear maps over the Frobenius image -/

section FrobeniusLinear

variable {R A Ω : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup Ω] [Module A Ω]
  [Module R Ω] (p : ℕ) [CharP A p]

/-- A derivation of a ring of characteristic `p` as a linear map over the Frobenius image. -/
def _root_.Derivation.frobeniusLinear (d : Derivation R A Ω) : A →ₗ[frobeniusImage R A p] Ω where
  toFun := d
  map_add' := map_add d
  map_smul' r a := by
    rw [Subalgebra.smul_def, smul_eq_mul, d.leibniz,
      apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) d r.property, smul_zero,
      add_zero]
    rfl

@[simp]
theorem _root_.Derivation.frobeniusLinear_apply (d : Derivation R A Ω) (a : A) :
    d.frobeniusLinear p a = d a := (rfl)

variable {p} {N : Type*} [AddCommGroup N] [Module (frobeniusImage R A p) N]

/-- The Leibniz rule for the operator `a ⊗ n ↦ D a ⊗ n`. -/
private theorem rTensor_frobeniusLinear_smul (D : Derivation R A A) (a : A)
    (z : A ⊗[frobeniusImage R A p] N) :
    (D.frobeniusLinear p).rTensor N (a • z) =
      a • (D.frobeniusLinear p).rTensor N z + D a • z := by
  induction z using TensorProduct.inductionOn with
  | tmul b n => simp [smul_tmul', add_tmul, mul_comm b]
  | add y z hy hz => simp only [smul_add, map_add, hy, hz]; abel

end FrobeniusLinear

/-! ### Descent in coordinates -/

section Coordinates

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ} [Fact p.Prime] [CharP A p]
  {D : ι → Derivation R A A} {s : ι → A} {N : Type*} [AddCommGroup N]
  [Module (frobeniusImage R A p) N]

/-- The span of the tensors `a ⊗ n` with `a` a polynomial in the coordinates in `t`. -/
private def tensorSpan (p : ℕ) (s : ι → A) (N : Type*) [AddCommGroup N]
    [Module (frobeniusImage R A p) N] (t : Set ι) :
    AddSubgroup (A ⊗[frobeniusImage R A p] N) :=
  .closure {z | ∃ a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t), ∃ n : N, a ⊗ₜ n = z}

private theorem isUnit_natCast (k : ℕ) (h₀ : 0 < k) (h : k < p) : IsUnit (k : A) :=
  (CharP.isUnit_natCast_iff Fact.out).2 (Nat.not_dvd_of_pos_of_lt h₀ h)

omit [Fact p.Prime] [CharP A p] in
private theorem exists_of_mem_tensorSpan_empty {z : A ⊗[frobeniusImage R A p] N}
    (hz : z ∈ tensorSpan p s N ∅) : ∃ n : N, 1 ⊗ₜ n = z := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, n, rfl⟩ := hz
    rw [Set.image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at ha
    obtain ⟨r, rfl⟩ := ha
    exact ⟨r • n, by rw [← smul_tmul, Algebra.algebraMap_eq_smul_one]⟩
  | zero => exact ⟨0, tmul_zero ..⟩
  | add y z _ _ hy hz =>
    obtain ⟨m, rfl⟩ := hy
    obtain ⟨n, rfl⟩ := hz
    exact ⟨m + n, tmul_add ..⟩
  | neg y _ hy =>
    obtain ⟨m, rfl⟩ := hy
    exact ⟨-m, tmul_neg ..⟩

omit [CharP A p] in
private theorem exists_of_mem_tensorSpan_insert {i : ι} {t : Set ι}
    {z : A ⊗[frobeniusImage R A p] N} (hz : z ∈ tensorSpan p s N (insert i t)) :
    ∃ w : ℕ → A ⊗[frobeniusImage R A p] N, (∀ k, w k ∈ tensorSpan p s N t) ∧
      z = ∑ k ∈ range p, s i ^ k • w k := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, n, rfl⟩ := hz
    rw [Set.image_insert_eq] at ha
    obtain ⟨u, hu, rfl⟩ := exists_sum_pow_mul_of_mem_adjoin_insert (Fact.out : p.Prime).ne_zero
      (Subalgebra.algebraMap_mem _
        (⟨_, pow_mem_frobeniusImage R A p (s i)⟩ : frobeniusImage R A p)) ha
    exact ⟨fun k ↦ u k ⊗ₜ n, fun k ↦ AddSubgroup.subset_closure ⟨_, hu k, n, rfl⟩,
      by simp [sum_tmul, smul_tmul']⟩
  | zero => exact ⟨0, fun _ ↦ zero_mem _, by simp⟩
  | add y z _ _ hy hz =>
    obtain ⟨u, hu, rfl⟩ := hy
    obtain ⟨v, hv, rfl⟩ := hz
    exact ⟨u + v, fun k ↦ add_mem (hu k) (hv k), by simp [sum_add_distrib]⟩
  | neg y _ hy =>
    obtain ⟨u, hu, rfl⟩ := hy
    exact ⟨-u, fun k ↦ neg_mem (hu k), by simp⟩

omit [Fact p.Prime] [CharP A p] in
private theorem exists_mem_tensorSpan
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)
    (z : A ⊗[frobeniusImage R A p] N) : ∃ t : Finset ι, z ∈ tensorSpan p s N t := by
  classical
  have mono {t t' : Finset ι} (h : t ⊆ t') :
      tensorSpan (R := R) p s N t ≤ tensorSpan (R := R) p s N t' := by
    refine AddSubgroup.closure_mono ?_
    rintro _ ⟨a, ha, n, rfl⟩
    exact ⟨a, Algebra.adjoin_mono (Set.image_mono (coe_subset.2 h)) ha, n, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul a n =>
    have ha : a ∈ Algebra.adjoin (frobeniusImage R A p) (Set.range s) := hs ▸ Algebra.mem_top
    obtain ⟨t, ht⟩ : ∃ t : Finset ι, a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t) := by
      have mono {t t' : Finset ι} (h : t ⊆ t') := Algebra.adjoin_mono
        (R := frobeniusImage R A p) (Set.image_mono (f := s) (coe_subset.2 h))
      induction ha using Algebra.adjoin_induction with
      | mem a ha =>
        obtain ⟨i, rfl⟩ := ha
        exact ⟨{i}, Algebra.subset_adjoin ⟨i, by simp, rfl⟩⟩
      | algebraMap r => exact ⟨∅, Subalgebra.algebraMap_mem _ r⟩
      | add x y _ _ hx hy =>
        obtain ⟨t, ht⟩ := hx
        obtain ⟨t', ht'⟩ := hy
        exact ⟨t ∪ t', add_mem (mono subset_union_left ht) (mono subset_union_right ht')⟩
      | mul x y _ _ hx hy =>
        obtain ⟨t, ht⟩ := hx
        obtain ⟨t', ht'⟩ := hy
        exact ⟨t ∪ t', mul_mem (mono subset_union_left ht) (mono subset_union_right ht')⟩
    exact ⟨t, AddSubgroup.subset_closure ⟨a, ht, n, rfl⟩⟩
  | add y z hy hz =>
    obtain ⟨t, ht⟩ := hy
    obtain ⟨t', ht'⟩ := hz
    exact ⟨t ∪ t', add_mem (mono subset_union_left ht) (mono subset_union_right ht')⟩

variable [DecidableEq ι] (hD : ∀ i j, D i (s j) = if i = j then 1 else 0)
include hD

omit [Fact p.Prime] in
private theorem apply_eq_zero_of_mem_adjoin {i : ι} {t : Set ι} (hi : i ∉ t) {a : A}
    (ha : a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t)) : D i a = 0 := by
  induction ha using Algebra.adjoin_induction with
  | mem a ha =>
    obtain ⟨j, hj, rfl⟩ := ha
    rw [hD, ite_eq_right]
    rintro rfl
    exact absurd hj hi
  | algebraMap r =>
    exact apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _ r.property
  | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  | mul x y _ _ hx hy => rw [Derivation.leibniz, hx, hy, smul_zero, smul_zero, add_zero]

omit [Fact p.Prime] in
private theorem rTensor_eq_zero_of_mem_tensorSpan {i : ι} {t : Set ι} (hi : i ∉ t)
    {z : A ⊗[frobeniusImage R A p] N} (hz : z ∈ tensorSpan p s N t) :
    ((D i).frobeniusLinear p).rTensor N z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, n, rfl⟩ := hz
    simp [apply_eq_zero_of_mem_adjoin hD hi ha]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | neg y _ hy => rw [map_neg, hy, neg_zero]

/-- **Injectivity of descent in coordinates.** Let `E i` be additive operators on `M` that satisfy
the Leibniz rule for `D i`. An injective map `f` into the common kernel of the `E i`, linear over
the Frobenius image, has injective linear extension `A ⊗ N → M`. -/
theorem injective_liftBaseChange_of_apply_eq_zero {M : Type*} [AddCommGroup M] [Module A M]
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) {E : ι → M →+ M}
    (hE : ∀ i (a : A) m, E i (a • m) = a • E i m + D i a • m)
    {f : N →ₗ[frobeniusImage R A p] M} (hf : Function.Injective f) (hEf : ∀ i n, E i (f n) = 0) :
    Function.Injective (f.liftBaseChange A) := by
  have hcomm (i : ι) (z : A ⊗[frobeniusImage R A p] N) :
      f.liftBaseChange A (((D i).frobeniusLinear p).rTensor N z) = E i (f.liftBaseChange A z) := by
    induction z using TensorProduct.inductionOn with
    | tmul a n => simp [hE, hEf]
    | add y z hy hz => simp only [map_add, hy, hz]
  refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
  obtain ⟨t, ht⟩ := exists_mem_tensorSpan hs z
  induction t using Finset.induction_on generalizing z with
  | empty =>
    obtain ⟨n, rfl⟩ := exists_of_mem_tensorSpan_empty (by simpa using ht)
    rw [(injective_iff_map_eq_zero f).1 hf n (by simpa using hz), tmul_zero]
  | insert i t hi ih =>
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_tensorSpan_insert (by simpa using ht)
    refine sum_eq_zero fun k hk ↦ ?_
    suffices h : f.liftBaseChange A (w k) = 0 by rw [ih (w k) h (hw k), smul_zero]
    refine eq_zero_of_sum_pow_smul_eq_zero (x := s i) (w := fun k ↦ f.liftBaseChange A (w k))
      (hE i) (by simp [hD]) isUnit_natCast (fun k ↦ ?_)
      (by simpa [-LinearMap.liftBaseChange_tmul] using hz) k (mem_range.1 hk)
    rw [← hcomm, rTensor_eq_zero_of_mem_tensorSpan hD (by simpa using hi) (hw k), map_zero]

/-- An element of `A ⊗ N` killed by every `D i ⊗ 1` has the form `1 ⊗ n`. -/
private theorem exists_one_tmul_eq (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)
    {z : A ⊗[frobeniusImage R A p] N}
    (hz : ∀ i, ((D i).frobeniusLinear p).rTensor N z = 0) : ∃ n : N, 1 ⊗ₜ n = z := by
  obtain ⟨t, ht⟩ := exists_mem_tensorSpan hs z
  induction t using Finset.induction_on generalizing z with
  | empty => exact exists_of_mem_tensorSpan_empty (by simpa using ht)
  | insert i t hi ih =>
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_tensorSpan_insert (by simpa using ht)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    have h : ∑ k ∈ range p, s i ^ k • w k = w 0 := by
      have := sum_pow_smul_eq_of_apply_eq_zero (N := (((D i).frobeniusLinear p).rTensor N :
          A ⊗[frobeniusImage R A p] N →+ A ⊗[frobeniusImage R A p] N)) (x := s i) (w := w) (n := q)
        (rTensor_frobeniusLinear_smul (D i)) (by simp [hD])
        (fun k h₀ h₁ ↦ isUnit_natCast (p := p) k h₀ (hq ▸ h₁))
        (fun k ↦ rTensor_eq_zero_of_mem_tensorSpan hD (by simpa using hi) (hw k))
      have hr : range p = range (q + 1) := congrArg range hq
      rw [hr] at hz ⊢
      exact this (hz i)
    rw [h] at hz ⊢
    exact ih hz (hw 0)

/-- One step of the retraction: the coefficient of `x ^ 0` in an expansion in powers of `x`. -/
private theorem exists_coeff_zero {i : ι} {t : Set ι} (hi : i ∉ t) :
    ∃ φ : A →ₗ[frobeniusImage R A p] A, ∀ u : ℕ → A,
      (∀ k, u k ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t)) →
        φ (∑ k ∈ range p, s i ^ k * u k) = u 0 := by
  let K := Algebra.adjoin (frobeniusImage R A p) (s '' t)
  let E : Derivation K A A := .mk'
    { toFun := D i
      map_add' := map_add _
      map_smul' := fun r a ↦ by
        rw [Subalgebra.smul_def, smul_eq_mul, Derivation.leibniz,
          apply_eq_zero_of_mem_adjoin hD hi r.property, smul_zero, add_zero]
        rfl } fun a b ↦ (D i).leibniz a b
  obtain ⟨φ, hφ, -⟩ := exists_pMonomialOperators (p := p) (x := fun _ : Unit ↦ s i)
    (D := fun _ ↦ E) fun _ _ ↦ by simp [E, hD]
  have hφk (k : ℕ) (hk : k < p) : φ 0 (s i ^ k) = if k = 0 then 1 else 0 := by
    have h := hφ 0 (Finsupp.single () ⟨k, hk⟩)
    rw [pMonomial_single] at h
    rw [h]
    simp [eq_comm (a := (0 : Unit →₀ Fin p)), Fin.ext_iff]
  refine ⟨(φ 0).restrictScalars _, fun u hu ↦ ?_⟩
  rw [LinearMap.restrictScalars_apply, map_sum, sum_eq_single 0]
  · rw [mul_comm]
    exact ((φ 0).map_smul ⟨u 0, hu 0⟩ _).trans (by
      rw [hφk 0 (Fact.out : p.Prime).pos]; simp [Subalgebra.smul_def])
  · intro k hk h₀
    rw [mul_comm]
    exact ((φ 0).map_smul ⟨u k, hu k⟩ _).trans (by
      rw [hφk k (mem_range.1 hk), ite_eq_right h₀, smul_zero])
  · exact fun h ↦ absurd (mem_range.2 (Fact.out : p.Prime).pos) h

/-- For finitely many coordinates, the Frobenius image is a direct summand of the ring. -/
private theorem exists_retraction [Finite ι]
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) :
    ∃ ρ : A →ₗ[frobeniusImage R A p] A, ρ 1 = 1 ∧ ∀ a, ρ a ∈ frobeniusImage R A p := by
  have := Fintype.ofFinite ι
  suffices h : ∀ t : Finset ι, ∃ ρ : A →ₗ[frobeniusImage R A p] A, ρ 1 = 1 ∧
      ∀ a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t), ρ a ∈ frobeniusImage R A p by
    obtain ⟨ρ, h₁, h⟩ := h univ
    exact ⟨ρ, h₁, fun a ↦ h a (by simp [hs])⟩
  intro t
  induction t using Finset.induction_on with
  | empty =>
    refine ⟨.id, rfl, fun a ha ↦ ?_⟩
    rw [coe_empty, Set.image_empty, Algebra.adjoin_empty, Algebra.mem_bot] at ha
    obtain ⟨r, rfl⟩ := ha
    exact r.property
  | insert i t hi ih =>
    obtain ⟨ρ, h₁, h⟩ := ih
    obtain ⟨φ, hφ⟩ := exists_coeff_zero hD (t := (t : Set ι)) (by simpa using hi)
    refine ⟨ρ ∘ₗ φ, ?_, fun a ha ↦ ?_⟩
    · have := hφ (fun k ↦ if k = 0 then 1 else 0) fun k ↦ by
        split_ifs
        exacts [one_mem _, zero_mem _]
      have h0 : 0 < p := (Fact.out : p.Prime).pos
      simp only [mul_ite, mul_one, mul_zero, sum_ite_eq', mem_range, h0, ite_true, pow_zero] at this
      rw [LinearMap.comp_apply, this, h₁]
    · rw [coe_insert, Set.image_insert_eq] at ha
      obtain ⟨u, hu, rfl⟩ := exists_sum_pow_mul_of_mem_adjoin_insert (Fact.out : p.Prime).ne_zero
        (Subalgebra.algebraMap_mem _
          (⟨_, pow_mem_frobeniusImage R A p (s i)⟩ : frobeniusImage R A p)) ha
      rw [LinearMap.comp_apply, hφ u hu]
      exact h _ (hu 0)

private theorem injective_one_tmul [Finite ι]
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) :
    Function.Injective (TensorProduct.mk (frobeniusImage R A p) A N 1) := by
  obtain ⟨ρ, h₁, h⟩ := exists_retraction hD hs
  let r : A →ₗ[frobeniusImage R A p] frobeniusImage R A p :=
    { toFun := fun a ↦ ⟨ρ a, h a⟩
      map_add' := fun a b ↦ Subtype.ext (map_add ρ a b)
      map_smul' := fun c a ↦ Subtype.ext (map_smul ρ c a) }
  have hr : r 1 = 1 := Subtype.ext h₁
  refine Function.LeftInverse.injective (g := TensorProduct.lid _ N ∘ r.rTensor N) fun n ↦ ?_
  simp [hr]

end Coordinates

/-! ### Connections -/

namespace ModuleConnection

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ} [Fact p.Prime] [CharP A p]
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hb : ∀ i, KaehlerDifferential.D R A (s i) = b i)
  (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)
include hb hs

omit hs in
private theorem dualDerivation_apply_eq [DecidableEq ι] (i j : ι) :
    b.dualDerivation i (s j) = if i = j then 1 else 0 := by
  rw [b.dualDerivation_apply_of_kaehlerD_eq hb]
  simp [eq_comm]

/-- **Injectivity in Cartier descent**: horizontal elements that are independent over the Frobenius
image stay independent over `A`. The connection is not assumed flat. -/
theorem injective_liftBaseChange_of_le_horizontal {M : Type*} [AddCommGroup M] [Module A M]
    [Module R M] [IsScalarTower R A M] (c : ModuleConnection (KaehlerDifferential.D R A) M)
    (P : Submodule (frobeniusImage R A p) M) (hP : ∀ m ∈ P, c m = 0) :
    Function.Injective (P.subtype.liftBaseChange A) := by
  classical
  exact injective_liftBaseChange_of_apply_eq_zero (dualDerivation_apply_eq hb) hs
    (E := fun i ↦ (c.evalDerivation (b.dualDerivation i)).toAddMonoidHom)
    (fun i a m ↦ c.evalDerivation_leibniz _ a m) P.injective_subtype
    fun i m ↦ by simp [evalDerivation_eq_contract, contract_apply, hP m m.property]

variable (N : Type*) [AddCommGroup N] [Module (frobeniusImage R A p) N]

/-- **The converse in Cartier descent**: the horizontal elements of `A ⊗ N`, for the connection
`d ⊗ 1`, are the elements `1 ⊗ n`. -/
theorem range_mk_one_eq_ker_rTensor :
    LinearMap.range (TensorProduct.mk (frobeniusImage R A p) A N 1) =
      LinearMap.ker (((KaehlerDifferential.D R A).frobeniusLinear p).rTensor N) := by
  classical
  ext z
  refine ⟨?_, fun hz ↦ exists_one_tmul_eq (dualDerivation_apply_eq hb) hs fun i ↦ ?_⟩
  · rintro ⟨n, rfl⟩
    simp
  · have h : (b.dualDerivation i).frobeniusLinear p =
        ((b.dualDerivation i).liftKaehlerDifferential.restrictScalars _) ∘ₗ
          (KaehlerDifferential.D R A).frobeniusLinear p := by
      ext a
      simp
    rw [h, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero]

/-- `n ↦ 1 ⊗ n` is injective, since the Frobenius image is a direct summand of `A`. -/
theorem injective_mk_one [Finite ι] :
    Function.Injective (TensorProduct.mk (frobeniusImage R A p) A N 1) := by
  classical
  exact injective_one_tmul (dualDerivation_apply_eq hb) hs

omit N in
/-- **The kernel of `d` is the Frobenius image**, in coordinates. -/
theorem kaehlerD_eq_zero_iff_mem_frobeniusImage {a : A} :
    KaehlerDifferential.D R A a = 0 ↔ a ∈ frobeniusImage R A p := by
  refine ⟨fun h ↦ ?_, apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _⟩
  have hz : a ⊗ₜ[frobeniusImage R A p] (1 : frobeniusImage R A p) ∈
      LinearMap.ker (((KaehlerDifferential.D R A).frobeniusLinear p).rTensor _) := by simp [h]
  rw [← range_mk_one_eq_ker_rTensor hb hs] at hz
  obtain ⟨r, hr⟩ := hz
  have h' : TensorProduct.rid _ A ((1 : A) ⊗ₜ[frobeniusImage R A p] r) =
      TensorProduct.rid _ A (a ⊗ₜ[frobeniusImage R A p] 1) := congrArg _ hr
  rw [rid_tmul, rid_tmul, one_smul, Subalgebra.smul_def, smul_eq_mul, mul_one] at h'
  exact h' ▸ r.property

end ModuleConnection

end TauCeti
