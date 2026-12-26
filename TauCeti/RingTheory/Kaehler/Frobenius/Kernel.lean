/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Derivation.Frobenius.Basic
public import TauCeti.RingTheory.Kaehler.DualDerivation
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.TensorProduct.DirectLimitFG
import TauCeti.RingTheory.Adjoin.FG
import TauCeti.RingTheory.Adjoin.Polynomial.Basic
import TauCeti.RingTheory.Derivation.Basic
import TauCeti.RingTheory.Derivation.PMonomialOperator

/-!
# Kernel of the exterior differential in coordinates

Let `A` be an `R`-algebra of prime characteristic `p`, with Frobenius image `A' = R[A ^ p]`. Assume
that `Ω[A⁄R]` has a basis of exact differentials `d (s i)` and that the `s i` generate `A` over
`A'`, as for a polynomial ring (with an arbitrary index type `ι`). This file proves:

* `TauCeti.liftBaseChange_injective_of_apply_eq_zero`: an injective `A'`-linear map into the common
  kernel of Leibniz operators for the coordinate derivations has injective `A`-linear extension.
* `TauCeti.range_tensorProduct_mk_one_eq_ker_rTensor` and `TauCeti.tensorProduct_mk_one_injective`:
  for any `A'`-module `N`, the map `n ↦ 1 ⊗ n` identifies `N` with the kernel of `d ⊗ 1` on
  `A ⊗[A'] N`.
* `TauCeti.kaehlerD_eq_zero_iff_mem_frobeniusImage`: `da = 0` if and only if `a ∈ A'`.

## References

* N. M. Katz, *Nilpotent connections and the monodromy theorem*, Theorem 5.1.
-/

public section

open TensorProduct Finset

namespace TauCeti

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
    obtain ⟨u, hu, rfl⟩ := TauCeti.Algebra.exists_sum_pow_mul_of_mem_adjoin_insert
      (Fact.out : p.Prime).ne_zero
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
    have ha : a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' Set.univ) := by
      rw [Set.image_univ, hs]
      exact Algebra.mem_top
    obtain ⟨t, -, ht⟩ := TauCeti.Algebra.exists_finset_of_mem_adjoin_image ha
    exact ⟨t, AddSubgroup.subset_closure ⟨a, ht, n, rfl⟩⟩
  | add y z hy hz =>
    obtain ⟨t, ht⟩ := hy
    obtain ⟨t', ht'⟩ := hz
    exact ⟨t ∪ t', add_mem (mono subset_union_left ht) (mono subset_union_right ht')⟩

variable [DecidableEq ι] (hD : ∀ i j, D i (s j) = if j = i then 1 else 0)
include hD

omit [Fact p.Prime] in
private theorem apply_eq_zero_of_mem_adjoin {i : ι} {t : Set ι} (hi : i ∉ t) {a : A}
    (ha : a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t)) : D i a = 0 := by
  let D' : Derivation (frobeniusImage R A p) A A :=
    (D i).ofMapAlgebraMap fun r ↦
      apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _ r.property
  have hle : Algebra.adjoin (frobeniusImage R A p) (s '' t) ≤ D'.kerSubalgebra := by
    refine Algebra.adjoin_le ?_
    rintro _ ⟨j, hj, rfl⟩
    rw [SetLike.mem_coe, Derivation.mem_kerSubalgebra, Derivation.coe_ofMapAlgebraMap, hD,
      ite_eq_right]
    rintro rfl
    exact absurd hj hi
  simpa only [D', Derivation.coe_ofMapAlgebraMap] using Derivation.mem_kerSubalgebra.1 (hle ha)

omit [Fact p.Prime] in
private theorem rTensor_eq_zero_of_mem_tensorSpan {i : ι} {t : Set ι} (hi : i ∉ t)
    {z : A ⊗[frobeniusImage R A p] N} (hz : z ∈ tensorSpan p s N t) :
    ((D i).toLinearMapFrobeniusImage p).rTensor N z = 0 := by
  induction hz using AddSubgroup.closure_induction with
  | mem z hz =>
    obtain ⟨a, ha, n, rfl⟩ := hz
    simp [apply_eq_zero_of_mem_adjoin hD hi ha]
  | zero => simp
  | add y z _ _ hy hz => rw [map_add, hy, hz, add_zero]
  | neg y _ hy => rw [map_neg, hy, neg_zero]

/-- **Injectivity of descent in coordinates.** Let `D i` be derivations of `A` and `s i` elements
generating `A` over `frobeniusImage R A p`, with `D i (s j) = δ_{ij}`. Let `E i` be additive
operators on `M` that satisfy the Leibniz rule for `D i`. An injective map `f` into the common
kernel of the `E i`, linear over the Frobenius image, has injective linear extension `A ⊗ N → M`. -/
theorem liftBaseChange_injective_of_apply_eq_zero {M : Type*} [AddCommGroup M] [Module A M]
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) {E : ι → M →+ M}
    (hE : ∀ i (a : A) m, E i (a • m) = a • E i m + D i a • m)
    {f : N →ₗ[frobeniusImage R A p] M} (hf : Function.Injective f) (hEf : ∀ i n, E i (f n) = 0) :
    Function.Injective (f.liftBaseChange A) := by
  have hcomm (i : ι) (z : A ⊗[frobeniusImage R A p] N) :
      f.liftBaseChange A (((D i).toLinearMapFrobeniusImage p).rTensor N z) =
        E i (f.liftBaseChange A z) := by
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
    (hz : ∀ i, ((D i).toLinearMapFrobeniusImage p).rTensor N z = 0) : ∃ n : N, 1 ⊗ₜ n = z := by
  obtain ⟨t, ht⟩ := exists_mem_tensorSpan hs z
  induction t using Finset.induction_on generalizing z with
  | empty => exact exists_of_mem_tensorSpan_empty (by simpa using ht)
  | insert i t hi ih =>
    obtain ⟨w, hw, rfl⟩ := exists_of_mem_tensorSpan_insert (by simpa using ht)
    obtain ⟨q, hq⟩ := Nat.exists_eq_succ_of_ne_zero (Fact.out : p.Prime).ne_zero
    have h : ∑ k ∈ range p, s i ^ k • w k = w 0 := by
      have := sum_pow_smul_eq_of_apply_eq_zero
        (N := (((D i).toLinearMapFrobeniusImage p).rTensor N :
          A ⊗[frobeniusImage R A p] N →+ A ⊗[frobeniusImage R A p] N)) (x := s i) (w := w) (n := q)
        (Derivation.rTensor_toLinearMapFrobeniusImage_smul (D i)) (by simp [hD])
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
  let E : Derivation K A A :=
    (D i).ofMapAlgebraMap (R := K) fun r ↦ apply_eq_zero_of_mem_adjoin hD hi r.property
  obtain ⟨φ, hφ, -⟩ := exists_pMonomialOperators (p := p) (x := fun _ : Unit ↦ s i)
    (D := fun _ ↦ E) fun _ _ ↦ by simp [E, hD]
  have hφk (k : ℕ) (hk : k < p) : φ 0 (s i ^ k) = if k = 0 then 1 else 0 := by
    have h := hφ 0 (Finsupp.single () ⟨k, hk⟩)
    rw [pMonomial_single] at h
    rw [h]
    simp [eq_comm (a := (0 : Unit →₀ Fin p)), Fin.ext_iff]
  refine ⟨(φ 0).restrictScalars _, fun u hu ↦ ?_⟩
  have hφ_smul (k : ℕ) : φ 0 (s i ^ k * u k) = u k * φ 0 (s i ^ k) := by
    rw [mul_comm, ← smul_eq_mul, ← Subalgebra.smul_def ⟨u k, hu k⟩ (s i ^ k), (φ 0).map_smul,
      Subalgebra.smul_def, smul_eq_mul]
  rw [LinearMap.restrictScalars_apply, map_sum, sum_eq_single 0]
  · rw [hφ_smul 0, hφk 0 (Fact.out : p.Prime).pos]
    simp
  · intro k hk h₀
    rw [hφ_smul k, hφk k (mem_range.1 hk), ite_eq_right (fun h ↦ absurd h h₀), mul_zero]
  · exact fun h ↦ absurd (mem_range.2 (Fact.out : p.Prime).pos) h

/-- For any finite subset `t` of coordinates, there is a `frobeniusImage R A p`-linear map
sending `1` to `1` and mapping `A'[s '' t]` into `A'`. -/
private theorem exists_retraction (t : Finset ι) :
    ∃ ρ : A →ₗ[frobeniusImage R A p] A, ρ 1 = 1 ∧
      ∀ a ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t), ρ a ∈ frobeniusImage R A p := by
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
      obtain ⟨u, hu, rfl⟩ := TauCeti.Algebra.exists_sum_pow_mul_of_mem_adjoin_insert
        (Fact.out : p.Prime).ne_zero
        (Subalgebra.algebraMap_mem _
          (⟨_, pow_mem_frobeniusImage R A p (s i)⟩ : frobeniusImage R A p)) ha
      rw [LinearMap.comp_apply, hφ u hu]
      exact h _ (hu 0)

private theorem injective_one_tmul
    (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤) :
    Function.Injective (TensorProduct.mk (frobeniusImage R A p) A N 1) := by
  refine (injective_iff_map_eq_zero _).2 fun n hn ↦ ?_
  have h0 : ((⊥ : Subalgebra (frobeniusImage R A p) A).val.toLinearMap.rTensor N)
      ((1 : (⊥ : Subalgebra (frobeniusImage R A p) A)) ⊗ₜ n) =
      ((⊥ : Subalgebra (frobeniusImage R A p) A).val.toLinearMap.rTensor N) 0 := by
    simpa using hn
  obtain ⟨B, hB_le, ⟨g, hg⟩, hBn⟩ :=
    TensorProduct.Algebra.eq_of_fg_of_subtype_eq Subalgebra.fg_bot h0
  have hgt (a : g) : ∃ t : Finset ι, (a : A) ∈ Algebra.adjoin (frobeniusImage R A p) (s '' t) := by
    have ha : (a : A) ∈ Algebra.adjoin (frobeniusImage R A p) (s '' Set.univ) := by
      rw [Set.image_univ, hs]
      exact Algebra.mem_top
    obtain ⟨t, -, ht⟩ := TauCeti.Algebra.exists_finset_of_mem_adjoin_image ha
    exact ⟨t, ht⟩
  choose f hf using hgt
  let t : Finset ι := g.attach.biUnion f
  have hBt : B ≤ Algebra.adjoin (frobeniusImage R A p) (s '' t) := by
    rw [← hg, Algebra.adjoin_le_iff]
    intro a ha
    exact Algebra.adjoin_mono
      (Set.image_mono (coe_subset.2 (subset_biUnion_of_mem f (mem_attach g ⟨a, ha⟩))))
      (hf ⟨a, ha⟩)
  obtain ⟨ρ, h₁, hρ⟩ := exists_retraction hD t
  let r : B →ₗ[frobeniusImage R A p] frobeniusImage R A p :=
    { toFun := fun b ↦ ⟨ρ b.val, hρ b.val (hBt b.property)⟩
      map_add' := fun a b ↦ Subtype.ext (map_add ρ a.val b.val)
      map_smul' := fun c a ↦ Subtype.ext (map_smul ρ c a.val) }
  have hr : r 1 = 1 := Subtype.ext h₁
  have := congrArg (TensorProduct.lid (frobeniusImage R A p) N ∘ r.rTensor N) hBn
  simpa [hr] using this

end Coordinates

section Kaehler

variable {R A ι : Type*} [CommRing R] [CommRing A] [Algebra R A] {p : ℕ} [Fact p.Prime] [CharP A p]
  {b : Module.Basis ι A Ω[A⁄R]} {s : ι → A} (hb : ∀ i, KaehlerDifferential.D R A (s i) = b i)
  (hs : Algebra.adjoin (frobeniusImage R A p) (Set.range s) = ⊤)
include hb hs

variable (N : Type*) [AddCommGroup N] [Module (frobeniusImage R A p) N]

/-- **The converse in Cartier descent**: when `Ω[A⁄R]` has a basis `d (s i)` and the `s i`
generate `A` over `A' = frobeniusImage R A p`, the image of `n ↦ 1 ⊗ n` in `A ⊗[A'] N` is the
kernel of `d ⊗ 1`. -/
theorem range_tensorProduct_mk_one_eq_ker_rTensor :
    LinearMap.range (TensorProduct.mk (frobeniusImage R A p) A N 1) =
      LinearMap.ker (((KaehlerDifferential.D R A).toLinearMapFrobeniusImage p).rTensor N) := by
  classical
  ext z
  refine ⟨?_, fun hz ↦ exists_one_tmul_eq (b.dualDerivation_apply_of_kaehlerD_eq hb) hs fun i ↦ ?_⟩
  · rintro ⟨n, rfl⟩
    simp
  · have h : (b.dualDerivation i).toLinearMapFrobeniusImage p =
        ((b.dualDerivation i).liftKaehlerDifferential.restrictScalars _) ∘ₗ
          (KaehlerDifferential.D R A).toLinearMapFrobeniusImage p := by
      ext a
      simp
    rw [h, LinearMap.rTensor_comp, LinearMap.comp_apply, LinearMap.mem_ker.1 hz, map_zero]

/-- For coordinates `s i` that generate `A` over the Frobenius image `A' = frobeniusImage R A p`
and whose differentials form a basis of `Ω[A⁄R]`, the map `n ↦ 1 ⊗ n` from `N` to `A ⊗[A'] N` is
injective. Together with `range_tensorProduct_mk_one_eq_ker_rTensor`, it identifies `N` with the
kernel of `d ⊗ 1`. -/
theorem tensorProduct_mk_one_injective :
    Function.Injective (TensorProduct.mk (frobeniusImage R A p) A N 1) := by
  classical
  exact injective_one_tmul (b.dualDerivation_apply_of_kaehlerD_eq hb) hs

omit N in
/-- **The kernel of `d` is the Frobenius image**, in coordinates: when `Ω[A⁄R]` has a basis
`d (s i)` and the `s i` generate `A` over `A' = frobeniusImage R A p`, an element `a : A`
satisfies `d a = 0` if and only if `a ∈ A'`. -/
theorem kaehlerD_eq_zero_iff_mem_frobeniusImage {a : A} :
    KaehlerDifferential.D R A a = 0 ↔ a ∈ frobeniusImage R A p := by
  refine ⟨fun h ↦ ?_, apply_eq_zero_of_mem_frobeniusImage p (CharP.cast_eq_zero A p) _⟩
  have hz : a ⊗ₜ[frobeniusImage R A p] (1 : frobeniusImage R A p) ∈
      LinearMap.ker (((KaehlerDifferential.D R A).toLinearMapFrobeniusImage p).rTensor _) := by
    simp [h]
  rw [← range_tensorProduct_mk_one_eq_ker_rTensor hb hs] at hz
  obtain ⟨r, hr⟩ := hz
  have h' : TensorProduct.rid _ A ((1 : A) ⊗ₜ[frobeniusImage R A p] r) =
      TensorProduct.rid _ A (a ⊗ₜ[frobeniusImage R A p] 1) := congrArg _ hr
  rw [rid_tmul, rid_tmul, one_smul, Subalgebra.smul_def, smul_eq_mul, mul_one] at h'
  exact h' ▸ r.property

end Kaehler

end TauCeti
