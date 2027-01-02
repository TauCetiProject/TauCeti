/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.TopologicalBasis.Coefficients
public import TauCeti.RingTheory.Prismatic.Nygaard
public import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.Ideal.Span.Pair

/-!
# Nygaard filtration of an adically free algebra

Suppose Frobenius permutes a topological basis up to factors of the form `u i * d ^ w i`,
with `u i` a unit. This is the setting of equation (10) of Bhatt and Scholze,
*Prisms and prismatic cohomology*, §12.2, with permutation multiplication by `p`
and weight the integer part of the index. We prove both coefficient formulas of
Lemma 12.7 (1)–(2) for the completed module. The lift through the divided Frobenius
involves applying inverse Frobenius to an infinite family of coefficients.
-/

public section

open Ideal Filter

variable {ι A B : Type*} [CommRing A] [CommRing B] [Algebra A B] {I : Ideal A}
  {φ : A ≃+* A} {d e : A}

/-- For a weakly regular pair `d, p`, division by `d` on its image is continuous for
the `(p,d)`-adic topology. -/
theorem RingTheory.Sequence.IsWeaklyRegular.exists_pow_mem_of_mul_mem {p : A}
    (h : RingTheory.Sequence.IsWeaklyRegular A [d, p]) (k : ℕ) :
    ∃ l : ℕ, ∀ a, d * a ∈ span {p, d} ^ l → a ∈ span {p, d} ^ k := by
  refine ⟨k + (k + 1), fun a ha ↦ ?_⟩
  obtain ⟨b, c, he⟩ := mem_span_pair.mp (span_pair_pow_add_le_span_pow_pair p d k (k + 1) ha)
  have hr := h.isSMulRegular_quotient_pow_smul_top k
  rw [Ideal.smul_eq_mul, Ideal.mul_top, span_singleton_pow,
    isSMulRegular_quotient_iff_mem_of_smul_mem] at hr
  have hc : a - c * d ^ k ∈ span {p ^ k} := hr _ <| mem_span_singleton'.mpr ⟨b, by
    rw [smul_eq_mul, mul_sub, ← he, pow_succ]
    ring⟩
  apply span_pow_pair_le_span_pair_pow p d k
  rw [← sub_add_cancel a (c * d ^ k)]
  exact add_mem ((span_singleton_le_iff_mem _).mpr (subset_span (by simp)) hc)
    (mul_mem_left _ _ (subset_span (by simp)))

/-- In a two-generator ideal, a power congruence for the second generator guarantees
continuity of the inverse automorphism. -/
theorem Ideal.span_pair_pow_le_map_of_sub_mem {p : A} {r : ℕ} {φ : A →+* A}
    (hp : φ p = p) (hd : d ^ r - φ d ∈ span {p}) :
    span {p, d} ^ (1 + r) ≤ (span {p, d}).map φ := by
  refine (span_pair_pow_add_le_span_pow_pair p d 1 r).trans ?_
  rw [pow_one, Ideal.map_span, Set.image_pair, hp]
  have h : p ∈ span {p, φ d} := subset_span (by simp)
  have hd' := (span_singleton_le_iff_mem _).mpr h hd
  rw [span_insert, sup_le_iff, span_singleton_le_iff_mem, span_singleton_le_iff_mem]
  have hf : φ d ∈ span {p, φ d} := subset_span (by simp)
  exact ⟨h, (Submodule.sub_mem_iff_left _ hf).mp hd'⟩

namespace TauCeti.Prismatic.Nygaard

variable [IsHausdorff I A] (c : AdicBasis ι I B) {Φ : B →+* B}
  (hφ : ∀ a, Φ (algebraMap A B a) = algebraMap A B (φ a))
  {σ : Equiv.Perm ι} {w : ι → ℕ}

include hφ in
/-- The diagonal formula on the basis determines all coordinates, even for
infinite sums. Untwisting by the inverse automorphism gives a linear map. -/
theorem coord_map_of_perm {m : ι → A} (hΦ : ∀ i, Φ (c.b i) = m i • c.b (σ i))
    (x : B) (i : ι) :
    c.coord (σ i) (Φ x) = m i * φ (c.coord i x) := by
  let f : B →ₗ[A] A :=
    { toFun := fun y ↦ φ.symm (c.coord (σ i) (Φ y))
      map_add' := by intros; simp only [map_add]
      map_smul' := by
        intro a y
        have h : Φ (a • y) = φ a • Φ y := by rw [Algebra.smul_def, map_mul, hφ, Algebra.smul_def]
        simp only [h, map_smul, smul_eq_mul, map_mul, RingEquiv.symm_apply_apply,
          RingHom.id_apply] }
  have hf : f = φ.symm (m i) • c.coord i := by
    refine c.linearMap_ext fun j ↦ ?_
    change φ.symm (c.coord (σ i) (Φ (c.b j))) = φ.symm (m i) * c.coord i (c.b j)
    by_cases hij : i = j
    · subst j
      simp [hΦ]
    · simp [hΦ, c.coord_b_ne hij, c.coord_b_ne (σ.injective.ne hij)]
  have he : φ.symm (c.coord (σ i) (Φ x)) = φ.symm (m i) * c.coord i x :=
    LinearMap.congr_fun hf x
  simpa only [RingEquiv.apply_symm_apply, map_mul] using congrArg φ he

variable (hdiv : ∀ k : ℕ, ∃ l : ℕ, ∀ a, d * a ∈ I ^ l → a ∈ I ^ k)

include hdiv in
private theorem isLeftRegular_of_division : IsLeftRegular d := by
  refine fun x y h ↦
    (IsHausdorff.eq_iff_smodEq (I := I)).mpr fun k ↦ ?_
  obtain ⟨l, hl⟩ := hdiv k
  rw [SModEq.sub_mem, Ideal.smul_eq_mul, Ideal.mul_top]
  apply hl
  change d * x = d * y at h
  rw [mul_sub, h, sub_self]
  exact zero_mem _

omit [IsHausdorff I A]

variable [IsAdicComplete I B]

include hdiv in
private theorem pow_division_continuous (n k : ℕ) :
    ∃ l : ℕ, ∀ a, d ^ n * a ∈ I ^ l → a ∈ I ^ k := by
  induction n with
  | zero => exact ⟨k, by simp⟩
  | succ n ih =>
    obtain ⟨j, hj⟩ := ih
    obtain ⟨l, hl⟩ := hdiv j
    exact ⟨l, fun a ha ↦ hj a (hl _ (by rwa [← mul_assoc, ← pow_succ']))⟩

include hdiv in
private theorem pow_dvd_iff_coord (n : ℕ) (x : B) :
    algebraMap A B d ^ n ∣ x ↔ ∀ i, d ^ n ∣ c.coord i x := by
  rw [← map_pow, dvd_def, ← c.exists_mul_coord_iff (pow_division_continuous hdiv n)
    (fun _ ↦ d ^ n) (fun _ ↦ dvd_refl _) x]
  refine exists_congr fun y ↦ ?_
  rw [← Algebra.smul_def]
  exact ⟨fun h i ↦ by rw [h, map_smul, smul_eq_mul],
    fun h ↦ c.eq_of_forall_coord_eq fun i ↦ by rw [h, map_smul, smul_eq_mul]⟩

private theorem pow_dvd_mul_iff {M : Type*} [Monoid M] {d : M}
    (hd : IsLeftRegular d) (x : M) (n k : ℕ) :
    d ^ n ∣ d ^ k * x ↔ d ^ (n - k) ∣ x := by
  rcases le_total k n with h | h
  · have he : d ^ n = d ^ k * d ^ (n - k) := by rw [← pow_add, Nat.add_sub_of_le h]
    rw [he, (hd.pow k).dvd_cancel_left]
  · rw [Nat.sub_eq_zero_of_le h, pow_zero]
    exact iff_of_true (dvd_mul_of_dvd_left (pow_dvd_pow d h) x) (one_dvd x)

variable (hΦ : ∀ i, ∃ u : Aˣ, Φ (c.b i) = ((u : A) * d ^ w i) • c.b (σ i))

include hφ hΦ hdiv in
/-- Bhatt–Scholze, Lemma 12.7 (1) for a weighted permutation of a topological basis.
Here `φ e = d` and subtraction of weights is truncated at zero. -/
theorem mem_fil_iff_forall_coord (he : φ e = d) {x : B} {n : ℕ} :
    x ∈ fil Φ (span {algebraMap A B d}) n ↔ ∀ i, e ^ (n - w i) ∣ c.coord i x := by
  choose u hu using hΦ
  rw [mem_fil_span_singleton_iff, pow_dvd_iff_coord c hdiv, σ.surjective.forall]
  refine forall_congr' fun i ↦ ?_
  have := c.isAdicComplete_base i
  rw [coord_map_of_perm c hφ hu, mul_assoc, (u i).isUnit.dvd_mul_left,
    pow_dvd_mul_iff (isLeftRegular_of_division hdiv), ← he, ← map_pow, map_dvd_iff]

include hdiv in
private theorem division_continuous_of_map {r : ℕ} (he : φ e = d)
    (hle : I.map φ ≤ I) (hinv : I ^ r ≤ I.map φ) (k : ℕ) :
    ∃ l : ℕ, ∀ a, e * a ∈ I ^ l → a ∈ I ^ k := by
  obtain ⟨l, hl⟩ := hdiv (r * k)
  refine ⟨l, fun a ha ↦ ?_⟩
  have hh : d * φ a ∈ I ^ l := by
    have hm := mem_map_of_mem φ.toRingHom ha
    rw [Ideal.map_pow, map_mul, show φ.toRingHom e = d from he] at hm
    exact Ideal.pow_right_mono hle l hm
  have hm := hl (φ a) hh
  rw [pow_mul] at hm
  rw [← comap_map_of_bijective φ.toRingHom φ.bijective (I := I ^ k), Ideal.mem_comap,
    Ideal.map_pow]
  exact Ideal.pow_right_mono hinv k hm

include hφ hΦ hdiv in
/-- If the coefficient automorphism is adically bicontinuous, the Nygaard step
is the completed weighted direct sum. The divided coefficients are themselves
the coordinates of a unique vector. -/
theorem mem_fil_iff_existsUnique_coord {r : ℕ} (he : φ e = d)
    (hle : I.map φ ≤ I) (hinv : I ^ r ≤ I.map φ) {x : B} {n : ℕ} :
    x ∈ fil Φ (span {algebraMap A B d}) n ↔
      ∃! y, ∀ i, c.coord i x = e ^ (n - w i) * c.coord i y := by
  have he' := division_continuous_of_map hdiv he hle hinv
  rw [mem_fil_iff_forall_coord c hφ hdiv hΦ he,
    ← c.exists_mul_coord_iff (pow_division_continuous he' n)
      (fun i ↦ e ^ (n - w i)) (fun i ↦ pow_dvd_pow e (Nat.sub_le _ _)) x]
  refine ⟨fun ⟨y, hy⟩ ↦ ⟨y, hy, fun z hz ↦ c.eq_of_forall_coord_eq fun i ↦ ?_⟩,
    fun h ↦ h.exists⟩
  have := c.isAdicComplete_base i
  exact ((isLeftRegular_of_division he').pow (n - w i)) ((hz i).symm.trans (hy i))

/-- The inverse automorphism preserves adically vanishing families. Reindexing
and multiplying by arbitrary scalars leaves them adically vanishing as well. -/
private theorem exists_coord_map_symm {r : ℕ} (hinv : I ^ r ≤ I.map φ)
    (σ : Equiv.Perm ι) (a : ι → A) (y : B) :
    ∃ x : B, ∀ i, φ (c.coord i x) = a i * c.coord (σ i) y := by
  let b (i : ι) := φ.symm (a i * c.coord (σ i) y)
  have hb (n : ℕ) : ∀ᶠ i in cofinite, b i ∈ I ^ n := by
    have h : I ^ (r * n) ≤ (I ^ n).map φ := by
      rw [pow_mul, Ideal.map_pow]
      exact Ideal.pow_right_mono hinv n
    refine (σ.injective.tendsto_cofinite.eventually
      (c.eventually_coord_mem_pow y (r * n))).mono fun i hi ↦ ?_
    rw [← comap_map_of_bijective φ.toRingHom φ.bijective (I := I ^ n), Ideal.mem_comap,
      show φ.toRingHom (b i) = _ from φ.apply_symm_apply (a i * c.coord (σ i) y)]
    exact h (mul_mem_left _ _ hi)
  obtain ⟨x, hx, -⟩ := c.existsUnique_of_eventually_mem_pow b hb
  exact ⟨x, fun i ↦ by simp only [hx, b, φ.apply_symm_apply]⟩

private theorem eq_of_le_weight {M : Type*} [CommMonoid M] {d : M}
    (n k : ℕ) (hk : k ≤ n) (u : Mˣ) (z : M) :
    (u : M) * d ^ k * ((↑u⁻¹ * d ^ (n - k)) * z) = d ^ n * z := by
  rw [← mul_assoc, mul_mul_mul_comm (u : M) _ (↑u⁻¹ : M), Units.mul_inv, one_mul, ← pow_add,
    Nat.add_sub_of_le hk]

include hφ hΦ hdiv in
/-- Bhatt–Scholze, Lemma 12.7 (2) for a weighted permutation of a topological basis.
The image of graded divided Frobenius consists of the classes whose only possibly
nonzero coordinates modulo `d` are those indexed by `σ i` with `w i ≤ n`. -/
theorem mk_mem_range_grDividedFrobenius_iff_forall_coord {r : ℕ} (hinv : I ^ r ≤ I.map φ)
    (hdB : IsRegular (algebraMap A B d)) {n : ℕ} {y : B} :
    Ideal.Quotient.mk _ y ∈ Set.range (grDividedFrobenius Φ hdB n) ↔
      ∀ i, n < w i → d ∣ c.coord (σ i) y := by
  choose u hu using hΦ
  have he (x : B) : algebraMap A B d ^ n * y - Φ x ∈ span {algebraMap A B d} ^ (n + 1) ↔
      ∀ i, d ^ (n + 1) ∣ d ^ n * c.coord (σ i) y - ↑(u i) * d ^ w i * φ (c.coord i x) := by
    rw [span_singleton_pow, mem_span_singleton, pow_dvd_iff_coord c hdiv, σ.surjective.forall]
    refine forall_congr' fun i ↦ ?_
    have := c.isAdicComplete_base i
    rw [map_sub, ← map_pow, ← Algebra.smul_def, map_smul, smul_eq_mul, coord_map_of_perm c hφ hu]
  have hw (i : ι) (hi : n < w i) (x : B) :
      d ^ (n + 1) ∣ (u i : A) * d ^ w i * φ (c.coord i x) :=
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow d hi) _) _
  rw [mk_mem_range_grDividedFrobenius_iff]
  constructor
  · rintro ⟨x, hx⟩ i hi
    have := c.isAdicComplete_base i
    have h := dvd_add ((he x).mp hx i) (hw i hi x)
    rw [sub_add_cancel, pow_succ, ((isLeftRegular_of_division hdiv).pow n).dvd_cancel_left] at h
    exact h
  · intro hy
    obtain ⟨x, hx⟩ := exists_coord_map_symm c hinv σ (fun i ↦
      (↑(u i)⁻¹ : A) * d ^ (n - w i)) y
    refine ⟨x, (he x).mpr fun i ↦ ?_⟩
    rcases lt_or_ge n (w i) with hi | hi
    · exact dvd_sub (by rw [pow_succ]; exact mul_dvd_mul_left _ (hy i hi)) (hw i hi x)
    · rw [hx, eq_of_le_weight n (w i) hi, sub_self]
      exact dvd_zero _

end TauCeti.Prismatic.Nygaard
