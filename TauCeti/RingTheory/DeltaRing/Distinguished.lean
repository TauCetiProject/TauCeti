/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Ideal
public import TauCeti.RingTheory.DeltaRing.Basic
import TauCeti.RingTheory.DeltaRing.Frobenius.Jacobson
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Distinguished elements of δ-rings

An element `d` of a `δ`-ring `A` is *distinguished* when `δ d` is a unit. Distinguished elements
are the generators of the ideals of oriented prisms. This file proves the basic properties of
distinguished elements from Bhatt and Scholze, *Prisms and prismatic cohomology*, §2.3, where
`rad(A)` is the Jacobson radical `Ring.jacobson A`:

* `δ`-maps preserve distinguished elements, and a distinguished `d` has `p ∈ (d, φ d)`;
* if `p ∈ rad(A)` then `p` is distinguished, as `δ p = 1 - p ^ (p - 1)`;
* if `d ∈ rad(A)`, a unit multiple of a distinguished `d` is distinguished (Lemma 2.23);
* if `f * h` is distinguished and `f ∈ rad(A)`, then `f` is distinguished, and if moreover
  `p ∈ rad(A)` then `h` is a unit (Lemma 2.24), so in a nonzero ring with `p ∈ rad(A)` no product
  of two elements of `rad(A)`, such as `p ^ 2`, is distinguished;
* if `d, p ∈ rad(A)`, then `d` is distinguished if and only if `p ∈ (d, φ d)` (Lemma 2.25);
* if `d ∈ rad(A)`, distinguishedness only depends on the ideal `(d)` (Lemma 2.25);
* for an ideal `J`, if `p ∈ rad(A)` then the elements `δ x` for `x ∈ J` generate the unit ideal if
  and only if `p ∈ J + φ(J) A`, the condition in the definition of a prism.

Lemmas 2.23 and 2.24 and the last part of Lemma 2.25 assume `p ∈ rad(A)` in the source; the
proofs here only use it to make `h` a unit, by writing `δ (x * y) = x ^ p * δ y + δ x * φ y`.

The converse in Lemma 2.25 is proved modulo every maximal ideal `m` containing `δ d`, rather than
after a completion as in the source: writing `p = a d + b φ d` gives
`p * (1 - b δ d) = c * d`, and applying `δ` and reducing modulo `m` gives `1 = 0`.

The file also proves that if `p ∈ rad(A)` and `p ∈ J + φ(J) A` for an ideal `J`, then
`p ∈ φ^r(J) A + φ^s(J) A` for all `r ≠ s`. For `J = (d)` with `d` distinguished this is a step of
Anschütz and Le Bras towards the regularity of the sequence `(φ^r(d), φ^s(d))`. They show by
induction on `r` that `φ^r(d) ≡ p u` modulo `d` for a unit `u`. For a general `J` there is no such
generator, and the proof here works modulo a maximal ideal containing the elements `a` with
`a p ∈ J + φ^k(J) A`.

## Main definitions

* `TauCeti.DeltaRing.IsDistinguished p d`: `δ d` is a unit.

## Main results

* `TauCeti.DeltaRing.IsDistinguished.map`: `δ`-maps preserve distinguished elements, and
  `TauCeti.DeltaRing.isDistinguished_map_iff`: local ones also reflect them.
* `TauCeti.DeltaRing.IsDistinguished.natCast_mem_span_frobenius`: `p ∈ (d, φ d)` for distinguished
  `d`, and `TauCeti.DeltaRing.IsDistinguished.natCast_mem_sup_map_frobenius`: `p ∈ J + φ(J) A` for
  an ideal `J` containing a distinguished element.
* `TauCeti.DeltaRing.isDistinguished_natCast_self`: `p` is distinguished when `p ∈ rad(A)`.
* `TauCeti.DeltaRing.IsDistinguished.unit_mul`: unit multiples (Lemma 2.23).
* `TauCeti.DeltaRing.IsDistinguished.of_mul_left` and
  `TauCeti.DeltaRing.IsDistinguished.isUnit_of_mul_right`: the factor lemma (Lemma 2.24).
* `TauCeti.DeltaRing.not_isDistinguished_mul` and
  `TauCeti.DeltaRing.not_isDistinguished_natCast_sq`: products of two elements of `rad(A)`, such
  as `p ^ 2`, are not distinguished when `p ∈ rad(A)` and `A` is nonzero.
* `TauCeti.DeltaRing.IsDistinguished.of_dvd`: divisors in the Jacobson radical.
* `TauCeti.DeltaRing.isDistinguished_iff_natCast_mem_span_frobenius` and
  `TauCeti.DeltaRing.isDistinguished_iff_of_span_singleton_eq`: Lemma 2.25.
* `TauCeti.DeltaRing.span_delta_image_eq_top_iff`: `δ(J)` generates the unit ideal if and only if
  `p ∈ J + φ(J) A`, and then `p ∈ J ^ p + φ(J) A`
  (`TauCeti.DeltaRing.natCast_mem_pow_sup_map_frobenius`).
* `TauCeti.DeltaRing.natCast_mem_map_frobenius_pow_sup_map_frobenius_pow`: if `p ∈ rad(A)` and
  `p ∈ J + φ(J) A`, then `p ∈ φ^r(J) A + φ^s(J) A` for `r ≠ s`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Definition 2.19, Example 2.20 (1), Lemmas 2.23–2.25.
* J. Anschütz and A.-C. Le Bras, *Prismatic Dieudonné theory*, arXiv:1907.10525, Lemma 2.1.7, whose
  proof refers to *The p-completed cyclotomic trace in degree 2*, arXiv:1907.10530, Lemmas 3.3
  and 3.6; the congruence `φ^r(d) ≡ p u` modulo `d` is Lemma 3.5 there.
-/

public section

namespace TauCeti

namespace DeltaRing

variable {p : ℕ} {A B : Type*} [CommRing A] [CommRing B] [DeltaRing p A] [DeltaRing p B]

variable (p) in
/-- An element `d` of a `δ`-ring is **distinguished** when `δ d` is a unit (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Definition 2.19). -/
def IsDistinguished (d : A) : Prop :=
  IsUnit (delta p d)

/-- Unfolding lemma for `IsDistinguished`. -/
theorem isDistinguished_iff {d : A} : IsDistinguished p d ↔ IsUnit (delta p d) :=
  Iff.rfl

/-- `δ`-maps preserve distinguished elements. -/
theorem IsDistinguished.map {f : A →+* B} (hf : IsDeltaMap p f) {d : A}
    (hd : IsDistinguished p d) : IsDistinguished p (f d) := by
  rw [isDistinguished_iff, ← hf.map_delta]
  exact (isDistinguished_iff.1 hd).map f

/-- A `δ`-map which is a local homomorphism preserves and reflects distinguished elements. -/
theorem isDistinguished_map_iff {f : A →+* B} [IsLocalHom f] (hf : IsDeltaMap p f) {d : A} :
    IsDistinguished p (f d) ↔ IsDistinguished p d := by
  rw [isDistinguished_iff, isDistinguished_iff, ← hf.map_delta, isUnit_map_iff]

variable [hp : Fact p.Prime]

/-- For `x` in the Jacobson radical, `δ (x * y) = x ^ p * δ y + δ x * φ y` is a unit if and only if
`δ x * φ y` is. -/
private theorem isUnit_delta_mul_iff {x y : A} (hxJ : x ∈ Ring.jacobson A) :
    IsUnit (delta p (x * y)) ↔ IsUnit (delta p x * frobenius p A y) := by
  have h : delta p (x * y) = delta p x * frobenius p A y + x ^ p * delta p y := by
    rw [delta_mul, frobenius_apply]
    ring
  rw [h, Ring.isUnit_add_iff_of_mem_jacobson
    (Ideal.mul_mem_right _ _ (Ideal.pow_mem_of_mem _ hxJ _ hp.out.pos))]

/-- A distinguished element `d` has `p ∈ (d, φ d)`, as `φ d = d ^ p + p * δ d`. -/
theorem IsDistinguished.natCast_mem_span_frobenius {d : A} (hd : IsDistinguished p d) :
    (p : A) ∈ Ideal.span {d, frobenius p A d} := by
  obtain ⟨u, hu⟩ := isDistinguished_iff.1 hd
  have hdp : d ^ (p - 1) * d = d ^ p := pow_sub_one_mul hp.out.ne_zero d
  have hv : (↑u⁻¹ : A) * delta p d = 1 := by rw [← hu, Units.inv_mul]
  refine Ideal.mem_span_pair.2 ⟨-(↑u⁻¹ * d ^ (p - 1)), ↑u⁻¹, ?_⟩
  rw [frobenius_apply]
  linear_combination (-(↑u⁻¹ : A)) * hdp + (p : A) * hv

/-- An ideal `J` containing a distinguished element satisfies `p ∈ J + φ(J) A`. -/
theorem IsDistinguished.natCast_mem_sup_map_frobenius {J : Ideal A} {d : A}
    (hd : IsDistinguished p d) (hdJ : d ∈ J) : (p : A) ∈ J ⊔ J.map (frobenius p A) := by
  have h := hd.natCast_mem_span_frobenius
  rw [Ideal.span_insert] at h
  exact sup_le_sup ((Ideal.span_singleton_le_iff_mem _).2 hdJ)
    ((Ideal.span_singleton_le_iff_mem _).2 (Ideal.mem_map_of_mem _ hdJ)) h

/-- If `p` lies in the Jacobson radical, then `p` is distinguished: `δ p = 1 - p ^ (p - 1)`
(Bhatt and Scholze, *Prisms and prismatic cohomology*, Example 2.20 (1)). -/
theorem isDistinguished_natCast_self (hpJ : (p : A) ∈ Ring.jacobson A) :
    IsDistinguished p (p : A) := by
  rw [isDistinguished_iff, delta_natCast_self, sub_eq_add_neg,
    Ring.isUnit_add_iff_of_mem_jacobson (neg_mem (Ideal.pow_mem_of_mem _ hpJ _
      (Nat.sub_pos_of_lt hp.out.one_lt)))]
  exact isUnit_one

/-- **Unit multiples of distinguished elements.** If `d` is distinguished and lies in the Jacobson
radical, then `u * d` is distinguished for every unit `u` (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Lemma 2.23, which also assumes `p` in the Jacobson radical). -/
theorem IsDistinguished.unit_mul {d u : A} (hd : IsDistinguished p d) (hu : IsUnit u)
    (hdJ : d ∈ Ring.jacobson A) : IsDistinguished p (u * d) := by
  rw [mul_comm, isDistinguished_iff, isUnit_delta_mul_iff hdJ]
  exact (isDistinguished_iff.1 hd).mul (hu.map (frobenius p A))

/-- **The factor lemma, distinguished factor.** If `f * h` is distinguished and `f` lies in the
Jacobson radical, then `f` is distinguished (Bhatt and Scholze, *Prisms and prismatic cohomology*,
Lemma 2.24, which also assumes `p` in the Jacobson radical). -/
theorem IsDistinguished.of_mul_left {f h : A} (hd : IsDistinguished p (f * h))
    (hfJ : f ∈ Ring.jacobson A) : IsDistinguished p f :=
  isDistinguished_iff.2
    (isUnit_of_mul_isUnit_left ((isUnit_delta_mul_iff hfJ).1 (isDistinguished_iff.1 hd)))

/-- **The factor lemma, unit factor.** If `f * h` is distinguished and `f` and `p` lie in the
Jacobson radical, then `h` is a unit (Bhatt and Scholze, *Prisms and prismatic cohomology*,
Lemma 2.24). -/
theorem IsDistinguished.isUnit_of_mul_right {f h : A} (hd : IsDistinguished p (f * h))
    (hfJ : f ∈ Ring.jacobson A) (hpJ : (p : A) ∈ Ring.jacobson A) : IsUnit h := by
  have hφ := isUnit_of_mul_isUnit_right ((isUnit_delta_mul_iff hfJ).1 (isDistinguished_iff.1 hd))
  exact ((isFrobeniusLift_frobenius p A).isUnit_map_iff (RingHom.id A) hpJ h).mp hφ

/-- If `p` lies in the Jacobson radical of a nonzero `δ`-ring, then a product of two elements of
the Jacobson radical is not distinguished. -/
theorem not_isDistinguished_mul [Nontrivial A] {f h : A} (hfJ : f ∈ Ring.jacobson A)
    (hhJ : h ∈ Ring.jacobson A) (hpJ : (p : A) ∈ Ring.jacobson A) :
    ¬ IsDistinguished p (f * h) := fun hd =>
  (Ring.jacobson_lt_top A).ne (Ideal.eq_top_of_isUnit_mem _ hhJ (hd.isUnit_of_mul_right hfJ hpJ))

/-- If `p` lies in the Jacobson radical of a nonzero `δ`-ring, then `p ^ 2` is not
distinguished. -/
theorem not_isDistinguished_natCast_sq [Nontrivial A] (hpJ : (p : A) ∈ Ring.jacobson A) :
    ¬ IsDistinguished p ((p : A) ^ 2) := by
  rw [sq]
  exact not_isDistinguished_mul hpJ hpJ hpJ

/-- A divisor in the Jacobson radical of a distinguished element is distinguished. -/
theorem IsDistinguished.of_dvd {d e : A} (hd : IsDistinguished p d) (hed : e ∣ d)
    (heJ : e ∈ Ring.jacobson A) : IsDistinguished p e := by
  obtain ⟨x, rfl⟩ := hed
  exact hd.of_mul_left heJ

/-- If `p ∈ (d, φ d)` and `d` and `p` lie in the Jacobson radical, then `δ d` lies in no maximal
ideal. -/
private theorem delta_notMem_of_natCast_mem_span {d : A}
    (hspan : (p : A) ∈ Ideal.span {d, frobenius p A d}) (hdJ : d ∈ Ring.jacobson A)
    (hpJ : (p : A) ∈ Ring.jacobson A) (m : Ideal A) [hm : m.IsMaximal] : delta p d ∉ m := by
  intro hδ
  obtain ⟨a, b, hab⟩ := Ideal.mem_span_pair.1 hspan
  rw [frobenius_apply] at hab
  have hdp : d ^ (p - 1) * d = d ^ p := pow_sub_one_mul hp.out.ne_zero d
  have h1 : (p : A) * (1 - b * delta p d) = (a + b * d ^ (p - 1)) * d := by
    linear_combination -hab - b * hdp
  have hpm : (p : A) ∈ m := Ring.jacobson_le_of_isMaximal m hpJ
  have hdm : d ∈ m := Ring.jacobson_le_of_isMaximal m hdJ
  have hw : 1 - b * delta p d ∉ m := fun h =>
    hm.ne_top ((Ideal.eq_top_iff_one m).2 (by simpa using m.add_mem h (m.mul_mem_left b hδ)))
  refine delta_natCast_mul_notMem hm.isPrime.isRadical hpm hw ?_
  rw [h1, delta_mul]
  exact m.add_mem (m.add_mem (m.mul_mem_left _ hδ)
    (m.mul_mem_right _ (m.pow_mem_of_mem hdm _ hp.out.pos))) (m.mul_mem_left _ hδ)

/-- **Distinguished elements in the Jacobson radical.** If `d` and `p` lie in the Jacobson
radical, then `d` is distinguished if and only if `p ∈ (d, φ d)` (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Lemma 2.25). -/
theorem isDistinguished_iff_natCast_mem_span_frobenius {d : A} (hdJ : d ∈ Ring.jacobson A)
    (hpJ : (p : A) ∈ Ring.jacobson A) :
    IsDistinguished p d ↔ (p : A) ∈ Ideal.span {d, frobenius p A d} := by
  refine ⟨IsDistinguished.natCast_mem_span_frobenius, fun hspan => ?_⟩
  by_contra hd
  rw [isDistinguished_iff] at hd
  obtain ⟨m, hm, hδ⟩ := exists_max_ideal_of_mem_nonunits hd
  exact delta_notMem_of_natCast_mem_span hspan hdJ hpJ m hδ

/-- **Distinguishedness depends only on the ideal.** If `(d) = (e)` and `d` lies in the Jacobson
radical, then `d` is distinguished if and only if `e` is (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Lemma 2.25, which also assumes `p` in the Jacobson radical). -/
theorem isDistinguished_iff_of_span_singleton_eq {d e : A}
    (hde : Ideal.span {d} = Ideal.span {e}) (hdJ : d ∈ Ring.jacobson A) :
    IsDistinguished p d ↔ IsDistinguished p e := by
  have hed : e ∣ d := Ideal.span_singleton_le_span_singleton.1 hde.le
  have hde' : d ∣ e := Ideal.span_singleton_le_span_singleton.1 hde.ge
  have heJ : e ∈ Ring.jacobson A := by
    obtain ⟨x, rfl⟩ := hde'
    exact Ideal.mul_mem_right _ _ hdJ
  exact ⟨fun h => h.of_dvd hed heJ, fun h => h.of_dvd hde' hdJ⟩

section Ideal

open Ideal

variable {J : Ideal A}

/-- If the elements `δ x` for `x ∈ J` generate the unit ideal, then `p ∈ J ^ p + φ(J) A`, because
`p * δ x = φ x - x ^ p`. -/
theorem natCast_mem_pow_sup_map_frobenius (h : span (delta p '' (J : Set A)) = ⊤) :
    (p : A) ∈ J ^ p ⊔ J.map (frobenius p A) := by
  have hle : span (delta p '' (J : Set A)) ≤ (J ^ p ⊔ J.map (frobenius p A)).colon {(p : A)} := by
    rw [span_le]
    rintro _ ⟨x, hx, rfl⟩
    refine Submodule.mem_colon_singleton.mpr ?_
    rw [smul_eq_mul, show delta p x * (p : A) = -x ^ p + frobenius p A x by
      rw [frobenius_apply]; ring]
    exact add_mem (Ideal.mem_sup_left (neg_mem (pow_mem_pow hx p)))
      (Ideal.mem_sup_right (mem_map_of_mem _ hx))
  exact Set.singleton_subset_iff.mp
    (Submodule.colon_eq_top_iff_subset.mp (top_le_iff.mp (h ▸ hle)))

/-- **The prism condition in terms of `δ`.** Let `J` be an ideal of a `δ`-ring with `p` in the
Jacobson radical. The elements `δ x` for `x ∈ J` generate the unit ideal if and only if
`p ∈ J + φ(J) A`. For `J = (d)` with `d` in the Jacobson radical this is
`isDistinguished_iff_natCast_mem_span_frobenius`. -/
theorem span_delta_image_eq_top_iff (hpJ : (p : A) ∈ Ring.jacobson A) :
    span (delta p '' (J : Set A)) = ⊤ ↔ (p : A) ∈ J ⊔ J.map (frobenius p A) := by
  have hle : J ^ p ⊔ J.map (frobenius p A) ≤ J ⊔ J.map (frobenius p A) :=
    sup_le ((pow_le_self hp.out.ne_zero).trans le_sup_left) le_sup_right
  refine ⟨fun h ↦ hle (natCast_mem_pow_sup_map_frobenius h), fun hJ ↦ ?_⟩
  by_contra hne
  obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hne
  have hpm := Ring.jacobson_le_of_isMaximal m hpJ
  have hδ : ∀ x ∈ J, delta p x ∈ m := fun x hx ↦ hle (subset_span ⟨x, hx, rfl⟩)
  -- As `φ x = x ^ p + p * δ x`, the element `p` has the form `a + p * v` with `a ∈ J` and `v ∈ m`.
  have hmap : J ⊔ J.map (frobenius p A) ≤ J ⊔ span {(p : A)} * m := by
    refine sup_le le_sup_left (map_le_iff_le_comap.mpr fun x hx ↦ ?_)
    rw [mem_comap, frobenius_apply]
    exact add_mem (Ideal.mem_sup_left (J.pow_mem_of_mem hx p hp.out.pos))
      (Ideal.mem_sup_right (mul_mem_mul (mem_span_singleton_self _) (hδ x hx)))
  obtain ⟨a, ha, y, hy, hay⟩ := Submodule.mem_sup.mp (hmap hJ)
  obtain ⟨v, hv, rfl⟩ := mem_span_singleton_mul.mp hy
  -- So `δ (p * (1 - v)) = δ a ∈ m`, although `1 - v ∉ m`.
  refine delta_natCast_mul_notMem hm.isPrime.isRadical hpm (w := 1 - v) (fun h ↦ ?_) ?_
  · exact hm.ne_top ((eq_top_iff_one _).mpr (by simpa using add_mem h hv))
  · rw [show (p : A) * (1 - v) = a by linear_combination -hay]
    exact hδ a ha

/-- Let `J` be an ideal of a `δ`-ring with `p` in the Jacobson radical. If `p ∈ J + φ(J) A`, then
`p ∈ J + φ^k(J) A` for every `k > 0`. For `J = (d)` with `d` distinguished this follows from the
congruence `φ^k(d) ≡ p u` modulo `d`, for a unit `u`, of Anschütz and Le Bras (*The p-completed
cyclotomic trace in degree 2*, Lemma 3.5); the proof here is different, and works modulo a maximal
ideal. -/
theorem natCast_mem_sup_map_frobenius_pow (hpJ : (p : A) ∈ Ring.jacobson A)
    (hJ : (p : A) ∈ J ⊔ J.map (frobenius p A)) {k : ℕ} (hk : 0 < k) :
    (p : A) ∈ J ⊔ J.map (frobenius p A ^ k) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_one.mpr hk
  suffices h : (J ⊔ J.map (frobenius p A ^ (k + 1))).colon {(p : A)} = ⊤ from
    Set.singleton_subset_iff.mp (Submodule.colon_eq_top_iff_subset.mp h)
  -- Otherwise this colon ideal lies in a maximal ideal `m`, and we show `δ(J) ⊆ m`.
  by_contra hT
  obtain ⟨m, hm, hle⟩ := exists_le_maximal _ hT
  have hpm := Ring.jacobson_le_of_isMaximal m hpJ
  refine hm.ne_top (top_le_iff.mp
    (((span_delta_image_eq_top_iff hpJ).mpr hJ).ge.trans (span_le.mpr ?_)))
  rintro _ ⟨x, hx, rfl⟩
  rw [SetLike.mem_coe, ← frobenius_pow_mem_iff_of_natCast_mem hm.isPrime.isRadical hpm k]
  -- Write `φ^k(x) = x ^ p ^ k + c p`. Modulo `J`, `φ^(k + 1)(x) = φ^k(x) ^ p + p φ^k(δ x)` is `p`
  -- times `φ^k(δ x) + c ^ p p ^ (p - 1)`.
  have hmod := (isFrobeniusLift_frobenius p A).mk_pow_apply k x
  rw [← map_pow, Ideal.Quotient.eq] at hmod
  obtain ⟨c, hc⟩ := mem_span_singleton'.mp hmod
  obtain ⟨e, he⟩ := sub_dvd_pow_sub_pow ((frobenius p A ^ k) x) (c * p) p
  have hsucc : (frobenius p A ^ (k + 1)) x =
      (frobenius p A ^ k) x ^ p + p * (frobenius p A ^ k) (delta p x) := by
    simp only [pow_succ, RingHom.mul_def, RingHom.comp_apply, frobenius_apply, map_add, map_pow,
      map_mul, map_natCast]
  have hpow : (p : A) ^ (p - 1) * p = (p : A) ^ p := pow_sub_one_mul hp.out.ne_zero _
  have hmem : (frobenius p A ^ k) (delta p x) + c ^ p * (p : A) ^ (p - 1) ∈ m := by
    refine hle (Submodule.mem_colon_singleton.mpr ?_)
    have heq : ((frobenius p A ^ k) (delta p x) + c ^ p * (p : A) ^ (p - 1)) • (p : A) =
        (frobenius p A ^ (k + 1)) x - x ^ p ^ k * e := by
      rw [smul_eq_mul]
      linear_combination c ^ p * hpow - hsucc - he + e * hc
    rw [heq]
    exact sub_mem (Ideal.mem_sup_right (mem_map_of_mem _ hx))
      (Ideal.mem_sup_left (mul_mem_right _ _ (J.pow_mem_of_mem hx _ (pow_pos hp.out.pos k))))
  exact (add_mem_cancel_right (m.mul_mem_left _
    (m.pow_mem_of_mem hpm _ (Nat.sub_pos_of_lt hp.out.one_lt)))).mp hmem

/-- Let `J` be an ideal of a `δ`-ring with `p` in the Jacobson radical. If `p ∈ J + φ(J) A`, then
`p ∈ φ^r(J) A + φ^s(J) A` for all `r ≠ s`. For `J = (d)` with `d` distinguished this is a step in
the proof of Anschütz and Le Bras, *Prismatic Dieudonné theory*, Lemma 2.1.7. -/
theorem natCast_mem_map_frobenius_pow_sup_map_frobenius_pow (hpJ : (p : A) ∈ Ring.jacobson A)
    (hJ : (p : A) ∈ J ⊔ J.map (frobenius p A)) {r s : ℕ} (hrs : r ≠ s) :
    (p : A) ∈ J.map (frobenius p A ^ r) ⊔ J.map (frobenius p A ^ s) := by
  wlog h : r < s generalizing r s
  · rw [sup_comm]
    exact this hrs.symm (hrs.symm.lt_of_le (not_lt.mp h))
  have hmem := mem_map_of_mem (frobenius p A ^ r)
    (natCast_mem_sup_map_frobenius_pow hpJ hJ (Nat.sub_pos_of_lt h))
  rwa [map_natCast, Ideal.map_sup, Ideal.map_map, ← RingHom.mul_def, ← pow_add,
    Nat.add_sub_cancel' h.le] at hmem

end Ideal

end DeltaRing

end TauCeti
