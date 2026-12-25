/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Almost.Algebra
public import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.Nakayama

/-!
# Tight henselian pairs of almost algebras

Let `S = (V, m)` be a basic setup and `A` an almost `V`-algebra. An ideal of `A` is represented by
an ideal `I` of the ring `A_*` of almost elements, and two ideals of `A_*` represent the same ideal
of `A` when they have the same saturation `{x | m • x ⊆ I}`. This file defines tight ideals, the
Jacobson radical and henselian pairs in these terms, and proves that idempotents lift uniquely along
a tight henselian pair: this is how decompositions of an almost algebra modulo a tight ideal are
lifted.

## Main definitions

* `TauCeti.Almost.Algebra.idealElements`: the saturation of an ideal `I` of `A_*`, that is the
  almost elements `x` with `ε • x ∈ I` for all `ε ∈ m`.
* `TauCeti.Almost.Algebra.quotient` and `TauCeti.Almost.Algebra.toQuotient`: the almost algebra
  `A / I` and the projection `A ⟶ A / I`.
* `TauCeti.Almost.Algebra.IsTight`: some power of `I` lies in `m₀ A` for a finitely generated ideal
  `m₀ ≤ m`.
* `TauCeti.Almost.Algebra.jacobson`: the Jacobson radical of `A`.
* `TauCeti.Almost.Algebra.IsHenselianPair`: the pair `(A, I)` is henselian.

## Main results

* `TauCeti.Almost.Algebra.elements_map_toQuotient_eq_zero_iff`: the kernel of `A_* → (A / I)_*` is
  the saturation of `I`.
* `TauCeti.Almost.Algebra.isHenselianPair_iff`: `(A, I)` is henselian iff the pair of `A_*` and
  `m` times the saturation of `I` is henselian.
* `TauCeti.Almost.Algebra.IsHenselianPair.bijOn_isIdempotentElem`: if `(A, I)` is a henselian pair
  and `I` is tight, then `A_* → (A / I)_*` is a bijection on idempotents.

## Implementation notes

The map `A_* → (A / I)_*` is not surjective in general, so an idempotent `e` of `(A / I)_*` is first
known only through the lifts `a` of its multiples `ε • e`, for `ε ∈ m`. The private part of the file
works with the submodule of `V × A_*` of such pairs `(ε, a)`, and measures by an ideal `L` how far
it is from the graph of an idempotent (`IsIdempotentGraph`). The ideal `L` is made smaller in steps:
to a power of `m I` by the polynomial `3 X ^ 2 - 2 X ^ 3`, and then to zero by one Newton step for
each generator of `m₀`.

## References

* O. Gabber, L. Ramero, *Almost ring theory*, Lecture Notes in Mathematics 1800, §5.1,
  Definitions 5.1.1, 5.1.5 and 5.1.8, and Proposition 5.1.17.
-/

public section

universe u

open CategoryTheory Polynomial

namespace TauCeti.Almost

/-! ### Idempotents known through the lifts of their multiples -/

section Core

variable {V R B : Type*} [CommRing V] [CommRing R] [_root_.Algebra V R] [CommRing B]
  [_root_.Algebra V B]

/-- The pairs `(ε, a)` such that `a` lifts `ε • e` along `φ`. -/
private def liftGraph (φ : R →ₐ[V] B) (e : B) : Submodule V (V × R) :=
  LinearMap.ker (φ.toLinearMap ∘ₗ LinearMap.snd V V R -
    LinearMap.toSpanSingleton V B e ∘ₗ LinearMap.fst V V R)

/-- The defining equation `φ a = ε • e` of the pairs in `liftGraph φ e`. -/
private theorem mem_liftGraph {φ : R →ₐ[V] B} {e : B} {p : V × R} :
    p ∈ liftGraph φ e ↔ φ p.2 = p.1 • e := by
  simp [liftGraph, sub_eq_zero]

/-- The submodule `Γ` of `V × R` consists, modulo `L`, of the pairs `(ε, ε • e)` for an idempotent
`e`, and its first components contain `m`. -/
private structure IsIdempotentGraph (m : Ideal V) (L : Ideal R) (Γ : Submodule V (V × R)) :
    Prop where
  le_map : m ≤ Γ.map (LinearMap.fst V V R)
  mul_mem : ∀ p ∈ Γ, ∀ q ∈ Γ, p.2 * (algebraMap V R q.1 - q.2) ∈ L

/-- An idempotent graph modulo `L` is one modulo each larger ideal. -/
private theorem IsIdempotentGraph.mono {m : Ideal V} {L L' : Ideal R} {Γ : Submodule V (V × R)}
    (h : IsIdempotentGraph m L Γ) (hL : L ≤ L') : IsIdempotentGraph m L' Γ :=
  ⟨h.le_map, fun p hp q hq ↦ hL (h.mul_mem p hp q hq)⟩

/-- The homogeneous and polarized form of the polynomial `3 X ^ 2 - 2 X ^ 3`: from lifts `aᵢ` of
`εᵢ • e`, for `i = 1, 2, 3`, it makes a lift of `(ε₁ * ε₂ * ε₃) • e`. -/
private def cubic (p₁ p₂ p₃ : V × R) : V × R :=
  (p₁.1 * p₂.1 * p₃.1, p₁.2 * p₂.2 * algebraMap V R p₃.1 +
    p₁.2 * p₃.2 * (algebraMap V R p₂.1 - p₂.2) + p₂.2 * p₃.2 * (algebraMap V R p₁.1 - p₁.2))

/-- `cubic` makes lifts of multiples of an idempotent from three such lifts. -/
private theorem cubic_mem_liftGraph {φ : R →ₐ[V] B} {e : B} (he : IsIdempotentElem e)
    {p₁ p₂ p₃ : V × R} (h₁ : p₁ ∈ liftGraph φ e) (h₂ : p₂ ∈ liftGraph φ e)
    (h₃ : p₃ ∈ liftGraph φ e) : cubic p₁ p₂ p₃ ∈ liftGraph φ e := by
  rw [mem_liftGraph, _root_.Algebra.smul_def] at h₁ h₂ h₃ ⊢
  have he' : e * e = e := he
  simp only [cubic, map_add, map_mul, map_sub, AlgHom.commutes, h₁, h₂, h₃]
  linear_combination (algebraMap V B p₁.1 * algebraMap V B p₂.1 * algebraMap V B p₃.1) *
    (1 - 2 * e) * he'

/-- The second components `aᵢ` of the `pᵢ` occur at least twice in each term of `cubic p₁ p₂ p₃`,
and the complementary lifts `ε - a` of the `qᵢ` occur at least twice in each term of
`ε₁ * ε₂ * ε₃ - cubic q₁ q₂ q₃`. So the product lies in `L` if all products of two elements
`a * (ε - b)` do. -/
private theorem cubic_mul_sub_cubic_mem {L : Ideal R} {T : Set (V × R)}
    (hL : ∀ p ∈ T, ∀ q ∈ T, ∀ p' ∈ T, ∀ q' ∈ T, p.2 * (algebraMap V R q.1 - q.2) *
      (p'.2 * (algebraMap V R q'.1 - q'.2)) ∈ L) {p₁ p₂ p₃ q₁ q₂ q₃ : V × R} (h₁ : p₁ ∈ T)
    (h₂ : p₂ ∈ T) (h₃ : p₃ ∈ T) (k₁ : q₁ ∈ T) (k₂ : q₂ ∈ T) (k₃ : q₃ ∈ T) :
    (cubic p₁ p₂ p₃).2 * (algebraMap V R (cubic q₁ q₂ q₃).1 - (cubic q₁ q₂ q₃).2) ∈ L := by
  have h (p) (hp : p ∈ T) (p') (hp' : p' ∈ T) (q) (hq : q ∈ T) (q') (hq' : q' ∈ T) (c : R) :
      p.2 * p'.2 * ((algebraMap V R q.1 - q.2) * (algebraMap V R q'.1 - q'.2)) * c ∈ L := by
    convert L.mul_mem_right c (hL p hp q hq p' hp' q' hq') using 1
    ring
  have h' (p) (hp : p ∈ T) (p') (hp' : p' ∈ T) (c : R) : p.2 * p'.2 * c *
      (algebraMap V R (cubic q₁ q₂ q₃).1 - (cubic q₁ q₂ q₃).2) ∈ L := by
    convert L.add_mem (L.add_mem (h p hp p' hp' q₁ k₁ q₂ k₂ (c * algebraMap V R q₃.1))
      (h p hp p' hp' q₁ k₁ q₃ k₃ (c * q₂.2))) (h p hp p' hp' q₂ k₂ q₃ k₃ (c * q₁.2)) using 1
    simp only [cubic, map_mul]
    ring
  convert L.add_mem (L.add_mem (h' p₁ h₁ p₂ h₂ (algebraMap V R p₃.1))
    (h' p₁ h₁ p₃ h₃ (algebraMap V R p₂.1 - p₂.2)))
    (h' p₂ h₂ p₃ h₃ (algebraMap V R p₁.1 - p₁.2)) using 1
  simp only [cubic]
  ring

/-- If the products `a * (ε - b)` of a set of lifts have pairwise products in `L`, then `cubic`
gives lifts that are idempotent modulo `L`. -/
private theorem exists_isIdempotentGraph {m : Ideal V} (hm : IsIdempotentElem m) {L : Ideal R}
    {φ : R →ₐ[V] B} {e : B} (he : IsIdempotentElem e) {T : Set (V × R)}
    (hT : T ⊆ liftGraph φ e) (hs : m ≤ Ideal.span (Prod.fst '' T))
    (hL : ∀ p ∈ T, ∀ q ∈ T, ∀ p' ∈ T, ∀ q' ∈ T, p.2 * (algebraMap V R q.1 - q.2) *
      (p'.2 * (algebraMap V R q'.1 - q'.2)) ∈ L) :
    ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m L Γ := by
  set U : Set (V × R) := {x | ∃ p₁ ∈ T, ∃ p₂ ∈ T, ∃ p₃ ∈ T, cubic p₁ p₂ p₃ = x}
  refine ⟨Submodule.span V U, Submodule.span_le.mpr ?_, ?_, fun p hp q hq ↦ ?_⟩
  · rintro _ ⟨p₁, h₁, p₂, h₂, p₃, h₃, rfl⟩
    exact cubic_mem_liftGraph he (hT h₁) (hT h₂) (hT h₃)
  · calc m = m * m * m := by rw [hm.eq, hm.eq]
      _ ≤ Ideal.span (Prod.fst '' T) * Ideal.span (Prod.fst '' T) *
          Ideal.span (Prod.fst '' T) := Ideal.mul_mono (Ideal.mul_mono hs hs) hs
      _ ≤ _ := by
        rw [Ideal.span_mul_span, Ideal.span_mul_span, Submodule.map_span]
        refine Ideal.span_mono ?_
        rintro _ ⟨_, ⟨_, ⟨p₁, h₁, rfl⟩, _, ⟨p₂, h₂, rfl⟩, rfl⟩, _, ⟨p₃, h₃, rfl⟩, rfl⟩
        exact ⟨_, ⟨p₁, h₁, p₂, h₂, p₃, h₃, rfl⟩, rfl⟩
  · induction hp, hq using Submodule.span_induction₂ with
    | mem_mem p q hp hq =>
      obtain ⟨p₁, h₁, p₂, h₂, p₃, h₃, rfl⟩ := hp
      obtain ⟨q₁, k₁, q₂, k₂, q₃, k₃, rfl⟩ := hq
      exact cubic_mul_sub_cubic_mem hL h₁ h₂ h₃ k₁ k₂ k₃
    | zero_left => simp
    | zero_right => simp
    | add_left x y z _ _ _ hx hy => simpa [add_mul] using L.add_mem hx hy
    | add_right x y z _ _ _ hx hy =>
      convert L.add_mem hx hy using 1
      simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring
    | smul_left r x y _ _ hx => simpa using Submodule.smul_of_tower_mem L r hx
    | smul_right r x y _ _ hx =>
      convert L.mul_mem_left (algebraMap V R r) hx using 1
      rw [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, map_mul, _root_.Algebra.smul_def]
      ring

/-- A Newton step: if `a * (d - a)` is small modulo `L`, then `a` is close to an element `x` with
`x * (d - x) ∈ L`. -/
private theorem exists_sq_sub_mul_mem {J L : Ideal R} [HenselianRing R J] {d a j : R} (hj : j ∈ J)
    (ha : a * (d - a) + d ^ 5 * j ∈ L) :
    ∃ x, x * (d - x) ∈ L ∧ ∃ i ∈ J, x = a + (2 * a - d) * (d ^ 3 * i) := by
  have hjac {y : R} (hy : y ∈ J) : IsUnit (1 + y) :=
    Ideal.isUnit_of_sub_one_mem_jacobson _ (by simpa using HenselianRing.jac (I := J) hy)
  obtain ⟨u, hu⟩ := (hjac (J.mul_mem_left (4 * d ^ 3) hj)).exists_right_inv
  obtain ⟨w, hw, hwJ⟩ := HenselianRing.is_henselian (I := J) (X ^ 2 + X + C (d ^ 3 * j * u))
    (by monicity!) 0 (by simpa using J.mul_mem_right u (J.mul_mem_left (d ^ 3) hj))
    (by simp [derivative_pow])
  have hw' : w ^ 2 + w + d ^ 3 * j * u = 0 := by simpa using hw
  obtain ⟨v, hv⟩ := (hjac (by simpa using hwJ)).exists_right_inv
  refine ⟨a + (2 * a - d) * w, ?_, -(u * v) * j, J.mul_mem_left _ hj, ?_⟩
  · convert L.mul_mem_right (1 + 4 * (w ^ 2 + w)) ha using 1
    linear_combination (-d ^ 2 * (1 + 4 * d ^ 3 * j)) * hw' + d ^ 5 * j * hu
  · linear_combination (2 * a - d) * (v * hw' - w * hv)

/-- Lifting along `R ⧸ L → R ⧸ (δ ^ 5 J + L)`, for `δ ∈ m`. The element `x` with `x * (δ - x) ∈ L`
and the corrected lifts depend on each other, so this is one proof. -/
private theorem exists_isIdempotentGraph_of_mem {m : Ideal V} (hm : IsIdempotentElem m)
    {J L : Ideal R} [HenselianRing R J] {φ : R →ₐ[V] B} (hφ : ∀ x ∈ J, φ x = 0) {e : B}
    (he : IsIdempotentElem e) {δ : V} (hδ : δ ∈ m)
    (h : ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m (Ideal.span {algebraMap V R δ ^ 5} * J ⊔ L) Γ) :
    ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m L Γ := by
  obtain ⟨Γ, hΓ, hm₁, hmul⟩ := h
  obtain ⟨⟨δ', a⟩, ha, hδ'⟩ := hm₁ hδ
  obtain rfl : δ' = δ := hδ'
  set d := algebraMap V R δ'
  have hex {x : R} (hx : x ∈ Ideal.span {d ^ 5} * J ⊔ L) : ∃ j ∈ J, x + d ^ 5 * j ∈ L := by
    obtain ⟨y, hy, l, hl, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨j, hj, rfl⟩ := Ideal.mem_span_singleton_mul.mp hy
    exact ⟨-j, J.neg_mem hj, by convert hl using 1; ring⟩
  obtain ⟨j, hj, haj⟩ := hex (hmul _ ha _ ha)
  obtain ⟨x, hx, i, hi, hxa⟩ := exists_sq_sub_mul_mem hj haj
  -- Each lift `b` of `ε • e` has a correction `b'` with `δ * b' = ε * x`.
  have hlift (p) (hp : p ∈ Γ) : ∃ k ∈ J, d * (p.2 + d ^ 2 * k) - algebraMap V R p.1 * x ∈ L := by
    obtain ⟨j₁, hj₁, h₁⟩ := hex (hmul _ hp _ ha)
    obtain ⟨j₂, hj₂, h₂⟩ := hex (hmul _ ha _ hp)
    refine ⟨d ^ 2 * (j₁ - j₂) + algebraMap V R p.1 * (2 * a - d) * i,
      J.add_mem (J.mul_mem_left _ (J.sub_mem hj₁ hj₂)) (J.mul_mem_left _ hi), ?_⟩
    convert L.sub_mem h₁ h₂ using 1
    rw [hxa]
    ring
  refine exists_isIdempotentGraph (T := {q | ∃ p ∈ Γ, ∃ k ∈ J, q = (p.1, p.2 + d ^ 2 * k) ∧
    d * q.2 - algebraMap V R q.1 * x ∈ L}) hm he ?_ ?_ ?_
  · rintro _ ⟨p, hp, k, hk, rfl, -⟩
    simpa [mem_liftGraph, hφ k hk] using mem_liftGraph.mp (hΓ hp)
  · refine fun ε hε ↦ Ideal.subset_span ?_
    obtain ⟨p, hp, rfl⟩ := hm₁ hε
    obtain ⟨k, hk, h⟩ := hlift p hp
    exact ⟨_, ⟨p, hp, k, hk, rfl, h⟩, rfl⟩
  · -- A product `t` of the form `b * (ε' - b')` is divisible by `δ ^ 2` and killed by it.
    have h₁ (p) (hp : p ∈ Γ) (k) (q) (hq : q ∈ Γ) (l : R) :
        ∃ i, (p.2 + d ^ 2 * k) * (algebraMap V R q.1 - (q.2 + d ^ 2 * l)) - d ^ 2 * i ∈ L := by
      obtain ⟨j, -, h⟩ := hex (hmul _ hp _ hq)
      refine ⟨-d ^ 3 * j + k * (algebraMap V R q.1 - (q.2 + d ^ 2 * l)) - p.2 * l, ?_⟩
      convert h using 1
      ring
    rintro _ ⟨p, hp, k, _, rfl, _⟩ _ ⟨q, hq, l, _, rfl, _⟩ _ ⟨p', _, k', _, rfl, hpx'⟩
      _ ⟨q', _, l', _, rfl, hqx'⟩
    obtain ⟨i, hi⟩ := h₁ p hp k q hq l
    have h₂ : d ^ 2 * ((p'.2 + d ^ 2 * k') * (algebraMap V R q'.1 - (q'.2 + d ^ 2 * l'))) ∈ L := by
      convert L.add_mem (L.sub_mem (L.mul_mem_right
        (d * (algebraMap V R q'.1 - (q'.2 + d ^ 2 * l'))) hpx')
        (L.mul_mem_left (algebraMap V R p'.1 * x) hqx'))
        (L.mul_mem_left (algebraMap V R p'.1 * algebraMap V R q'.1) hx) using 1
      ring
    convert L.add_mem (L.mul_mem_right
      ((p'.2 + d ^ 2 * k') * (algebraMap V R q'.1 - (q'.2 + d ^ 2 * l'))) hi)
      (L.mul_mem_left i h₂) using 1
    ring

/-- Lifting along `R ⧸ L → R ⧸ (∑ δ ^ 5 J + L)`, for finitely many `δ ∈ m`. -/
private theorem exists_isIdempotentGraph_of_finset {m : Ideal V} (hm : IsIdempotentElem m)
    {J : Ideal R} [HenselianRing R J] {φ : R →ₐ[V] B} (hφ : ∀ x ∈ J, φ x = 0) {e : B}
    (he : IsIdempotentElem e) (s : Finset V) (hs : ↑s ⊆ (m : Set V)) (L : Ideal R)
    (h : ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m
      (Ideal.span ((algebraMap V R · ^ 5) '' (s : Set V)) * J ⊔ L) Γ) :
    ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m L Γ := by
  classical
  induction s using Finset.induction_on generalizing L with
  | empty => simpa using h
  | insert δ s _ ih =>
    rw [Finset.coe_insert, Set.insert_subset_iff] at hs
    refine ih hs.2 L (exists_isIdempotentGraph_of_mem hm hφ he hs.1 ?_)
    rwa [Finset.coe_insert, Set.image_insert_eq, Ideal.span_insert, Ideal.sup_mul, sup_assoc] at h

/-- The lifts of the multiples `ε • e` along an almost surjective map are idempotent modulo an ideal
that contains `m` times the kernel. -/
private theorem exists_isIdempotentGraph_of_ker {m : Ideal V} (hm : IsIdempotentElem m)
    {J : Ideal R} {φ : R →ₐ[V] B} (hker : ∀ x, φ x = 0 → ∀ ε ∈ m, ε • x ∈ J)
    (hsurj : ∀ b, ∀ ε ∈ m, ∃ a, φ a = ε • b) {e : B} (he : IsIdempotentElem e) :
    ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m J Γ := by
  refine ⟨m • liftGraph φ e, Submodule.smul_le_right, ?_, fun p hp q hq ↦ ?_⟩
  · rw [Submodule.map_smul'']
    nth_rw 1 [← hm.eq]
    refine Submodule.smul_mono le_rfl fun ε hε ↦ ?_
    obtain ⟨a, ha⟩ := hsurj e ε hε
    exact ⟨(ε, a), mem_liftGraph.mpr ha, rfl⟩
  · have hq' := mem_liftGraph.mp (Submodule.smul_le_right hq)
    induction hp using Submodule.smul_induction_on' with
    | smul ε hε p hp =>
      rw [Prod.smul_snd, smul_mul_assoc]
      refine hker _ ?_ ε hε
      have he' : e * e = e := he
      rw [map_mul, map_sub, AlgHom.commutes, hq', mem_liftGraph.mp hp]
      simp only [_root_.Algebra.smul_def]
      linear_combination (-algebraMap V B p.1 * algebraMap V B q.1) * he'
    | add p _ p' _ hp hp' => simpa [add_mul] using J.add_mem hp hp'

/-- Lifting along the square-zero extensions `R ⧸ J ^ 2 ^ (k + 1) → R ⧸ J ^ 2 ^ k`. -/
private theorem exists_isIdempotentGraph_pow {m : Ideal V} (hm : IsIdempotentElem m) {J : Ideal R}
    {φ : R →ₐ[V] B} {e : B} (he : IsIdempotentElem e)
    (h₀ : ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m J Γ) (k : ℕ) :
    ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m (J ^ 2 ^ k) Γ := by
  induction k with
  | zero => simpa using h₀
  | succ k ih =>
    obtain ⟨Γ, hΓ, h⟩ := ih
    refine exists_isIdempotentGraph (T := Γ) hm he hΓ
      (h.le_map.trans fun _ hx ↦ Ideal.subset_span hx) fun p hp q hq p' hp' q' hq' ↦ ?_
    rw [pow_succ 2 k, pow_mul, sq]
    exact Ideal.mul_mem_mul (h.mul_mem p hp q hq) (h.mul_mem p' hp' q' hq')

/-- For a tight ideal, the idempotent `e` has lifts that are exactly idempotent. -/
private theorem exists_isIdempotentGraph_bot {m m₀ : Ideal V} (hm : IsIdempotentElem m)
    (hm₀ : m₀ ≤ m) (hfg : m₀.FG) {J : Ideal R} [HenselianRing R J] {n : ℕ}
    (hn : J ^ n ≤ m₀.map (algebraMap V R)) {φ : R →ₐ[V] B} (hφ : ∀ x ∈ J, φ x = 0)
    (hker : ∀ x, φ x = 0 → ∀ ε ∈ m, ε • x ∈ J) (hsurj : ∀ b, ∀ ε ∈ m, ∃ a, φ a = ε • b) {e : B}
    (he : IsIdempotentElem e) : ∃ Γ ≤ liftGraph φ e, IsIdempotentGraph m ⊥ Γ := by
  obtain ⟨s, rfl⟩ := hfg
  refine exists_isIdempotentGraph_of_finset hm hφ he s
    (Ideal.span_le.mp hm₀) ⊥ ?_
  obtain ⟨t, ht⟩ := Ideal.exists_pow_le_of_le_radical_of_fg
    (I := (Ideal.span (s : Set V)).map (algebraMap V R))
    (J := Ideal.span ((algebraMap V R · ^ 5) '' (s : Set V))) (by
      rw [Ideal.map_span, Ideal.span_le]
      rintro _ ⟨δ, hδ, rfl⟩
      exact ⟨5, Ideal.subset_span ⟨δ, hδ, rfl⟩⟩) (Ideal.FG.map ⟨s, rfl⟩ _)
  obtain ⟨Γ, hΓ, h⟩ := exists_isIdempotentGraph_pow hm he
    (exists_isIdempotentGraph_of_ker hm hker hsurj he) (n * t + 1)
  refine ⟨Γ, hΓ, h.mono ?_⟩
  rw [sup_bot_eq]
  calc J ^ 2 ^ (n * t + 1) ≤ J ^ (n * t + 1) := Ideal.pow_le_pow_right Nat.lt_two_pow_self.le
    _ = (J ^ n) ^ t * J := by rw [pow_succ, pow_mul]
    _ ≤ _ := Ideal.mul_mono_left ((Ideal.pow_right_mono hn t).trans ht)

/-- Two idempotents that agree almost modulo a tight ideal are equal. -/
private theorem eq_of_isIdempotentElem_of_sub_mem {m m₀ : Ideal V} (hm : IsIdempotentElem m)
    (hm₀ : m₀ ≤ m) (hfg : m₀.FG) {J : Ideal R} (hJ : J ≤ Ring.jacobson R) {n : ℕ}
    (hn : J ^ n ≤ m₀.map (algebraMap V R)) (hsep : ∀ x : R, (∀ ε ∈ m, ε • x = 0) → x = 0)
    {e e' : R} (he : IsIdempotentElem e) (he' : IsIdempotentElem e')
    (h : ∀ ε ∈ m, ε • (e - e') ∈ J) : e = e' := by
  have h₁ : e * e = e := he
  have h₂ : e' * e' = e' := he'
  have h₃ : (e - e') * (e - e') ^ 2 = e - e' := by
    linear_combination (e + 1 - 3 * e') * h₁ + (3 * e - e' - 1) * h₂
  -- `g = (e - e') ^ 2` is idempotent, and so is the ideal `m * g`, which lies in `J`.
  set g := (e - e') ^ 2 with hg
  have hgg : g * g = g := by linear_combination (e - e') * h₃
  set M : Ideal R := m.map (algebraMap V R) * Ideal.span {g} with hM
  have hMM : IsIdempotentElem M := by
    rw [IsIdempotentElem, hM, mul_mul_mul_comm, ← Ideal.map_mul, hm.eq,
      Ideal.span_singleton_mul_span_singleton, hgg]
  have hMJ : M ≤ J := by
    rw [hM, Ideal.map, Ideal.span_mul_span, Ideal.span_le]
    rintro _ ⟨_, ⟨ε, hε, rfl⟩, _, rfl, rfl⟩
    have h' := J.mul_mem_right (e - e') (h ε hε)
    rwa [_root_.Algebra.smul_def, mul_assoc, ← sq] at h'
  have hMn : M ≤ m₀.map (algebraMap V R) :=
    (hMM.pow_succ_eq n).ge.trans ((Ideal.pow_le_pow_right n.le_succ).trans
      ((Ideal.pow_right_mono hMJ n).trans hn))
  set N : Ideal R := m₀.map (algebraMap V R) * Ideal.span {g}
  have hMN : M ≤ N := hMM.eq.ge.trans (Ideal.mul_mono hMn (hM ▸ Ideal.mul_le_right))
  have hN : N = ⊥ := by
    refine Submodule.eq_bot_of_le_smul_of_le_jacobson J N
      ((hfg.map _).mul (Submodule.fg_span_singleton g)) ?_ hJ
    exact (Ideal.mul_mono_left (Ideal.map_mono hm₀)).trans
      (hMM.eq.ge.trans (Ideal.mul_mono hMJ hMN))
  have hg0 : g = 0 := hsep g fun ε hε ↦ by
    have := hMN (Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hε) (Ideal.mem_span_singleton_self g))
    rwa [hN, Ideal.mem_bot, ← _root_.Algebra.smul_def] at this
  rwa [hg0, mul_zero, eq_comm, sub_eq_zero] at h₃

/-- Idempotents lift along `φ` when every linear map `m → R` is multiplication by an element. -/
private theorem exists_isIdempotentElem_map_eq {m m₀ : Ideal V} (hm : IsIdempotentElem m)
    (hm₀ : m₀ ≤ m) (hfg : m₀.FG) {J : Ideal R} [HenselianRing R J] {n : ℕ}
    (hn : J ^ n ≤ m₀.map (algebraMap V R)) {φ : R →ₐ[V] B} (hφ : ∀ x ∈ J, φ x = 0)
    (hker : ∀ x, φ x = 0 → ∀ ε ∈ m, ε • x ∈ J) (hsurj : ∀ b, ∀ ε ∈ m, ∃ a, φ a = ε • b)
    (hR : ∀ f : m →ₗ[V] R, ∃ x : R, ∀ ε, f ε = ε • x)
    (hsepR : ∀ x : R, (∀ ε ∈ m, ε • x = 0) → x = 0)
    (hsepB : ∀ x : B, (∀ ε ∈ m, ε • x = 0) → x = 0) {e : B} (he : IsIdempotentElem e) :
    ∃ x, IsIdempotentElem x ∧ φ x = e := by
  obtain ⟨Γ, hΓ, hmap, hmul⟩ := exists_isIdempotentGraph_bot hm hm₀ hfg hn hφ hker hsurj he
  simp only [Ideal.mem_bot] at hmul
  have huniq {ε : V} {a b : R} (ha : (ε, a) ∈ Γ) (hb : (ε, b) ∈ Γ) : a = b := by
    refine sub_eq_zero.mp (hsepR _ fun δ hδ ↦ ?_)
    obtain ⟨⟨δ', c⟩, hc, hδ'⟩ := hmap hδ
    obtain rfl : δ' = δ := hδ'
    have h₁ := hmul _ (Γ.sub_mem ha hb) _ hc
    have h₂ := hmul _ hc _ (Γ.sub_mem ha hb)
    simp only [Prod.mk_sub_mk, sub_self, map_zero] at h₁ h₂
    rw [_root_.Algebra.smul_def]
    linear_combination h₁ - h₂
  have hex (ε : m) : ∃ a, ((ε : V), a) ∈ Γ := by
    obtain ⟨⟨ε', a⟩, ha, hε'⟩ := hmap ε.property
    obtain rfl : ε' = ε := hε'
    exact ⟨a, ha⟩
  choose f hf using hex
  obtain ⟨x, hx⟩ := hR
    { toFun := f
      map_add' := fun a b ↦ huniq (hf _) (Γ.add_mem (hf a) (hf b))
      map_smul' := fun c a ↦ huniq (hf _) (Γ.smul_mem c (hf a)) }
  replace hx (ε : m) : f ε = (ε : V) • x := hx ε
  refine ⟨x, ?_, ?_⟩
  · refine sub_eq_zero.mp (hsepR _ fun ε hε ↦ hsepR _ fun δ hδ ↦ ?_)
    have h := hmul _ (hf ⟨ε, hε⟩) _ (hf ⟨δ, hδ⟩)
    simp only [hx, _root_.Algebra.smul_def] at h ⊢
    linear_combination -h
  · refine sub_eq_zero.mp (hsepB _ fun ε hε ↦ ?_)
    have h := mem_liftGraph.mp (hΓ (hf ⟨ε, hε⟩))
    simp only [hx, map_smul] at h
    rw [smul_sub, h, sub_self]

end Core

variable {V : Type u} [CommRing V] (S : BasicSetup V)

namespace Algebra

variable (A : Algebra S)

/-! ### Ideals, quotients and henselian pairs -/

/-- The **saturation** of an ideal `I` of `A_*`: the almost elements `x` with `ε • x ∈ I` for all
`ε ∈ m`. These are the almost elements of the ideal of `A` that `I` represents. -/
noncomputable def idealElements (I : Ideal ((elements S).obj A)) : Ideal ((elements S).obj A) where
  carrier := {x | ∀ ε ∈ S.ideal, ε • x ∈ I}
  add_mem' hx hy ε hε := by simpa only [smul_add] using I.add_mem (hx ε hε) (hy ε hε)
  zero_mem' ε _ := by simp
  smul_mem' c x hx ε hε := by
    rw [smul_comm]
    exact I.smul_mem c (hx ε hε)

variable {S A} {I J : Ideal ((elements S).obj A)}

/-- An almost element `x` lies in the saturation of `I` iff `m • x ⊆ I`. -/
@[simp]
theorem mem_idealElements {x : (elements S).obj A} :
    x ∈ idealElements S A I ↔ ∀ ε ∈ S.ideal, ε • x ∈ I :=
  Iff.rfl

/-- An ideal lies in its saturation. -/
theorem le_idealElements : I ≤ idealElements S A I :=
  fun _ hx _ _ ↦ Submodule.smul_of_tower_mem I _ hx

/-- The product of `m` with the saturation of `I` lies in `I`. -/
theorem ideal_map_mul_idealElements_le :
    S.ideal.map (algebraMap V ((elements S).obj A)) * idealElements S A I ≤ I := by
  rw [Ideal.map, ← Ideal.span_eq (idealElements S A I), Ideal.span_mul_span, Ideal.span_le]
  rintro _ ⟨_, ⟨ε, hε, rfl⟩, x, hx, rfl⟩
  simpa [_root_.Algebra.smul_def] using hx ε hε

variable (S A)

/-- The **quotient** `A / I` of an almost algebra by an ideal: the almostification of `A_* ⧸ I`.
It is reducible because the lemmas on `toAlmost` apply to it. -/
noncomputable abbrev quotient (I : Ideal ((elements S).obj A)) : Algebra S :=
  (toAlmost S).obj (CommAlgCat.of V ((elements S).obj A ⧸ I))

/-- The **projection** `A ⟶ A / I`; on almost elements it is `A_* → A_* ⧸ I → (A / I)_*`
(`elements_map_toQuotient_apply`). -/
noncomputable def toQuotient (I : Ideal ((elements S).obj A)) : A ⟶ quotient S A I :=
  (homEquiv S A _).symm (((adj S).unit.app
    (CommAlgCat.of V ((elements S).obj A ⧸ I))).hom.comp (Ideal.Quotient.mkₐ V I))

variable {S A}

/-- On almost elements, the projection `A ⟶ A / I` is the quotient map `A_* → A_* ⧸ I` followed by
the unit of the adjunction between almostification and almost elements. -/
theorem elements_map_toQuotient_apply (x : (elements S).obj A) :
    (elements S).map (toQuotient S A I) x = ((adj S).unit.app
      (CommAlgCat.of V ((elements S).obj A ⧸ I))).hom (Ideal.Quotient.mk I x) := by
  rw [toQuotient, elements_map_homEquiv_symm_apply]
  -- Both sides are now the value at `x` of the same composite of algebra maps.
  rfl

/-- `Module.elements_eq_zero` for the module structure that the `V`-algebra `A_*` carries, which
agrees with that of the module of almost elements only after `elements` is unfolded. -/
private theorem eq_zero_of_forall_smul_eq_zero {x : (elements S).obj A}
    (hx : ∀ ε ∈ S.ideal, ε • x = 0) : x = 0 :=
  Module.elements_eq_zero (M := A.X) hx

-- Not a `simp` lemma: `elements_map_apply` rewrites the left-hand side first.
/-- The kernel of `A_* → (A / I)_*` is the saturation of `I`. -/
theorem elements_map_toQuotient_eq_zero_iff {x : (elements S).obj A} :
    (elements S).map (toQuotient S A I) x = 0 ↔ x ∈ idealElements S A I := by
  have h := (BasicSetup.isAlmostIso_iff.mp
    (isAlmostIso_adj_unit_app S (CommAlgCat.of V ((elements S).obj A ⧸ I)))).1
  rw [elements_map_toQuotient_apply, mem_idealElements]
  refine ⟨fun hx ε hε ↦ ?_, fun hx ↦ eq_zero_of_forall_smul_eq_zero fun ε hε ↦ ?_⟩
  · have := congrArg Subtype.val (h.smul_eq_zero hε ⟨Ideal.Quotient.mk I x, hx⟩)
    exact Ideal.Quotient.eq_zero_iff_mem.mp this
  · rw [← map_smul]
    exact (congrArg _ (Ideal.Quotient.eq_zero_iff_mem.mpr (hx ε hε))).trans (map_zero _)

/-- For `ε ∈ m`, the multiple `ε • y` of an almost element `y` of `A / I` lifts to `A_*`. -/
theorem exists_elements_map_toQuotient_eq_smul (y : (elements S).obj (quotient S A I)) {ε : V}
    (hε : ε ∈ S.ideal) : ∃ x, (elements S).map (toQuotient S A I) x = ε • y := by
  have h := (BasicSetup.isAlmostIso_iff.mp
    (isAlmostIso_adj_unit_app S (CommAlgCat.of V ((elements S).obj A ⧸ I)))).2
  have hy := h.smul_eq_zero hε (Submodule.Quotient.mk y)
  rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at hy
  obtain ⟨z, hz⟩ := hy
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective z
  exact ⟨x, (elements_map_toQuotient_apply x).trans hz⟩

variable (S A)

/-- An ideal `I` of an almost algebra `A` is **tight** if there are a finitely generated ideal
`m₀ ≤ m` and `n` with `I ^ n ≤ m₀ A` as ideals of `A`, that is up to saturation (Gabber–Ramero,
Definition 5.1.5). -/
def IsTight (I : Ideal ((elements S).obj A)) : Prop :=
  ∃ m₀ ≤ S.ideal, m₀.FG ∧
    ∃ n : ℕ, I ^ n ≤ idealElements S A (m₀.map (algebraMap V ((elements S).obj A)))

/-- The **Jacobson radical** of an almost algebra `A`: the ideal that the Jacobson radical of `A_*`
represents (Gabber–Ramero, Definition 5.1.1). -/
noncomputable def jacobson : Ideal ((elements S).obj A) :=
  idealElements S A (Ideal.jacobson ⊥)

/-- The pair `(A, I)` of an almost algebra and an ideal is **henselian** if `I` lies in the Jacobson
radical of `A` and the pair of `A_*` and `m` times the saturation of `I` is henselian
(Gabber–Ramero, Definition 5.1.8). -/
structure IsHenselianPair (I : Ideal ((elements S).obj A)) : Prop where
  le_jacobson : I ≤ jacobson S A
  henselianRing : HenselianRing ((elements S).obj A)
    (S.ideal.map (algebraMap V ((elements S).obj A)) * idealElements S A I)

variable {S A}

/-- An almost element lies in the Jacobson radical of `A` iff `m` multiplies it into the Jacobson
radical of the ring `A_*`. -/
theorem mem_jacobson {x : (elements S).obj A} :
    x ∈ jacobson S A ↔ ∀ ε ∈ S.ideal, ε • x ∈ Ideal.jacobson ⊥ :=
  Iff.rfl

/-- The definition of a tight ideal. -/
theorem isTight_iff : IsTight S A I ↔ ∃ m₀ ≤ S.ideal, m₀.FG ∧
    ∃ n : ℕ, I ^ n ≤ idealElements S A (m₀.map (algebraMap V ((elements S).obj A))) :=
  Iff.rfl

/-- If `x` lies in the saturation of `I` and `ε ∈ m`, then `ε • x` lies in `m` times it. -/
private theorem smul_mem_ideal_map_mul {x : (elements S).obj A} (hx : x ∈ idealElements S A I)
    {ε : V} (hε : ε ∈ S.ideal) :
    ε • x ∈ S.ideal.map (algebraMap V ((elements S).obj A)) * idealElements S A I := by
  rw [_root_.Algebra.smul_def]
  exact Ideal.mul_mem_mul (Ideal.mem_map_of_mem _ hε) hx

/-- A pair `(A, I)` is henselian iff the pair of `A_*` and `m` times the saturation of `I` is: the
condition on the Jacobson radical follows. -/
theorem isHenselianPair_iff : IsHenselianPair S A I ↔ HenselianRing ((elements S).obj A)
    (S.ideal.map (algebraMap V ((elements S).obj A)) * idealElements S A I) := by
  refine ⟨IsHenselianPair.henselianRing, fun h ↦ ⟨fun x hx ↦ mem_jacobson.mpr fun ε hε ↦ ?_, h⟩⟩
  rw [Ideal.jacobson_bot]
  exact h.jac (smul_mem_ideal_map_mul (le_idealElements hx) hε)

/-- **Idempotents lift uniquely along tight henselian pairs** (Gabber–Ramero, Proposition 5.1.17):
if `(A, I)` is a henselian pair and `I` is tight, then the projection `A ⟶ A / I` induces a
bijection from the idempotents of `A_*` to the idempotents of `(A / I)_*`. -/
theorem IsHenselianPair.bijOn_isIdempotentElem (h : IsHenselianPair S A I) (hI : IsTight S A I) :
    Set.BijOn ((elements S).map (toQuotient S A I)) {e | IsIdempotentElem e}
      {e | IsIdempotentElem e} := by
  obtain ⟨m₀, hm₀, hfg, n, hn⟩ := hI
  have := h.henselianRing
  set φ := ((elements S).map (toQuotient S A I)).hom
  set J := S.ideal.map (algebraMap V ((elements S).obj A)) * idealElements S A I
  have hφ (x) (hx : x ∈ J) : φ x = 0 :=
    elements_map_toQuotient_eq_zero_iff.mpr (Ideal.mul_le_right hx)
  have hker (x) (hx : φ x = 0) (ε) (hε : ε ∈ S.ideal) : ε • x ∈ J :=
    smul_mem_ideal_map_mul (elements_map_toQuotient_eq_zero_iff.mp hx) hε
  have hJn : J ^ (n + 1) ≤ m₀.map (algebraMap V ((elements S).obj A)) := by
    rw [pow_succ']
    exact (Ideal.mul_mono Ideal.mul_le_left ((Ideal.pow_right_mono
      ideal_map_mul_idealElements_le n).trans hn)).trans ideal_map_mul_idealElements_le
  refine ⟨fun e he ↦ IsIdempotentElem.map he φ, fun e he e' he' hee' ↦ ?_, fun e he ↦ ?_⟩
  · refine eq_of_isIdempotentElem_of_sub_mem S.isIdempotentElem hm₀ hfg HenselianRing.jac hJn
      (fun _ ↦ eq_zero_of_forall_smul_eq_zero) he he' (hker _ ?_)
    exact (map_sub φ e e').trans (sub_eq_zero.mpr hee')
  · exact exists_isIdempotentElem_map_eq S.isIdempotentElem hm₀ hfg hJn hφ hker
      (fun b _ ↦ exists_elements_map_toQuotient_eq_smul b) (Module.exists_elements_eq_smul S A.X)
      (fun _ ↦ eq_zero_of_forall_smul_eq_zero) (fun _ ↦ eq_zero_of_forall_smul_eq_zero) he

end Algebra

end TauCeti.Almost
