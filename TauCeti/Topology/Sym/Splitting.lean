/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sym.MatchingDistance
import TauCeti.Topology.MetricSpace.MetricSeparated

/-!
# Splitting multiple-valued maps

A `Q`-valued map assigns to each point an unordered `Q`-tuple, a point of `Sym α Q`, and is
measured by Almgren's matching distance `Sym.qDist`. If all values of `f` on a set `B` are close to
one unordered tuple whose points fall into two groups far apart, then the points of each value
fall into the same two groups, and `f` is on `B` the concatenation of a `K`-valued and an
`L`-valued map, `K + L = Q`, whose values have no point in common
(`TauCeti.exists_eq_append_of_forall_qDist_le`). If moreover two values of `f` are at matching
distance at most the distance `r` by which the groups stay apart, an optimal matching of them
respects the groups, and the squared matching distances of the two parts add up to that of `f`.

If any two values of `f` on `B` are at matching distance at most `r`, and one value has two points
further apart than `3 (N - 1) r`, where `N ≤ Q` is the number of distinct points of this value, this
additivity holds for all pairs of points of `B` (`TauCeti.exists_pos_eq_append_of_forall_qDist_le`).
`Bornology.IsBounded.exists_pos_eq_append_of_lipschitzOnWith` is the resulting splitting of a
Lipschitz `Q`-valued map, into parts that are Lipschitz with the same constant, on a bounded set on
which one value has two points further apart than `3 (Q - 1) C diam B`, where `C` is the Lipschitz
constant. It is the step by which statements on `Q`-valued maps are proved by induction on `Q`.

## References

* C. De Lellis, E. N. Spadaro, *Q-valued functions revisited*, Mem. Amer. Math. Soc. 211 (2011),
  no. 991, Proposition 1.6.
-/

public section

open Metric Sym
open scoped NNReal

namespace TauCeti

variable {X α : Type*} [PseudoMetricSpace α]

/-- **Splitting near a separated tuple.** If on `B` the values of `f` are within `r` of the
tuple `s.append t`, and the points of `s` are further than `3 * r` from those of `t`, then on `B`
the map `f` is the concatenation of maps `g` and `h` whose values are further than `r` apart.
Between values of `f` at matching distance at most `r` the squared matching distance is the sum
of those of `g` and `h`. -/
theorem exists_eq_append_of_forall_qDist_le {K L : ℕ} {f : X → Sym α (K + L)} {B : Set X} {r : ℝ}
    {s : Sym α K} {t : Sym α L} (hst : ∀ a ∈ s, ∀ b ∈ t, 3 * r < dist a b)
    (hf : ∀ x ∈ B, qDist (s.append t) (f x) ≤ r) :
    ∃ (g : X → Sym α K) (h : X → Sym α L), (∀ x ∈ B, f x = (g x).append (h x)) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ a ∈ g x, ∀ b ∈ h y, r < dist a b) ∧
      ∀ x ∈ B, ∀ y ∈ B, qDist (f x) (f y) ≤ r →
        qDist (f x) (f y) ^ 2 = qDist (g x) (g y) ^ 2 + qDist (h x) (h y) ^ 2 := by
  -- cut each value of `f` along an optimal matching with `s.append t`
  choose g h hgh heq using fun x ↦ exists_append_eq_and_qDist_sq_add_eq s t (f x)
  have hg (x) (hx : x ∈ B) : qDist s (g x) ≤ r :=
    (le_of_sq_le_sq (le_of_add_le_of_nonneg_left (heq x).le (sq_nonneg _)) (qDist_nonneg _ _)).trans
      (hf x hx)
  have hh (x) (hx : x ∈ B) : qDist t (h x) ≤ r :=
    (le_of_sq_le_sq (le_of_add_le_of_nonneg_right (heq x).le (sq_nonneg _))
      (qDist_nonneg _ _)).trans (hf x hx)
  have hsep (x) (hx : x ∈ B) (y) (hy : y ∈ B) (a) (ha : a ∈ g x) (b) (hb : b ∈ h y) :
      r < dist a b := by
    obtain ⟨a', ha', haa'⟩ :=
      Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 (rel_abs_dist_le_qDist s (g x))) ha
    obtain ⟨b', hb', hbb'⟩ :=
      Multiset.exists_mem_of_rel_of_mem (Multiset.rel_flip.2 (rel_abs_dist_le_qDist t (h y))) hb
    have h₁ := hst a' ha' b' hb'
    have h₂ := dist_triangle4_right a' b' a b
    have h₃ : dist a' a ≤ r := (le_abs_self _).trans (haa'.trans (hg x hx))
    have h₄ : dist b' b ≤ r := (le_abs_self _).trans (hbb'.trans (hh y hy))
    linarith
  refine ⟨g, h, fun x _ ↦ (hgh x).symm, hsep, fun x hx y hy hxy ↦ ?_⟩
  rw [← hgh x, ← hgh y] at hxy ⊢
  exact qDist_append_append_sq_of_forall_lt fun a ha b hb ↦
    (hxy.trans_lt (hsep x hx y hy a ha b hb)).trans_le (le_abs_self _)

/-- **Splitting of a `Q`-valued map with small oscillation.** If the values of `f` on `B` are at
matching distance at most `r` from each other, and the value at some `x₀ ∈ B` has two points
further apart than `3 * (N - 1) * r`, where `N` is the number of distinct points of `f x₀`, then on
`B` the map `f` is the concatenation of a `K`-valued and an `L`-valued map, `K + L = Q` with
`K, L > 0`, whose values are further than `r` apart, and the squared matching distance of two values
of `f` is the sum of those of the two parts. -/
theorem exists_pos_eq_append_of_forall_qDist_le [DecidableEq α] {Q : ℕ} {f : X → Sym α Q}
    {B : Set X} {r : ℝ} (hf : ∀ x ∈ B, ∀ y ∈ B, qDist (f x) (f y) ≤ r) {x₀ : X} (hx₀ : x₀ ∈ B)
    {a b : α} (ha : a ∈ f x₀) (hb : b ∈ f x₀)
    (hab : 3 * (((f x₀ : Multiset α).toFinset.card : ℝ) - 1) * r < dist a b) :
    ∃ (K L : ℕ) (hKL : K + L = Q) (g : X → Sym α K) (h : X → Sym α L), 0 < K ∧ 0 < L ∧
      (∀ x ∈ B, f x = Sym.cast hKL ((g x).append (h x))) ∧
      (∀ x ∈ B, ∀ y ∈ B, ∀ a ∈ g x, ∀ b ∈ h y, r < dist a b) ∧
      ∀ x ∈ B, ∀ y ∈ B, qDist (f x) (f y) ^ 2 = qDist (g x) (g y) ^ 2 + qDist (h x) (h y) ^ 2 := by
  have hr : 0 ≤ r := (qDist_nonneg _ _).trans (hf x₀ hx₀ x₀ hx₀)
  obtain ⟨S, T, hST, haS, hbT, hsep⟩ := Multiset.exists_eq_add_and_forall_lt_dist
    (s := (f x₀ : Multiset α)) ha hb (δ := 3 * r) (by positivity) (by linarith)
  obtain rfl : S.card + T.card = Q := by rw [← Multiset.card_add, ← hST, Sym.card_coe]
  have hfx₀ : (Sym.mk S rfl).append (Sym.mk T rfl) = f x₀ :=
    Sym.coe_injective (by rw [Sym.coe_append, Sym.coe_mk, Sym.coe_mk, hST])
  obtain ⟨g, h, hgh, hgh', hsq⟩ := exists_eq_append_of_forall_qDist_le (f := f) (B := B) (r := r)
    (s := Sym.mk S rfl) (t := Sym.mk T rfl) hsep fun x hx ↦ hfx₀ ▸ hf x₀ hx₀ x hx
  exact ⟨S.card, T.card, rfl, g, h, Multiset.card_pos_iff_exists_mem.2 ⟨a, haS⟩,
    Multiset.card_pos_iff_exists_mem.2 ⟨b, hbT⟩, fun x hx ↦ by rw [hgh x hx, Sym.cast_rfl], hgh',
    fun x hx y hy ↦ hsq x hx y hy (hf x hx y hy)⟩

/-- **Splitting of Lipschitz `Q`-valued maps** (De Lellis–Spadaro, Proposition 1.6). Let `f` be
`C`-Lipschitz for the matching distance on a bounded set `B`, and suppose that the value at some
`x₀ ∈ B` has two points further apart than `3 * (Q - 1) * C * diam B`. Then on `B` the map `f` is
the concatenation of a `K`-valued and an `L`-valued map, `K + L = Q` with `K, L > 0`, which are
`C`-Lipschitz on `B` and have no point in common at any `x ∈ B`. -/
theorem _root_.Bornology.IsBounded.exists_pos_eq_append_of_lipschitzOnWith [PseudoMetricSpace X]
    {Q : ℕ} {f : X → Sym α Q} {B : Set X} (hB : Bornology.IsBounded B) {C : ℝ≥0}
    (hf : LipschitzOnWith C f B) {x₀ : X} (hx₀ : x₀ ∈ B) {a b : α}
    (ha : a ∈ f x₀) (hb : b ∈ f x₀) (hab : 3 * ((Q : ℝ) - 1) * (C * diam B) < dist a b) :
    ∃ (K L : ℕ) (hKL : K + L = Q) (g : X → Sym α K) (h : X → Sym α L), 0 < K ∧ 0 < L ∧
      (∀ x ∈ B, f x = Sym.cast hKL ((g x).append (h x))) ∧
      (∀ x ∈ B, ∀ a ∈ g x, a ∉ h x) ∧ LipschitzOnWith C g B ∧ LipschitzOnWith C h B := by
  classical
  have hf' : ∀ x ∈ B, ∀ y ∈ B, qDist (f x) (f y) ≤ C * dist x y := by
    simpa only [dist_eq_qDist] using hf.dist_le_mul
  have hcard : ((f x₀ : Multiset α).toFinset.card : ℝ) ≤ Q := mod_cast
    (Multiset.toFinset_card_le _).trans_eq Sym.card_coe
  obtain ⟨K, L, hKL, g, h, hK, hL, hgh, hsep, hsq⟩ := exists_pos_eq_append_of_forall_qDist_le
    (fun x hx y hy ↦ (hf' x hx y hy).trans
      (mul_le_mul_of_nonneg_left (dist_le_diam_of_mem hB hx hy) C.coe_nonneg)) hx₀ ha hb
    (hab.trans_le' (by gcongr))
  refine ⟨K, L, hKL, g, h, hK, hL, hgh, fun x hx a ha hah ↦ ?_,
    .of_dist_le_mul fun x hx y hy ↦ ?_, .of_dist_le_mul fun x hx y hy ↦ ?_⟩
  · exact (hsep x hx x hx a ha a hah).not_ge
      ((dist_self a).trans_le (mul_nonneg C.coe_nonneg diam_nonneg))
  · rw [dist_eq_qDist]
    exact (le_of_sq_le_sq (le_of_add_le_of_nonneg_left (hsq x hx y hy).ge (sq_nonneg _))
      (qDist_nonneg _ _)).trans (hf' x hx y hy)
  · rw [dist_eq_qDist]
    exact (le_of_sq_le_sq (le_of_add_le_of_nonneg_right (hsq x hx y hy).ge (sq_nonneg _))
      (qDist_nonneg _ _)).trans (hf' x hx y hy)

end TauCeti
