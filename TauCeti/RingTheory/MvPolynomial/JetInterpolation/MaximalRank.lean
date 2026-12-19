/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MvPolynomial.JetInterpolation
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Maximal rank of double points and the number of points

Let `P : ι → σ → k` be `q = card ι` points in `r = card σ` variables over a field, and let
`N = (d + r).choose r` be the number of monomials of total degree at most `d`. The first-jet matrix
`TauCeti.firstJetMatrix P d` has `q (r + 1)` rows and `N` columns, so its rank is at most
`min N (q (r + 1))` (`TauCeti.rank_firstJetMatrix_le`). The points have *maximal rank* in degree
`d` when this bound is attained. This is the conclusion of the Alexander–Hirschowitz theorem for
`q` general double points: it means that the first-jet map `TauCeti.firstJetMap P d` is
surjective (the points are well poised) when `q (r + 1) ≤ N`, and injective (no nonzero polynomial
of degree at most `d` is singular at all the points) when `N ≤ q (r + 1)`
(`TauCeti.rank_firstJetMatrix_eq_min_iff`).

The two halves behave oppositely when points are added or removed. A subfamily of well-poised
points is well poised, so a well-poised witness for `q` points gives one for every smaller number
of points (`TauCeti.exists_injective_wellPoised_of_card_le`). Conversely, a polynomial singular at
a family of points is singular at each subfamily, so injectivity passes to larger families, and
when `σ → k` is infinite (e.g. an infinite field `k` with `σ` nonempty) distinct points can always
be added (`TauCeti.exists_injective_firstJetMap_injective_of_card_le`). Consequently maximal rank
for every number of points follows from maximal rank at the two *critical counts*
`⌊N / (r + 1)⌋` and `⌈N / (r + 1)⌉`, the numbers `q` with
`N < (q + 1) (r + 1)` and `q (r + 1) < N + (r + 1)`
(`TauCeti.exists_injective_rank_firstJetMatrix_eq_min_of_critical`). This is the last step of the
Horace method, which establishes maximal rank by induction at the critical counts only.

Finally, the rank of the first-jet matrix does not change under a homomorphism of fields
(`TauCeti.rank_firstJetMatrix_map`), so a configuration with rational coordinates attaining a
given rank attains it over every field of characteristic zero.

## Main results

* `TauCeti.rank_firstJetMatrix_map`: the rank of the first-jet matrix is invariant under field
  homomorphisms applied to the coordinates.
* `TauCeti.rank_firstJetMatrix_eq_min_iff`: the first-jet matrix has maximal rank iff the
  first-jet map is surjective or injective.
* `TauCeti.exists_injective_wellPoised_of_card_le`: distinct well-poised points give distinct
  well-poised points in every smaller number.
* `TauCeti.exists_injective_firstJetMap_injective_of_card_le`: when `σ → R` is infinite, points
  with injective first-jet map give distinct such points in every larger number.
* `TauCeti.exists_injective_rank_firstJetMatrix_eq_min`,
  `TauCeti.exists_injective_rank_firstJetMatrix_eq_min_of_critical`: when `σ → k` is infinite,
  maximal rank for every number of distinct points follows from a well-poised configuration and an
  injective one whose sizes differ by at most one, in particular from maximal rank at the two
  critical counts.

## References

* M. C. Brambilla, G. Ottaviani, *On the Alexander–Hirschowitz theorem*, J. Pure Appl. Algebra
  212 (2008), no. 5, 1229–1251, §§1, 6.
-/

public section

namespace TauCeti

open MvPolynomial

variable {ι ι₀ ι₁ κ σ R k : Type*}

section CommSemiring

variable [CommSemiring R] {P : ι → σ → R} {d : ℕ}

/-- A family of distinct well-poised points gives a family of distinct well-poised points of
every smaller size. -/
theorem exists_injective_wellPoised_of_card_le [Fintype ι] [Fintype κ]
    (hP : Function.Injective P) (hw : WellPoised P d) (h : Fintype.card κ ≤ Fintype.card ι) :
    ∃ Q : κ → σ → R, Function.Injective Q ∧ WellPoised Q d := by
  -- Take a subfamily.
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  exact ⟨P ∘ e, hP.comp e.injective, hw.comp_injective e.injective⟩

/-- If the points are drawn from an infinite set `σ → R`, a family of points with injective
first-jet map gives a family of distinct points with injective first-jet map of every larger
size. -/
theorem exists_injective_firstJetMap_injective_of_card_le [Infinite (σ → R)] [Fintype ι]
    [Fintype κ] (hinj : Function.Injective (firstJetMap P d))
    (h : Fintype.card ι ≤ Fintype.card κ) :
    ∃ Q : κ → σ → R, Function.Injective Q ∧ Function.Injective (firstJetMap Q d) := by
  classical
  -- Enlarge the finite set of points to a set `t` of `card κ` points.
  obtain ⟨t, hst, ht⟩ := Infinite.exists_superset_card_eq (Finset.univ.image P)
    (Fintype.card κ) (Finset.card_image_le.trans h)
  let e : κ ≃ t := Fintype.equivOfCardEq (by simp [ht])
  -- `P` factors through the inclusion of `t`, so the first-jet map of `t` is injective: a
  -- polynomial singular at all the points of `t` is singular at the points of `P`, hence zero.
  have hPt : ∀ i, P i ∈ t := fun i ↦ hst (Finset.mem_image_of_mem P (Finset.mem_univ i))
  have ht' : Function.Injective (firstJetMap ((↑) : t → σ → R) d) := by
    rw [← show ((↑) : t → σ → R) ∘ (fun i ↦ ⟨P i, hPt i⟩) = P from
      funext fun i ↦ Subtype.coe_mk (P i) (hPt i), firstJetMap_comp, LinearMap.coe_comp] at hinj
    exact hinj.of_comp
  refine ⟨(↑) ∘ e, Subtype.val_injective.comp e.injective, ?_⟩
  rw [firstJetMap_comp, LinearMap.coe_comp]
  exact (LinearMap.funLeft_injective_of_surjective _ _ _ e.surjective).comp ht'

end CommSemiring

section Field

variable [Field k] {P : ι → σ → k} {d : ℕ}

/-- The rank of the first-jet matrix does not change when a field homomorphism is applied to the
coordinates of the points. In particular a rational configuration has the same rank over every
field of characteristic zero. -/
@[simp]
theorem rank_firstJetMatrix_map {L : Type*} [Field L] [Finite ι] [Finite σ] (φ : k →+* L) :
    (firstJetMatrix (fun i s ↦ φ (P i s)) d).rank = (firstJetMatrix P d).rank := by
  rw [← firstJetMatrix_map, Matrix.rank_map]

/-- **Maximal rank.** Over a field, the first-jet matrix of `card ι` points in `card σ` variables
attains its upper bound `min ((d + card σ).choose (card σ)) (card ι * (card σ + 1))` iff the
first-jet map is surjective (the points are well poised) or injective (no nonzero polynomial of
total degree at most `d` is singular at all the points). -/
theorem rank_firstJetMatrix_eq_min_iff [Fintype ι] [Fintype σ] :
    (firstJetMatrix P d).rank = min ((d + Fintype.card σ).choose (Fintype.card σ))
        (Fintype.card ι * (Fintype.card σ + 1)) ↔
      WellPoised P d ∨ Function.Injective (firstJetMap P d) := by
  rw [wellPoised_iff_rank, firstJetMap_injective_iff_rank]
  have hle := rank_firstJetMatrix_le P d
  generalize (firstJetMatrix P d).rank = a at hle ⊢
  generalize (d + Fintype.card σ).choose (Fintype.card σ) = N at hle ⊢
  generalize Fintype.card ι * (Fintype.card σ + 1) = M at hle ⊢
  omega

/-- **Maximal rank for every number of points.** Over a field `k` such that `σ → k` is infinite
(e.g. an infinite field with `σ` nonempty), suppose there are well-poised points `P₀` and points
`P₁` with injective first-jet map in degree `d`, and that `P₁` has at most one point more than
`P₀`. Then for every number `card ι` of points there are distinct points of
maximal rank `min ((d + card σ).choose (card σ)) (card ι * (card σ + 1))`. -/
theorem exists_injective_rank_firstJetMatrix_eq_min [Infinite (σ → k)] [Fintype σ]
    [Fintype ι₀] [Fintype ι₁] [Fintype ι] {P₀ : ι₀ → σ → k} {P₁ : ι₁ → σ → k}
    (hw : WellPoised P₀ d) (hinj : Function.Injective (firstJetMap P₁ d))
    (h : Fintype.card ι₁ ≤ Fintype.card ι₀ + 1) :
    ∃ P : ι → σ → k, Function.Injective P ∧
      (firstJetMatrix P d).rank = min ((d + Fintype.card σ).choose (Fintype.card σ))
        (Fintype.card ι * (Fintype.card σ + 1)) := by
  -- Take a subfamily of `P₀` if `card ι ≤ card ι₀`, and enlarge the set of points of `P₁`
  -- otherwise.
  rcases le_or_gt (Fintype.card ι) (Fintype.card ι₀) with hι | hι
  · obtain ⟨P, hP, hPw⟩ := exists_injective_wellPoised_of_card_le (κ := ι) hw.injective hw hι
    exact ⟨P, hP, rank_firstJetMatrix_eq_min_iff.2 (.inl hPw)⟩
  · obtain ⟨P, hP, hPinj⟩ :=
      exists_injective_firstJetMap_injective_of_card_le (κ := ι) hinj (by omega)
    exact ⟨P, hP, rank_firstJetMatrix_eq_min_iff.2 (.inr hPinj)⟩

/-- **The critical counts suffice.** Over a field `k` such that `σ → k` is infinite (e.g. an
infinite field with `σ` nonempty), write `r = card σ` and `N = (d + r).choose r`. If for both
critical counts `q`, namely `⌊N / (r + 1)⌋` and `⌈N / (r + 1)⌉`, which are the `q` with
`N < (q + 1) (r + 1)` and `q (r + 1) < N + (r + 1)`, there are `q` points whose first-jet matrix
in degree `d` has maximal rank `min N (q (r + 1))`, then for every number `card ι` of points there
are distinct such points. -/
theorem exists_injective_rank_firstJetMatrix_eq_min_of_critical [Infinite (σ → k)] [Fintype σ]
    (h : ∀ q : ℕ, (d + Fintype.card σ).choose (Fintype.card σ) < (q + 1) * (Fintype.card σ + 1) →
      q * (Fintype.card σ + 1) <
        (d + Fintype.card σ).choose (Fintype.card σ) + (Fintype.card σ + 1) →
      ∃ P : Fin q → σ → k,
        (firstJetMatrix P d).rank = min ((d + Fintype.card σ).choose (Fintype.card σ))
          (q * (Fintype.card σ + 1)))
    (ι : Type*) [Fintype ι] :
    ∃ P : ι → σ → k, Function.Injective P ∧
      (firstJetMatrix P d).rank = min ((d + Fintype.card σ).choose (Fintype.card σ))
        (Fintype.card ι * (Fintype.card σ + 1)) := by
  set N := (d + Fintype.card σ).choose (Fintype.card σ)
  set r := Fintype.card σ
  -- The floor count `q₀ = ⌊N / (r + 1)⌋` and its defining inequalities.
  set q₀ := N / (r + 1)
  have hq₀ : q₀ * (r + 1) ≤ N := Nat.div_mul_le_self N (r + 1)
  have hq₀' : N < (q₀ + 1) * (r + 1) := by
    rw [add_one_mul]
    exact Nat.lt_div_mul_add (Nat.succ_pos r)
  obtain ⟨P₀, h₀⟩ := h q₀ hq₀' (by omega)
  -- At the floor count, maximal rank is full row rank.
  have hw : WellPoised P₀ d := by
    rw [wellPoised_iff_rank, Fintype.card_fin, h₀, min_eq_right hq₀]
  -- The ceiling count is `q₀` if `r + 1` divides `N` and `q₀ + 1` otherwise; there maximal rank is
  -- full column rank.
  rcases hq₀.eq_or_lt with hdvd | hlt
  · have hinj : Function.Injective (firstJetMap P₀ d) := by
      rw [firstJetMap_injective_iff_rank, h₀, hdvd, min_self]
    exact exists_injective_rank_firstJetMatrix_eq_min hw hinj (by omega)
  · obtain ⟨P₁, h₁⟩ := h (q₀ + 1) (by rw [add_one_mul]; omega) (by rw [add_one_mul]; omega)
    have hinj : Function.Injective (firstJetMap P₁ d) := by
      rw [firstJetMap_injective_iff_rank, h₁, min_eq_left hq₀'.le]
    exact exists_injective_rank_firstJetMatrix_eq_min hw hinj (by simp)

end Field

end TauCeti
