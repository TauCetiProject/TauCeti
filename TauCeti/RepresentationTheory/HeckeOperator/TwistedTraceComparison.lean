/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Hom.TwistedNorm.Basic
public import TauCeti.Combinatorics.Enumerative.WeightedSampleTotal
import Mathlib.Tactic.Group

/-!
# Comparison of twisted and untwisted sums under base change

The twisted trace identity for a cyclic extension `L / K` compares a sum over pairs `(x, γ)` of an
adelic and a rational point of a group over `K` with a sum over pairs `(x, δ)` for the group over
`L`, twisted by a generator `σ` of the Galois group. This file contains the part of the argument
which does not depend on the groups. Let

* `e : Γ →* G` and `e' : Γ' →* G'` be the inclusions of rational into adelic points over `K` and
  `L`,
* `j : Γ →* Γ'` and `bc : G →* G'` the base change of rational and adelic points,
* `ω : Γ' →* Γ'` and `σ : G' →* G'` the action of the generator, and `q` the degree.

`TauCeti.IsTwistedBaseChange` collects the properties of these maps: compatibility, Galois descent
for rational and adelic points, and a Hasse principle for rational cocycles of twisted norm one.
Let `f` and `φ` be functions on `G` and `G'`, with `φ` invariant under twisted conjugation by a
subgroup `K'` of `G'`. `TauCeti.IsTwistedMatching` states that they match: for the `ν ∈ Γ'` in some
class, which contains the norms that contribute to the sums, there are `A ν ∈ Γ'` and `B ν ∈ G'`,
compatible with conjugation, through which the value of `f` at a conjugate of `ν` is the value of
`φ` at an element whose twisted norm is that conjugate.

The two sums are given as weighted sample totals (`TauCeti.IsWeightedSampleTotal`). The map
`(y, γ) ↦ ((B (j γ))⁻¹ * bc y, (A (j γ))⁻¹)` matches their terms and moves, so that the totals
`a` and `b`, with marginal constants `c` and `c'`, satisfy `b * c = c' * a`.

## Main definitions

* `TauCeti.IsTwistedBaseChange e e' bc j σ ω q`: the properties of the base change maps.
* `TauCeti.IsTwistedMatching e e' bc j σ ω q K' f φ Good A B`: the matching of `f` and `φ`.

## Main results

* `TauCeti.IsTwistedMatching.mul_eq_mul_of_isWeightedSampleTotal`: the comparison `b * c = c' * a`.

## References

* J. Arthur, L. Clozel, *Simple algebras, base change and the advanced theory of the trace
  formula*, Annals of Math. Studies 120 (1989).

## Provenance

Adapted from `New.IsBaseChangeMaps`, `New.IsMatchingRoots`,
`New.IsMatchingRoots.exists_descent_of_ne_zero`, `New.IsMatchingRoots.exists_bijOn_of_ne_zero` and
`New.IsMatchingRoots.mul_eq_mul_of_isSampleTotal` in
`src/Lib/GaloisRep/BaseChange/TwistedTraceIdentity.lean` of
https://github.com/leanprover-community/riemann-hypothesis (commit `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC), generalized from
rational and finite adelic points of definite unitary groups to arbitrary groups.
-/

public section

open Function

namespace TauCeti

variable {G G' Γ Γ' : Type*} [Group G] [Group G'] [Group Γ] [Group Γ']

/-- The properties of the base change maps between rational points `Γ`, `Γ'` and adelic points `G`,
`G'` over the two fields of a cyclic extension of degree `q`: `e` and `e'` include rational into
adelic points, `j` and `bc` are base change, and `ω` and `σ` are the action of a generator of the
Galois group. -/
structure IsTwistedBaseChange (e : Γ →* G) (e' : Γ' →* G') (bc : G →* G') (j : Γ →* Γ')
    (σ : G' →* G') (ω : Γ' →* Γ') (q : ℕ) : Prop where
  /-- Base change of rational points is injective. -/
  injective_base : Injective j
  /-- Rational points embed in adelic points. -/
  injective_rational : Injective e'
  /-- The inclusion of rational points is equivariant. -/
  rational_apply (δ : Γ') : e' (ω δ) = σ (e' δ)
  /-- The inclusions of rational points commute with base change. -/
  rational_base (γ : Γ) : e' (j γ) = bc (e γ)
  /-- The generator has order dividing `q` on adelic points. -/
  iterate_eq (x : G') : σ^[q] x = x
  /-- The adelic points fixed by the generator are the base changes. -/
  apply_eq_self_iff (x : G') : σ x = x ↔ ∃ y, bc y = x
  /-- The rational points fixed by the generator are the base changes. -/
  rational_apply_eq_self_iff (δ : Γ') : ω δ = δ ↔ ∃ γ, j γ = δ
  /-- The Hasse principle: a rational cocycle of twisted norm one which splits adelically splits. -/
  exists_apply_eq_inv_mul (s : Γ') (u : G') : e' s = u * (σ u)⁻¹ → ω.twistedNorm q s = 1 →
    ∃ g, ω g = s⁻¹ * g

/-- The functions `f` on `G` and `φ` on `G'` match, through a class `Good` of rational points over
the larger field and elements `A ν ∈ Γ'`, `B ν ∈ G'` for `ν` in this class. -/
structure IsTwistedMatching {R : Type*} [Zero R] (e : Γ →* G) (e' : Γ' →* G') (bc : G →* G')
    (j : Γ →* Γ') (σ : G' →* G') (ω : Γ' →* Γ') (q : ℕ) (K' : Subgroup G') (f : G → R) (φ : G' → R)
    (Good : Γ' → Prop) (A : Γ' → Γ') (B : Γ' → G') : Prop where
  /-- `φ` is invariant under twisted conjugation by `K'`. -/
  apply_inv_mul_mul_apply_of_mem (k : G') (hk : k ∈ K') (x : G') : φ (k⁻¹ * x * σ k) = φ x
  /-- The class contains the `j γ` that contribute to the sum over the smaller field. -/
  good_of_ne_zero (x : G) (γ : Γ) : f (x⁻¹ * e γ * x) ≠ 0 → Good (j γ)
  /-- The class contains the twisted norms that contribute to the twisted sum. -/
  good_twistedNorm (x : G') (δ : Γ') : φ (x⁻¹ * e' δ * σ x) ≠ 0 → Good (ω.twistedNorm q δ)
  /-- The class and the elements `A`, `B` are compatible with conjugation. -/
  good_and_conj {ν ν' : Γ'} (g : Γ') : Good ν → SemiconjBy g ν ν' →
    Good ν' ∧ A ν' = g * A ν * g⁻¹ ∧ B ν' = e' g * B ν * (e' g)⁻¹
  /-- Up to conjugation by `B ν`, the twisted norm of `δ` is `ν` times that of `A ν * δ`. -/
  map_twistedNorm {ν δ : Γ'} : Good ν → SemiconjBy δ (ω ν) ν →
    e' (ω.twistedNorm q δ) = e' ν * ((B ν)⁻¹ * e' (ω.twistedNorm q (A ν * δ)) * B ν)
  /-- There is an element `r` which differs from `δ` by a twisted conjugate of `A ν * δ`. For every
  `y`, if `y⁻¹ * r * y` has twisted norm `y⁻¹ * ν * y`, then `f` at every descent of
  `y⁻¹ * ν * y` is `φ (y⁻¹ * r * y)`, and every `x` of twisted norm `y⁻¹ * ν * y` with
  `φ x ≠ 0` lies in the coset `(y⁻¹ * r * y) * K'`. -/
  exists_inv_mul_eq {ν δ : Γ'} : Good ν → SemiconjBy δ (ω ν) ν →
    ∃ r : G', r⁻¹ * e' δ = (B ν)⁻¹ * e' (A ν * δ) * σ (B ν) ∧
      ∀ y : G',
        (∀ g : G, bc g = y⁻¹ * e' ν * y → σ.twistedNorm q (y⁻¹ * r * y) = y⁻¹ * e' ν * y →
          f g = φ (y⁻¹ * r * y)) ∧
        ∀ x : G', σ.twistedNorm q x = y⁻¹ * e' ν * y → φ x ≠ 0 → (y⁻¹ * r * y)⁻¹ * x ∈ K'

variable {e : Γ →* G} {e' : Γ' →* G'} {bc : G →* G'} {j : Γ →* Γ'} {σ : G' →* G'} {ω : Γ' →* Γ'}
  {q : ℕ}

namespace IsTwistedBaseChange

variable (H : IsTwistedBaseChange e e' bc j σ ω q)
include H

/-- The generator has order dividing `q` on rational points. -/
theorem rational_iterate_eq (δ : Γ') : ω^[q] δ = δ :=
  H.injective_rational (((show Semiconj e' ω σ from H.rational_apply).iterate_right q δ).trans
    (H.iterate_eq _))

/-- The twisted norm of a twisted conjugate `x⁻¹ * δ * σ x` of a rational point `δ` is the conjugate
by `x` of the twisted norm of `δ`. -/
theorem twistedNorm_inv_mul_mul_apply (x : G') (δ : Γ') :
    σ.twistedNorm q (x⁻¹ * e' δ * σ x) = x⁻¹ * e' (ω.twistedNorm q δ) * x := by
  rw [σ.twistedNorm_inv_mul_mul_apply_of_iterate_eq (H.iterate_eq x),
    MonoidHom.map_twistedNorm e' H.rational_apply]

/-- `ω` fixes base changes of rational points. -/
theorem rational_apply_base (γ : Γ) : ω (j γ) = j γ :=
  (H.rational_apply_eq_self_iff _).2 ⟨γ, rfl⟩

/-- `σ` fixes base changes. -/
theorem apply_base (y : G) : σ (bc y) = bc y :=
  (H.apply_eq_self_iff _).2 ⟨y, rfl⟩

end IsTwistedBaseChange

namespace IsTwistedMatching

variable {R : Type*} [Zero R] {K' : Subgroup G'} {f : G → R} {φ : G' → R} {Good : Γ' → Prop}
  {A : Γ' → Γ'} {B : Γ' → G'} (M : IsTwistedMatching e e' bc j σ ω q K' f φ Good A B)
  (H : IsTwistedBaseChange e e' bc j σ ω q)

include M

/-- `A ν` commutes with `ν`. -/
private theorem commute_inv {ν : Γ'} (hν : Good ν) : Commute (A ν)⁻¹ ν :=
  Commute.inv_left (mul_eq_of_eq_mul_inv (M.good_and_conj ν hν rfl).2.1)

include H

private theorem semiconjBy_inv {γ : Γ} (hγ : Good (j γ)) :
    SemiconjBy (A (j γ))⁻¹ (ω (j γ)) (j γ) := by
  rw [H.rational_apply_base]
  exact M.commute_inv hγ

/-- If `j γ` is in the class `Good`, the twisted norm of `(A (j γ))⁻¹` is `j γ`. -/
theorem twistedNorm_inv {γ : Γ} (hγ : Good (j γ)) : ω.twistedNorm q (A (j γ))⁻¹ = j γ := by
  apply H.injective_rational
  rw [M.map_twistedNorm hγ (M.semiconjBy_inv H hγ)]
  simp

/-- If `j γ` is in the class `Good`, the value of `f` at `x⁻¹ * γ * x` is the value of `φ` at the
twisted conjugate of `(A (j γ))⁻¹` by `(B (j γ))⁻¹ * bc x`. -/
theorem apply_conj_eq_apply_inv_mul_mul_apply (x : G) {γ : Γ} (hγ : Good (j γ)) :
    f (x⁻¹ * e γ * x) =
      φ (((B (j γ))⁻¹ * bc x)⁻¹ * e' (A (j γ))⁻¹ * σ ((B (j γ))⁻¹ * bc x)) := by
  obtain ⟨r, hr, hmatch⟩ := M.exists_inv_mul_eq hγ (M.semiconjBy_inv H hγ)
  have hB : Commute (B (j γ)) (e' (j γ)) :=
    mul_eq_of_eq_mul_inv (M.good_and_conj (j γ) hγ rfl).2.2
  set y : G' := (B (j γ))⁻¹ * bc x
  have hr' : r = e' (A (j γ))⁻¹ * (σ (B (j γ)))⁻¹ * B (j γ) := by
    simpa [eq_inv_mul_iff_mul_eq, eq_mul_inv_iff_mul_eq, mul_assoc] using congrArg Inv.inv hr
  have h_eq : y⁻¹ * r * y = y⁻¹ * e' (A (j γ))⁻¹ * σ y := by
    simp [y, hr', H.apply_base, mul_assoc]
  have h_norm : σ.twistedNorm q (y⁻¹ * r * y) = y⁻¹ * e' (j γ) * y := by
    rw [h_eq, H.twistedNorm_inv_mul_mul_apply, M.twistedNorm_inv H hγ]
  have h_bc : bc (x⁻¹ * e γ * x) = y⁻¹ * e' (j γ) * y := by
    simp [y, ← H.rational_base, hB.left_comm, mul_assoc]
  rw [(hmatch y).1 _ h_bc h_norm, h_eq]

/-- **Descent of a pair.** Let every `s ∈ K'` of twisted norm one split in `K'`, and let
`φ (x⁻¹ * δ * σ x) ≠ 0`. The cocycle `A ν * δ`, for the twisted norm `ν` of `δ`, splits by some `g`,
and `(x, δ)` descends to a pair `(y, γ)` over the smaller field, up to `g`, `B ν` and an element of
`K'`. -/
private theorem exists_descent
    (hK' : ∀ s ∈ K', σ.twistedNorm q s = 1 → ∃ t ∈ K', σ t = s⁻¹ * t) {x : G'} {δ : Γ'}
    (hφ : φ (x⁻¹ * e' δ * σ x) ≠ 0) :
    ∃ k ∈ K', ∃ (g : Γ') (y : G) (γ : Γ), ω g = (A (ω.twistedNorm q δ) * δ)⁻¹ * g ∧
      bc y = e' g⁻¹ * B (ω.twistedNorm q δ) * x * k ∧ j γ = g⁻¹ * ω.twistedNorm q δ * g := by
  set ν := ω.twistedNorm q δ
  have hν : SemiconjBy δ (ω ν) ν := ω.semiconjBy_twistedNorm (H.rational_iterate_eq δ)
  have hgood : Good ν := M.good_twistedNorm x δ hφ
  -- The cocycle `A ν * δ` has twisted norm one.
  have hone : ω.twistedNorm q (A ν * δ) = 1 := by
    have h : (B ν)⁻¹ * e' (ω.twistedNorm q (A ν * δ)) * B ν = 1 :=
      left_eq_mul.1 (M.map_twistedNorm hgood hν)
    refine H.injective_rational ?_
    rw [map_one]
    exact mul_left_cancel ((mul_eq_one_iff_eq_inv.1 h).trans (mul_one (B ν)⁻¹).symm)
  -- By the matching condition at `x`, a twisted conjugate of it lies in `K'`.
  have hmem : (B ν * x)⁻¹ * e' (A ν * δ) * σ (B ν * x) ∈ K' := by
    obtain ⟨r, hr, hmatch⟩ := M.exists_inv_mul_eq hgood hν
    have h_eq : (x⁻¹ * r * x)⁻¹ * (x⁻¹ * e' δ * σ x) =
        (B ν * x)⁻¹ * e' (A ν * δ) * σ (B ν * x) :=
      calc _ = x⁻¹ * (r⁻¹ * e' δ) * σ x := by group
        _ = _ := by rw [hr, map_mul σ (B ν) x]; group
    simpa only [h_eq] using (hmatch x).2 _ (H.twistedNorm_inv_mul_mul_apply x δ) hφ
  -- So it splits in `K'`, hence adelically, hence rationally by the Hasse principle.
  obtain ⟨k, hk, hk_eq⟩ := hK' _ hmem <| by
    rw [H.twistedNorm_inv_mul_mul_apply, hone, map_one, mul_one, inv_mul_cancel]
  obtain ⟨g, hg⟩ := H.exists_apply_eq_inv_mul (A ν * δ) (B ν * x * k) (by
    rw [map_mul σ (B ν * x) k, hk_eq]
    group) hone
  -- Twisting by `g` gives elements fixed by the generator, which descend.
  obtain ⟨y, hy⟩ := (H.apply_eq_self_iff (e' g⁻¹ * B ν * x * k)).1 (by
    simp only [map_mul, map_inv, ← H.rational_apply, hg, hk_eq]
    group)
  obtain ⟨γ, hγ⟩ := (H.rational_apply_eq_self_iff (g⁻¹ * ν * g)).1 <| by
    rw [map_mul, map_mul, map_inv, hg, eq_inv_mul_of_mul_eq hν]
    calc _ = g⁻¹ * A ν * (ν * (A ν)⁻¹) * g := by group
      _ = g⁻¹ * ν * g := by rw [← (M.commute_inv hgood).eq]; group
  exact ⟨k, hk, g, y, γ, hg, hy, hγ⟩

/-- **The bijection of moves.** Let `φ (x⁻¹ * δ * σ x) ≠ 0`. There are a pair `z` over the smaller
field and a map `J` which, for every pair `p`, maps the moves from `p` to `z` bijectively onto the
moves from `(x, δ)` to `((B (j p.2))⁻¹ * bc p.1, (A (j p.2))⁻¹)` if `j p.2` is in the class
`Good`, and
onto the empty set otherwise. -/
private theorem exists_bijOn
    (hK' : ∀ s ∈ K', σ.twistedNorm q s = 1 → ∃ t ∈ K', σ t = s⁻¹ * t) {x : G'} {δ : Γ'}
    (hφ : φ (x⁻¹ * e' δ * σ x) ≠ 0) :
    ∃ (z : G × Γ) (J : Γ → Γ'), ∀ p : G × Γ, Set.BijOn J
      {a | z.1⁻¹ * e a * p.1 ∈ K'.comap bc ∧ a⁻¹ * z.2 * a = p.2}
      {g | (((B (j p.2))⁻¹ * bc p.1)⁻¹ * e' g * x ∈ K' ∧ g⁻¹ * (A (j p.2))⁻¹ * ω g = δ) ∧
        Good (j p.2)} := by
  obtain ⟨k, hk, g, y, γ, hg, hy, hγ⟩ := M.exists_descent H hK' hφ
  have hgood : Good (ω.twistedNorm q δ) := M.good_twistedNorm x δ hφ
  set ν := ω.twistedNorm q δ with hν_def
  refine ⟨(y, γ), fun a ↦ (g * j a)⁻¹, fun p ↦
    ⟨fun a ⟨ha_mem, ha_conj⟩ ↦ ?_, ?_, fun a ⟨⟨ha_mem, ha_conj⟩, hp⟩ ↦ ?_⟩⟩
  · -- `(g * j a)⁻¹` conjugates `ν` to `j p.2`, and `A`, `B` follow the conjugation.
    have h_semi : SemiconjBy (g * j a)⁻¹ ν (j p.2) := by
      simp [SemiconjBy, ← ha_conj, hγ, mul_assoc]
    obtain ⟨hp, hA, hB⟩ := M.good_and_conj (g * j a)⁻¹ hgood h_semi
    refine ⟨⟨?_, ?_⟩, hp⟩
    · simpa only [hB, mul_inv_rev, map_mul, map_inv, H.rational_base, mul_assoc, inv_inv,
        mul_inv_cancel_left, mul_inv_cancel, mul_one, hy] using inv_mem (mul_mem hk ha_mem)
    · simp [hA, hg, H.rational_apply_base, mul_assoc]
  · simp [H.injective_base.eq_iff]
  · -- `a` twists `(A (j p.2))⁻¹`, of twisted norm `j p.2`, to `δ`, so it conjugates `j p.2` to `ν`.
    -- Then `(a * g)⁻¹` is fixed by the generator and descends to a move.
    have h_semi : a⁻¹ * j p.2 = ν * a⁻¹ := by
      rw [hν_def, ← ha_conj,
        ω.twistedNorm_inv_mul_mul_apply_of_iterate_eq (H.rational_iterate_eq a),
        M.twistedNorm_inv H hp]
      group
    obtain ⟨-, hA, hB⟩ := M.good_and_conj _ hp h_semi
    obtain ⟨a', ha'⟩ := (H.rational_apply_eq_self_iff (a * g)⁻¹).1 (by
      simp [hg, ← ha_conj, hA, mul_assoc])
    refine ⟨a', ⟨?_, H.injective_base ?_⟩, by simp [ha']⟩
    · simpa only [mul_assoc, Subgroup.mem_comap, map_mul, map_inv, hy, hB, inv_inv, mul_inv_rev,
        ← H.rational_base, ha', mul_inv_cancel_left] using inv_mem (mul_mem ha_mem hk)
    · simp [ha', hγ, ← h_semi, mul_assoc]

end IsTwistedMatching

namespace IsTwistedMatching

variable {R : Type*} [CommSemiring R] {K' : Subgroup G'} {f : G → R} {φ : G' → R}
  {Good : Γ' → Prop} {A : Γ' → Γ'} {B : Γ' → G'}
  (M : IsTwistedMatching e e' bc j σ ω q K' f φ Good A B) (H : IsTwistedBaseChange e e' bc j σ ω q)

include M H

/-- **Comparison of twisted and untwisted sums under base change.** Let `f` and `φ` match, and let
every `s ∈ K'` of twisted norm one split in `K'`. Let `t` and `t'` be functions on the rational
points, `t'` invariant under twisted conjugation, with `t' δ = t γ` if the twisted norm of `δ` is
the base change of `γ`. Let `a` be a weighted sample total of `(x, γ) ↦ f (x⁻¹ * γ * x) * t γ` for
the moves into the preimage of `K'`, with marginal constant `c`, and `b` one of
`(x, δ) ↦ φ (x⁻¹ * δ * σ x) * t' δ` for the moves into `K'`, with marginal constant `c'`. Then
`b * c = c' * a`. -/
theorem mul_eq_mul_of_isWeightedSampleTotal
    (hK' : ∀ s ∈ K', σ.twistedNorm q s = 1 → ∃ u ∈ K', σ u = s⁻¹ * u) {t : Γ → R} {t' : Γ' → R}
    (ht' : ∀ g δ, t' (g⁻¹ * δ * ω g) = t' δ)
    (ht : ∀ δ γ, ω.twistedNorm q δ = j γ → t' δ = t γ) {c c' a b : R}
    (ha : IsWeightedSampleTotal
      (fun p r : G × Γ ↦ ({g | r.1⁻¹ * e g * p.1 ∈ K'.comap bc ∧ g⁻¹ * r.2 * g = p.2}.ncard : R))
      (fun p ↦ f (p.1⁻¹ * e p.2 * p.1) * t p.2) c a)
    (hb : IsWeightedSampleTotal
      (fun p r : G' × Γ' ↦ ({g | r.1⁻¹ * e' g * p.1 ∈ K' ∧ g⁻¹ * r.2 * ω g = p.2}.ncard : R))
      (fun p ↦ φ (p.1⁻¹ * e' p.2 * σ p.1) * t' p.2) c' b) :
    b * c = c' * a := by
  -- `m` sends a pair over the smaller field to a pair with the same term.
  let m (p : G × Γ) : G' × Γ' := ((B (j p.2))⁻¹ * bc p.1, (A (j p.2))⁻¹)
  -- A move from `y` to `m p` preserves the terms, if `j p.2` is in the class `Good`.
  have hterm (p : G × Γ) (hp : Good (j p.2)) (y : G' × Γ') (g : Γ')
      (hg : (m p).1⁻¹ * e' g * y.1 ∈ K' ∧ g⁻¹ * (m p).2 * ω g = y.2) :
      φ (y.1⁻¹ * e' y.2 * σ y.1) * t' y.2 = f (p.1⁻¹ * e p.2 * p.1) * t p.2 := by
    rw [← hg.2, ht', ht _ _ (M.twistedNorm_inv H hp),
      M.apply_conj_eq_apply_inv_mul_mul_apply H p.1 hp,
      ← M.apply_inv_mul_mul_apply_of_mem _ hg.1 (((B (j p.2))⁻¹ * bc p.1)⁻¹ * _ * _)]
    congr 2
    simp only [m, map_mul, map_inv, H.rational_apply]
    group
  refine IsWeightedSampleTotal.mul_eq_mul_of_bijOn ha hb m
    (fun p hp y ⟨g, hg⟩ ↦ hterm p (M.good_of_ne_zero p.1 p.2 (left_ne_zero_of_mul hp)) y g hg)
    fun (x, δ) hx ↦ ?_
  obtain ⟨z, J, hJ⟩ := M.exists_bijOn H hK' (left_ne_zero_of_mul hx)
  refine ⟨z, fun p hp ↦ ⟨J, ?_⟩, fun p hp ↦ ?_⟩
  · have hgood : Good (j p.2) := M.good_of_ne_zero p.1 p.2 (left_ne_zero_of_mul hp)
    simpa only [hgood, and_true] using hJ p
  · -- A move from `p` to `z` gives one from `(x, δ)` to `m p`, so the term at `p` is nonzero.
    refine (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun g hg ↦ ?_)).trans
      (Set.ncard_empty _)
    obtain ⟨hmove, hgood⟩ := (hJ p).mapsTo hg
    exact hx ((hterm p hgood (x, δ) (J g) hmove).trans hp)

end IsTwistedMatching

end TauCeti
