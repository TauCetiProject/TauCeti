/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Additive
public import TauCeti.RepresentationTheory.Homological.ContCohomology.InnerConjugation
public import TauCeti.Topology.Algebra.Matrix.SpecialLinearGroup

import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Central elements acting without fixed vectors kill continuous cohomology

Let `G` be a locally compact group, `X` a topological representation of `G` and `z` a central
element of `G`. Since `z` is central, its action `X.ρ z` is an endomorphism of `X` in `TopRep`,
and the compatible pair consisting of the identity of `G` and `X.ρ z` is the inner compatible pair
of `z`. Inner automorphisms act trivially on continuous cohomology
(`TauCeti.ContinuousCohomology.map_eq_id_of_inner`), so the coefficient map of `X.ρ z` is the
identity of `Hⁿ(G, X)` in every degree. By additivity of coefficient maps, the coefficient map of
`X.ρ z - 1` is then zero. If `X.ρ z - 1` is an automorphism of `X`, its coefficient map is also an
isomorphism, so `Hⁿ(G, X) = 0` for every `n`.

This is the all-degree form of Sah's lemma, whose degree-one case for discrete modules is
`TauCeti.ContCohomology.subsingleton_H1_of_commute`. The typical instance is a central element
acting by a scalar `r` with `r - 1` a unit. For example, `-1` is central in `SL(n, K)` when `n` is
even, so a representation of `SL(n, K)` on which `-1` acts by `-1`, over coefficients in which
`2` is a unit, has no continuous cohomology in any degree. For `SL₂(ℚ_p)`, this applies to
the restriction of a smooth representation of `GL₂(ℚ_p)` over a field of odd characteristic
whose central character is nontrivial at `-1`.

## Main results

* `TauCeti.ContinuousCohomology.coeffMap_eq_id_of_commute`: the action of a central element
  induces the identity on continuous cohomology.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_commute`: if `z` is central
  and `X.ρ z - 1` is an automorphism of `X`, then `Hⁿ(G, X) = 0` for every `n`.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_of_smul_eq`: the same when `z`
  acts by a scalar `r` with `r - 1` a unit.
* `TauCeti.ContinuousCohomology.subsingleton_continuousCohomology_specialLinearGroup`: for
  `m` of even cardinality, if `-1 ∈ SL(m, K)` acts by `-1` and `2` is a unit of the
  coefficients, then `Hⁱ(SL(m, K), X) = 0` in every degree.

## References

* C.-H. Sah, *Automorphisms of finite groups*, J. Algebra 10 (1968), 47–68: a central element `z`
  kills `Hⁿ(G, M)` through `z - 1`.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Chapter I, §5:
  inner automorphisms act trivially on cohomology.
* P. Fust, *Continuous group cohomology and Ext-groups*, Münster J. Math. 15 (2022), 279–304,
  Proposition 5.1: the central-element step in the vanishing of `Hⁱ(SL₂(ℚ_p), π)`.
-/

public section

open CategoryTheory

namespace TauCeti.ContinuousCohomology

open _root_.ContinuousCohomology

section Ring

variable {R : Type*} [Ring R] [TopologicalSpace R] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] {X : TopRep R G} {z : G}

/-- **A central element acts trivially on continuous cohomology.** If `z` is central in `G` and
`f` is an endomorphism of `X` acting as `z`, then the coefficient map of `f` is the identity of
`Hⁿ(G, X)` in every degree. -/
theorem coeffMap_eq_id_of_commute (hz : ∀ g, Commute z g) (f : X ⟶ X)
    (hf : ∀ v, f.hom v = X.ρ z v) (n : ℕ) : coeffMap f n = 𝟙 _ :=
  (coeffMap_def f n).trans <| map_eq_id_of_inner z (ContinuousMonoidHom.id G)
    (fun x => by
      rw [ContinuousMonoidHom.coe_id, id_eq, mul_assoc, ← (hz x).eq, inv_mul_cancel_left])
    f hf n

/-- **Central elements without fixed vectors kill continuous cohomology.** If `z` is central in `G`
and `X.ρ z - 1` is an automorphism `e` of `X`, then `Hⁿ(G, X) = 0` for every `n`: the coefficient
map of `X.ρ z` is the identity, so that of `e` is zero, and it is also an isomorphism. -/
theorem subsingleton_continuousCohomology_of_commute (hz : ∀ g, Commute z g) (e : X ⟶ X)
    [IsIso e] (he : ∀ v, e.hom v = X.ρ z v - v) (n : ℕ) :
    Subsingleton (continuousCohomology n X) := by
  have h0 : coeffMap e n = 0 := by
    have h := coeffMap_eq_id_of_commute hz (e + 𝟙 X)
      (fun v => by rw [TopRep.hom_add, add_apply, he]; exact sub_add_cancel _ _) n
    have hadd : coeffMap (e + 𝟙 X) n = coeffMap e n + 𝟙 _ := by
      rw [← coeffMap_id X n]
      exact (continuousCohomologyFunctor R G n).map_add
    rw [hadd] at h
    exact add_eq_right.mp h
  have : IsIso (coeffMap e n) := (continuousCohomologyFunctor R G n).map_isIso e
  have hid : 𝟙 (continuousCohomology n X) = 0 := by
    rw [← cancel_mono (coeffMap e n), h0, Limits.comp_zero, Limits.zero_comp]
  exact ⟨fun x y => (congrArg (fun f : continuousCohomology n X ⟶ _ => f.hom x) hid).trans
    (congrArg (fun f : continuousCohomology n X ⟶ _ => f.hom y) hid).symm⟩

end Ring

section CommRing

variable {R : Type*} [CommRing R] [TopologicalSpace R] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [LocallyCompactSpace G] {X : TopRep R G} {z : G}

/-- **Sah's lemma in every degree.** If `z` is central in `G` and acts on `X` by a scalar `r` with
`r - 1` a unit, then `Hⁿ(G, X) = 0` for every `n`. -/
theorem subsingleton_continuousCohomology_of_smul_eq (hz : ∀ g, Commute z g) {r : R}
    (hzr : ∀ v, X.ρ z v = r • v) (hr : IsUnit (r - 1)) (n : ℕ) :
    Subsingleton (continuousCohomology n X) := by
  have : IsIso ((r - 1) • 𝟙 X) :=
    ⟨(↑hr.unit⁻¹ : R) • 𝟙 X, by simp [smul_smul], by simp [smul_smul]⟩
  refine subsingleton_continuousCohomology_of_commute hz ((r - 1) • 𝟙 X) (fun v => ?_) n
  rw [TopRep.hom_smul, smul_apply, TopRep.hom_id, ContIntertwiningMap.id_apply, hzr, sub_smul,
    one_smul]

end CommRing

section SpecialLinearGroup

variable {R : Type*} [CommRing R] [TopologicalSpace R]
  {m : Type*} [Fintype m] [DecidableEq m] [Fact (Even (Fintype.card m))]
  {K : Type*} [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  [LocallyCompactSpace (Matrix.SpecialLinearGroup m K)]

/-- **Representations of `SL(m, K)` on which `-1` acts by `-1` have no continuous cohomology.**
For `m` of even cardinality, the matrix `-1` is central in `SL(m, K)`. If it acts on `X` by `-1`
and `2` is a unit of the coefficient ring, then `Hⁱ(SL(m, K), X) = 0` for every `i`. -/
theorem subsingleton_continuousCohomology_specialLinearGroup
    {X : TopRep R (Matrix.SpecialLinearGroup m K)} (h : ∀ v, X.ρ (-1) v = -v) (h2 : IsUnit (2 : R))
    (i : ℕ) : Subsingleton (continuousCohomology i X) :=
  subsingleton_continuousCohomology_of_smul_eq (z := -1) (r := -1) Commute.neg_one_left
    (fun v => by rw [h, neg_one_smul]) (by rw [(by ring : (-1 : R) - 1 = -2)]; exact h2.neg) i

/-- For an odd prime `p`, a representation of `SL₂(ℚ_p)` over `𝔽_p` on which `-1` acts by `-1` has
no continuous cohomology; local compactness of `SL₂(ℚ_p)` is found by instance search. -/
example {p : ℕ} [Fact p.Prime] (hp : p ≠ 2)
    {X : TopRep (ZMod p) (Matrix.SpecialLinearGroup (Fin 2) ℚ_[p])} (h : ∀ v, X.ρ (-1) v = -v)
    (i : ℕ) : Subsingleton (continuousCohomology i X) :=
  subsingleton_continuousCohomology_specialLinearGroup h
    (Ne.isUnit (by
      rw [← Nat.cast_ofNat, Ne, ZMod.natCast_eq_zero_iff, Nat.dvd_prime Nat.prime_two]
      exact fun h => h.elim (Fact.out : p.Prime).ne_one hp)) i

end SpecialLinearGroup

end TauCeti.ContinuousCohomology
