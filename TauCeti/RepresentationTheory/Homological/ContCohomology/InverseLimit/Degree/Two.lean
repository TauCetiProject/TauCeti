/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Tower
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.GroupExtension.Cohomology

import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Central.Defect

/-!
# Classes in `H²` with values in an inverse limit

Let `B` be the inverse limit of a sequence `A n` of commutative topological `Γ`-groups with trivial
`lim¹`. If `H¹(Γ, A n)` is trivial for each `n`, a class in the explicit continuous cohomology
`H²(Γ, B)` is determined by its images in the groups `H²(Γ, A n)`. The term `lim¹` is trivial if the
transitions are surjective (`TauCeti.GroupTower.subsingleton_limOne_of_surjective`).

For towers of discrete coefficient modules with surjective transitions, and the cohomology of
homogeneous continuous cochains, `TauCeti.ContinuousCohomology.milnorShortComplex_shortExact` gives
the complete sequence `0 → lim¹ Hⁿ → Hⁿ⁺¹(lim) → lim Hⁿ⁺¹ → 0`. Here the groups `A n` are not
assumed discrete, the transitions need only have trivial `lim¹`, and the cocycles are explicit.

## Main results

* `TauCeti.ContCohomology.eq_zero_of_forall_explicitCoeff2_eq_zero`: a class with trivial images at
  all levels is trivial.
* `TauCeti.ContCohomology.eq_of_forall_explicitCoeff2_eq`: two classes with the same images at all
  levels are equal.

## References

* K. Rubin, *Euler Systems*, Appendix B, §2.
-/

public section

open Topology

namespace TauCeti.ContCohomology

universe u v w

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
  {A : ℕ → Type v} [∀ n, CommGroup (A n)] [∀ n, TopologicalSpace (A n)]
  [∀ n, IsTopologicalGroup (A n)] [∀ n, MulDistribMulAction Γ (A n)] [∀ n, ContinuousSMul Γ (A n)]
  {B : Type w} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [MulDistribMulAction Γ B]
  [ContinuousSMul Γ B]

/-- **A class in the cohomology of a limit is trivial if its images are trivial.** Let `B` be the
inverse limit of a sequence `A n` of commutative topological `Γ`-groups with continuous transitions:
`B` embeds into the product by the maps `π n`, and each compatible family comes from `B`. If `lim¹`
of the sequence is trivial, for example for surjective transitions
(`TauCeti.GroupTower.subsingleton_limOne_of_surjective`), and `H¹(Γ, A n)` is trivial for each `n`,
a class in `H²(Γ, B)` with trivial image in `H²(Γ, A n)` for each `n` is trivial. -/
theorem eq_zero_of_forall_explicitCoeff2_eq_zero (a : ∀ n, A (n + 1) →*[Γ] A n)
    (hac : ∀ n, Continuous (a n))
    (ha : Subsingleton (GroupTower.limOne fun n ↦ (a n : A (n + 1) →* A n))) (π : ∀ n, B →*[Γ] A n)
    (hπ : IsEmbedding fun b n ↦ π n b) (haπ : ∀ n b, a n (π (n + 1) b) = π n b)
    (hlim : ∀ x : ∀ n, A n, (∀ n, a n (x (n + 1)) = x n) → ∃ b, ∀ n, π n b = x n)
    [∀ n, Subsingleton (NonabelianH1 Γ (A n))] {c : H2 Γ (Additive B)}
    (h : ∀ n, explicitCoeff2 Γ (Additive B) (π n).toAdditive
      ((π n).continuous_toAdditive ((continuous_apply n).comp hπ.continuous)) c = 0) :
    c = 0 := by
  obtain ⟨α, hα, rfl⟩ := FactorSet.exists_contCohomologyClass_eq c
  have hπc n : Continuous (π n) := (continuous_apply n).comp hπ.continuous
  -- The image of the factor set at each level is the coboundary of a function `x n`.
  have h1 n : ∃ x : Γ → A n, Continuous x ∧
      ∀ g k, g • x k / x (g * k) * x g = π n (α (g, k)) := by
    obtain ⟨x, hx, hxα⟩ := (FactorSet.contCohomologyClass_eq_zero_iff (α.map (π n))
      (α.continuous_map (π n) (hπc n) hα)).1
        (by rw [FactorSet.contCohomologyClass_map α (π n) (hπc n) hα, h])
    exact ⟨x, hx, fun g k ↦ (hxα g k).trans (by simp)⟩
  choose x hxc hx using h1
  -- Successive functions have the same coboundary, so they differ by an element `t n`.
  have h2 n : ∃ t : A n, ∀ g, a n (x (n + 1) g) = t⁻¹ * x n g * g • t :=
    NonabelianH1.exists_eq_twist_of_coboundary_eq (hxc n) ((hac n).comp (hxc (n + 1)))
      fun g k ↦ by
        have h3 := congrArg (a n) (hx (n + 1) g k)
        rw [map_mul, map_div, map_smul, haπ] at h3
        exact h3.trans (hx n g k).symm
  choose t ht using h2
  -- As `lim¹` is trivial, twists by elements `m n` give a compatible family, hence `y : Γ → B`.
  obtain ⟨m, hm⟩ := (GroupTower.limOne_mk_eq_mk_iff (fun n ↦ (a n : A (n + 1) →* A n))
    (x := t) (y := 1)).1 (Subsingleton.elim _ _)
  replace hm n : a n (m (n + 1)) = (t n)⁻¹ * m n := by
    have h3 : m n * 1 * (a n (m (n + 1)))⁻¹ = t n := hm n
    rw [← h3, mul_one, mul_inv_rev, inv_inv, inv_mul_cancel_right]
  have h3 g : ∃ b, ∀ n, π n b = (m n)⁻¹ * x n g * g • m n := by
    refine hlim _ fun n ↦ ?_
    rw [map_mul, map_mul, map_inv, map_smul, hm, ht, smul_mul', smul_inv']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_inv]
    abel
  choose y hy using h3
  have hyc : Continuous y := by
    rw [hπ.isInducing.continuous_iff, continuous_pi_iff]
    intro n
    refine Continuous.congr ?_ fun g ↦ (hy g n).symm
    exact (continuous_const.mul (hxc n)).mul (continuous_id.smul continuous_const)
  refine (FactorSet.contCohomologyClass_eq_zero_iff _ _).2
    ⟨y, hyc, fun g k ↦ hπ.injective (funext fun n ↦ ?_)⟩
  rw [map_mul, map_div, map_smul, hy, hy, hy, ← hx n g k]
  -- A twist does not change the coboundary of `x n`, which is its defect.
  simpa only [NonabelianH1.defect_apply, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using
    NonabelianH1.defect_twist_of_commute (b := x n) (u := m n) (p := (g, k)) (Commute.all _ _)

/-- **A class in the cohomology of a limit is determined by its images.** Let `B` be the inverse
limit of a sequence `A n` of commutative topological `Γ`-groups with continuous transitions: `B`
embeds into the product by the maps `π n`, and each compatible family comes from `B`. If `lim¹` of
the sequence is trivial, for example for surjective transitions
(`TauCeti.GroupTower.subsingleton_limOne_of_surjective`), and `H¹(Γ, A n)` is trivial for each `n`,
two classes in `H²(Γ, B)` with the same image in `H²(Γ, A n)` for each `n` are equal. -/
theorem eq_of_forall_explicitCoeff2_eq (a : ∀ n, A (n + 1) →*[Γ] A n)
    (hac : ∀ n, Continuous (a n))
    (ha : Subsingleton (GroupTower.limOne fun n ↦ (a n : A (n + 1) →* A n))) (π : ∀ n, B →*[Γ] A n)
    (hπ : IsEmbedding fun b n ↦ π n b) (haπ : ∀ n b, a n (π (n + 1) b) = π n b)
    (hlim : ∀ x : ∀ n, A n, (∀ n, a n (x (n + 1)) = x n) → ∃ b, ∀ n, π n b = x n)
    [∀ n, Subsingleton (NonabelianH1 Γ (A n))] {c c' : H2 Γ (Additive B)}
    (h : ∀ n, explicitCoeff2 Γ (Additive B) (π n).toAdditive
        ((π n).continuous_toAdditive ((continuous_apply n).comp hπ.continuous)) c =
      explicitCoeff2 Γ (Additive B) (π n).toAdditive
        ((π n).continuous_toAdditive ((continuous_apply n).comp hπ.continuous)) c') :
    c = c' :=
  sub_eq_zero.1 <| eq_zero_of_forall_explicitCoeff2_eq_zero a hac ha π hπ haπ hlim fun n ↦ by
    rw [map_sub, h, sub_self]

end TauCeti.ContCohomology
