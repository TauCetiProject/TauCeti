/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.GroupExtension.Cohomology

import TauCeti.Algebra.Group.Tower

/-!
# Classes in `H²` with values in an inverse limit

Let `B` be the inverse limit of a sequence `A n` of commutative topological `Γ`-groups with
surjective transitions. If `H¹(Γ, A n)` is trivial for each `n`, a class in the explicit continuous
cohomology `H²(Γ, B)` is determined by its images in the groups `H²(Γ, A n)`.

For discrete coefficient modules and the cohomology of homogeneous continuous cochains,
`TauCeti.ContinuousCohomology.milnorShortComplex_shortExact` gives the complete sequence
`0 → lim¹ Hⁿ → Hⁿ⁺¹(lim) → lim Hⁿ⁺¹ → 0`. Here the groups `A n` are not assumed discrete, and the
cocycles are explicit.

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

/-- If `H¹(Γ, M)` is trivial, two continuous functions `Γ → M` with the same coboundary differ by
the coboundary of an element of `M`. -/
private theorem exists_eq_mul_of_coboundary_eq {Γ M : Type*} [Group Γ] [TopologicalSpace Γ]
    [CommGroup M] [TopologicalSpace M] [IsTopologicalGroup M] [MulDistribMulAction Γ M]
    [Subsingleton (NonabelianH1 Γ M)] {x y : Γ → M} (hx : Continuous x) (hy : Continuous y)
    (h : ∀ g k, g • y k / y (g * k) * y g = g • x k / x (g * k) * x g) :
    ∃ t : M, ∀ g, y g = x g * (t⁻¹ * g • t) := by
  let δ : NonabelianH1.Cocycle Γ M := ⟨fun g ↦ y g / x g, hy.div' hx, fun g k ↦ by
    have h1 : y (g * k) = g • y k * y g / (g • x k / x (g * k) * x g) := by
      rw [← h g k]
      apply Additive.ofMul.injective
      simp only [ofMul_mul, ofMul_div]
      abel
    rw [h1, smul_div']
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel⟩
  obtain ⟨t, ht⟩ := NonabelianH1.mk_eq_one_iff.1 (Subsingleton.elim (NonabelianH1.mk δ) 1)
  exact ⟨t, fun g ↦ by rw [← ht g]; exact (mul_div_cancel _ _).symm⟩

/-- The coboundary of a function `Γ → M` does not change when the function is multiplied by the
coboundary of an element of `M`. -/
private theorem coboundary_mul_eq {Γ M : Type*} [Group Γ] [CommGroup M] [MulDistribMulAction Γ M]
    (x : Γ → M) (m : M) (g k : Γ) :
    g • (x k * (m⁻¹ * k • m)) / (x (g * k) * (m⁻¹ * (g * k) • m)) * (x g * (m⁻¹ * g • m)) =
      g • x k / x (g * k) * x g := by
  simp only [smul_mul', smul_inv', mul_smul]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_div, ofMul_inv]
  abel

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] [ContinuousMul Γ]
  {A : ℕ → Type v} [∀ n, CommGroup (A n)] [∀ n, TopologicalSpace (A n)]
  [∀ n, IsTopologicalGroup (A n)] [∀ n, MulDistribMulAction Γ (A n)] [∀ n, ContinuousSMul Γ (A n)]
  {B : Type w} [CommGroup B] [TopologicalSpace B] [IsTopologicalGroup B] [MulDistribMulAction Γ B]
  [ContinuousSMul Γ B]

/-- **A class in the cohomology of a limit is trivial if its images are trivial.** Let `B` be the
inverse limit of a sequence `A n` of commutative topological `Γ`-groups with continuous surjective
transitions: `B` embeds into the product by the maps `π n`, and each compatible family comes from
`B`. If `H¹(Γ, A n)` is trivial for each `n`, a class in `H²(Γ, B)` with trivial image in
`H²(Γ, A n)` for each `n` is trivial. -/
theorem eq_zero_of_forall_explicitCoeff2_eq_zero (a : ∀ n, A (n + 1) →*[Γ] A n)
    (hac : ∀ n, Continuous (a n)) (ha : ∀ n, Function.Surjective (a n)) (π : ∀ n, B →*[Γ] A n)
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
  have h2 n : ∃ t : A n, ∀ g, a n (x (n + 1) g) = x n g * (t⁻¹ * g • t) :=
    exists_eq_mul_of_coboundary_eq (hxc n) ((hac n).comp (hxc (n + 1))) fun g k ↦ by
      have h3 := congrArg (a n) (hx (n + 1) g k)
      rw [map_mul, map_div, map_smul, haπ] at h3
      exact h3.trans (hx n g k).symm
  choose t ht using h2
  -- Elements `m n` correct the functions to a compatible family, which gives `y : Γ → B`.
  obtain ⟨m, hm⟩ := GroupTower.exists_mul_map_inv_eq (G := A)
    (fun n ↦ (a n : A (n + 1) →* A n)) ha t
  replace hm n : a n (m (n + 1)) = m n * (t n)⁻¹ := by
    have h3 : m n * (a n (m (n + 1)))⁻¹ = t n := hm n
    rw [← h3, mul_inv_rev, inv_inv, mul_comm (a n _), mul_inv_cancel_left]
  have h3 g : ∃ b, ∀ n, π n b = x n g * ((m n)⁻¹ * g • m n) := by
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
    exact (hxc n).mul (continuous_const.mul (continuous_id.smul continuous_const))
  refine (FactorSet.contCohomologyClass_eq_zero_iff _ _).2
    ⟨y, hyc, fun g k ↦ hπ.injective (funext fun n ↦ ?_)⟩
  rw [map_mul, map_div, map_smul, hy, hy, hy, ← hx n g k]
  exact coboundary_mul_eq (x n) (m n) g k

/-- **A class in the cohomology of a limit is determined by its images.** Let `B` be the inverse
limit of a sequence `A n` of commutative topological `Γ`-groups with continuous surjective
transitions: `B` embeds into the product by the maps `π n`, and each compatible family comes from
`B`. If `H¹(Γ, A n)` is trivial for each `n`, two classes in `H²(Γ, B)` with the same image in
`H²(Γ, A n)` for each `n` are equal. -/
theorem eq_of_forall_explicitCoeff2_eq (a : ∀ n, A (n + 1) →*[Γ] A n)
    (hac : ∀ n, Continuous (a n)) (ha : ∀ n, Function.Surjective (a n)) (π : ∀ n, B →*[Γ] A n)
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
