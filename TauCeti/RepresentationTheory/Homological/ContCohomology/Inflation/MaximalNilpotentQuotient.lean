/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Nilpotent
public import TauCeti.RepresentationTheory.Homological.ContCohomology.ExplicitFunctoriality
public import TauCeti.Topology.Algebra.Group.LowerCentralSeries.MaximalProP
import TauCeti.GroupTheory.GroupExtension.Of.Nilpotent
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Extension
import TauCeti.Topology.Algebra.GroupExtension.Cohomology

/-!
# Inflation from nilpotent quotients read in the maximal nilpotent quotients

Let `G` be a topological group, let `G^n = G ⧸ γ_n` be its maximal quotient of nilpotency class at
most `n` (`TauCeti.maximalNilpotentQuotient`), and let `G^n(p)` be the maximal pro-`p` quotient of
`G^n`. Let `ρ` be a continuous homomorphism from `G^n` to a nilpotent topological group `B` of class
less than `n`; for `n ≥ 2` the group `B` may be any abelian group. Let `P` be a T₁ topological
abelian group on which everything acts trivially. This file proves that a class `c ∈ H²(B, P)`
inflates to zero in `H²(G, P)` if and only if it already inflates to zero in `H²(G^n, P)`
(`TauCeti.ContCohomology.explicitMap2_comp_maximalNilpotentQuotient_eq_zero_iff`), and the same for
`G^n(p)` when `B` and `P` are profinite and pro-`p`. Taking `n = 2`, the vanishing of a class
inflated from an abelian quotient can be read in the two-step nilpotent quotient `G^2`.

The class `c` is the class of a continuous factor set `α` of `B` with values in `P`
(`TauCeti.FactorSet.exists_contCohomologyClass_eq`). If `x : G → P` is a continuous primitive of
the inflation of `α`, then `g ↦ (-x g, ρ g)` is a continuous homomorphism from `G` to the twisted
product of `α`. As a central extension of `B`, that group has class at most `n`
(`TauCeti.FactorSet.top_lowerCentralSeries_extension_eq_bot`), and it is pro-`p` when `B` and `P`
are (`GroupExtension.isProP`). So the homomorphism factors through `G^n`, respectively `G^n(p)`,
and the `P`-coordinate of the factorization gives a primitive there. For `G^n` it suffices that `P`
is T₁: `ρ` already factors, so on `γ_n` the homomorphism takes values in the copy of `P`, where its
kernel is closed. For `G^n(p)` this is the universal property.

## Main results

* `TauCeti.ContCohomology.explicitMap2_comp_maximalNilpotentQuotient_eq_zero_iff`: a class inflated
  from a quotient of `G^n` of class less than `n` vanishes on `G` exactly when it vanishes on `G^n`.
* `explicitMap2_comp_maximalProPQuotient_maximalNilpotentQuotient_eq_zero_iff`, in the namespace
  `TauCeti.ContCohomology`: the same for `G^n(p)` and profinite pro-`p` groups `B` and `P`.

## References

* P. Koymans and C. Pagano, *Two-step nilpotent extensions are not anabelian*, Math. Z. **306**
  (2024), art. 31, Section 1.
-/

public section

namespace TauCeti.ContCohomology

open Multiplicative FactorSet FactorSet.Extension

universe u uB uP

/-! ### Descent along a quotient map -/

section Descent

variable {B : Type uB} [Group B] [TopologicalSpace B] [ContinuousMul B]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
    [DistribMulAction B P] [ContinuousSMul B P]

/-- Every class of `H²(B, P)` is represented by a continuous factor set `α`, and its pullback along
`φ : H → B` vanishes exactly when the pullback of `α` has a continuous primitive; for trivial
actions. -/
private theorem exists_factorSet_forall_explicitMap2_eq_zero_iff
    (htB : ∀ (b : B) (z : P), b • z = z) (c : H2 B P) :
    ∃ α : FactorSet B (Multiplicative P), Continuous ⇑α ∧
      ∀ {H : Type u} [Group H] [TopologicalSpace H] [ContinuousMul H] [DistribMulAction H P]
        [ContinuousSMul H P] (φ : H →ₜ* B) (htH : ∀ (h : H) (z : P), h • z = z),
        explicitMap2 B P H P φ (.id P) continuous_id (fun h z ↦ by simp [htB, htH]) c = 0 ↔
          ∃ x : H → P, Continuous x ∧
            ∀ h k : H, x h + x k - x (h * k) = toAdd (α (φ h, φ k)) := by
  -- `Additive (Multiplicative P)` is `P` with the same group, topology and action instances, so
  -- the factor-set statements for the multiplicative coefficients `Multiplicative P` apply to
  -- `c : H2 B P` as they stand; `key.trans` below uses this again to read `explicitMap2` on
  -- `Additive (Multiplicative P)` as `explicitMap2` on `P`.
  obtain ⟨α, hα, hc⟩ := exists_contCohomologyClass_eq (M := Multiplicative P) c
  refine ⟨α, hα, fun {H} _ _ _ _ _ φ htH ↦ ?_⟩
  have hφ (h : H) (z : Multiplicative P) : h • z = φ h • z :=
    toAdd.injective (by simp [htB, htH])
  have key := (α.comap (φ : H →* B) hφ).contCohomologyClass_eq_zero_iff
    (α.continuous_comap φ hφ hα)
  rw [contCohomologyClass_comap (hα := hα), hc] at key
  refine key.trans ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    refine ⟨fun g ↦ toAdd (x g), continuous_toAdd.comp hx, fun g k ↦ ?_⟩
    have := congrArg toAdd (h g k)
    simp only [comap_apply, toAdd_mul, toAdd_div, toAdd_smul, htH] at this
    refine Eq.trans ?_ this
    abel
  · rintro ⟨x, hx, h⟩
    refine ⟨fun g ↦ ofAdd (x g), continuous_ofAdd.comp hx, fun g k ↦ toAdd.injective ?_⟩
    simp only [comap_apply, toAdd_mul, toAdd_div, toAdd_smul, htH, toAdd_ofAdd]
    refine Eq.trans ?_ (h g k)
    abel

variable {G Q : Type u} [Group G] [TopologicalSpace G] [ContinuousMul G]
  [Group Q] [TopologicalSpace Q] [ContinuousMul Q]
  [DistribMulAction G P] [ContinuousSMul G P] [DistribMulAction Q P] [ContinuousSMul Q P]

/-- **Descent of the vanishing of an inflated class along a quotient map.** Let `f : G → Q` be a
continuous surjective homomorphism and `ρ : Q → B` a continuous homomorphism such that every
continuous lift of `ρ ∘ f` to the twisted product of a continuous factor set factors continuously
through `f`. Then a class of `H²(B, P)` inflates to zero on `G` exactly when it inflates to zero on
`Q`; for trivial actions. -/
private theorem explicitMap2_comp_eq_zero_iff_of_forall_exists
    (htB : ∀ (b : B) (z : P), b • z = z) (htG : ∀ (g : G) (z : P), g • z = z)
    (htQ : ∀ (q : Q) (z : P), q • z = z) (f : G →ₜ* Q) (hf : Function.Surjective f) (ρ : Q →ₜ* B)
    (hfac : ∀ α : FactorSet B (Multiplicative P), Continuous ⇑α → ∀ L : G →* α.Extension,
      Continuous L → (∀ g, (L g).right = ρ (f g)) →
      ∃ L' : Q →* α.Extension, Continuous L' ∧ ∀ g, L' (f g) = L g)
    (c : H2 B P) :
    explicitMap2 B P G P (ρ.comp f) (.id P) continuous_id (fun g z ↦ by simp [htB, htG]) c = 0 ↔
      explicitMap2 B P Q P ρ (.id P) continuous_id (fun q z ↦ by simp [htB, htQ]) c = 0 := by
  obtain ⟨α, hα, hc⟩ := exists_factorSet_forall_explicitMap2_eq_zero_iff htB c
  rw [hc _ htG, hc _ htQ]
  constructor
  · rintro ⟨x, hx, h⟩
    -- The pair `(-x, ρ ∘ f)` is a continuous homomorphism to the twisted product of `α`.
    let L : G →* α.Extension := MonoidHom.mk' (fun g ↦ ⟨ofAdd (-x g), ρ (f g)⟩) fun g k ↦ by
      refine Extension.ext (toAdd.injective ?_) (by simp)
      have := h g k
      simp only [ContinuousMonoidHom.comp_toFun] at this
      simp only [mul_left, toAdd_mul, toAdd_smul, toAdd_ofAdd, htB, ← this]
      abel
    have hL : Continuous L := isInducing_leftRight.continuous_iff.2
      ((continuous_ofAdd.comp hx.neg).prodMk (ρ.continuous.comp f.continuous))
    obtain ⟨L', hL', hL'f⟩ := hfac α hα L hL fun _ ↦ rfl
    have hright (q : Q) : (L' q).right = ρ q := by
      obtain ⟨g, rfl⟩ := hf q
      exact congrArg Extension.right (hL'f g)
    refine ⟨fun q ↦ -toAdd (L' q).left, (continuous_toAdd.comp (continuous_left.comp hL')).neg,
      fun q r ↦ ?_⟩
    simp only [map_mul, mul_left, toAdd_mul, toAdd_smul, htB, hright]
    abel
  · rintro ⟨x, hx, h⟩
    exact ⟨fun g ↦ x (f g), hx.comp f.continuous, fun g k ↦ by
      simpa only [map_mul, ContinuousMonoidHom.comp_toFun] using h (f g) (f k)⟩

end Descent

/-! ### The maximal nilpotent quotients -/

section MaximalNilpotentQuotient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n p : ℕ}
  {B : Type uB} [Group B] [TopologicalSpace B] [Group.IsNilpotent B]
  {P : Type uP} [AddCommGroup P] [TopologicalSpace P] [IsTopologicalAddGroup P]
  [DistribMulAction B P] [ContinuousSMul B P] [DistribMulAction G P] [ContinuousSMul G P]

/-- **Inflation from a nilpotent quotient can be read in the maximal quotient of class `n`.** Let
`ρ : G^n → B` be a continuous homomorphism from the maximal quotient `G^n = G ⧸ γ_n` of class at
most `n` to a nilpotent group `B` of class less than `n`; for `n ≥ 2`, any abelian `B` is allowed.
For trivial actions on a T₁ (for a topological group, equivalently Hausdorff) coefficient group `P`,
a class of `H²(B, P)` inflates to zero in `H²(G, P)` if and only if it inflates to zero in
`H²(G^n, P)`. -/
theorem explicitMap2_comp_maximalNilpotentQuotient_eq_zero_iff [ContinuousMul B] [T1Space P]
    [DistribMulAction (maximalNilpotentQuotient n G) P]
    [ContinuousSMul (maximalNilpotentQuotient n G) P]
    (hn : Group.nilpotencyClass B < n) (htB : ∀ (b : B) (z : P), b • z = z)
    (htG : ∀ (g : G) (z : P), g • z = z)
    (htQ : ∀ (q : maximalNilpotentQuotient n G) (z : P), q • z = z)
    (ρ : maximalNilpotentQuotient n G →ₜ* B) (c : H2 B P) :
    explicitMap2 B P G P
        (ρ.comp ⟨maximalNilpotentQuotient.mk n G, maximalNilpotentQuotient.continuous_mk n G⟩)
        (.id P) continuous_id (fun g z ↦ by simp [htB, htG]) c = 0 ↔
      explicitMap2 B P (maximalNilpotentQuotient n G) P ρ (.id P) continuous_id
        (fun q z ↦ by simp [htB, htQ]) c = 0 := by
  refine explicitMap2_comp_eq_zero_iff_of_forall_exists htB htG htQ _
    (maximalNilpotentQuotient.mk_surjective n G) ρ (fun α _ L hL hLr ↦ ?_) c
  -- On `γ_n` the homomorphism `L` takes values in the copy of `P`, where its kernel is closed, and
  -- it kills the algebraic lower central term, since its target has class at most `n`.
  let N : Subgroup G := closedLowerCentralSeries G n ⊓ L.ker
  have hN : IsClosed (N : Set G) := by
    have hNeq : (N : Set G) =
        (closedLowerCentralSeries G n : Set G) ∩ (fun g ↦ toAdd (L g).left) ⁻¹' {0} := by
      ext g
      simp only [N, Subgroup.coe_inf, Set.mem_inter_iff, SetLike.mem_coe, MonoidHom.mem_ker,
        Set.mem_preimage, Set.mem_singleton_iff, and_congr_right_iff]
      refine fun hg ↦ ⟨fun h1 ↦ by rw [h1, one_left, toAdd_one], fun h0 ↦
        Extension.ext (toAdd.injective h0) ((hLr g).trans ?_)⟩
      exact (congrArg ρ ((QuotientGroup.eq_one_iff g).2 hg)).trans (map_one ρ)
    rw [hNeq]
    exact (isClosed_closedLowerCentralSeries n).inter
      (isClosed_singleton.preimage (continuous_toAdd.comp (continuous_left.comp hL)))
  have hker : (⊤ : Subgroup G).lowerCentralSeries n ≤ L.ker := by
    rw [← Subgroup.map_eq_bot_iff, Subgroup.map_lowerCentralSeries, ← le_bot_iff,
      ← α.top_lowerCentralSeries_extension_eq_bot (fun b z ↦ toAdd.injective (by simp [htB])) hn]
    exact Subgroup.lowerCentralSeries_mono n le_top
  have hle : closedLowerCentralSeries G n ≤ L.ker :=
    ((closedLowerCentralSeries_le_iff hN).2 (le_inf
      (closedLowerCentralSeries_eq_topologicalClosure (G := G) n ▸
        Subgroup.le_topologicalClosure _) hker)).trans inf_le_right
  exact ⟨QuotientGroup.lift _ L hle,
    (QuotientGroup.isQuotientMap_mk _).continuous_iff.2 hL, fun _ ↦ rfl⟩

/-- **Inflation from a nilpotent pro-`p` quotient can be read in the maximal pro-`p` quotient of
class `n`.** Let `G^n(p)` be the maximal pro-`p` quotient of the maximal quotient `G ⧸ γ_n` of class
at most `n`, and let `ρ : G^n(p) → B` be a continuous homomorphism to a nilpotent profinite pro-`p`
group `B` of class less than `n`; for `n ≥ 2`, any abelian profinite pro-`p` group `B` is allowed.
For trivial actions on a profinite pro-`p` abelian group `P`, a class of `H²(B, P)` inflates to zero
in `H²(G, P)` if and only if it inflates to zero in `H²(G^n(p), P)`. -/
theorem explicitMap2_comp_maximalProPQuotient_maximalNilpotentQuotient_eq_zero_iff
    [IsTopologicalGroup B] [CompactSpace B] [TotallyDisconnectedSpace B]
    [CompactSpace P] [TotallyDisconnectedSpace P]
    [DistribMulAction (maximalProPQuotient p (maximalNilpotentQuotient n G)) P]
    [ContinuousSMul (maximalProPQuotient p (maximalNilpotentQuotient n G)) P]
    (hB : IsProP p B) (hP : IsProP p (Multiplicative P)) (hn : Group.nilpotencyClass B < n)
    (htB : ∀ (b : B) (z : P), b • z = z) (htG : ∀ (g : G) (z : P), g • z = z)
    (htQ : ∀ (q : maximalProPQuotient p (maximalNilpotentQuotient n G)) (z : P), q • z = z)
    (ρ : maximalProPQuotient p (maximalNilpotentQuotient n G) →ₜ* B) (c : H2 B P) :
    explicitMap2 B P G P
        (ρ.comp ⟨(maximalProPQuotient.mk p _).comp (maximalNilpotentQuotient.mk n G),
          (maximalProPQuotient.continuous_mk p _).comp
            (maximalNilpotentQuotient.continuous_mk n G)⟩)
        (.id P) continuous_id (fun g z ↦ by simp [htB, htG]) c = 0 ↔
      explicitMap2 B P (maximalProPQuotient p (maximalNilpotentQuotient n G)) P ρ (.id P)
        continuous_id (fun q z ↦ by simp [htB, htQ]) c = 0 := by
  refine explicitMap2_comp_eq_zero_iff_of_forall_exists htB htG htQ _
    ((maximalProPQuotient.mk_surjective p _).comp (maximalNilpotentQuotient.mk_surjective n G)) ρ
    (fun α hα L hL _ ↦ ?_) c
  -- The twisted product of `α` is a profinite pro-`p` group of class at most `n`.
  have := Extension.isTopologicalGroup hα
  have hE : IsProP p α.Extension := α.groupExtension.isProP
    (by simpa only [groupExtension_inl] using continuous_inl α)
    (by simpa only [groupExtension_rightHom] using isOpenMap_rightHom α) hP hB
  obtain ⟨L', ⟨hL', hL'f⟩, -⟩ :=
    existsUnique_continuousMonoidHom_maximalProPQuotient_maximalNilpotentQuotient hE
      (α.top_lowerCentralSeries_extension_eq_bot (fun b z ↦ toAdd.injective (by simp [htB])) hn)
      L hL
  exact ⟨L', hL', hL'f⟩

end MaximalNilpotentQuotient

end TauCeti.ContCohomology
