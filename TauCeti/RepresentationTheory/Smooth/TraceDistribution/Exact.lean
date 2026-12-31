/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Smooth.TraceDistribution

/-!
# The trace distribution along short exact sequences

Let `G` be a topological group whose compact open subgroups of pro-order invertible in a commutative
ring `A` form a neighbourhood basis of `1`. For such a subgroup `K` the averaging projector makes
the functor `V ↦ V^K` exact on smooth representations. This file draws two consequences.

* The class of smooth representations with finite projective invariants is closed under
  subrepresentations and quotients which split over `A`.
* The trace distribution is additive: for a short exact sequence `0 → W → V → U → 0` of smooth
  representations with finite projective invariants,
  `tr.dist(V) = tr.dist(W) + tr.dist(U)`.

## Main results

* `Representation.HasFiniteProjectiveInvariants.of_leftInverse`,
  `Representation.HasFiniteProjectiveInvariants.of_rightInverse`: subrepresentations and quotients
  which split over `A`.
* `Representation.traceDistribution_eq_add_of_exact`: additivity of the trace distribution.
* `Representation.traceDistribution_congr`: invariance under equivalence.

## References

* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §2.3, Corollary 1, for the exactness of
  `V ↦ V^K`.
-/

public section

open Function TauCeti TauCeti.HaarMeasureWithValues

namespace Representation

variable {A G W V U : Type*} [CommRing A] [Group G] [TopologicalSpace G]
  [AddCommGroup W] [Module A W] [AddCommGroup V] [Module A V] [AddCommGroup U] [Module A U]
  {σ : Representation A G W} {ρ : Representation A G V} {τ : Representation A G U}

namespace HasFiniteProjectiveInvariants

variable [SeparatelyContinuousMul G]

omit [SeparatelyContinuousMul G] in
/-- It suffices that `W^K` is a retract of `V^K` for every `K`, where `V` has finite projective
invariants. -/
private theorem of_retract [ρ.HasFiniteProjectiveInvariants]
    (h : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → HasUnitProOrder A K →
      ∃ (i : invariants (σ.comp (K : Subgroup G).subtype) →ₗ[A]
          invariants (ρ.comp (K : Subgroup G).subtype))
        (q : invariants (ρ.comp (K : Subgroup G).subtype) →ₗ[A]
          invariants (σ.comp (K : Subgroup G).subtype)), q ∘ₗ i = LinearMap.id) :
    σ.HasFiniteProjectiveInvariants := by
  refine ⟨fun K hK hKA ↦ ?_, fun K hK hKA ↦ ?_⟩ <;> obtain ⟨i, q, hq⟩ := h K hK hKA
  · have := finite_invariants (ρ := ρ) K hK hKA
    exact .of_surjective q (LinearMap.surjective_of_comp_eq_id _ _ hq)
  · have := projective_invariants (ρ := ρ) K hK hKA
    exact .of_split i q hq

/-- **Split subrepresentations.** If `V` has finite projective invariants and `f : W → V` is an
intertwining map with an `A`-linear retraction, then `W` has finite projective invariants. -/
theorem of_leftInverse [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
    (f : σ.IntertwiningMap ρ) {r : V →ₗ[A] W} (hr : LeftInverse r f) :
    σ.HasFiniteProjectiveInvariants := by
  have := IsSmooth.of_injective f hr.injective
  refine of_retract (ρ := ρ) fun K hK hKA ↦ ?_
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  let σ' := σ.comp (K : Subgroup G).subtype
  refine ⟨(f.res (K : Subgroup G).subtype).invariantsMap,
    (isProj_smoothAverage σ' hKA).codRestrict ∘ₗ r ∘ₗ Submodule.subtype _,
    LinearMap.ext fun w ↦ ?_⟩
  simp [hr (w : W)]

/-- **Split quotients.** If `V` has finite projective invariants and `g : V → U` is an intertwining
map with an `A`-linear section, then `U` has finite projective invariants. -/
theorem of_rightInverse [ρ.IsSmooth] [ρ.HasFiniteProjectiveInvariants]
    (g : ρ.IntertwiningMap τ) {s : U →ₗ[A] V} (hs : RightInverse s g) :
    τ.HasFiniteProjectiveInvariants := by
  have := IsSmooth.of_surjective g hs.surjective
  refine of_retract (ρ := ρ) fun K hK hKA ↦ ?_
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  let ρ' := ρ.comp (K : Subgroup G).subtype
  let τ' := τ.comp (K : Subgroup G).subtype
  let g' : IntertwiningMap ρ' τ' := g.res (K : Subgroup G).subtype
  refine ⟨(isProj_smoothAverage ρ' hKA).codRestrict ∘ₗ s ∘ₗ Submodule.subtype _,
    g'.invariantsMap, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
  have h := IntertwiningMap.map_smoothAverage ρ' hKA g' (s u)
  have hu : g' (s u) = u := by
    rw [IntertwiningMap.coe_res]
    exact hs u
  rw [hu, smoothAverage_apply_of_mem_invariants τ' hKA u.property] at h
  simpa using h

end HasFiniteProjectiveInvariants

/-! ### Additivity -/

variable [IsTopologicalGroup G] [T2Space G]

/-- **The trace distribution is additive.** For a short exact sequence `0 → W → V → U → 0` of smooth
representations with finite projective invariants, the trace distribution of `V` is the sum of those
of `W` and `U`. -/
theorem traceDistribution_eq_add_of_exact [σ.IsSmooth] [ρ.IsSmooth]
    [τ.IsSmooth] [σ.HasFiniteProjectiveInvariants] [ρ.HasFiniteProjectiveInvariants]
    [τ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder A G) (f : σ.IntertwiningMap ρ)
    (g : ρ.IntertwiningMap τ) (hf : Injective f) (hg : Surjective g) (hfg : Exact f g) :
    ρ.traceDistribution hG = σ.traceDistribution hG + τ.traceDistribution hG := by
  ext φ μ
  obtain ⟨K, hKc, hKu, -, hφ⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG ⊤ φ
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hKc
  obtain ⟨_, _, hσ⟩ := σ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hφ μ
  obtain ⟨_, _, hρ⟩ := ρ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hφ μ
  obtain ⟨_, _, hτ⟩ := τ.traceDistribution_eq_projectiveTrace_of_isCompact hG hKc hKu hφ μ
  -- The coercions of `K` to a type, directly and through `Subgroup G`, agree definitionally.
  have hKu' : HasUnitProOrder A (K : Subgroup G) := hKu
  let f' := f.res (K : Subgroup G).subtype
  let g' := g.res (K : Subgroup G).subtype
  have hf' : Injective f' := by rwa [IntertwiningMap.coe_res]
  have hg' : Surjective g' := by rwa [IntertwiningMap.coe_res]
  have hfg' : Exact f' g' := by rwa [IntertwiningMap.coe_res, IntertwiningMap.coe_res]
  rw [LinearMap.add_apply, LinearMap.add_apply, hρ, hσ, hτ]
  -- The sequence `0 → W^K → V^K → U^K → 0` is exact, and the operators commute with its maps.
  refine LinearMap.projectiveTrace_eq_add_of_exact (f'.invariantsMap_injective hf')
    (g'.invariantsMap_surjective hKu' hg') (f'.invariantsMap_exact g' hf' hfg') ?_ ?_
  · ext w
    simp [f', IntertwiningMap.coe_res, map_integratedAction]
  · ext v
    simp only [LinearMap.comp_apply, IntertwiningMap.coe_invariantsMap_apply]
    rw [coe_integratedActionInvariants_apply, coe_integratedActionInvariants_apply]
    simp [g', IntertwiningMap.coe_res, map_integratedAction]

/-- Equivalent representations have the same trace distribution. -/
theorem traceDistribution_congr [ρ.IsSmooth] [τ.IsSmooth]
    [ρ.HasFiniteProjectiveInvariants] [τ.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A G) (e : ρ.Equiv τ) :
    ρ.traceDistribution hG = τ.traceDistribution hG := by
  -- Apply additivity to `0 → 0 → V → U → 0`.
  have h := traceDistribution_eq_add_of_exact (σ := trivial A G PUnit.{1}) hG 0 e.toIntertwiningMap
    (injective_of_subsingleton _) e.toLinearEquiv.surjective fun v ↦ by
      simpa [eq_comm] using e.toLinearEquiv.map_eq_zero_iff (x := v)
  rw [h]
  ext f μ
  simp [traceDistribution_trivial]

end Representation
