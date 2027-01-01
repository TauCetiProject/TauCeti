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
ring `A` form a neighbourhood basis of `1`.

* The class of smooth representations with finite projective invariants is closed under
  subrepresentations and quotients which split over `A`, because for such a subgroup `K` the
  averaging projector makes the functor `V ↦ V^K` exact on smooth representations.
* The trace distribution is additive: for a short exact sequence `0 → W → V → U → 0` of smooth
  representations with finite projective invariants,
  `tr.dist(V) = tr.dist(W) + tr.dist(U)`.

## Main results

* `Representation.HasFiniteProjectiveInvariants.of_leftInverse`,
  `Representation.HasFiniteProjectiveInvariants.of_rightInverse`: subrepresentations and quotients
  which split over `A`.
* `Representation.smoothTrace_eq_add_of_exact`, `Representation.smoothTrace_congr`: the trace of
  operators with image in the invariants of an open subgroup is additive along short exact
  sequences and invariant under equivalence.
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

/-- **The trace on `leftSmoothEnd` is additive.** For a short exact sequence `0 → W → V → U → 0` of
representations with finite projective invariants, and operators `S` on `W`, `T` on `V` and `R` on
`U` with image in the invariants of an open subgroup that commute with the maps of the sequence,
`tr T = tr S + tr R`. The representations need not be smooth. -/
theorem smoothTrace_eq_add_of_exact [SeparatelyContinuousMul G]
    [σ.HasFiniteProjectiveInvariants] [ρ.HasFiniteProjectiveInvariants]
    [τ.HasFiniteProjectiveInvariants] (hG : HasCofinalUnitProOrder A G) (f : σ.IntertwiningMap ρ)
    (g : ρ.IntertwiningMap τ) (hf : Injective f) (hg : Surjective g) (hfg : Exact f g)
    {S : σ.leftSmoothEnd} {T : ρ.leftSmoothEnd} {R : τ.leftSmoothEnd}
    (hS : ∀ w, f (S.val w) = T.val (f w)) (hR : ∀ v, g (T.val v) = R.val (g v)) :
    ρ.smoothTrace hG T = σ.smoothTrace hG S + τ.smoothTrace hG R := by
  obtain ⟨K₁, -, -, -, h₁⟩ := σ.exists_le_forall_apply_mem_invariants hG ⊤ S.property
  obtain ⟨K₂, -, -, hK₂, h₂⟩ := τ.exists_le_forall_apply_mem_invariants hG K₁ R.property
  obtain ⟨K, hKc, hKu, hK, hT⟩ := ρ.exists_le_forall_apply_mem_invariants hG K₂ T.property
  replace h₁ (w) := invariants_comp_subtype_antitone (hK.trans hK₂) (h₁ w)
  replace h₂ (u) := invariants_comp_subtype_antitone hK (h₂ u)
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := σ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := σ) K hKc hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := τ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := τ) K hKc hKu
  let f' := (f.res (K : Subgroup G).subtype).invariantsMap
  let g' := (g.res (K : Subgroup G).subtype).invariantsMap
  -- A section `l : U^K → V` of `g`, and `r : V^K → W` with `f (r v) = v - l (g v)`.
  obtain ⟨l, hl⟩ := Module.projective_lifting_property g.toLinearMap
    (invariants (τ.comp (K : Subgroup G).subtype)).subtype hg
  replace hl (u) : g (l u) = u := congr($hl u)
  let r := (Submodule.subtype _ - l ∘ₗ g').codRestrictOfInjective f.toLinearMap hf fun v ↦
    (hfg _).1 (by simp [hl, g', IntertwiningMap.coe_res])
  have hr (v) : f (r v) = v - l (g' v) := LinearMap.codRestrictOfInjective_comp_apply ..
  -- On `V^K` the operator `T` is `f S r + T l g`, and the trace is cyclic.
  have h : T.val.restrict (fun v _ ↦ hT v) =
      f' ∘ₗ (S.val.codRestrict _ h₁ ∘ₗ r) + (T.val.codRestrict _ hT ∘ₗ l) ∘ₗ g' := by
    ext v
    simp [f', IntertwiningMap.coe_res, hS, hr]
  rw [smoothTrace_eq_projectiveTrace ρ hG K T hT, smoothTrace_eq_projectiveTrace σ hG K S h₁,
    smoothTrace_eq_projectiveTrace τ hG K R h₂, h, map_add, LinearMap.projectiveTrace_cyclic,
    LinearMap.projectiveTrace_cyclic g']
  congr 2
  · ext w
    have hw : r (f' w) = w := hf <| by
      have : g' (f' w) = 0 := Subtype.ext <| by
        simpa [f', g', IntertwiningMap.coe_res] using hfg.apply_apply_eq_zero (w : W)
      simp [hr, this, f', IntertwiningMap.coe_res]
    simp [hw]
  · ext u
    simp [g', IntertwiningMap.coe_res, hR, hl]

/-- Operators corresponding to each other under an equivalence of representations have the same
trace. -/
theorem smoothTrace_congr [SeparatelyContinuousMul G]
    [ρ.HasFiniteProjectiveInvariants] [τ.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A G) (e : ρ.Equiv τ) {T : ρ.leftSmoothEnd} {R : τ.leftSmoothEnd}
    (h : ∀ v, e (T.val v) = R.val (e v)) : ρ.smoothTrace hG T = τ.smoothTrace hG R := by
  -- Apply additivity to `0 → 0 → V → U → 0`.
  rw [smoothTrace_eq_add_of_exact (σ := trivial A G PUnit.{1}) hG 0 e.toIntertwiningMap
    (injective_of_subsingleton _) e.toLinearEquiv.surjective (fun v ↦ by
      simpa [eq_comm] using e.toLinearEquiv.map_eq_zero_iff (x := v)) (S := 0) (by simp) h,
    map_zero, zero_add]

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
  simpa only [LinearMap.add_apply, traceDistribution_apply] using
    smoothTrace_eq_add_of_exact hG f g hf hg hfg (map_integratedAction μ σ f φ)
      (map_integratedAction μ ρ g φ)

/-- Equivalent representations have the same trace distribution. -/
theorem traceDistribution_congr [ρ.IsSmooth] [τ.IsSmooth]
    [ρ.HasFiniteProjectiveInvariants] [τ.HasFiniteProjectiveInvariants]
    (hG : HasCofinalUnitProOrder A G) (e : ρ.Equiv τ) :
    ρ.traceDistribution hG = τ.traceDistribution hG := by
  ext φ μ
  simpa only [traceDistribution_apply] using
    smoothTrace_congr hG e (map_integratedAction μ ρ e.toIntertwiningMap φ)

end Representation
