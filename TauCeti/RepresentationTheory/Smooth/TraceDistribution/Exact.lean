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
  subrepresentations and quotients which split over `A`. It suffices to know that the
  invariants are finite projective for arbitrarily small `K`.
* The trace distribution is additive: for a short exact sequence `0 → W → V → U → 0` of smooth
  representations with finite projective invariants,
  `tr.dist(V) = tr.dist(W) + tr.dist(U)`. So the trace distribution of a representation of finite
  length is the sum of those of its constituents.

## Main results

* `Representation.HasFiniteProjectiveInvariants.of_forall_exists_le`: finite projectivity of the
  invariants can be checked on arbitrarily small open subgroups.
* `Representation.HasFiniteProjectiveInvariants.of_leftInverse`,
  `Representation.HasFiniteProjectiveInvariants.of_rightInverse`: subrepresentations and quotients
  which split over `A`.
* `Representation.traceDistribution_eq_add_of_exact`: additivity of the trace distribution.
* `Representation.traceDistribution_congr`: invariance under equivalence.
* `Representation.traceDistribution_eq_projectiveTrace_integratedAction`: on a finite projective
  module the trace may be taken on the whole module.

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

/-- **Finite projective invariants can be checked on small subgroups.** A representation has finite
projective invariants as soon as every compact open subgroup of invertible pro-order contains an
open subgroup with finitely generated projective invariants. -/
theorem of_forall_exists_le
    (h : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → HasUnitProOrder A K →
      ∃ K' ≤ K, Module.Finite A (invariants (ρ.comp (K' : Subgroup G).subtype)) ∧
        Module.Projective A (invariants (ρ.comp (K' : Subgroup G).subtype))) :
    ρ.HasFiniteProjectiveInvariants := by
  suffices key : ∀ K : OpenSubgroup G, IsCompact (K : Set G) → HasUnitProOrder A K →
      Module.Finite A (invariants (ρ.comp (K : Subgroup G).subtype)) ∧
        Module.Projective A (invariants (ρ.comp (K : Subgroup G).subtype)) from
    ⟨fun K hK hKA ↦ (key K hK hKA).1, fun K hK hKA ↦ (key K hK hKA).2⟩
  intro K hK hKA
  obtain ⟨K', hK', _, _⟩ := h K hK hKA
  have : CompactSpace (K : Subgroup G) := isCompact_iff_compactSpace.1 hK
  -- The vectors fixed by `K'` are smooth, and averaging the smooth vectors over `K` gives a
  -- retraction of the inclusion `V^K ⊆ V^{K'}`.
  have hsm : invariants (ρ.comp (K' : Subgroup G).subtype) ≤ ρ.smoothVectors.toSubmodule :=
    fun v hv ↦ mem_smoothVectors_iff_exists_openSubgroup.2
      ⟨K', fun k hk ↦ mem_stabilizer.2 (hv ⟨k, hk⟩)⟩
  let σ := ρ.smoothVectors.toRepresentation.comp (K : Subgroup G).subtype
  let r : invariants (ρ.comp (K' : Subgroup G).subtype) →ₗ[A]
      invariants (ρ.comp (K : Subgroup G).subtype) :=
    ((Submodule.subtype _ ∘ₗ smoothAverage σ hKA).codRestrict _ fun v k ↦
      congrArg Subtype.val (smoothAverage_apply_mem_invariants σ hKA v k)) ∘ₗ
        Submodule.inclusion hsm
  have hr : r ∘ₗ Submodule.inclusion (invariants_comp_subtype_antitone hK') = LinearMap.id :=
    LinearMap.ext fun v ↦ Subtype.ext <| congrArg (Submodule.subtype ρ.smoothVectors.toSubmodule) <|
      smoothAverage_apply_of_mem_invariants σ hKA
        (v := Submodule.inclusion hsm
          (Submodule.inclusion (invariants_comp_subtype_antitone hK') v))
        fun k ↦ Subtype.ext (v.property k)
  exact ⟨.of_surjective r (LinearMap.surjective_of_comp_eq_id _ _ hr), .of_split _ r hr⟩

/-- A smooth representation on a finitely generated projective module has finite projective
invariants: its kernel is open, and small subgroups fix every vector. -/
instance of_finite [ρ.IsSmooth] [Module.Finite A V]
    [Module.Projective A V] : ρ.HasFiniteProjectiveInvariants :=
  .of_forall_exists_le fun K _ _ ↦ by
    refine ⟨K ⊓ ⟨ρ.ker, IsSmooth.isOpen_ker⟩, inf_le_left, ?_⟩
    have h : invariants (ρ.comp ((K ⊓ ⟨ρ.ker, IsSmooth.isOpen_ker⟩ : OpenSubgroup G) :
        Subgroup G).subtype) = ⊤ :=
      eq_top_iff.2 fun v _ k ↦ congrArg (· v) (MonoidHom.mem_ker.1 k.property.2)
    rw [h]
    exact ⟨inferInstance, .of_equiv (LinearEquiv.ofTop _ rfl).symm⟩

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
    (smoothAverage σ' hKA).codRestrict _ (smoothAverage_apply_mem_invariants σ' hKA) ∘ₗ r ∘ₗ
      Submodule.subtype _, LinearMap.ext fun w ↦ Subtype.ext ?_⟩
  simpa [hr (w : W)] using smoothAverage_apply_of_mem_invariants σ' hKA w.property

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
  refine ⟨(smoothAverage ρ' hKA).codRestrict _ (smoothAverage_apply_mem_invariants ρ' hKA) ∘ₗ s ∘ₗ
      Submodule.subtype _, g'.invariantsMap, LinearMap.ext fun u ↦ Subtype.ext ?_⟩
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
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := σ) K hKc hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := τ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := σ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := τ) K hKc hKu
  have hKu' : HasUnitProOrder A (K : Subgroup G) := hKu
  let f' := f.res (K : Subgroup G).subtype
  let g' := g.res (K : Subgroup G).subtype
  have hf' : Injective f' := by rwa [IntertwiningMap.coe_res]
  have hg' : Surjective g' := by rwa [IntertwiningMap.coe_res]
  have hfg' : Exact f' g' := by rwa [IntertwiningMap.coe_res, IntertwiningMap.coe_res]
  rw [LinearMap.add_apply, LinearMap.add_apply, traceDistribution_eq_projectiveTrace ρ hG K hφ,
    traceDistribution_eq_projectiveTrace σ hG K hφ, traceDistribution_eq_projectiveTrace τ hG K hφ]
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

/-- On a finitely generated projective module the trace distribution is the trace of the integrated
action on the whole module. -/
theorem traceDistribution_eq_projectiveTrace_integratedAction [ρ.IsSmooth]
    [Module.Finite A V] [Module.Projective A V] (hG : HasCofinalUnitProOrder A G)
    (f : LocallyConstant.compactlySupported A G A) (μ : HaarMeasureWithValues A G) :
    ρ.traceDistribution hG f μ = LinearMap.projectiveTrace A V (μ.integratedAction ρ f) := by
  obtain ⟨K, hKc, hKu, hK, hf⟩ := (compactlySupportedRep A G G A).exists_le_mem_invariants hG
    ⟨ρ.ker, IsSmooth.isOpen_ker⟩ f
  have := HasFiniteProjectiveInvariants.finite_invariants (ρ := ρ) K hKc hKu
  have := HasFiniteProjectiveInvariants.projective_invariants (ρ := ρ) K hKc hKu
  let e : invariants (ρ.comp (K : Subgroup G).subtype) ≃ₗ[A] V :=
    LinearEquiv.ofTop _ (eq_top_iff.2 fun v _ k ↦
      congrArg (· v) (MonoidHom.mem_ker.1 (hK k.property)))
  rw [traceDistribution_eq_projectiveTrace ρ hG K hf, ← LinearMap.projectiveTrace_conj _ e]
  congr 1
  ext v
  simp [e, LinearEquiv.conj_apply]

end Representation
