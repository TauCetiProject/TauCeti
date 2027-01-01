/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Group.Subgroup.BiInvariant
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module
import TauCeti.RepresentationTheory.Irreducible.Density
import TauCeti.RepresentationTheory.Smooth.Averaging
import TauCeti.RepresentationTheory.Smooth.CompactSupport.Level.Algebra

/-!
# Density for the Hecke algebra at a fixed level

Let `ρ` be a smooth irreducible representation over a field `k` of a Hausdorff topological group `G`
on `V`, with scalar endomorphisms only, let `μ` be a `k`-valued Haar measure on `G`, and let `K` be
a compact open subgroup of nonzero volume such that `V^K` is finite-dimensional. This file shows
that test functions act on `V` by all endomorphisms `T` with `T ∘ ρ(u) = T` for `u ∈ K`, and that
the `K`-bi-invariant test functions act on `V^K` by all of `End(V^K)`.

The proof replaces Burnside's theorem for the Hecke algebra of `K` by Jacobson density for the group
algebra: `T` agrees on the finite-dimensional space `V^K` with some `a ∈ k[G]`, and then
`T = ρ(a) ∘ ρ(e_K)` is the action of the test function `μ(K)⁻¹ (a ⋆ 1_K) ⋆ e_K`, where `e_K` is the
normalized indicator of `K`.

## Main results

* `TauCeti.HaarMeasureWithValues.exists_mul_normalizedIndicator_eq_self_and_integratedActionHom_eq`:
  an endomorphism that factors through the averaging projector of `K` is the action of a test
  function.
* `TauCeti.HaarMeasureWithValues.exists_biInvariant_forall_integratedAction_eq`: the
  `K`-bi-invariant test functions act on `V^K` by all of `End(V^K)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, Lemma 7, p. 19.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.
-/

public section

open LocallyConstant Representation

namespace TauCeti.HaarMeasureWithValues

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module k V] {μ : HaarMeasureWithValues k G}
  {ρ : Representation k G V} [ρ.IsIrreducible] [ρ.IsSmooth]

/-- **Endomorphisms factoring through the averaging projector of `K` come from test functions.** Let
`ρ` be smooth and irreducible with scalar endomorphisms only, and let `K` be a compact open subgroup
of nonzero volume with `V^K` finite-dimensional. An endomorphism `T` with `T ∘ ρ(u) = T` for all
`u ∈ K` is the action of a test function invariant under right translation by `K`. -/
theorem exists_mul_normalizedIndicator_eq_self_and_integratedActionHom_eq
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    {K : OpenSubgroup G} {hK : IsCompact (K : Set G)} (h : IsUnit (μ (K.toCompactOpens hK)))
    [Module.Finite k (invariants (ρ.comp (K : Subgroup G).subtype))]
    {T : V →ₗ[k] V} (hT : ∀ g ∈ K, T ∘ₗ ρ g = T) :
    ∃ f : HeckeAlgebra μ, f * HeckeAlgebra.normalizedIndicator μ K hK h = f ∧
      integratedActionHom μ ρ f = T := by
  classical
  set e := HeckeAlgebra.normalizedIndicator μ K hK h
  let b := Module.finBasis k (invariants (ρ.comp (K : Subgroup G).subtype))
  have he (v : V) :
      (K : Subgroup G) ≤ ρ.stabilizer (integratedAction μ ρ e.toCompactlySupported v) :=
    le_stabilizer_integratedAction_normalizedIndicator μ ρ h v
  -- By density some `a ∈ k[G]` acts as `T` on the finite-dimensional space `V^K`.
  obtain ⟨a, ha⟩ := IsIrreducible.exists_forall_mem_asAlgebraHom_apply_eq ‹_› hEnd T
    (Finset.univ.image fun i ↦ (b i : V))
  have haK {w : V} (hw : w ∈ invariants (ρ.comp (K : Subgroup G).subtype)) :
      ρ.asAlgebraHom a w = T w := by
    have hab : ρ.asAlgebraHom a ∘ₗ Submodule.subtype _ = T ∘ₗ Submodule.subtype _ :=
      b.ext fun i ↦ ha _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))
    exact LinearMap.congr_fun hab ⟨w, hw⟩
  -- `T` is unchanged by averaging over `K` first.
  have hTe (v : V) : T (integratedAction μ ρ e.toCompactlySupported v) = T v := by
    rw [map_integratedAction_of_forall_apply_eq μ T (w := T v),
      HeckeAlgebra.integral_normalizedIndicator, one_smul]
    intro g hg
    refine LinearMap.congr_fun (hT g ?_) v
    by_contra hgK
    exact hg (by rw [HeckeAlgebra.normalizedIndicator_apply, Set.indicator_of_notMem hgK])
  -- The function `μ(K)⁻¹ (a ⋆ 1_K)` acts as `ρ(a)` on `V^K`.
  let f₀ : HeckeAlgebra μ :=
    .ofCompactlySupported ((μ (K.toCompactOpens hK))⁻¹ • convIndicator k K hK a)
  have hf₀ {w : V} (hw : (K : Subgroup G) ≤ ρ.stabilizer w) :
      integratedActionHom μ ρ f₀ w = ρ.asAlgebraHom a w := by
    simp only [f₀, integratedActionHom_apply, map_smul, LinearMap.smul_apply,
      integratedAction_convIndicator μ ρ a hw, smul_smul, inv_mul_cancel₀ h.ne_zero, one_smul]
  have hee : e * e = e := HeckeAlgebra.isIdempotentElem_normalizedIndicator h
  refine ⟨f₀ * e, by rw [mul_assoc, hee], LinearMap.ext fun v ↦ ?_⟩
  calc integratedActionHom μ ρ (f₀ * e) v
      = integratedActionHom μ ρ f₀ (integratedAction μ ρ e.toCompactlySupported v) := by simp
    _ = ρ.asAlgebraHom a (integratedAction μ ρ e.toCompactlySupported v) := hf₀ (he v)
    _ = T (integratedAction μ ρ e.toCompactlySupported v) :=
        haK (mem_invariants_comp_subtype_iff.2 (he v))
    _ = T v := hTe v

/-- **Burnside's theorem at level `K`.** Let `ρ` be smooth and irreducible with scalar endomorphisms
only, let `μ` be a nonzero Haar measure, and let `K` be a compact open subgroup of invertible
pro-order with `V^K` finite-dimensional. Every endomorphism of `V^K` is the action of a
`K`-bi-invariant test function. -/
theorem exists_biInvariant_forall_integratedAction_eq
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) {K : OpenSubgroup G}
    (hK : IsCompact (K : Set G)) (hKu : HasUnitProOrder k K) (hμ : μ ≠ 0)
    [Module.Finite k (invariants (ρ.comp (K : Subgroup G).subtype))]
    (T : Module.End k (invariants (ρ.comp (K : Subgroup G).subtype))) :
    ∃ f : compactlySupported k G k, (K : Subgroup G).BiInvariant f.val ∧
      ∀ v : invariants (ρ.comp (K : Subgroup G).subtype), integratedAction μ ρ f v = T v := by
  have h := (apply_toCompactOpens_ne_zero hK hKu hμ).isUnit
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have : IsSmooth (ρ.comp (K : Subgroup G).subtype) := .comp continuous_subtypeVal
  set e := HeckeAlgebra.normalizedIndicator μ K hK h
  have hee : e * e = e := HeckeAlgebra.isIdempotentElem_normalizedIndicator h
  have hp := isProj_smoothAverage (ρ.comp (K : Subgroup G).subtype) hKu
  -- Extend `T` to `V` by composing with the averaging projector.
  obtain ⟨f, hfe, hf⟩ := exists_mul_normalizedIndicator_eq_self_and_integratedActionHom_eq hEnd h
    (T := Submodule.subtype _ ∘ₗ T ∘ₗ hp.codRestrict) fun g hg ↦ LinearMap.ext fun v ↦
      congrArg (fun w ↦ (T w : V)) <| Subtype.ext <| by
        rw [hp.codRestrict_apply, hp.codRestrict_apply]
        exact smoothAverage_apply_apply _ hKu ⟨g, hg⟩ v
  refine ⟨(e * f).toCompactlySupported, Subgroup.biInvariant_iff_forall_mul_eq.2 fun u hu x ↦
    ⟨(HeckeAlgebra.normalizedIndicator_mul_eq_iff h (e * f)).1 (by rw [← mul_assoc, hee]) u hu x,
      (HeckeAlgebra.mul_normalizedIndicator_eq_iff h (e * f)).1 (by rw [mul_assoc, hfe]) u hu x⟩,
    fun v ↦ ?_⟩
  calc integratedAction μ ρ (e * f).toCompactlySupported v
      = integratedAction μ ρ e.toCompactlySupported (integratedActionHom μ ρ f v) := by
        rw [← integratedActionHom_apply, map_mul, mul_apply_eq_comp, integratedActionHom_apply]
    _ = integratedAction μ ρ e.toCompactlySupported (T v) := by
        simp [hf, hp.codRestrict_apply_cod]
    _ = T v := integratedAction_normalizedIndicator_eq_self_of_forall μ ρ h
        (mem_invariants_comp_subtype_iff.1 (T v).property)

end TauCeti.HaarMeasureWithValues
