/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.TwoSided
public import TauCeti.RepresentationTheory.Smooth.ExternalLinHom.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Module
public import TauCeti.Algebra.Group.Subgroup.BiInvariant
import TauCeti.RepresentationTheory.Intertwining
import TauCeti.RepresentationTheory.Irreducible.Density
import TauCeti.RepresentationTheory.Smooth.Averaging

/-!
# Test functions act as all smooth endomorphisms

Let `ρ` be a smooth representation of a locally profinite group `G` on `V`, and let `μ` be a Haar
measure on `G` with values in the coefficients. A test function `f ∈ C_c^∞(G)` acts on `V` by
`ρ(f) = ∫ f(g) ρ(g) dμ(g)` (`TauCeti.HaarMeasureWithValues.integratedAction`). This file studies the
map `f ↦ ρ(f)` as a map into the smooth endomorphisms `End(V)^∞`, the smooth vectors of `End(V)`
under `(b, a) • T = ρ(a) ∘ T ∘ ρ(b⁻¹)` (`Representation.externalLinHom ρ ρ`).

* Every `ρ(f)` is a smooth endomorphism. If `μ` is also invariant under right translation,
  `f ↦ ρ(f)` is equivariant for the two-sided translation action
  `((b, a) • f)(x) = f(a⁻¹ x b)` on test functions.
* If `ρ` is irreducible and admissible over a field and its only endomorphisms are the scalars,
  which is automatic over an algebraically closed field, then `f ↦ ρ(f)` is onto `End(V)^∞`. At a
  compact open subgroup `K`, the `K`-bi-invariant test functions act on `V^K` by all of `End(V^K)`.

The proof of surjectivity replaces Burnside's theorem for the Hecke algebra of `K` by Jacobson
density for the group algebra: an endomorphism `T` with `T ∘ ρ(u) = T` for `u ∈ K` agrees on the
finite-dimensional space `V^K` with some `a ∈ k[G]`, and then `T = ρ(a) ∘ ρ(e_K)` is the action of
the test function `∑ a_g λ_g e_K`, where `e_K` is the normalized indicator of `K` and `λ_g` is left
translation. Right invariance of `μ` is not needed for surjectivity.

## Main definitions

* `TauCeti.HaarMeasureWithValues.integratedActionTwoSided ρ hμ`: the `G × G`-equivariant map
  `C_c^∞(G) → End(V)^∞`, `f ↦ ρ(f)`, for a bi-invariant Haar measure.

## Main results

* `TauCeti.HaarMeasureWithValues.range_integratedAction`: the operators `ρ(f)` are exactly the
  smooth endomorphisms.
* `TauCeti.HaarMeasureWithValues.integratedActionTwoSided_surjective`: the equivariant map is
  surjective.
* `TauCeti.HaarMeasureWithValues.exists_biInvariant_forall_integratedAction_eq`: the
  `K`-bi-invariant test functions act on `V^K` by all of `End(V^K)`.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §4.2, Lemma 7, p. 19, and §5.2, pp. 23–25.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer, 2006, §4.
-/

public section

open LocallyConstant Representation

namespace TauCeti.HaarMeasureWithValues

section Equivariance

variable {A G V : Type*} [CommSemiring A] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommMonoid V] [Module A V] (μ : HaarMeasureWithValues A G)
  (ρ : Representation A G V) [ρ.IsSmooth]

/-- A test function acts by a smooth endomorphism. The Haar measure need not be right invariant: a
compact open subgroup preserves it under right translation. -/
theorem integratedAction_mem_smoothVectors_externalLinHom (hG : HasCofinalUnitProOrder A G)
    (f : compactlySupported A G A) :
    integratedAction μ ρ f ∈ (externalLinHom ρ ρ).smoothVectors := by
  obtain ⟨U₀, hU₀, h₀, -⟩ := hG.exists_le ⊤
  refine mem_smoothVectors_externalLinHom_iff.2
    ⟨⟨U₀ ⊓ ⟨_, IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRightRep A G A) f⟩,
      fun g hg ↦ ?_⟩,
    ⟨_, IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRep A G G A) f⟩, fun h hh ↦ ?_⟩
  · ext v
    have hfix := mem_stabilizer.1 (inv_mem hg.2)
    have hμ : rightTranslation A A G g μ = μ := by
      rw [rightTranslation_apply_eq_smul hU₀ h₀, rightTranslationCharacter_apply_of_mem hU₀ h₀ hU₀
        hg.1, Units.val_one, one_smul]
    have h := integratedAction_compactlySupportedRightRep μ ρ g⁻¹ f v
    rw [hfix, inv_inv, hμ] at h
    exact h.symm
  · ext v
    have h := integratedAction_compactlySupportedRep μ ρ h f v
    rw [mem_stabilizer.1 hh] at h
    exact h.symm

variable {μ}

/-- **The equivariant map `C_c^∞(G) → End(V)^∞`**, `f ↦ ρ(f) = ∫ f(g) ρ(g) dμ(g)`, for a Haar
measure `μ` invariant under right translation. It carries `((b, a) • f)(x) = f(a⁻¹ x b)` to
`ρ(a) ∘ ρ(f) ∘ ρ(b⁻¹)`. -/
noncomputable def integratedActionTwoSided (hμ : ∀ g, rightTranslation A A G g μ = μ) :
    IntertwiningMap (compactlySupportedTwoSidedRep A G A)
      (externalLinHom ρ ρ).smoothVectors.toRepresentation :=
  IntertwiningMap.liftSmoothVectors (σ := externalLinHom ρ ρ)
    { toLinearMap := integratedAction μ ρ
      isIntertwining' p := by
        ext f v
        simp [compactlySupportedTwoSidedRep_apply, integratedAction_compactlySupportedRightRep,
          integratedAction_compactlySupportedRep, hμ] }

@[simp]
theorem coe_integratedActionTwoSided_apply (hμ : ∀ g, rightTranslation A A G g μ = μ)
    (f : compactlySupported A G A) :
    (integratedActionTwoSided ρ hμ f : V →ₗ[A] V) = integratedAction μ ρ f := by
  simp [integratedActionTwoSided]

end Equivariance

section Surjectivity

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module k V] {μ : HaarMeasureWithValues k G}
  {ρ : Representation k G V} [ρ.IsIrreducible]

/-- **Endomorphisms factoring through the averaging projector of `K` come from test functions.** Let
`ρ` be smooth and irreducible with scalar endomorphisms only, and let `K` be a compact open subgroup
with `V^K` finite-dimensional. An endomorphism `T` with `T ∘ ρ(u) = T` for all `u ∈ K` is the action
of a test function invariant under right translation by `K`. -/
theorem exists_mul_normalizedIndicator_eq_integratedActionHom_eq [ρ.IsSmooth]
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    {K : OpenSubgroup G} {hK : IsCompact (K : Set G)} (h : IsUnit (μ (K.toCompactOpens hK)))
    [Module.Finite k (invariants (ρ.comp (K : Subgroup G).subtype))]
    {T : V →ₗ[k] V} (hT : ∀ g ∈ K, T ∘ₗ ρ g = T) :
    ∃ f : HeckeAlgebra μ, f * HeckeAlgebra.normalizedIndicator μ K hK h = f ∧
      integratedActionHom μ ρ f = T := by
  classical
  set e := HeckeAlgebra.normalizedIndicator μ K hK h
  let b := Module.finBasis k (invariants (ρ.comp (K : Subgroup G).subtype))
  have he (v : V) : integratedAction μ ρ e.toCompactlySupported v ∈
      invariants (ρ.comp (K : Subgroup G).subtype) := fun g ↦
    le_stabilizer_integratedAction_normalizedIndicator μ ρ h v g.property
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
  -- The function `∑_g a_g λ_g e_K` acts as `ρ(a) ∘ e_K`.
  let φ (v : V) : IntertwiningMap (compactlySupportedRep k G G k) ρ :=
    { toLinearMap := (integratedAction μ ρ).flip v
      isIntertwining' g := LinearMap.ext fun f ↦ integratedAction_compactlySupportedRep μ ρ g f v }
  let f₀ : HeckeAlgebra μ := .ofCompactlySupported
    ((compactlySupportedRep k G G k).asAlgebraHom a e.toCompactlySupported)
  have hf₀ (v : V) : integratedActionHom μ ρ f₀ v =
      ρ.asAlgebraHom a (integratedAction μ ρ e.toCompactlySupported v) := by
    rw [integratedActionHom_apply]
    exact (φ v).apply_asAlgebraHom a e.toCompactlySupported
  have hee : e * e = e := HeckeAlgebra.isIdempotentElem_normalizedIndicator h
  refine ⟨f₀ * e, by rw [mul_assoc, hee], LinearMap.ext fun v ↦ ?_⟩
  rw [map_mul, mul_apply_eq_comp, hf₀, integratedActionHom_apply,
    integratedAction_normalizedIndicator_eq_self_of_forall μ ρ h fun g hg ↦ he v ⟨g, hg⟩,
    haK (he v), hTe]

/-- **The test functions act by exactly the smooth endomorphisms** of an irreducible admissible
representation whose only endomorphisms are the scalars. Over an algebraically closed field every
irreducible admissible representation satisfies this, by
`Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible`. -/
theorem range_integratedAction [ρ.IsAdmissible]
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hG : HasCofinalUnitProOrder k G) (hμ : μ ≠ 0) :
    LinearMap.range (integratedAction μ ρ) = (externalLinHom ρ ρ).smoothVectors.toSubmodule := by
  refine le_antisymm ?_ fun T hT ↦ ?_
  · rintro _ ⟨f, rfl⟩
    exact integratedAction_mem_smoothVectors_externalLinHom μ ρ hG f
  · obtain ⟨⟨K₀, hK₀⟩, -⟩ := mem_smoothVectors_externalLinHom_iff.1 hT
    obtain ⟨K, hKc, hKu, hK⟩ := hG.exists_le K₀
    have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
    obtain ⟨f, -, hf⟩ := exists_mul_normalizedIndicator_eq_integratedActionHom_eq hEnd
      (apply_toCompactOpens_ne_zero hKc hKu hμ).isUnit (T := T) fun g hg ↦ hK₀ g (hK hg)
    exact ⟨f.toCompactlySupported, LinearMap.ext fun v ↦ by rw [← integratedActionHom_apply, hf]⟩

/-- **`C_c^∞(G) → End(V)^∞` is surjective** for an irreducible admissible representation whose only
endomorphisms are the scalars. -/
theorem integratedActionTwoSided_surjective [ρ.IsAdmissible]
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hG : HasCofinalUnitProOrder k G) (hμ : μ ≠ 0) (hμr : ∀ g, rightTranslation k k G g μ = μ) :
    Function.Surjective (integratedActionTwoSided ρ hμr) := by
  rintro ⟨T, hT⟩
  obtain ⟨f, rfl⟩ := (range_integratedAction hEnd hG hμ).ge hT
  exact ⟨f, Subtype.ext (coe_integratedActionTwoSided_apply ρ hμr f)⟩

/-- **Burnside's theorem at level `K`.** Let `ρ` be smooth and irreducible with scalar endomorphisms
only, and let `K` be a compact open subgroup of invertible pro-order with `V^K` finite-dimensional.
Every endomorphism of `V^K` is the action of a `K`-bi-invariant test function. -/
theorem exists_biInvariant_forall_integratedAction_eq [ρ.IsSmooth]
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
  obtain ⟨f, hfe, hf⟩ := exists_mul_normalizedIndicator_eq_integratedActionHom_eq hEnd h
    (T := Submodule.subtype _ ∘ₗ T ∘ₗ hp.codRestrict) fun g hg ↦ LinearMap.ext fun v ↦
      congrArg (fun w ↦ (T w : V)) <| Subtype.ext <| by
        rw [hp.codRestrict_apply, hp.codRestrict_apply]
        exact smoothAverage_apply_apply _ hKu ⟨g, hg⟩ v
  refine ⟨(e * f).toCompactlySupported, Subgroup.biInvariant_iff_forall_mul_eq.2 fun u hu x ↦
    ⟨(HeckeAlgebra.normalizedIndicator_mul_eq_iff h (e * f)).1 (by rw [← mul_assoc, hee]) u hu x,
      (HeckeAlgebra.mul_normalizedIndicator_eq_iff h (e * f)).1 (by rw [mul_assoc, hfe]) u hu x⟩,
    fun v ↦ ?_⟩
  rw [← integratedActionHom_apply, map_mul, hf, mul_apply_eq_comp, integratedActionHom_apply,
    LinearMap.comp_apply, LinearMap.comp_apply, hp.codRestrict_apply_cod]
  exact integratedAction_normalizedIndicator_eq_self_of_forall μ ρ h fun g hg ↦
    (T v).property ⟨g, hg⟩

end Surjectivity

end TauCeti.HaarMeasureWithValues
