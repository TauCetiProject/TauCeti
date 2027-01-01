/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.CompactSupport.TwoSided
public import TauCeti.RepresentationTheory.Smooth.ExternalLinHom.Basic
public import TauCeti.RepresentationTheory.Smooth.Hecke.Action
import TauCeti.RepresentationTheory.Smooth.CompactSupport.ConvIndicator
import TauCeti.RepresentationTheory.Smooth.Hecke.Density

/-!
# Test functions act as all smooth endomorphisms

Let `ρ` be a smooth representation of a Hausdorff topological group `G` on `V`, and let `μ` be a
Haar measure on `G` with values in the coefficients. A test function `f ∈ C_c^∞(G)` acts on `V` by
`ρ(f) = ∫ f(g) ρ(g) dμ(g)` (`TauCeti.HaarMeasureWithValues.integratedAction`). This file studies the
map `f ↦ ρ(f)` as a map into the smooth endomorphisms `End(V)^∞`, the smooth vectors of `End(V)`
under `(b, a) • T = ρ(a) ∘ T ∘ ρ(b⁻¹)` (`Representation.externalLinHom ρ ρ`).

* Every `ρ(f)` is a smooth endomorphism. If `μ` is also invariant under right translation,
  `f ↦ ρ(f)` is equivariant for the two-sided translation action
  `((b, a) • f)(x) = f(a⁻¹ x b)` on test functions.
* If `ρ` is irreducible and admissible over a field, its only endomorphisms are the scalars, and
  `μ ≠ 0`, then `f ↦ ρ(f)` is onto `End(V)^∞`.

Surjectivity reduces to a fixed level: a smooth endomorphism `T` satisfies `T ∘ ρ(u) = T` for `u` in
a compact open subgroup `K` with `μ(K) ≠ 0`, and such endomorphisms come from test functions by
`TauCeti.HaarMeasureWithValues.exists_mul_normalizedIndicator_eq_self_and_integratedActionHom_eq`.
Right invariance of `μ` is not needed for this.

## Main definitions

* `TauCeti.HaarMeasureWithValues.integratedActionTwoSided μ ρ hμ`: the `G × G`-equivariant map
  `C_c^∞(G) → End(V)^∞`, `f ↦ ρ(f)`, for a bi-invariant Haar measure `μ`.

## Main results

* `TauCeti.HaarMeasureWithValues.range_integratedAction`: for `ρ` irreducible and admissible with
  scalar endomorphisms only and `μ ≠ 0`, the operators `ρ(f)` are exactly the smooth endomorphisms.
* `TauCeti.HaarMeasureWithValues.integratedActionTwoSided_surjective`: under the same hypotheses, if
  `μ` is bi-invariant, the equivariant map is surjective.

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
theorem integratedAction_mem_smoothVectors_externalLinHom (f : compactlySupported A G A) :
    integratedAction μ ρ f ∈ (externalLinHom ρ ρ).smoothVectors := by
  rcases eq_or_ne f 0 with rfl | hf
  · rw [map_zero]
    exact zero_mem (externalLinHom ρ ρ).smoothVectors.toSubmodule
  -- A nonzero `f` is invariant under right translation by a compact open subgroup `U`.
  obtain ⟨U, hU, a, rfl⟩ := exists_convIndicator_eq_of_ne_zero hf
  refine mem_smoothVectors_externalLinHom_iff.2 ⟨⟨U, fun g hg ↦ LinearMap.ext fun v ↦ ?_⟩,
    ⟨_, IsSmooth.isOpen_stabilizer (ρ := compactlySupportedRep A G G A) (convIndicator A U hU a)⟩,
    fun h hh ↦ LinearMap.ext fun v ↦ ?_⟩
  · have hfix : compactlySupportedRightRep A G A g⁻¹ (convIndicator A U hU a) =
        convIndicator A U hU a := compactlySupported.ext fun x ↦ by
      rw [compactlySupportedRightRep_apply_coe, convIndicator_apply_mul_of_mem a x (inv_mem hg)]
    have h := integratedAction_compactlySupportedRightRep μ ρ g⁻¹ (convIndicator A U hU a) v
    rw [hfix, inv_inv, rightTranslation_apply_of_mem hU hg] at h
    exact h.symm
  · have h := integratedAction_compactlySupportedRep μ ρ h (convIndicator A U hU a) v
    rw [mem_stabilizer.1 hh] at h
    exact h.symm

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
    (integratedActionTwoSided μ ρ hμ f : V →ₗ[A] V) = integratedAction μ ρ f := by
  simp [integratedActionTwoSided]

end Equivariance

section Surjectivity

variable {k G V : Type*} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [AddCommGroup V] [Module k V] {μ : HaarMeasureWithValues k G}
  {ρ : Representation k G V} [ρ.IsIrreducible] [ρ.IsAdmissible]

/-- **The test functions act by exactly the smooth endomorphisms**, for a nonzero Haar measure and
an irreducible admissible representation over a field whose only endomorphisms are the scalars. Over
an algebraically closed field the last condition is automatic when `G` has a compact open subgroup,
by `Representation.IsIrreducible.algebraMap_intertwiningMap_bijective_of_isAdmissible`. -/
theorem range_integratedAction (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ)))
    (hμ : μ ≠ 0) :
    LinearMap.range (integratedAction μ ρ) = (externalLinHom ρ ρ).smoothVectors.toSubmodule := by
  refine le_antisymm ?_ fun T hT ↦ ?_
  · rintro _ ⟨f, rfl⟩
    exact integratedAction_mem_smoothVectors_externalLinHom μ ρ f
  · obtain ⟨⟨K₀, hK₀⟩, -⟩ := mem_smoothVectors_externalLinHom_iff.1 hT
    obtain ⟨K, hKc, hK, hμK⟩ := exists_openSubgroup_apply_ne_zero hμ K₀
    have := IsAdmissible.finite_invariants (ρ := ρ) K hKc
    obtain ⟨f, -, hf⟩ := exists_mul_normalizedIndicator_eq_self_and_integratedActionHom_eq hEnd
      hμK.isUnit (T := T) fun g hg ↦ hK₀ g (hK hg)
    exact ⟨f.toCompactlySupported, LinearMap.ext fun v ↦ by rw [← integratedActionHom_apply, hf]⟩

/-- **`C_c^∞(G) → End(V)^∞` is surjective**, for a nonzero bi-invariant Haar measure and an
irreducible admissible representation over a field whose only endomorphisms are the scalars. -/
theorem integratedActionTwoSided_surjective
    (hEnd : Function.Surjective (algebraMap k (IntertwiningMap ρ ρ))) (hμ : μ ≠ 0)
    (hμr : ∀ g, rightTranslation k k G g μ = μ) :
    Function.Surjective (integratedActionTwoSided μ ρ hμr) := by
  rintro ⟨T, hT⟩
  obtain ⟨f, rfl⟩ := (range_integratedAction hEnd hμ).ge hT
  exact ⟨f, Subtype.ext (coe_integratedActionTwoSided_apply μ ρ hμr f)⟩

end Surjectivity

end TauCeti.HaarMeasureWithValues
