/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Idempotent
public import TauCeti.RepresentationTheory.HeckeAlgebra.Archimedean.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.RepresentationTheory.Compact.HeckeAlgebra.Action

/-!
# Local units of the archimedean Hecke algebra

Let `K` be a compact subgroup of a real Lie group `G`. Multiplication by the normalized Haar measure
of `K` maps the Hecke algebra `R(K)` of representative functions to the algebra `H(𝔤, K)` of
`K`-finite distributions on `G` supported on `K`. In particular a finite set `S` of irreducible
types of `K` gives an idempotent `e_S` of `H(𝔤, K)`.

These idempotents form a directed local identity: finitely many elements `T` of `H(𝔤, K)` satisfy
`e_S * T = T = T * e_S` for a common `S`. So `H(𝔤, K)`, which need not have a unit, is an
idempotented algebra. On either side the reason is that `T` lies in a finite-dimensional space
stable under translation by `K`, which has only finitely many types.

## Main definitions

* `TauCeti.archimedeanHeckeAlgebra.ofCompact`: the homomorphism `R(K) → H(𝔤, K)`, `a ↦ a · dk`.

## Main results

* `TauCeti.archimedeanHeckeAlgebra.exists_finiteTypeIdempotent_forall_mul_eq_self`: finitely many
  elements of `H(𝔤, K)` have a common two-sided local unit `e_S`.
* `TauCeti.archimedeanHeckeAlgebra.instIsIdempotented`: `H(𝔤, K)` is idempotented.

## References

* D. Flath, *Decomposition of representations into tensor products*, Proc. Sympos. Pure Math. 33,
  Part 1 (1979), 179–183, §3.
* A. W. Knapp and D. A. Vogan, *Cohomological Induction and Unitary Representations*, Princeton
  University Press (1995), Chapter I.
-/

public section

noncomputable section

open MeasureTheory WithConv
open scoped ContDiff Manifold TensorProduct TauCeti.ManifoldWeakWhitney

namespace TauCeti

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]
  [SigmaCompactSpace G] {K : Subgroup G}

open CompactlySupportedDistribution CompactHeckeAlgebra

/-- Let `K` act on the distributions through `ρ`, such that `k ↦ (ρ k T) f` is continuous for all
`T` and `f`. Then `K` acts on the `K`-finite distributions by a continuous locally finite
representation. -/
private theorem isContinuousGFinite_gFiniteSubrepresentation
    {ρ : Representation ℂ K (CompactlySupportedDistribution I G)}
    (hρ : ∀ (T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯),
      Continuous fun k ↦ ρ k T f) :
    ρ.gFiniteSubrepresentation.toRepresentation.IsContinuousGFinite := by
  refine .of_separating ρ.isGFinite_gFiniteSubrepresentation
    (S := Set.range fun f ↦ eval f ∘ₗ ρ.gFiniteSubrepresentation.toSubmodule.subtype) ?_ ?_
  · intro T hT
    obtain ⟨f, hf⟩ := exists_eval_ne_zero (Subtype.coe_ne_coe.2 hT)
    exact ⟨_, ⟨f, rfl⟩, hf⟩
  · rintro _ ⟨f, rfl⟩ T
    simpa using hρ T f

variable [IsTopologicalGroup G] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- A `K`-finite distribution is the average of its translates against some `e_S`. -/
private theorem exists_finiteTypeIdempotent_integral_eq {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) {ρ : Representation ℂ K (CompactlySupportedDistribution I G)}
    (hρ : ∀ (T : CompactlySupportedDistribution I G) (f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯),
      Continuous fun k ↦ ρ k T f)
    {T : CompactlySupportedDistribution I G} (hT : ρ.IsGFinite T) :
    ∃ S, ∀ f : C^∞⟮I, G; 𝓘(ℝ, ℂ), ℂ⟯,
      ∫ k, finiteTypeIdempotent models S k * ρ k T f ∂haarProb K = T f := by
  have hc := isContinuousGFinite_gFiniteSubrepresentation hρ
  let T' : ρ.gFiniteSubrepresentation.toSubmodule := ⟨T, ρ.mem_gFiniteSubrepresentation.2 hT⟩
  obtain ⟨S, hS⟩ := hc.exists_finiteTypeIdempotent_heckeAction_eq_self h T'
  refine ⟨S, fun f ↦ ?_⟩
  have := hc.dual_heckeAction_apply (finiteTypeIdempotent models S) T'
    (eval f ∘ₗ ρ.gFiniteSubrepresentation.toSubmodule.subtype)
  rw [hS] at this
  simpa [T'] using this.symm

namespace archimedeanHeckeAlgebra

variable (I K) in
/-- The homomorphism `R(K) → H(𝔤, K)` which sends a representative function `a` on `K` to the
distribution `a · dk`. -/
def ofCompact : CompactHeckeAlgebra ℂ K →ₙₐ[ℂ] archimedeanHeckeAlgebra I K where
  toFun a := ⟨haarDensity I K (toContinuousMap ℂ K a),
    haarDensity_mem_archimedeanHeckeAlgebra a.toContinuousMap_mem⟩
  map_smul' c a := Subtype.ext <| by simp
  map_zero' := Subtype.ext <| by simp
  map_add' a b := Subtype.ext <| by simp
  map_mul' a b := Subtype.ext <| by simp [haarDensity_mul_haarDensity]

@[simp]
theorem coe_ofCompact (a : CompactHeckeAlgebra ℂ K) :
    (ofCompact I K a : CompactlySupportedDistribution I G) =
      haarDensity I K (toContinuousMap ℂ K a) :=
  (rfl)

/-- Every `T` in the Hecke algebra has a left unit `e_S`. -/
private theorem exists_finiteTypeIdempotent_mul_eq_self {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) (T : archimedeanHeckeAlgebra I K) :
    ∃ S, ofCompact I K (finiteTypeIdempotent models S) * T = T := by
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_integral_eq h
    (ρ := (leftTranslation I G).comp K.subtype)
    (fun T f ↦ by
      simpa [Function.comp_def] using
        (contMDiff_delta_mul_apply T f).continuous.comp continuous_subtypeVal)
    (mem_archimedeanHeckeAlgebra_iff.1 T.property).2.1
  refine ⟨S, Subtype.ext (CompactlySupportedDistribution.ext fun f ↦ ?_)⟩
  simpa [haarDensity_mul_apply] using hS f

/-- Every `T` in the Hecke algebra has a right unit `e_S`. -/
private theorem exists_mul_finiteTypeIdempotent_eq_self {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) (T : archimedeanHeckeAlgebra I K) :
    ∃ S, T * ofCompact I K (finiteTypeIdempotent models S) = T := by
  obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_integral_eq h
    (ρ := (rightTranslation I G).comp K.subtype)
    (fun T f ↦ by
      simpa [Function.comp_def] using
        (contMDiff_mul_delta_apply T f).continuous.comp continuous_subtypeVal.inv)
    (mem_archimedeanHeckeAlgebra_iff.1 T.property).2.2
  -- Substituting `k⁻¹` for `k` shows that the conjugate of `e_S` is a right unit.
  let a : CompactHeckeAlgebra ℂ K :=
    toConv ⟨_, star_mem_representativeSubmodule (finiteTypeIdempotent models S).toContinuousMap_mem⟩
  have ha : T * ofCompact I K a = T := by
    refine Subtype.ext (CompactlySupportedDistribution.ext fun f ↦ ?_)
    rw [← hS f, ← integral_inv_eq_self, NonUnitalSubalgebra.coe_mul, coe_ofCompact,
      mul_haarDensity_apply]
    simp [a, finiteTypeIdempotent_apply_inv, -finiteTypeIdempotent_apply]
  obtain ⟨S', hS'⟩ := CompactHeckeAlgebra.exists_finiteTypeIdempotent_mul_eq_self h a
  refine ⟨S', ?_⟩
  rw [← ha, mul_assoc, ← map_mul, ← (commute_finiteTypeIdempotent models S' a).eq, hS']

/-- **The idempotents `e_S` are two-sided local units of `H(𝔤, K)`**: for a skeleton of the unitary
dual of `K`, finitely many elements of the Hecke algebra are fixed on both sides by a common
`e_S`. -/
theorem exists_finiteTypeIdempotent_forall_mul_eq_self {ι : Type*} {models : ι → IrrepModel ℂ K}
    (h : IsIrrepSkeleton models) (s : Finset (archimedeanHeckeAlgebra I K)) :
    ∃ S, ∀ T ∈ s, ofCompact I K (finiteTypeIdempotent models S) * T = T ∧
      T * ofCompact I K (finiteTypeIdempotent models S) = T := by
  classical
  choose L hL using exists_finiteTypeIdempotent_mul_eq_self (I := I) h
  choose R hR using exists_mul_finiteTypeIdempotent_eq_self (I := I) h
  -- a common local unit in `R(K)` of the one-sided units of the elements of `s`
  obtain ⟨S, hS⟩ := CompactHeckeAlgebra.exists_finiteTypeIdempotent_forall_mul_eq_self h
    (s.image (fun T ↦ finiteTypeIdempotent models (L T)) ∪
      s.image fun T ↦ finiteTypeIdempotent models (R T))
  refine ⟨S, fun T hT ↦ ⟨?_, ?_⟩⟩
  · nth_rw 1 [← hL T]
    rw [← mul_assoc, ← map_mul,
      hS _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hT)), hL]
  · nth_rw 1 [← hR T]
    rw [mul_assoc, ← map_mul, ← (commute_finiteTypeIdempotent models S _).eq,
      hS _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hT)), hR]

omit [IsTopologicalGroup G] [MeasurableSpace K] [BorelSpace K] in
/-- **The archimedean Hecke algebra is idempotented.** -/
instance instIsIdempotented : IsIdempotented (archimedeanHeckeAlgebra I K) where
  exists_isIdempotentElem s := by
    have := topologicalGroup_of_lieGroup I ∞ (G := G)
    let _ : MeasurableSpace K := borel K
    have : BorelSpace K := ⟨rfl⟩
    have h := isIrrepSkeleton_model ℂ K
    obtain ⟨S, hS⟩ := exists_finiteTypeIdempotent_forall_mul_eq_self h s
    exact ⟨_, (isIdempotentElem_finiteTypeIdempotent h.pairwise_isEmpty_equiv S).map _, hS⟩

end archimedeanHeckeAlgebra

end TauCeti
