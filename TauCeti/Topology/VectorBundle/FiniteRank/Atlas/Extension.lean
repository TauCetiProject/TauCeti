/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.Topology.Compactness.Paracompact
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Basic
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Pi.Basic
import TauCeti.Topology.VectorBundle.Extension

/-!
# Extending sections of variable-rank bundles from closed subsets

Over a normal paracompact base, sections of real and complex bundles of finite, possibly unbounded,
rank extend from closed subsets (`FiniteRankAtlas.exists_continuous_section_extension`). This is
`TauCeti.exists_continuous_section_extension` on each rank stratum, and the strata are open and
closed. Applied to the vectors of a frame, it extends a frame over a closed set to a family of
operators over the whole base (`FiniteRankAtlas.exists_continuous_pi_clm_extension`), which is still
a frame over an open neighbourhood of the closed set
(`FiniteRankAtlas.isOpen_setOf_isInvertible`).

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4.
-/

public section

open Bundle Topology Filter

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [NormalSpace X]
  [ParacompactSpace X] (A : FiniteRankAtlas 𝕜 X)

/-- **Tietze extension for sections of a variable-rank bundle.** Over a normal paracompact base, a
section of a real or complex bundle of finite, possibly unbounded, rank that is continuous on a
closed set agrees there with a continuous global section. -/
theorem exists_continuous_section_extension {s : Set X} (hs : IsClosed s) {σ : ∀ x, A.Fiber x}
    (hσ : ContinuousOn (fun x ↦ (⟨x, σ x⟩ : TotalSpace Unit A.Fiber)) s) :
    ∃ τ : ∀ x, A.Fiber x, Continuous (fun x ↦ (⟨x, τ x⟩ : TotalSpace Unit A.Fiber)) ∧
      ∀ x ∈ s, τ x = σ x := by
  -- Extend on each clopen rank stratum.
  have hex (n : ℕ) : ∃ τ : ∀ x : {x // A.rank x = n}, (A.charts n).Fiber x,
      Continuous (fun x ↦ (⟨x, τ x⟩ : (A.charts n).TotalSpace)) ∧
        ∀ x : {x // A.rank x = n}, x.val ∈ s → τ x = fun i ↦ σ x (Fin.cast x.property.symm i) := by
    have hS : IsClosedEmbedding (Subtype.val : {x // A.rank x = n} → X) :=
      (A.rank.isLocallyConstant.isClosed_fiber n).isClosedEmbedding_subtypeVal
    have := hS.normalSpace
    have := hS.paracompactSpace
    refine TauCeti.exists_continuous_section_extension 𝕜 (F := Fin n → 𝕜)
      (hs.preimage continuous_subtypeVal) (continuousOn_iff_continuous_domRestrict.2 ?_)
    exact ((A.continuous_mk_iff_rankStrata continuous_subtypeVal _).1
      (continuousOn_iff_continuous_domRestrict.1 hσ) n).comp
      (f := fun x : ↥(Subtype.val ⁻¹' s : Set {x // A.rank x = n}) ↦
        (⟨⟨x.val.val, x.property⟩, x.val.property⟩ : {y : s // A.rank y = n})) (by fun_prop)
  choose τ hτ hτσ using hex
  refine ⟨fun x ↦ τ (A.rank x) ⟨x, rfl⟩,
    (A.continuous_mk_iff_rankStrata continuous_id _).2 fun n ↦ (hτ n).congr ?_,
    fun x hx ↦ hτσ _ ⟨x, rfl⟩ hx⟩
  rintro ⟨x, rfl⟩
  -- At a point of rank `n`, the glued section is `τ n` by definition.
  rfl

/-- **Extension of frames.** Over a normal paracompact base, let `φ` be a family of operators from a
finite-dimensional coordinate space to the fibres of a real or complex bundle that sends the basis
vectors to sections continuous on a closed set `s`. Then `φ` agrees on `s` with a family defined
over the whole base that sends the basis vectors to continuous sections. -/
theorem exists_continuous_pi_clm_extension {ι : Type*} [Finite ι] [DecidableEq ι]
    {s : Set X} (hs : IsClosed s) {φ : ∀ x, (ι → 𝕜) →L[𝕜] A.Fiber x}
    (hφ : ∀ i, ContinuousOn
      (fun x ↦ (⟨x, φ x (Pi.single i 1)⟩ : TotalSpace Unit A.Fiber)) s) :
    ∃ ψ : ∀ x, (ι → 𝕜) →L[𝕜] A.Fiber x,
      (∀ i, Continuous (fun x ↦ (⟨x, ψ x (Pi.single i 1)⟩ : TotalSpace Unit A.Fiber))) ∧
        ∀ x ∈ s, ψ x = φ x := by
  choose τ hτ hτφ using fun i ↦ A.exists_continuous_section_extension hs (hφ i)
  let e (x : X) := TauCeti.piRingContinuousLinearEquiv 𝕜 ι (A.Fiber x)
  have he (x : X) (i : ι) : (e x).symm (fun i ↦ τ i x) (Pi.single i 1) = τ i x :=
    (TauCeti.piRingContinuousLinearEquiv_apply _ i).symm.trans
      (congrFun ((e x).apply_symm_apply _) i)
  refine ⟨fun x ↦ (e x).symm fun i ↦ τ i x, fun i ↦ by simpa only [he] using hτ i, fun x hx ↦ ?_⟩
  refine (e x).symm_apply_eq.2 (funext fun i ↦ (hτφ i x hx).trans ?_)
  exact (TauCeti.piRingContinuousLinearEquiv_apply _ i).symm

end TauCeti.FiniteRankAtlas
