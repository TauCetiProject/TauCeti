/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.PeriodRing.Filter.Basic
public import TauCeti.RepresentationTheory.RestrictScalars
import TauCeti.LinearAlgebra.TensorProduct.Submodule

/-!
# Period comparison along a subgroup basis

For a finite module over its coefficient ring, admissibility along a filter with a subgroup
basis already holds along a single subgroup from that basis.

Adapted from the one finite extension form of potential crystallinity in
`src/Lib/PadicHodge/Crystalline/Basic.lean` of
https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6` (Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open Filter TensorProduct

namespace Representation

variable {F R G V : Type*} (B E : Type*) [CommRing F] [CommRing R] [Algebra F R]
  [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V] [Module R V] [IsScalarTower F R V]
  [Group G] [MulSemiringAction G B] [SMulCommClass G F B]
  [CommRing E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]

/-- If `V` is finitely generated over the coefficient ring, surjectivity of comparison along a
filter with a subgroup basis is equivalent to surjectivity along one of the basis subgroups. -/
theorem periodComparisonFilter_surjective_iff_exists_principal_of_hasBasis
    [Module.Finite R V] (ρ : Representation R G V)
    {I : Type*} {l : Filter G} {p : I → Prop} {H : I → Subgroup G}
    (hl : l.HasBasis p (fun i ↦ (H i : Set G))) :
    Function.Surjective ((ρ.restrictScalars F).periodComparisonFilter B E l) ↔
      ∃ i, p i ∧ Function.Surjective
        ((ρ.restrictScalars F).periodComparisonFilter B E (𝓟 (H i : Set G))) := by
  classical
  let σ := ρ.restrictScalars F
  constructor
  · intro h
    rw [periodComparisonFilter_surjective_iff_span_eq_top] at h
    obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := V)
    have hfin (v : V) := Submodule.mem_span_finite_of_mem_span
      (h ▸ Submodule.mem_top : (1 : B) ⊗ₜ[F] v ∈ _)
    choose T hT hv using hfin
    have he : ∀ᶠ g in l, ∀ v ∈ s, ∀ d ∈ T v, σ.periodAction B g d = d :=
      (eventually_all_finset s).2 fun v _ ↦ (eventually_all_finset (T v)).2 fun d hd ↦
        (σ.mem_periodInvariantsFilter_iff l).1 (hT v hd)
    obtain ⟨i, hpi, hi⟩ := hl.eventually_iff.1 he
    let P := σ.periodInvariantsFilter B E (𝓟 (H i : Set G))
    have hP (v) (hvs : v ∈ s) : (T v : Set (B ⊗[F] V)) ⊆ P := by
      intro d hd
      exact (σ.mem_periodInvariantsFilter_iff _).2
        (Filter.mem_principal.2 fun g hg ↦ hi hg v hvs d hd)
    let c (a : R) : σ.IntertwiningMap σ :=
      { toLinearMap := Algebra.lsmul F F V a
        isIntertwining' := fun g ↦ LinearMap.ext fun v ↦ by
          simp only [LinearMap.comp_apply, Algebra.lsmul_coe, σ, restrictScalars_apply]
          exact (map_smul (ρ g) a v).symm }
    have hc (a : R) : ∀ x ∈ Submodule.span B (P : Set (B ⊗[F] V)),
        (c a).toLinearMap.baseChange B x ∈ Submodule.span B (P : Set (B ⊗[F] V)) := by
      refine (Submodule.span_le (p := (Submodule.span B _).comap _)).2 fun y hy ↦
        Submodule.subset_span ((σ.mem_periodInvariantsFilter_iff _).2 ?_)
      filter_upwards [(σ.mem_periodInvariantsFilter_iff _).1 hy] with g hg
      rw [periodAction_baseChange, hg]
    have h1 (v : V) : (1 : B) ⊗ₜ[F] v ∈ Submodule.span B (P : Set (B ⊗[F] V)) := by
      have hvs : v ∈ Submodule.span R (s : Set V) := hs ▸ Submodule.mem_top
      induction hvs using Submodule.span_induction with
      | mem v hvs => exact Submodule.span_mono (hP v hvs) (hv v)
      | zero => simp
      | add v w _ _ hv hw => rw [TensorProduct.tmul_add]; exact add_mem hv hw
      | smul a v _ hv =>
        simpa only [LinearMap.baseChange_tmul, c, Algebra.lsmul_coe] using hc a _ hv
    refine ⟨i, hpi, (σ.periodComparisonFilter_surjective_iff_span_eq_top _).2 ?_⟩
    rw [eq_top_iff, ← TauCeti.span_one_tmul_eq_top (R := F) (A := B) (X := (id : V → V))
      (by rw [Set.range_id, Submodule.span_univ])]
    exact Submodule.span_le.2 (Set.range_subset_iff.2 h1)
  · rintro ⟨i, hi, h⟩
    exact σ.periodComparisonFilter_surjective_of_le
      (Filter.le_principal_iff.2 (hl.mem_iff.2 ⟨i, hi, subset_rfl⟩)) h

end Representation
