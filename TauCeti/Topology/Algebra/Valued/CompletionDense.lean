/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Completion of a valued field along a dense subfield

Let `ι : K →+* L` be a map of valued fields such that the valuation of `L` restricts to a
valuation equivalent to that of `K`, and such that every `l : L` is approximated by `ι a` to any
precision `w r` with `r ≠ 0`. Then `ι` induces an isomorphism of the completions of `K` and `L`.

## Main definitions

* `Valuation.completionRingEquivOfDense`: the induced isomorphism of completions.
-/

public section

open Topology UniformSpace

namespace Valuation

variable {K L : Type*} [Field K] [Field L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]

/-- The neighbourhoods of zero in `WithVal v` are cut out by the values of nonzero elements. -/
private theorem hasBasis_nhds_zero_withVal (v : Valuation K Γ₀) :
    (𝓝 (0 : WithVal v)).HasBasis (fun y : WithVal v ↦ y ≠ 0)
      (fun y ↦ {x | v x.ofVal < v y.ofVal}) := by
  refine (Valued.hasBasis_nhds_zero (WithVal v) Γ₀).to_hasBasis (fun γ _ ↦ ?_) fun y hy ↦ ?_
  · obtain ⟨y, hy⟩ := MonoidWithZeroHom.ValueGroup₀.restrict₀_surjective
      (.ofClass (Valued.v : Valuation (WithVal v) Γ₀)) γ.val
    change (Valued.v : Valuation (WithVal v) Γ₀).restrict y = γ.val at hy
    refine ⟨y, fun h ↦ γ.ne_zero (by rw [← hy, h, map_zero]), fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, ← hy, Valuation.restrict_lt_iff]
    exact hx
  · have h0 : (Valued.v : Valuation (WithVal v) Γ₀).restrict y ≠ 0 :=
      (Valuation.ne_zero_iff _).mpr hy
    refine ⟨Units.mk0 _ h0, trivial, fun x hx ↦ ?_⟩
    rw [Set.mem_ofPred_eq, Units.val_mk0, Valuation.restrict_lt_iff] at hx
    exact hx

variable (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L)

private theorem isUniformInducing_map_of_dense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    IsUniformInducing (WithVal.map v w ι) := by
  refine AddMonoidHom.isUniformInducing_of_isInducing (f := WithVal.map v w ι)
    (IsTopologicalAddGroup.isInducing_iff_nhds_zero.mpr ?_)
  refine (hasBasis_nhds_zero_withVal v).eq_of_same_basis ?_
  refine ((hasBasis_nhds_zero_withVal w).comap _).to_hasBasis (fun y hy ↦ ?_) fun a ha ↦ ?_
  · have hy' : y.ofVal ≠ 0 := fun h0 ↦
      hy (WithVal.ofVal_injective w (by rw [h0, WithVal.ofVal_zero]))
    obtain ⟨a, ha⟩ := hd y.ofVal y.ofVal hy'
    have hwa : w (ι a) = w y.ofVal := Valuation.map_eq_of_sub_lt _ ha
    have ha0 : a ≠ 0 := by
      rintro rfl
      rw [map_zero, map_zero] at hwa
      exact (w.ne_zero_iff.mpr hy') hwa.symm
    refine ⟨WithVal.toVal v a, fun h0 ↦ ha0 (WithVal.toVal_injective v
      (by rw [h0, WithVal.toVal_zero])), fun x hx ↦ ?_⟩
    change w (ι x.ofVal) < w y.ofVal
    rw [← hwa]
    exact h.lt_iff_lt.mpr hx
  · have ha' : a.ofVal ≠ 0 := fun h0 ↦
      ha (WithVal.ofVal_injective v (by rw [h0, WithVal.ofVal_zero]))
    refine ⟨WithVal.toVal w (ι a.ofVal), fun h0 ↦ ?_, fun x hx ↦ ?_⟩
    · exact (map_ne_zero ι).mpr ha' (by simpa using congrArg WithVal.ofVal h0)
    · exact h.lt_iff_lt.mp hx

private theorem denseRange_map_of_dense (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    DenseRange (WithVal.map v w ι) := by
  intro l
  rw [mem_closure_iff_nhds]
  intro s hs
  have hs' : (fun z ↦ l + z) ⁻¹' s ∈ 𝓝 (0 : WithVal w) :=
    (continuous_const_add l).continuousAt.preimage_mem_nhds (by rwa [add_zero])
  obtain ⟨r, hr, hrs⟩ := (hasBasis_nhds_zero_withVal w).mem_iff.mp hs'
  have hr' : r.ofVal ≠ 0 := fun h0 ↦ hr (WithVal.ofVal_injective w (by rw [h0, WithVal.ofVal_zero]))
  obtain ⟨a, ha⟩ := hd l.ofVal r.ofVal hr'
  have hmem : l + (WithVal.map v w ι (WithVal.toVal v a) - l) ∈ s :=
    hrs (show w (WithVal.map v w ι (WithVal.toVal v a) - l).ofVal < w r.ofVal from ha)
  rw [add_sub_cancel] at hmem
  exact ⟨_, hmem, Set.mem_range_self _⟩

/-- **A dense valued subfield has the same completion.** The ring isomorphism of completions
induced by a map `ι : K →+* L` of valued fields with dense image. -/
noncomputable def completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    v.Completion ≃+* w.Completion :=
  have hf := isUniformInducing_map_of_dense v w ι h hd
  have hc := hf.uniformContinuous.continuous
  RingEquiv.ofBijective (UniformSpace.Completion.mapRingHom (WithVal.map v w ι) hc)
    ⟨RingHom.injective _, by
      have hΦ : IsUniformInducing (UniformSpace.Completion.mapRingHom (WithVal.map v w ι) hc) :=
        UniformSpace.Completion.isUniformInducing_extension
          ((UniformSpace.Completion.isUniformInducing_coe _).comp hf)
      have hdense : DenseRange (UniformSpace.Completion.mapRingHom (WithVal.map v w ι) hc) := by
        refine (UniformSpace.Completion.denseRange_coe.comp (denseRange_map_of_dense v w ι hd)
          (UniformSpace.Completion.continuous_coe _)).mono ?_
        rintro _ ⟨a, rfl⟩
        exact ⟨a, UniformSpace.Completion.mapRingHom_coe hc a⟩
      rw [← Set.range_eq_univ, ← hdense.closure_range]
      exact (IsComplete.isClosed hΦ.isComplete_range).closure_eq.symm⟩

variable {v w ι}

/-- The isomorphism of completions extends `ι`. -/
@[simp]
theorem completionRingEquivOfDense_coe (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) (a : WithVal v) :
    completionRingEquivOfDense v w ι h hd a = (WithVal.map v w ι a : w.Completion) :=
  UniformSpace.Completion.mapRingHom_coe
    (isUniformInducing_map_of_dense v w ι h hd).uniformContinuous.continuous a

/-- The isomorphism of completions is continuous. -/
theorem continuous_completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    Continuous (completionRingEquivOfDense v w ι h hd) :=
  UniformSpace.Completion.continuous_map

end Valuation

end
