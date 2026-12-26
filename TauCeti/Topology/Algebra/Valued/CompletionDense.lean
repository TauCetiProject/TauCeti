/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.Valued.WithVal
public import TauCeti.Topology.Algebra.Valued.WithVal
import TauCeti.Topology.Algebra.UniformRing

/-!
# Completion of a valued field along a dense subfield

Let `ι : K →+* L` be a map of valued division rings such that the valuation of `L` restricts to a
valuation equivalent to that of `K`, and such that every `l : L` is approximated by `ι a` to any
precision `w r` with `r ≠ 0`. Then `ι` induces an isomorphism of the completions of `K` and `L`.

## Main definitions

* `Valuation.completionRingEquivOfDense`: the isomorphism of completions.

## Main results

* `Valuation.isEquiv_comap_completionRingEquivOfDense`: the isomorphism of completions is
  compatible with the extended valuations.
-/

public section

open Topology UniformSpace

namespace Valuation

variable {K L : Type*} [DivisionRing K] [DivisionRing L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]

variable (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L)

/-- A map of valued fields whose image approximates every element to any precision has dense
range for the valuation topologies. -/
theorem denseRange_withValMap_of_dense (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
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
    hrs (by simpa only [Set.mem_ofPred_eq, WithVal.ofVal_sub, WithVal.map_apply,
      WithVal.ofVal_toVal] using ha)
  rw [add_sub_cancel] at hmem
  exact ⟨_, hmem, Set.mem_range_self _⟩

private theorem exists_ne_zero_le_of_dense (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r)
    (r : L) (hr : r ≠ 0) : ∃ a, a ≠ 0 ∧ w (ι a) ≤ w r := by
  obtain ⟨a, ha⟩ := hd r r hr
  have hwa : w (ι a) = w r := Valuation.map_eq_of_sub_lt _ ha
  refine ⟨a, ?_, hwa.le⟩
  rintro rfl
  rw [map_zero, map_zero] at hwa
  exact (w.ne_zero_iff.mpr hr) hwa.symm

/-- **A dense valued subfield has the same completion.** The ring isomorphism of completions
induced by a map `ι : K →+* L` of valued fields with dense image. -/
noncomputable def completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    v.Completion ≃+* w.Completion :=
  (isUniformInducing_withValMap v w ι h (exists_ne_zero_le_of_dense w ι hd)).completionRingEquiv
    (denseRange_withValMap_of_dense v w ι hd)

variable {v w ι}

/-- The isomorphism of completions extends `ι`. -/
@[simp]
theorem completionRingEquivOfDense_coe (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) (a : WithVal v) :
    completionRingEquivOfDense v w ι h hd a = (WithVal.map v w ι a : w.Completion) :=
  IsUniformInducing.completionRingEquiv_coe _ _ a

/-- The isomorphism of completions is continuous. -/
theorem continuous_completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    Continuous (completionRingEquivOfDense v w ι h hd) :=
  (IsUniformInducing.isUniformInducing_completionRingEquiv _ _).uniformContinuous.continuous

/-- The inverse of the isomorphism of completions is continuous. -/
theorem continuous_completionRingEquivOfDense_symm (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    Continuous (completionRingEquivOfDense v w ι h hd).symm := by
  have hΦ : IsUniformInducing (completionRingEquivOfDense v w ι h hd) :=
    IsUniformInducing.isUniformInducing_completionRingEquiv _ _
  refine hΦ.isInducing.continuous_iff.mpr ?_
  simp only [Function.comp_def, RingEquiv.apply_symm_apply]
  exact continuous_id

end Valuation

namespace Valuation

-- the valuation of a completion is available for fields only
variable {K L : Type*} [Field K] [Field L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
  {v : Valuation K Γ₀} {w : Valuation L Λ₀} {ι : K →+* L}

/-- The isomorphism of completions is compatible with the extended valuations. -/
theorem isEquiv_comap_completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    ((Valued.v : Valuation w.Completion Λ₀).comap
      (completionRingEquivOfDense v w ι h hd).toRingHom).IsEquiv
      (Valued.v : Valuation v.Completion Γ₀) := by
  have hι : Continuous (WithVal.map v w ι) :=
    (isUniformInducing_withValMap v w ι h
      (exists_ne_zero_le_of_dense w ι hd)).uniformContinuous.continuous
  have he : (completionRingEquivOfDense v w ι h hd).toRingHom =
      Completion.mapRingHom (WithVal.map v w ι) hι := by
    refine DFunLike.coe_injective (Completion.ext (continuous_completionRingEquivOfDense h hd)
      Completion.continuous_map fun a ↦ ?_)
    exact (completionRingEquivOfDense_coe h hd a).trans (Completion.mapRingHom_coe hι a).symm
  rw [he]
  exact isEquiv_comap_completionMapRingHom h hι

end Valuation

end
