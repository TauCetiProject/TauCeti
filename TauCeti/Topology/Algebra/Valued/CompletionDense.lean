/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.UniformRing
public import Mathlib.Topology.Algebra.Valued.WithVal
public import TauCeti.Topology.Algebra.Valued.WithVal
import Mathlib.Topology.UniformSpace.CompleteSeparated

/-!
# Completion of a valued field along a dense subfield

Let `ι : K →+* L` be a map of valued division rings such that the valuation of `L` restricts to a
valuation equivalent to that of `K`, and such that every `l : L` is approximated by `ι a` to any
precision `w r` with `r ≠ 0`. Then `ι` induces an isomorphism of the completions of `K` and `L`.

## Main definitions

* `IsUniformInducing.completionRingEquiv`: a uniformly inducing ring map with dense range induces
  an isomorphism of completions.
* `Valuation.completionRingEquivOfDense`: the case of valued division rings.
-/

public section

open Topology UniformSpace

namespace IsUniformInducing

variable {R S : Type*} [Ring R] [UniformSpace R] [IsTopologicalRing R] [IsUniformAddGroup R]
  [Ring S] [UniformSpace S] [IsTopologicalRing S] [IsUniformAddGroup S] {f : R →+* S}

private theorem isUniformInducing_mapRingHom (hf : IsUniformInducing f) :
    IsUniformInducing (Completion.mapRingHom f hf.uniformContinuous.continuous) :=
  Completion.isUniformInducing_extension ((Completion.isUniformInducing_coe _).comp hf)

/-- A uniformly inducing ring map with dense range induces an isomorphism of completions. -/
noncomputable def completionRingEquiv (hf : IsUniformInducing f) (hd : DenseRange f) :
    Completion R ≃+* Completion S :=
  have hc := hf.uniformContinuous.continuous
  RingEquiv.ofBijective (Completion.mapRingHom f hc) <| by
    have hΦ : IsUniformInducing (Completion.mapRingHom f hc) := isUniformInducing_mapRingHom hf
    have hdense : DenseRange (Completion.mapRingHom f hc) := by
      refine (Completion.denseRange_coe.comp hd (Completion.continuous_coe _)).mono ?_
      rintro _ ⟨a, rfl⟩
      exact ⟨a, Completion.mapRingHom_coe hc a⟩
    refine ⟨hΦ.injective, ?_⟩
    rw [← Set.range_eq_univ, ← hdense.closure_range]
    exact (IsComplete.isClosed hΦ.isComplete_range).closure_eq.symm

/-- The underlying function of `completionRingEquiv` is `Completion.map f`. -/
theorem coe_completionRingEquiv (hf : IsUniformInducing f) (hd : DenseRange f) :
    ⇑(hf.completionRingEquiv hd) = Completion.map f := by
  -- `RingEquiv.ofBijective` and `Completion.mapRingHom` keep the underlying function
  rfl

/-- The isomorphism of completions is uniformly inducing. -/
theorem isUniformInducing_completionRingEquiv (hf : IsUniformInducing f) (hd : DenseRange f) :
    IsUniformInducing (hf.completionRingEquiv hd) := by
  rw [coe_completionRingEquiv]
  exact isUniformInducing_mapRingHom hf

/-- The isomorphism of completions extends `f`. -/
@[simp]
theorem completionRingEquiv_coe (hf : IsUniformInducing f) (hd : DenseRange f) (a : R) :
    hf.completionRingEquiv hd a = (f a : Completion S) :=
  Completion.mapRingHom_coe hf.uniformContinuous.continuous a

end IsUniformInducing

namespace Valuation

variable {K L : Type*} [DivisionRing K] [DivisionRing L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]

variable (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L)

/-- A map of valued fields with compatible valuations and dense image induces a uniform
embedding of the underlying uniform spaces. -/
theorem isUniformInducing_withValMap_of_dense (h : (w.comap ι).IsEquiv v)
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
    -- `WithVal.map v w ι x` is `WithVal.toVal w (ι x.ofVal)` by `WithVal.map_apply`
    change w (ι x.ofVal) < w y.ofVal
    rw [← hwa]
    exact h.lt_iff_lt.mpr hx
  · have ha' : a.ofVal ≠ 0 := fun h0 ↦
      ha (WithVal.ofVal_injective v (by rw [h0, WithVal.ofVal_zero]))
    refine ⟨WithVal.toVal w (ι a.ofVal), fun h0 ↦ ?_, fun x hx ↦ ?_⟩
    · exact (map_ne_zero ι).mpr ha' (by simpa using congrArg WithVal.ofVal h0)
    · simp only [Set.mem_preimage, Set.mem_ofPred_eq, WithVal.map_apply,
        ← Valuation.comap_apply] at hx
      exact h.lt_iff_lt.mp hx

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
  -- the `show` below unfolds `WithVal.map` under `WithVal.ofVal` (`WithVal.map_apply`)
  have hmem : l + (WithVal.map v w ι (WithVal.toVal v a) - l) ∈ s :=
    hrs (show w (WithVal.map v w ι (WithVal.toVal v a) - l).ofVal < w r.ofVal from ha)
  rw [add_sub_cancel] at hmem
  exact ⟨_, hmem, Set.mem_range_self _⟩

/-- **A dense valued subfield has the same completion.** The ring isomorphism of completions
induced by a map `ι : K →+* L` of valued fields with dense image. -/
noncomputable def completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    v.Completion ≃+* w.Completion :=
  (isUniformInducing_withValMap_of_dense v w ι h hd).completionRingEquiv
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
  refine Valuation.isEquiv_of_val_le_one fun z ↦ ?_
  have hS : IsClopen {z : v.Completion | Valued.v z ≤ 1} := by
    simpa only [Valuation.restrict_le_one_iff] using
      Valued.isClopen_closedBall (R := v.Completion) (r := 1) one_ne_zero
  have hT : IsClopen {z : w.Completion | Valued.v z ≤ 1} := by
    simpa only [Valuation.restrict_le_one_iff] using
      Valued.isClopen_closedBall (R := w.Completion) (r := 1) one_ne_zero
  let e : v.Completion ≃ₜ w.Completion :=
    { toEquiv := (completionRingEquivOfDense v w ι h hd).toEquiv
      continuous_toFun := continuous_completionRingEquivOfDense h hd
      continuous_invFun := continuous_completionRingEquivOfDense_symm h hd }
  have hcl : IsClosed {z : v.Completion |
      Valued.v (completionRingEquivOfDense v w ι h hd z) ≤ 1 ↔ Valued.v z ≤ 1} := by
    -- `e` has the underlying function of `completionRingEquivOfDense` by its definition
    have he : ⇑e = completionRingEquivOfDense v w ι h hd := rfl
    simpa only [iff_comm, he] using e.isClosed_setOfPred_iff hS hT
  refine UniformSpace.Completion.induction_on z hcl fun a ↦ ?_
  rw [Valuation.comap_apply, RingEquiv.coe_toRingHom,
    completionRingEquivOfDense_coe, Valued.valuedCompletion_apply,
    Valued.valuedCompletion_apply]
  exact h.le_one_iff_le_one

end Valuation

end
