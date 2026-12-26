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
# Completion of a valued division ring along a dense division subring

Let `ι : K →+* L` be a map of valued division rings such that the valuation of `L` restricts to a
valuation equivalent to that of `K`, and such that every `l : L` is approximated by `ι a` to any
precision `w r` with `r ≠ 0`. Then `ι` induces an isomorphism of the completions of `K` and `L`.

## Main definitions

* `Valuation.completionRingEquivOfDense`: the isomorphism of completions.

## Main results

* `Valuation.isEquiv_comap_completionRingEquivOfDense`: for fields `K` and `L`, the isomorphism of
  completions is compatible with the extended valuations.
-/

public section

open UniformSpace

namespace Valuation

section DivisionRing

variable {K L : Type*} [DivisionRing K] [DivisionRing L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]

variable (v : Valuation K Γ₀) (w : Valuation L Λ₀) (ι : K →+* L)

/-- **A dense valued division subring has the same completion.** The ring isomorphism of
completions induced by a map `ι : K →+* L` of valued division rings with dense image. -/
noncomputable def completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    v.Completion ≃+* w.Completion :=
  (isUniformInducing_withValMap v w ι h
    (exists_ne_zero_le_of_dense w ι fun r ↦ hd r r)).completionRingEquiv
    (denseRange_withValMap_of_dense v w ι hd)

variable {v w ι}

/-- The isomorphism of completions extends `ι`. -/
@[simp]
theorem completionRingEquivOfDense_coe (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) (a : WithVal v) :
    completionRingEquivOfDense v w ι h hd a = (WithVal.map v w ι a : w.Completion) := by
  rw [completionRingEquivOfDense, IsUniformInducing.completionRingEquiv_coe]

/-- The isomorphism of completions is continuous. -/
theorem continuous_completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    Continuous (completionRingEquivOfDense v w ι h hd) := by
  rw [completionRingEquivOfDense]
  exact (IsUniformInducing.isUniformInducing_completionRingEquiv _ _).uniformContinuous.continuous

/-- The inverse of the isomorphism of completions is continuous. -/
theorem continuous_completionRingEquivOfDense_symm (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    Continuous (completionRingEquivOfDense v w ι h hd).symm := by
  have hΦ : IsUniformInducing (completionRingEquivOfDense v w ι h hd) := by
    rw [completionRingEquivOfDense]
    exact IsUniformInducing.isUniformInducing_completionRingEquiv _ _
  exact ((completionRingEquivOfDense v w ι h hd).toEquiv.toHomeomorphOfIsInducing
    hΦ.isInducing).continuous_symm

end DivisionRing

-- the valuation of a completion is available for fields only
variable {K L : Type*} [Field K] [Field L] {Γ₀ Λ₀ : Type*}
  [LinearOrderedCommGroupWithZero Γ₀] [LinearOrderedCommGroupWithZero Λ₀]
  {v : Valuation K Γ₀} {w : Valuation L Λ₀} {ι : K →+* L}

/-- The isomorphism of completions of valued fields is compatible with the extended valuations. -/
theorem isEquiv_comap_completionRingEquivOfDense (h : (w.comap ι).IsEquiv v)
    (hd : ∀ l r : L, r ≠ 0 → ∃ a, w (ι a - l) < w r) :
    ((Valued.v : Valuation w.Completion Λ₀).comap
      (completionRingEquivOfDense v w ι h hd).toRingHom).IsEquiv
      (Valued.v : Valuation v.Completion Γ₀) := by
  have hι : Continuous (WithVal.map v w ι) :=
    (isUniformInducing_withValMap v w ι h
      (exists_ne_zero_le_of_dense w ι fun r ↦ hd r r)).uniformContinuous.continuous
  have he : (completionRingEquivOfDense v w ι h hd).toRingHom =
      Completion.mapRingHom (WithVal.map v w ι) hι := by
    refine Completion.ringHom_ext_of_continuous (continuous_completionRingEquivOfDense h hd)
      (by rw [Completion.coe_mapRingHom]; exact Completion.continuous_map)
      (RingHom.ext fun a ↦ ?_)
    exact (completionRingEquivOfDense_coe h hd a).trans (Completion.mapRingHom_coe hι a).symm
  rw [he]
  exact isEquiv_comap_completionMapRingHom h hι

end Valuation

end
