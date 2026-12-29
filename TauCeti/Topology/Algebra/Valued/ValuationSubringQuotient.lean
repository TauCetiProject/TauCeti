/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Topology.Algebra.Valued.ValuedField

import Mathlib.RingTheory.Valuation.Integral

/-!
# Quotients of the valuation subring of a valued field under completion

Let `K` be a valued field with valuation subring `O_K` and completion `K̂` with valuation subring
`O_{K̂}`. The canonical embedding `K →+* K̂` preserves the valuation, so it restricts to a ring
homomorphism `Valued.valuationSubringToCompletion : O_K →+* O_{K̂}`. For any nonzero `ϖ ∈ O_K`,
this map induces a ring isomorphism

```text
O_K ⧸ (ϖ) ≃+* O_{K̂} ⧸ (ϖ).
```

Injectivity holds for every `ϖ ∈ O_K`, including `ϖ = 0`, because `K →+* K̂` preserves the
valuation and divisibility in a valuation subring is comparison of valuations. Surjectivity uses
density of `K` in `K̂` to approximate any `y ∈ O_{K̂}` within distance `v(ϖ)`.

## Main definitions

* `Valued.valuationSubringToCompletion`: the canonical map `O_K →+* O_{K̂}`.
* `Valued.valuationSubringQuotientCompletionEquiv`: the ring isomorphism
  `O_K ⧸ (ϖ) ≃+* O_{K̂} ⧸ (ϖ)` for nonzero `ϖ ∈ O_K`.

## Main results

* `Valued.coe_valuationSubringToCompletion`: compatibility with the embedding `K →+* K̂`.
* `Valued.ker_mk_comp_valuationSubringToCompletion`: the kernel of `O_K →+* O_{K̂} ⧸ (ϖ)` is `(ϖ)`.
* `Valued.surjective_mk_comp_valuationSubringToCompletion`: for nonzero `ϖ ∈ O_K`, the map
  `O_K →+* O_{K̂} ⧸ (ϖ)` is surjective.
* `Valued.valuationSubringQuotientCompletionEquiv_mk`: evaluation on quotient classes.
-/

public section

open Filter Topology

namespace Valued

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- The canonical ring homomorphism from the valuation subring of a valued field `K` to the
valuation subring of its completion `K̂`. -/
noncomputable def valuationSubringToCompletion :
    (Valued.v : Valuation K Γ₀).valuationSubring →+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring :=
  ((UniformSpace.Completion.coeRingHom (α := K)).comp
    (Valued.v : Valuation K Γ₀).valuationSubring.subtype).codRestrict
    (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring
    fun x ↦ by
      rw [Valuation.mem_valuationSubring_iff, RingHom.comp_apply,
        ValuationSubring.coe_subtype]
      exact (Valued.valuedCompletion_apply (K := K) (x : K)).trans_le
        ((Valuation.mem_valuationSubring_iff _ _).mp x.property)

/-- On underlying elements, `valuationSubringToCompletion` is the canonical embedding `K → K̂`. -/
@[simp]
theorem coe_valuationSubringToCompletion (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    ((valuationSubringToCompletion x :
        (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring) :
      UniformSpace.Completion K) = (x : K) :=
  (rfl)

/-- The kernel of `O_K →+* O_{K̂} ⧸ (ϖ)` is the principal ideal `(ϖ)`, because divisibility in a
valuation subring is comparison of valuations and `K →+* K̂` preserves the valuation. -/
theorem ker_mk_comp_valuationSubringToCompletion
    (ϖ : (Valued.v : Valuation K Γ₀).valuationSubring) :
    RingHom.ker ((Ideal.Quotient.mk
        (Ideal.span {valuationSubringToCompletion ϖ})).comp valuationSubringToCompletion) =
      Ideal.span {ϖ} := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ?_))
  · rw [RingHom.mem_ker, RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hx
    have hle := ((Valuation.valuationSubring.integers
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀)).dvd_iff_le).mp hx
    rw [Algebra.algebraMap_ofSubsemiring_apply, Algebra.algebraMap_ofSubsemiring_apply,
      coe_valuationSubringToCompletion, coe_valuationSubringToCompletion,
      Valued.valuedCompletion_apply, Valued.valuedCompletion_apply] at hle
    exact Ideal.mem_span_singleton.mpr
      (((Valuation.valuationSubring.integers (Valued.v : Valuation K Γ₀)).dvd_iff_le).mpr hle)
  · simp [RingHom.mem_ker]

/-- For nonzero `ϖ ∈ O_K`, the composite `O_K →+* O_{K̂} ⧸ (ϖ)` is surjective, since `K` is dense
in `K̂` and any element of `K` within distance `v(ϖ)` of an element of `O_{K̂}` lies in `O_K`. -/
theorem surjective_mk_comp_valuationSubringToCompletion
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0) :
    Function.Surjective ((Ideal.Quotient.mk
      (Ideal.span {valuationSubringToCompletion ϖ})).comp valuationSubringToCompletion) := by
  intro q
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective q
  let vhat : Valuation (UniformSpace.Completion K) Γ₀ := Valued.v
  have hϖhat : ((ϖ : K) : UniformSpace.Completion K) ≠ 0 := by
    rwa [ne_eq, ← UniformSpace.Completion.coe_zero, UniformSpace.Completion.coe_inj]
  let γ : vhat.ValueGroup₀ˣ :=
    Units.mk0 (vhat.restrict ((ϖ : K) : UniformSpace.Completion K))
      ((Valuation.ne_zero_iff _).mpr hϖhat)
  have hnhds : {z : UniformSpace.Completion K |
      vhat.restrict (z - (y : UniformSpace.Completion K)) < γ.val} ∈
      𝓝 (y : UniformSpace.Completion K) :=
    Valued.mem_nhds.mpr ⟨γ, fun _ hz ↦ hz⟩
  obtain ⟨x, hx⟩ := UniformSpace.Completion.denseRange_coe.mem_nhds hnhds
  have hlt : vhat ((x : UniformSpace.Completion K) - (y : UniformSpace.Completion K)) <
      vhat ((ϖ : K) : UniformSpace.Completion K) := by
    rw [← Valuation.restrict_lt_iff]
    exact hx
  have hxmem : x ∈ (Valued.v : Valuation K Γ₀).valuationSubring := by
    rw [Valuation.mem_valuationSubring_iff, ← Valued.valuedCompletion_apply (K := K) x]
    have hxy : (x : UniformSpace.Completion K) =
        ((x : UniformSpace.Completion K) - (y : UniformSpace.Completion K)) +
          (y : UniformSpace.Completion K) := by ring
    calc
      vhat (x : UniformSpace.Completion K)
          = vhat (((x : UniformSpace.Completion K) - (y : UniformSpace.Completion K)) +
              (y : UniformSpace.Completion K)) := congrArg vhat hxy
      _ ≤ max (vhat ((x : UniformSpace.Completion K) - (y : UniformSpace.Completion K)))
            (vhat (y : UniformSpace.Completion K)) := vhat.map_add _ _
      _ ≤ 1 := max_le (hlt.le.trans (by
            rw [Valued.valuedCompletion_apply]
            exact (Valuation.mem_valuationSubring_iff _ _).mp ϖ.property))
          ((Valuation.mem_valuationSubring_iff _ _).mp y.property)
  refine ⟨⟨x, hxmem⟩, ?_⟩
  rw [RingHom.comp_apply, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact ((Valuation.valuationSubring.integers vhat).dvd_iff_le).mpr hlt.le

/-- **The valuation subring modulo a nonzero element is unchanged by completion**: for any valued
field `K` and nonzero `ϖ ∈ O_K`, the canonical map `O_K →+* O_{K̂}` induces a ring isomorphism
`O_K ⧸ (ϖ) ≃+* O_{K̂} ⧸ (ϖ)`. -/
noncomputable def valuationSubringQuotientCompletionEquiv
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0) :
    (Valued.v : Valuation K Γ₀).valuationSubring ⧸ Ideal.span {ϖ} ≃+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring ⧸
        Ideal.span {valuationSubringToCompletion ϖ} :=
  (Ideal.quotEquivOfEq (ker_mk_comp_valuationSubringToCompletion ϖ).symm).trans
    (RingHom.quotientKerEquivOfSurjective (surjective_mk_comp_valuationSubringToCompletion hϖ))

/-- `valuationSubringQuotientCompletionEquiv` sends the class of `x` to the class of its image in
`O_{K̂}`. -/
@[simp]
theorem valuationSubringQuotientCompletionEquiv_mk
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0)
    (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    valuationSubringQuotientCompletionEquiv hϖ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (valuationSubringToCompletion x) :=
  (rfl)

end Valued
