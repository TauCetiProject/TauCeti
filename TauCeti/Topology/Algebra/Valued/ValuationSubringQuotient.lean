/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuedField

import TauCeti.RingTheory.Valuation.ValuativeRel.ValuationSubring
import TauCeti.Topology.Algebra.ValuativeRel.Completion
import TauCeti.Topology.Algebra.Valued.Integer
import TauCeti.Topology.Algebra.Valued.ValuativeRel

/-!
# Quotients of the valuation subring of a valued field under completion

Let `K` be a valued field with valuation subring `O_K` and completion `K̂` with valuation subring
`O_{K̂}`. The canonical embedding `K →+* K̂` preserves the valuation, so it restricts to a ring
homomorphism `Valued.valuationSubringToCompletion : O_K →+* O_{K̂}`. For any nonzero `ϖ ∈ O_K`,
this map induces a ring isomorphism

```text
O_K ⧸ (ϖ) ≃+* O_{K̂} ⧸ (ϖ).
```

This is obtained from `UniformSpace.Completion.integerQuotientRingEquiv` applied to the open
principal ideal `(ϖ)` of `𝒪[K]`, transporting along the identifications between valuation subrings
and `ValuativeRel` integer rings on `K` and `K̂`.

## Main definitions

* `Valued.valuationSubringToCompletion`: the canonical map `O_K →+* O_{K̂}`.
* `Valued.valuationSubringQuotientCompletionEquiv`: the ring isomorphism
  `O_K ⧸ (ϖ) ≃+* O_{K̂} ⧸ (ϖ)` for nonzero `ϖ ∈ O_K`.

## Main results

* `Valued.coe_valuationSubringToCompletion`: compatibility with the embedding `K →+* K̂`.
* `Valued.valuationSubringQuotientCompletionEquiv_mk`: evaluation on quotient classes.
-/

public section

namespace Valued

variable {K Γ₀ : Type*} [Field K] [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀]

/-- The canonical ring homomorphism from the valuation subring of a valued field `K` to the
valuation subring of its completion `K̂`. -/
noncomputable def valuationSubringToCompletion :
    (Valued.v : Valuation K Γ₀).valuationSubring →+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring :=
  (UniformSpace.Completion.coeRingHom (α := K)).restrict
    (Valued.v : Valuation K Γ₀).valuationSubring
    (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring
    fun x hx ↦ (Valuation.mem_valuationSubring_iff _ _).mpr <|
      (Valued.valuedCompletion_apply (K := K) x).trans_le
        ((Valuation.mem_valuationSubring_iff _ _).mp hx)

/-- On underlying elements, `valuationSubringToCompletion` is the canonical embedding `K → K̂`. -/
@[simp]
theorem coe_valuationSubringToCompletion (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    ((valuationSubringToCompletion x :
        (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring) :
      UniformSpace.Completion K) = (x : K) :=
  (rfl)

/-- Compatibility of the transported integer algebra map with `valuationSubringToCompletion`. -/
private theorem valuationSubringEquivInteger_symm_algebraMap [ValuativeRel K]
    [IsValuativeTopology K] [(Valued.v : Valuation K Γ₀).Compatible]
    (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubringEquivInteger.symm
        (algebraMap (ValuativeRel.valuation K).integer
          (ValuativeRel.valuation (UniformSpace.Completion K)).integer
          ((Valued.v : Valuation K Γ₀).valuationSubringEquivInteger x)) =
      valuationSubringToCompletion x := by
  ext
  rw [Valuation.coe_valuationSubringEquivInteger_symm_apply,
    UniformSpace.Completion.coe_algebraMap_integer,
    Valuation.coe_valuationSubringEquivInteger_apply,
    coe_valuationSubringToCompletion]

/-- Construct `valuationSubringQuotientCompletionEquiv` given a compatible `ValuativeRel`
structure on `K`. -/
private noncomputable def valuationSubringQuotientCompletionEquivAux [ValuativeRel K]
    [IsValuativeTopology K] [(Valued.v : Valuation K Γ₀).Compatible]
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0) :
    (Valued.v : Valuation K Γ₀).valuationSubring ⧸ Ideal.span {ϖ} ≃+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring ⧸
        Ideal.span {valuationSubringToCompletion ϖ} :=
  let eK := (Valued.v : Valuation K Γ₀).valuationSubringEquivInteger
  let eKhat :=
    (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubringEquivInteger.symm
  let e1 := Ideal.quotientEquiv (Ideal.span {ϖ}) (Ideal.span {eK ϖ}) eK (by
    rw [Ideal.map_span, Set.image_singleton]; rfl)
  let e2 := UniformSpace.Completion.integerQuotientRingEquiv (Ideal.span {eK ϖ}) (by
    have h := Valued.integer.isOpen_ideal (K := K) (Γ₀ := Γ₀)
      (I := Ideal.span {(⟨(ϖ : K), (Valuation.mem_valuationSubring_iff _ _).mp ϖ.property⟩ :
        Valued.integer K)})
      (mt Ideal.span_singleton_eq_bot.mp fun h ↦ hϖ (congrArg Subtype.val h))
    have hI : (Valued.v : Valuation K Γ₀).integer = (ValuativeRel.valuation K).integer :=
      (Valued.v : Valuation K Γ₀).integer_eq_valuativeRel_integer
    rw [isOpen_induced_iff] at h ⊢
    obtain ⟨U, hU, hEq⟩ := h
    refine ⟨U, hU, Set.ext fun x ↦ ?_⟩
    have hmem := Set.ext_iff.mp hEq ⟨x.val, by simp [hI]⟩
    simpa [Ideal.mem_span_singleton, Subtype.ext_iff, dvd_iff_exists_eq_mul_right, eK, hI]
      using hmem)
  let e3 := Ideal.quotientEquiv
    ((Ideal.span {eK ϖ}).map
      (algebraMap (ValuativeRel.valuation K).integer
        (ValuativeRel.valuation (UniformSpace.Completion K)).integer))
    (Ideal.span {valuationSubringToCompletion ϖ}) eKhat (by
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
      exact congrArg (fun z ↦ Ideal.span {z})
        (valuationSubringEquivInteger_symm_algebraMap ϖ).symm)
  (e1.trans e2).trans e3

/-- Evaluation of `valuationSubringQuotientCompletionEquivAux` on quotient classes. -/
private theorem valuationSubringQuotientCompletionEquivAux_mk [ValuativeRel K]
    [IsValuativeTopology K] [(Valued.v : Valuation K Γ₀).Compatible]
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0)
    (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    valuationSubringQuotientCompletionEquivAux hϖ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (valuationSubringToCompletion x) := by
  dsimp only [valuationSubringQuotientCompletionEquivAux]
  rw [RingEquiv.trans_apply, RingEquiv.trans_apply, Ideal.quotientEquiv_mk,
    UniformSpace.Completion.integerQuotientRingEquiv_mk, Ideal.quotientEquiv_mk,
    valuationSubringEquivInteger_symm_algebraMap]

/-- Equip `K` with the `ValuativeRel` structure induced by `Valued.v` for a single definition or
proof, avoiding a polymorphic `local instance` diamond on `UniformSpace.Completion K`. -/
private noncomputable def withValuativeRel {α : Sort*}
    (f : [ValuativeRel K] → [IsValuativeTopology K] → [(Valued.v : Valuation K Γ₀).Compatible] →
      α) : α :=
  letI : ValuativeRel K := ValuativeRel.ofValuation (Valued.v : Valuation K Γ₀)
  haveI : (Valued.v : Valuation K Γ₀).Compatible := .ofValuation _
  haveI : IsValuativeTopology K :=
    IsValuativeTopology.of_mem_nhds_iff_vle (Valued.v : Valuation K Γ₀)
      (fun {_ _} ↦ Valued.mem_nhds)
  f

/-- Package `valuationSubringQuotientCompletionEquiv` together with its evaluation rule so the
`ValuativeRel` instances are constructed once. -/
private noncomputable def valuationSubringQuotientCompletionEquivPair
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0) :
    { e : (Valued.v : Valuation K Γ₀).valuationSubring ⧸ Ideal.span {ϖ} ≃+*
        (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring ⧸
          Ideal.span {valuationSubringToCompletion ϖ} //
      ∀ x, e (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (valuationSubringToCompletion x) } :=
  withValuativeRel (K := K) (Γ₀ := Γ₀)
    ⟨valuationSubringQuotientCompletionEquivAux hϖ,
      valuationSubringQuotientCompletionEquivAux_mk hϖ⟩

/-- **The valuation subring modulo a nonzero element is unchanged by completion**: for any valued
field `K` and nonzero `ϖ ∈ O_K`, the canonical map `O_K →+* O_{K̂}` induces a ring isomorphism
`O_K ⧸ (ϖ) ≃+* O_{K̂} ⧸ (ϖ)`. -/
noncomputable def valuationSubringQuotientCompletionEquiv
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0) :
    (Valued.v : Valuation K Γ₀).valuationSubring ⧸ Ideal.span {ϖ} ≃+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring ⧸
        Ideal.span {valuationSubringToCompletion ϖ} :=
  (valuationSubringQuotientCompletionEquivPair hϖ).val

/-- `valuationSubringQuotientCompletionEquiv` sends the class of `x` to the class of its image in
`O_{K̂}`. -/
@[simp]
theorem valuationSubringQuotientCompletionEquiv_mk
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0)
    (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    valuationSubringQuotientCompletionEquiv hϖ (Ideal.Quotient.mk _ x) =
      Ideal.Quotient.mk _ (valuationSubringToCompletion x) :=
  (valuationSubringQuotientCompletionEquivPair hϖ).property x

end Valued
