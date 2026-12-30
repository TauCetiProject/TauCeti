/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Valued.ValuedField

import TauCeti.Topology.Algebra.ValuativeRel.Completion
import TauCeti.Topology.Algebra.Valued.Integer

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

private theorem isOpen_span_integer {K : Type*} [Field K] [ValuativeRel K] [UniformSpace K]
    [IsUniformAddGroup K] [IsValuativeTopology K]
    {a : (ValuativeRel.valuation K).integer} (ha : (a : K) ≠ 0) :
    IsOpen ((Ideal.span {a} : Ideal (ValuativeRel.valuation K).integer) :
      Set (ValuativeRel.valuation K).integer) :=
  Valued.integer.isOpen_ideal
    (mt Ideal.span_singleton_eq_bot.mp fun h ↦ ha (congrArg Subtype.val h))

private theorem integer_completion_eq_valuationSubring {K Γ₀ : Type*} [Field K]
    [LinearOrderedCommGroupWithZero Γ₀] [Valued K Γ₀] [ValuativeRel K] [IsValuativeTopology K]
    [(Valued.v : Valuation K Γ₀).Compatible] :
    (ValuativeRel.valuation (UniformSpace.Completion K)).integer =
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring.toSubring := by
  ext z
  have hcl : IsClosed {z : UniformSpace.Completion K |
      z ∈ (ValuativeRel.valuation (UniformSpace.Completion K)).integer ↔
        z ∈ (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring} :=
    (Homeomorph.refl _).isClosed_setOfPred_iff
      (Valuation.isClopen_integer (v := ValuativeRel.valuation (UniformSpace.Completion K)))
      (Valued.isClopen_integer _)
  refine UniformSpace.Completion.induction_on z hcl fun a ↦ ?_
  rw [UniformSpace.Completion.coe_mem_integer_iff, ValuationSubring.mem_toSubring,
    Valuation.mem_valuationSubring_iff, Valued.valuedCompletion_apply, Valuation.mem_integer_iff]
  exact (ValuativeRel.isEquiv (ValuativeRel.valuation K)
    (Valued.v : Valuation K Γ₀)).le_one_iff_le_one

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

/-- Identification `O_K ≃+* 𝒪[K]` for a compatible `ValuativeRel` structure on a valued field. -/
private noncomputable def valuationSubringEquivInteger [ValuativeRel K]
    [(Valued.v : Valuation K Γ₀).Compatible] :
    (Valued.v : Valuation K Γ₀).valuationSubring ≃+* (ValuativeRel.valuation K).integer :=
  RingEquiv.subringCongr <| by
    ext x
    exact (ValuativeRel.isEquiv (Valued.v : Valuation K Γ₀)
      (ValuativeRel.valuation K)).le_one_iff_le_one

/-- Identification `𝒪[K̂] ≃+* O_{K̂}` for a compatible `ValuativeRel` structure on a valued
field. -/
private noncomputable def integerCompletionEquivValuationSubring [ValuativeRel K]
    [IsValuativeTopology K] [(Valued.v : Valuation K Γ₀).Compatible] :
    (ValuativeRel.valuation (UniformSpace.Completion K)).integer ≃+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring :=
  RingEquiv.subringCongr (integer_completion_eq_valuationSubring (K := K) (Γ₀ := Γ₀))

/-- Compatibility of the transported integer algebra map with `valuationSubringToCompletion`. -/
private theorem integerCompletionEquivValuationSubring_algebraMap [ValuativeRel K]
    [IsValuativeTopology K] [(Valued.v : Valuation K Γ₀).Compatible]
    (x : (Valued.v : Valuation K Γ₀).valuationSubring) :
    integerCompletionEquivValuationSubring
        (algebraMap (ValuativeRel.valuation K).integer
          (ValuativeRel.valuation (UniformSpace.Completion K)).integer
          (valuationSubringEquivInteger x)) =
      valuationSubringToCompletion x :=
  Subtype.ext <|
    (UniformSpace.Completion.coe_algebraMap_integer (K := K)
      (valuationSubringEquivInteger x)).trans (coe_valuationSubringToCompletion x).symm

/-- Construct `valuationSubringQuotientCompletionEquiv` given a compatible `ValuativeRel`
structure on `K`. -/
private noncomputable def valuationSubringQuotientCompletionEquivAux [ValuativeRel K]
    [IsValuativeTopology K] [(Valued.v : Valuation K Γ₀).Compatible]
    {ϖ : (Valued.v : Valuation K Γ₀).valuationSubring} (hϖ : (ϖ : K) ≠ 0) :
    (Valued.v : Valuation K Γ₀).valuationSubring ⧸ Ideal.span {ϖ} ≃+*
      (Valued.v : Valuation (UniformSpace.Completion K) Γ₀).valuationSubring ⧸
        Ideal.span {valuationSubringToCompletion ϖ} :=
  let eK := valuationSubringEquivInteger (K := K) (Γ₀ := Γ₀)
  let eKhat := integerCompletionEquivValuationSubring (K := K) (Γ₀ := Γ₀)
  let e1 := Ideal.quotientEquiv (Ideal.span {ϖ}) (Ideal.span {eK ϖ}) eK (by
    rw [Ideal.map_span, Set.image_singleton]; rfl)
  let e2 := UniformSpace.Completion.integerQuotientRingEquiv (Ideal.span {eK ϖ})
    (isOpen_span_integer (a := eK ϖ) hϖ)
  let e3 := Ideal.quotientEquiv
    ((Ideal.span {eK ϖ}).map
      (algebraMap (ValuativeRel.valuation K).integer
        (ValuativeRel.valuation (UniformSpace.Completion K)).integer))
    (Ideal.span {valuationSubringToCompletion ϖ}) eKhat (by
      rw [Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
      exact congrArg (fun z ↦ Ideal.span {z})
        (integerCompletionEquivValuationSubring_algebraMap ϖ))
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
    integerCompletionEquivValuationSubring_algebraMap]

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
