/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Defs
public import Mathlib.RingTheory.MvPowerSeries.Basic

import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Integral
import TauCeti.RingTheory.KrullDimension.PowerSeries
import TauCeti.RingTheory.MvPowerSeries.Evaluation.Basic
import TauCeti.RingTheory.MvPowerSeries.Ideal.LocalOrder
import TauCeti.RingTheory.MvPowerSeries.NonZeroDivisors

/-!
# Noether normalization of complete local rings

Let `R` be a complete Noetherian local ring and `s : Λ → R` a coefficient ring of `R`: a map from a
complete Noetherian local domain `Λ`, in practice a field or a complete discrete valuation ring,
which is surjective onto the residue field of `R`. If elements `x₁, …, xₙ` of `R` generate,
together with the maximal ideal of `Λ`, an ideal whose radical is the maximal ideal of `R`, and if
`dim Λ + n ≤ dim R`, then the map `Λ⟦X₁, …, Xₙ⟧ → R` sending `Xᵢ` to `xᵢ` is injective and finite.
This is the analogue for complete local rings of Noether normalization for algebras of finite type
over a field. It reduces finiteness questions about `R` to the regular ring `Λ⟦X₁, …, Xₙ⟧`.

## Main results

* `TauCeti.exists_injective_finite_mvPowerSeries`: Noether normalization of complete local rings.

## References

* [Stacks Project, Tag 032D](https://stacks.math.columbia.edu/tag/032D)
* H. Matsumura, *Commutative Ring Theory*, Cambridge University Press, 1986, Theorem 29.4.
-/

public section

open IsLocalRing Ideal MvPowerSeries

namespace TauCeti

variable {Λ R σ : Type*} [CommRing Λ] [IsLocalRing Λ] [IsAdicComplete (maximalIdeal Λ) Λ]
  [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [Finite σ]

/-- **Noether normalization of complete local rings.** Let `R` be a complete Noetherian local ring
and `s : Λ → R` a map from a complete Noetherian local domain which is surjective onto the residue
field of `R`. If the images of the maximal ideal of `Λ` and finitely many elements `x i` generate
an ideal whose radical is the maximal ideal of `R`, and there are at most `dim R - dim Λ` of the
`x i`, then the map `Λ⟦X i⟧ → R` extending `s` and sending `X i` to `x i` is injective and
finite. -/
theorem exists_injective_finite_mvPowerSeries [IsDomain Λ] [IsNoetherianRing Λ]
    [IsAdicComplete (maximalIdeal R) R] (s : Λ →+* R)
    (hs : Function.Surjective ((residue R).comp s)) (x : σ → R)
    (hrad : ((maximalIdeal Λ).map s ⊔ span (Set.range x)).radical = maximalIdeal R)
    (hdim : ringKrullDim Λ + Nat.card σ ≤ ringKrullDim R) :
    ∃ φ : MvPowerSeries σ Λ →+* R, φ.comp C = s ∧ (∀ i, φ (X i) = x i) ∧
      Function.Injective φ ∧ φ.Finite := by
  obtain ⟨φ, rfl, hφX⟩ := exists_ringHom_of_isAdicComplete (I := maximalIdeal R) s (x := x)
    fun i ↦ hrad ▸ le_radical (mem_sup_right (subset_span (Set.mem_range_self i)))
  let : Algebra (MvPowerSeries σ Λ) R := φ.toAlgebra
  have : Module.Finite (MvPowerSeries σ Λ) (ResidueField R) :=
    .of_surjective (Algebra.linearMap _ _) fun a ↦ (hs a).imp' C fun _ h ↦ h
  have hfin : φ.Finite := Module.Finite.of_radical_map_maximalIdeal_eq (MvPowerSeries σ Λ) R <| by
    rw [← hrad, maximalIdeal_eq_map_C_sup_span_range_X, Ideal.map_sup, Ideal.map_map,
      Ideal.map_span, ← Set.range_comp]
    exact congrArg (fun y ↦ (Ideal.map (φ.comp C) _ ⊔ span (Set.range y)).radical) (funext hφX)
  refine ⟨φ, rfl, hφX, ?_, hfin⟩
  -- The image of `φ` has the dimension of `R`, so `φ` cannot have a nonzero kernel.
  have : Module.Finite φ.range R :=
    RingHom.Finite.of_comp_finite (f := φ.rangeRestrict) (g := φ.range.subtype) hfin
  have hrange : Function.Injective φ.rangeRestrict :=
    (RingHom.injective_iff_ringKrullDim_le_of_surjective _ φ.rangeRestrict_surjective).mpr <| by
      rwa [MvPowerSeries.ringKrullDim_of_isNoetherianRing_of_finite,
        ← ringKrullDim_eq_of_isIntegral_of_faithfulSMul (R := φ.range) (S := R)]
  exact Subtype.val_injective.comp hrange

end TauCeti
