/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree

/-!
# Pro-`p` Iwahori double-coset operators for uniformizer coweights

Let `K` be a valued field with valuation subring `𝒪` and uniformizer `ϖ : Kˣ`
(`𝒪.valuation ϖ < 1` and `∀ x : K, 𝒪.valuation x < 1 → 𝒪.valuation x ≤ 𝒪.valuation ϖ`). For any
downward-closed predicate `P : m → Prop` on a finite linear order `m`, the double-coset operator
`[I₁ t I₁]` for `t i = if P i then ϖ else 1` acts on `I₁`-invariants of a smooth representation as
`q ^ (card {i // P i} * card {i // ¬P i}) • U_t`, where `q = Nat.card (IsLocalRing.ResidueField 𝒪)`.
Specializing `P` to `(· = ⊥)` gives `[I₁ diag(ϖ, 1, …, 1) I₁] v = q ^ (card m - 1) • U_t v`.

## References

* N. Iwahori and H. Matsumoto, *On some Bruhat decomposition and the structure of the Hecke rings
  of p-adic Chevalley groups*, Publ. Math. IHÉS **25** (1965), §2.
* Adapted from `src/Lib/LocalGL/Iwahori/HeckeDegrees.lean` in grh-lean
  (https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC):
  `New.heckeCoset_mulSingle_zero_eq`, generalized to any valuation subring admitting a uniformizer,
  any finite linear order `m`, any commutative ring `R`, and arbitrary downward-closed predicates.
-/

public section

open Matrix
open scoped Pointwise

namespace Representation

variable {R K Γ₀ V : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] {m : Type*} [Fintype m] [LinearOrder m]
  (ρ : Representation R (GL m K) V) [IsSmooth ρ]
  [CompactSpace ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
    (GeneralLinearGroup.map (algebraMap _ K)))]
  (hI : TauCeti.HasUnitProOrder R
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))))
  {ϖ : Kˣ} (hϖ_lt : (Valued.v (R := K)).valuationSubring.valuation (ϖ : K) < 1)
  (hϖ_max : ∀ x : K, (Valued.v (R := K)).valuationSubring.valuation x < 1 →
    (Valued.v (R := K)).valuationSubring.valuation x ≤
      (Valued.v (R := K)).valuationSubring.valuation (ϖ : K))
  {v : V} (hv : v ∈ invariants (ρ.comp
    ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
      (GeneralLinearGroup.map (algebraMap _ K))).subtype))
include hϖ_lt hϖ_max hv

/-- On `I₁`-invariants, the double-coset operator of `t i = if P i then ϖ else 1` (`P`
downward-closed, `ϖ` a uniformizer of `𝒪`) equals `q ^ (card {i // P i} * card {i // ¬P i}) • U_t`.
-/
theorem doubleCosetOperator_diagGL_ite_apply (P : m → Prop) [DecidablePred P]
    (hP : ∀ ⦃a b : m⦄, a ≤ b → P b → P a) :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (TauCeti.diagGL fun i : m ↦ if P i then ϖ else 1) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card {i : m // P i} * Fintype.card {i : m // ¬P i})) •
        ρ.uOperator _ hI (TauCeti.diagGL fun i : m ↦ if P i then ϖ else 1) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    ValuationSubring.relIndex_toConjAct_diagGL_ite_smul_map_iwahoriOne _ hϖ_lt hϖ_max P hP]

/-- On `I₁`-invariants (`[OrderBot m]`), the double-coset operator of `diagGL (Pi.mulSingle ⊥ ϖ)`
(`ϖ` a uniformizer of `𝒪`) equals `q ^ (Fintype.card m - 1) • U_{diagGL (Pi.mulSingle ⊥ ϖ)}`. -/
theorem doubleCosetOperator_diagGL_mulSingle_bot_apply [OrderBot m] :
    ρ.doubleCosetOperator ((TauCeti.iwahoriOne m (Valued.v (R := K)).valuationSubring).map
        (GeneralLinearGroup.map (algebraMap _ K)))
        (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) v =
      (Nat.card (IsLocalRing.ResidueField (Valued.v (R := K)).valuationSubring) ^
        (Fintype.card m - 1)) •
        ρ.uOperator _ hI (TauCeti.diagGL (Pi.mulSingle (⊥ : m) ϖ)) v := by
  rw [ρ.doubleCosetOperator_apply_eq_relIndex_smul_uOperator _ hI
      (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv,
    ValuationSubring.relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne _ hϖ_lt hϖ_max]

end Representation
