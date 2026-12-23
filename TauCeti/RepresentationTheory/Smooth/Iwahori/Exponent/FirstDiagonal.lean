/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.DoubleCoset
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.Iwahori.Degree

/-!
# Evaluating the first diagonal Hecke operator through an exponent

Adapted from the degree-one comparison in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsLocalRing Matrix
open scoped Pointwise WithZero

namespace Representation

variable {R K V W : Type*} [CommRing R] [Field K] [Valued K ℤᵐ⁰]
  [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W] {n : ℕ}

local notation "O" => Valuation.valuationSubring (Valued.v (R := K))
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O K))
  (TauCeti.iwahoriOne (Fin (n + 1)) O)
local notation "D" => Valuation.dominantDiagSubmonoid (ValuationSubring.valuation O) (Fin (n + 1))

/-- On fixed vectors, applying a normalized exponent to the first diagonal double-coset
operator gives the first torus character at the uniformizer. -/
theorem IsExponent.apply_doubleCosetOperator_diagGL_zero
    {ρ : Representation R (GL (Fin (n + 1)) K) V} [IsSmooth ρ] [CompactSpace I]
    {hI : TauCeti.HasUnitProOrder R I}
    {δ : Kˣ →* Rˣ} {θ : Fin (n + 1) → Kˣ →* Rˣ} {ϖ : Kˣ}
    {ξ : D →* R} {ℓ : V →ₗ[R] W} (hℓ : ρ.IsExponent I hI D ξ ℓ)
    (hϖ : ValuationSubring.valuation O (ϖ : K) < 1)
    (hmax : ∀ x : K, ValuationSubring.valuation O x < 1 →
      ValuationSubring.valuation O x ≤ ValuationSubring.valuation O (ϖ : K))
    (hδ : (Nat.card (ResidueField O) : R) * (δ ϖ : R) = 1)
    (hξ : ∀ t : Fin (n + 1) → Kˣ,
      ∀ ht : Monotone fun i ↦ ValuationSubring.valuation O (t i : K),
        ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ht⟩ =
          (TauCeti.normalizedTorusChar δ θ t : R))
    {v : V} (hv : v ∈ invariants (ρ.comp (Subgroup.subtype I))) :
    ℓ (ρ.doubleCosetOperator I (GeneralLinearGroup.diagonal (Pi.mulSingle 0 ϖ)) v) =
      (θ 0 ϖ : R) • ℓ v := by
  let t : Fin (n + 1) → Kˣ := Pi.mulSingle 0 ϖ
  have ht : Monotone fun i ↦ ValuationSubring.valuation O (t i : K) := by
    intro i j hij
    by_cases hj : j = 0
    · have hi : i = 0 := le_antisymm (hj ▸ hij) (Fin.zero_le i)
      simp [hi, hj]
    · by_cases hi : i = 0
      · simpa [t, hi, hj] using hϖ.le
      · simp [t, hi, hj]
  let d : D :=
    ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ht⟩
  have hξd : ξ d = (θ 0 ϖ : R) * (δ ϖ : R) ^ n := by
    change ξ ⟨GeneralLinearGroup.diagonal t,
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ht⟩ = _
    rw [hξ t ht]
    change ((TauCeti.normalizedTorusChar δ θ (Pi.mulSingle 0 ϖ) : Rˣ) : R) = _
    rw [TauCeti.normalizedTorusChar_mulSingle_fin, Units.val_mul, Units.val_pow_eq_pow_val]
    congr 1
  have hindex : (ConjAct.toConjAct (d : GL (Fin (n + 1)) K) • I).relIndex I =
    Nat.card (ResidueField O) ^ n := by
    have hbot : (⊥ : Fin (n + 1)) = 0 := rfl
    simpa [d, t, hbot] using
      (ValuationSubring.relIndex_toConjAct_diagGL_mulSingle_bot_smul_map_iwahoriOne
        (m := Fin (n + 1)) O hϖ hmax)
  exact hℓ.apply_doubleCosetOperator_eq_smul_of_relIndex d
    (Subgroup.isOpen_conjAct_smul_subgroupOf _ TauCeti.isOpen_map_iwahoriOne _) hv hindex hξd hδ

end Representation
