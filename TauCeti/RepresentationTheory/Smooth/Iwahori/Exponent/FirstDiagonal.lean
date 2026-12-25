/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Exponent.UOperator
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperTriangular.TorusCharacter
public import TauCeti.RepresentationTheory.Smooth.UOperator.Iwahori

/-!
# Evaluating the first diagonal Hecke operator through an exponent

Let `K` be a valued field with valuation subring `O`, and `I ⊆ GL_m(K)` the pro-`p` Iwahori
subgroup. On `I`-fixed vectors of a smooth representation, a normalized exponent `ℓ` for the
dominant diagonal submonoid sends the double coset operator of `diag(ϖ, 1, …, 1)` to the scalar
`θ ⊥ ϖ` times `ℓ`, for `ϖ` a uniformizer. With `q` the residue cardinality, the degree
`q ^ (card m - 1)` of the double coset cancels against the factor `(δ ϖ) ^ (card m - 1)` of the
normalized torus character, where `δ ϖ = q⁻¹`. This is the degree-one step in comparing Iwahori
Hecke eigenvalues with the characters of the torus.

## Main results

* `Representation.IsExponent.map_doubleCosetOperator_diagGL_mulSingle_bot_apply`

Adapted from the degree-one comparison in
`src/Lib/GaloisRep/LocalGlobal/IwahoriCompatibility.lean` of the community Riemann Hypothesis
repository (https://github.com/leanprover-community/riemann-hypothesis at `bc0e48a9c6`, Apache 2.0,
descended from https://github.com/lsernau/grh-lean, Copyright 2026 Anthropic, PBC).
-/

public section

open IsLocalRing Matrix
open scoped WithZero Finset

namespace Representation

variable {R K Γ₀ V W m : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [Valued K Γ₀] [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
  [Fintype m] [LinearOrder m] [OrderBot m]

local notation "O" => Valuation.valuationSubring (Valued.v (R := K))
local notation "I" => Subgroup.map (GeneralLinearGroup.map (algebraMap O K))
  (TauCeti.iwahoriOne m O)
local notation "D" => Valuation.dominantDiagSubmonoid (ValuationSubring.valuation O) m

/-- On vectors fixed by the pro-`p` Iwahori subgroup `I`, a normalized exponent evaluates the
double coset operator of `diag(ϖ, 1, …, 1)` (with `ϖ` in the least position `⊥`) as the
scalar `θ ⊥ ϖ`, for `ϖ` a uniformizer and `δ ϖ` inverse to the residue cardinality. -/
theorem IsExponent.map_doubleCosetOperator_diagGL_mulSingle_bot_apply
    {ρ : Representation R (GL m K) V} [IsSmooth ρ] [CompactSpace I]
    {hI : TauCeti.HasUnitProOrder R I}
    {δ : Kˣ →* Rˣ} {θ : m → Kˣ →* Rˣ} {ϖ : Kˣ}
    {ξ : D →* R} {ℓ : V →ₗ[R] W} (hℓ : ρ.IsExponent I hI D ξ ℓ)
    (hϖ : ValuationSubring.valuation O (ϖ : K) < 1)
    (hmax : ∀ x : K, ValuationSubring.valuation O x < 1 →
      ValuationSubring.valuation O x ≤ ValuationSubring.valuation O (ϖ : K))
    (hδ : (Nat.card (ResidueField O) : R) * (δ ϖ : R) = 1)
    (hξ : ∀ t : m → Kˣ,
      ∀ ht : Monotone fun i ↦ ValuationSubring.valuation O (t i : K),
        ξ ⟨GeneralLinearGroup.diagonal t, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ht⟩ =
          (TauCeti.normalizedTorusChar δ θ t : R))
    {v : V} (hv : v ∈ invariants (ρ.comp (Subgroup.subtype I))) :
    ℓ (ρ.doubleCosetOperator I (GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ)) v) =
      (θ ⊥ ϖ : R) • ℓ v := by
  have ht : Monotone fun i ↦ ValuationSubring.valuation O
      ((Pi.mulSingle (⊥ : m) ϖ : m → Kˣ) i : K) := by
    intro i j hij
    by_cases hj : j = ⊥
    · have hi : i = ⊥ := le_bot_iff.mp (hj ▸ hij)
      simp [hi, hj]
    · by_cases hi : i = ⊥
      · simpa [hi, hj] using hϖ.le
      · simp [hi, hj]
  have hcard : #(Finset.univ.filter ((⊥ : m) < ·)) = Fintype.card m - 1 := by
    rw [show Finset.univ.filter ((⊥ : m) < ·) = Finset.univ.erase ⊥ by
        ext; simp [bot_lt_iff_ne_bot],
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  have hξd : ξ ⟨GeneralLinearGroup.diagonal (Pi.mulSingle ⊥ ϖ),
      (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ht⟩ =
      (θ ⊥ ϖ : R) * (δ ϖ : R) ^ (Fintype.card m - 1) := by
    rw [hξ _ ht, TauCeti.normalizedTorusChar_mulSingle, hcard, Units.val_mul,
      Units.val_pow_eq_pow_val]
  rw [ρ.doubleCosetOperator_diagGL_mulSingle_bot_apply hI hϖ hmax hv, map_nsmul,
    hℓ.map_uOperator_apply ⟨_, (Valuation.diagGL_mem_dominantDiagSubmonoid_iff _).2 ht⟩ hv, hξd,
    ← Nat.cast_smul_eq_nsmul R, smul_smul, Nat.cast_pow, mul_left_comm, ← mul_pow, hδ, one_pow,
    mul_one]

end Representation
