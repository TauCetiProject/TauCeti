/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.RepresentationTheory.HeckeAlgebra.CharTwist
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# Satake parameters of twists

Let `K` be a nonarchimedean local field with ring of integers `R`, and let `χ` be a character of
`Kˣ` that is trivial on `Rˣ`. If a representation `ρ` of `GL_n(K)` has the Satake parameter `t`,
then its twist `ρ ⊗ (χ ∘ det)` has the Satake parameter `χ(ϖ) t`, for a uniformizer `ϖ`. The number
`χ(ϖ)` is the Satake parameter of `χ` as a representation of `GL₁(K)`, and the statements here are
in terms of this parameter, so that they do not mention `ϖ`.

The proof compares Hecke polynomials: the double coset of `diag(ϖ, …, ϖ, 1, …, 1)`, with `j` entries
`ϖ`, acts on the twist by `χ(ϖ) ^ j` times its action on `ρ`.

## Main results

* `Representation.HasSatakeParameter.charTwist`, `Representation.hasSatakeParameter_charTwist_iff`:
  Satake parameters of twists over a local field.
* `Representation.HasSatakeParameterAt.charTwist`,
  `Representation.hasSatakeParameterAt_charTwist_iff`: Satake parameters at a place of the twists of
  a representation of `GL_n(𝔸ᶠ)` by a character of the finite ideles.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§7 and 8.5.
-/

public section

open HeckeRing.GLn IsDedekindDomain IsLocalRing Matrix Polynomial TauCeti
  Subgroup.HeckeFunctionAlgebra

namespace Representation

/-! ### Twists over a local field -/

section Local

variable {R K V : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module ℂ V] {n : ℕ} {ρ : Representation ℂ (GL (Fin n) K) V}
  {t : GL (Fin n) ℂ} {s : GL (Fin 1) ℂ} {χ : Kˣ →* ℂˣ}

/-- **The Satake parameter of a twist.** If `ρ` has the Satake parameter `t` and `χ` has the Satake
parameter `s` as a representation of `GL₁(K)`, then `ρ ⊗ (χ ∘ det)` has the Satake parameter `s t`,
where `s` stands for the scalar matrix with its entry. -/
theorem HasSatakeParameter.charTwist (h : ρ.HasSatakeParameter R t)
    (hχ : (ofLinearCharacter
      (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter R s) :
    (Representation.charTwist (χ.comp GeneralLinearGroup.det) ρ).HasSatakeParameter R
      (GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det s) * t) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  obtain ⟨hχ, hχπ⟩ := (hasSatakeParameter_ofLinearCharacter_det_iff hϖ hπ).1 hχ
  rw [hχπ]
  obtain ⟨hs, θ, hθ, hP⟩ := (hasSatakeParameter_iff hϖ hπ).1 h
  have hK : integralGL R K (Fin n) ≤ (χ.comp GeneralLinearGroup.det).ker := by
    rintro _ ⟨g, rfl⟩
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, GeneralLinearGroup.map_det]
    exact hχ _
  have ht : (GeneralLinearGroup.scalar (Fin n) (χ π) * t).val = (χ π : ℂ) • t.val := by
    rw [Units.val_mul, GeneralLinearGroup.coe_scalar, scalar_apply, smul_eq_diagonal_mul]
  have hdet (j : Fin (n + 1)) : GeneralLinearGroup.det (minusculeDiag π n j) = π ^ (j : ℕ) :=
    Units.ext (by simp [j.is_le])
  refine (hasSatakeParameter_iff hϖ hπ).2 ⟨?_,
    θ.comp (Subgroup.HeckeFunctionAlgebra.charTwist _ hK), ?_, ?_⟩
  · rw [ht, ← toLin'_apply', map_smul, toLin'_apply']
    exact Module.End.IsSemisimple_smul _ hs
  · rw [hasSphericalCharacter_charTwist_iff hK]
    convert hθ
    ext f
    simp
  · have h0 : θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n (0 : Fin (n + 1)))) ≠ 0 := by simp
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, charTwist_indicatorDoubleCoset, map_smul,
      smul_eq_mul, MonoidHom.comp_apply, hdet, map_pow, Units.val_pow_eq_pow_val]
    rw [glnHeckePolynomial_pow_mul_eq_scaleRoots h0, hP, ← charpoly_smul_eq_scaleRoots, ht,
      smul_comm]

/-- **Satake parameters of a twist.** For a character `χ` with the Satake parameter `s`, the twist
`ρ ⊗ (χ ∘ det)` has the Satake parameter `s t` exactly if `ρ` has the Satake parameter `t`. -/
theorem hasSatakeParameter_charTwist_iff
    (hχ : (ofLinearCharacter
      (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter R s) :
    (charTwist (χ.comp GeneralLinearGroup.det) ρ).HasSatakeParameter R
        (GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det s) * t) ↔
      ρ.HasSatakeParameter R t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.charTwist hχ⟩
  have hχ' : χ ^ (-1 : ℤ) = χ⁻¹ := by ext; simp
  have h' := h.charTwist (hχ.ofLinearCharacter_zpow (-1))
  rwa [hχ', _root_.zpow_neg_one, MonoidHom.inv_comp, charTwist_inv_charTwist, map_inv, map_inv,
    inv_mul_cancel_left] at h'

end Local

/-! ### Twists at a place -/

section Global

variable {O F V : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V} {v : HeightOneSpectrum O}
  {t : GL (Fin n) ℂ} {s : GL (Fin 1) ℂ} {μ : (FiniteAdeleRing O F)ˣ →* ℂˣ}

/-- **Satake parameters of a twist at a place.** For a character `μ` of the finite ideles with the
Satake parameter `s` at `v`, the twist `π ⊗ (μ ∘ det)` has the Satake parameter `s t` at `v` exactly
if `π` has the Satake parameter `t` at `v`. -/
theorem hasSatakeParameterAt_charTwist_iff
    (hμ : (ofLinearCharacter
      (μ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v s) :
    (charTwist (μ.comp GeneralLinearGroup.det) π).HasSatakeParameterAt v
        (GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det s) * t) ↔
      π.HasSatakeParameterAt v t := by
  have h : (μ.comp GeneralLinearGroup.det).comp (FiniteAdeleRing.ofAdicCompletionGL F v) =
      (μ.comp (FiniteAdeleRing.unitsOfAdicCompletion F v)).comp
        (GeneralLinearGroup.det (n := Fin n)) := by
    ext; simp
  rw [hasSatakeParameterAt_iff, charTwist_comp, h, hasSatakeParameter_charTwist_iff
    (hasSatakeParameterAt_ofLinearCharacter_comp_det_iff.1 hμ), hasSatakeParameterAt_iff]

/-- **The Satake parameter of a twist at a place**: if `π` has the Satake parameter `t` at `v` and
the character `μ` of the finite ideles has the Satake parameter `s` at `v`, then `π ⊗ (μ ∘ det)` has
the Satake parameter `s t` at `v`. -/
theorem HasSatakeParameterAt.charTwist (h : π.HasSatakeParameterAt v t)
    (hμ : (ofLinearCharacter
      (μ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameterAt v s) :
    (Representation.charTwist (μ.comp GeneralLinearGroup.det) π).HasSatakeParameterAt v
      (GeneralLinearGroup.scalar (Fin n) (GeneralLinearGroup.det s) * t) :=
  (hasSatakeParameterAt_charTwist_iff hμ).2 h

end Global

end Representation
