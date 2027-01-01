/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.NumberTheory.LocalField.Basic
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Dual
public import TauCeti.RepresentationTheory.Langlands.SatakeParameter.FiniteAdeleRing
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.GroupTheory.DoubleCoset.Inv
import TauCeti.LinearAlgebra.Matrix.Charpoly.Roots
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Semisimple
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.DualRoots
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.HeckeRing.GLn.Topology
import TauCeti.NumberTheory.HeckeRing.GLn.ValuationSubring
import TauCeti.RepresentationTheory.HeckeAlgebra.HeckeRing
import TauCeti.RingTheory.DedekindDomain.AdicValuation.ValuativeRel
import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.IntegralGL

/-!
# Satake parameters of the contragredient

Let `R` be a discrete valuation ring with finite residue field and fraction field `K`, and let `ρ`
be a complex representation of `GL_n(K)`. Two representations deserve the name of a contragredient
of `ρ`:

* the twist `g ↦ ρ(ᵗg⁻¹)` by the inverse transpose, on the same space;
* the smooth dual of `ρ`, if `ρ` is smooth and `K` is a nonarchimedean local field.

For irreducible smooth `ρ` over a nonarchimedean local field they are isomorphic, by a theorem of
Gelfand and Kazhdan. That theorem is not used here, and `ρ` is not assumed to be irreducible. This
file proves that each of the two has the Satake parameter `ᵗt⁻¹` exactly if `ρ` has the Satake
parameter `t`. The proof is the same for both: since `ᵗg` lies in `GL_n(R) g GL_n(R)`, the
spherical Hecke algebra acts through the dual `θ^∨(f) = θ(x ↦ f(x⁻¹))` of the character `θ` through
which it acts on `ρ`. The roots `λ` of the Hecke polynomial of `θ` become the roots `q^(n-1) λ⁻¹` of
the Hecke polynomial of `θ^∨`
(`HeckeRing.GLn.roots_map_comp_heckeRingEquivOfMulComm_glnHeckePolynomial`).

The same holds for a representation `π` of `GL_n(𝔸ᶠ)`, over the finite adeles of the fraction field
of a Dedekind domain, at every place `v`. Here the smooth dual is formed for the action of
`GL_n(𝔸ᶠ)`, so it is not the smooth dual of the restriction of `π` to `GL_n(F_v)`.

## Main results

* `Representation.hasSatakeParameter_comp_inverseTranspose_iff`,
  `Representation.hasSatakeParameter_smoothDual_iff`: the parameter of the contragredient.
* `Representation.hasSatakeParameterAt_comp_inverseTranspose_iff`,
  `Representation.hasSatakeParameterAt_smoothDual_iff`: the parameter of the contragredient at a
  place.

## References

* A. Borel, *Automorphic L-functions*, §7.
* I. M. Gelfand and D. A. Kazhdan, *Representations of the group GL(n, K) where K is a local field*.
* D. Bump, *Automorphic Forms and Representations*, §§4.2 and 4.6.
-/

public section

open HeckeRing.GLn IsDedekindDomain IsLocalRing Matrix Polynomial TauCeti
  Subgroup.HeckeFunctionAlgebra

section Local

variable {R K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}

namespace Representation

variable {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  {ρ : Representation ℂ (GL (Fin n) K) V} {σ : Representation ℂ (GL (Fin n) K) W}
  {t : GL (Fin n) ℂ}

/-- If the spherical Hecke algebra acts on `σ` through the dual of the character through which it
acts on `ρ`, then `ᵗt⁻¹` is a Satake parameter of `σ` for every Satake parameter `t` of `ρ`. -/
private theorem HasSatakeParameter.inverseTranspose_of_dualCharacter (h : ρ.HasSatakeParameter R t)
    (hσ : ∀ θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ,
      ρ.HasSphericalCharacter _ θ → σ.HasSphericalCharacter _ (dualCharacter θ)) :
    σ.HasSatakeParameter R (GeneralLinearGroup.inverseTranspose t) := by
  obtain ⟨hs, θ, hθ, hP⟩ := h
  refine ⟨GeneralLinearGroup.isSemisimple_inverseTranspose hs, dualCharacter θ, hσ θ hθ,
    fun ϖ π hϖ hπ ↦ ?_⟩
  set c : ℂ := (√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) with hc
  have hc0 : c ≠ 0 := pow_ne_zero _ (Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos))
  have hc2 : (Nat.card (ResidueField R) : ℂ) ^ (n - 1) = c * c := by
    rw [hc, ← mul_pow, ← sq, Complex.sq_ofReal_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
  have hone (θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) :
      θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n (0 : Fin (n + 1)))) = 1 := by simp
  -- The roots of the Hecke polynomial of the dual character are the `c² λ⁻¹`,
  have hroots : (glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ) fun j ↦
      dualCharacter θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))).roots =
        (glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ) fun j ↦
          θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))).roots.map
            fun x ↦ (Nat.card (ResidueField R) : ℂ) ^ (n - 1) * x⁻¹ := by
    simpa [map_glnHeckePolynomial, minusculeCoset_def, HeckeAntiInvolution.onHeckeCoset_mk] using
      roots_map_comp_heckeRingEquivOfMulComm_glnHeckePolynomial π (Nat.card (ResidueField R))
        (θ.comp (toHeckeRingAlgEquiv _ ℂ).symm.toAlgHom).toRingHom (hc2 ▸ mul_ne_zero hc0 hc0)
  -- and those of the characteristic polynomial of `t⁻¹` are the inverses of those of `t`.
  have hinv : (t⁻¹).val.charpoly.roots = t.val.charpoly.roots.map (·⁻¹) := by
    simpa [aroots_def] using GeneralLinearGroup.aroots_charpoly_inv (Ω := ℂ) t
  have hmonic := monic_glnHeckePolynomial (q := (Nat.card (ResidueField R) : ℂ))
    (T := fun j ↦ dualCharacter θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j)))
    (hone (dualCharacter θ))
  refine eq_of_monic_of_associated hmonic (charpoly_monic _) <|
    (IsAlgClosed.associated_iff_roots_eq_roots hmonic.ne_zero (charpoly_monic _).ne_zero).2 ?_
  rw [hroots, hP ϖ π hϖ hπ, charpoly_smul_eq_scaleRoots, charpoly_smul_eq_scaleRoots,
    roots_scaleRoots _ hc0.isUnit, roots_scaleRoots _ hc0.isUnit,
    GeneralLinearGroup.coe_inverseTranspose, charpoly_transpose, hinv, Multiset.map_map,
    Multiset.map_map, hc2]
  refine Multiset.map_congr rfl fun x _ ↦ ?_
  simp only [Function.comp_apply]
  field_simp

/-- If the spherical Hecke algebra acts on `σ` through the dual of the character through which it
acts on `ρ`, then the Satake parameters of `σ` are the inverse transposes of those of `ρ`. -/
theorem hasSatakeParameter_iff_inverseTranspose_of_dualCharacter
    (h : ∀ θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ,
      σ.HasSphericalCharacter _ (dualCharacter θ) ↔ ρ.HasSphericalCharacter _ θ) :
    σ.HasSatakeParameter R t ↔ ρ.HasSatakeParameter R (GeneralLinearGroup.inverseTranspose t) := by
  refine ⟨fun hσ ↦ hσ.inverseTranspose_of_dualCharacter fun θ hθ ↦
    (h _).1 (by rwa [dualCharacter_dualCharacter]), fun hρ ↦ ?_⟩
  simpa using hρ.inverseTranspose_of_dualCharacter fun θ ↦ (h θ).2

/-- **The Satake parameter of the twist by the inverse transpose**: `g ↦ ρ(ᵗg⁻¹)` has the Satake
parameter `t` exactly if `ρ` has the Satake parameter `ᵗt⁻¹`. -/
@[simp]
theorem hasSatakeParameter_comp_inverseTranspose_iff :
    HasSatakeParameter (K := K) R
      (ρ.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := K))) t ↔
        ρ.HasSatakeParameter R (GeneralLinearGroup.inverseTranspose t) :=
  hasSatakeParameter_iff_inverseTranspose_of_dualCharacter fun _ ↦
    hasSphericalCharacter_comp_mulEquiv_dualCharacter_iff _
      (ValuationRing.exists_inverseTranspose_inv_mem_doubleCoset R)

/-- **The Satake parameter of a restriction of the smooth dual.** Let `ρ` be a smooth representation
of a group `G` with a compact open subgroup, and let `ι : GL_n(K) → G` be a homomorphism for which
`ι(GL_n(R))` is compact. Then the restriction along `ι` of the smooth dual of `ρ` has the Satake
parameter `t` exactly if the restriction of `ρ` has the Satake parameter `ᵗt⁻¹`. -/
theorem hasSatakeParameter_smoothDual_comp_iff {G : Type*} [Group G] [TopologicalSpace G]
    [SeparatelyContinuousMul G] {ρ : Representation ℂ G V} [ρ.IsSmooth] {ι : GL (Fin n) K →* G}
    (hι : IsCompact ((integralGL R K (Fin n)).map ι : Set G)) {U : OpenSubgroup G}
    (hU : IsCompact (U : Set G)) :
    HasSatakeParameter (V := ρ.dual.smoothVectors.toSubmodule) R (ρ.smoothDual.comp ι) t ↔
      HasSatakeParameter R (ρ.comp ι) (GeneralLinearGroup.inverseTranspose t) :=
  have : CompactSpace ((integralGL R K (Fin n)).map ι) := isCompact_iff_compactSpace.1 hι
  have : CompactSpace U := isCompact_iff_compactSpace.1 hU
  hasSatakeParameter_iff_inverseTranspose_of_dualCharacter
    (W := ρ.dual.smoothVectors.toSubmodule) fun _ ↦
      hasSphericalCharacter_smoothDual_comp_dualCharacter_iff hι (hasUnitProOrder_of_algebra ℚ) hU
        (hasUnitProOrder_of_algebra ℚ) <|
          Subgroup.relIndex_conjAct_inv_eq_of_inv_mem_doubleCoset GeneralLinearGroup.inverseTranspose
            (ValuationRing.exists_inverseTranspose_inv_mem_doubleCoset R)

end Representation

end Local

namespace Representation

open ValuativeRel in
/-- **The Satake parameter of the smooth dual**: over a nonarchimedean local field `K` with ring of
integers `𝒪[K]`, the smooth dual of a smooth representation `ρ` of `GL_n(K)` has the Satake
parameter `t` exactly if `ρ` has the Satake parameter `ᵗt⁻¹`. -/
@[simp]
theorem hasSatakeParameter_smoothDual_iff {K : Type*} [Field K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {V : Type*} [AddCommGroup V] [Module ℂ V]
    {n : ℕ} {ρ : Representation ℂ (GL (Fin n) K) V} [ρ.IsSmooth] {t : GL (Fin n) ℂ} :
    HasSatakeParameter (V := ρ.dual.smoothVectors.toSubmodule) 𝒪[K] ρ.smoothDual t ↔
      ρ.HasSatakeParameter 𝒪[K] (GeneralLinearGroup.inverseTranspose t) := by
  simpa only [MonoidHom.comp_id] using
    hasSatakeParameter_smoothDual_comp_iff (R := 𝒪[K]) (ρ := ρ) (t := t) (ι := .id _)
      (by simpa using isCompact_integralGL_integer K (Fin n))
      (U := ⟨_, isOpen_integralGL_integer K (Fin n)⟩) (isCompact_integralGL_integer K (Fin n))

variable {O F : Type*} [CommRing O] [IsDedekindDomain O] [Ring.HasFiniteQuotients O] [Field F]
  [Algebra O F] [IsFractionRing O F] {V : Type*} [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {π : Representation ℂ (GL (Fin n) (FiniteAdeleRing O F)) V} {v : HeightOneSpectrum O}
  {t : GL (Fin n) ℂ}

/-- **The Satake parameter of the twist by the inverse transpose at a place**: `g ↦ π(ᵗg⁻¹)` has the
Satake parameter `t` at `v` exactly if `π` has the Satake parameter `ᵗt⁻¹` at `v`. -/
@[simp]
theorem hasSatakeParameterAt_comp_inverseTranspose_iff :
    HasSatakeParameterAt (F := F)
      (π.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := FiniteAdeleRing O F))) v t ↔
        π.HasSatakeParameterAt v (GeneralLinearGroup.inverseTranspose t) := by
  have h :
      MonoidHom.comp ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := FiniteAdeleRing O F))
          (FiniteAdeleRing.ofAdicCompletionGL (ι := Fin n) F v) =
        (FiniteAdeleRing.ofAdicCompletionGL (ι := Fin n) F v).comp
          ↑(GeneralLinearGroup.inverseTranspose (n := Fin n) (A := v.adicCompletion F)) := by
    ext1 g
    exact FiniteAdeleRing.inverseTranspose_ofAdicCompletionGL v g
  rw [hasSatakeParameterAt_iff, hasSatakeParameterAt_iff, MonoidHom.comp_assoc, h,
    ← MonoidHom.comp_assoc]
  exact hasSatakeParameter_comp_inverseTranspose_iff

/-- **The Satake parameter of the smooth dual at a place**: the smooth dual of a smooth
representation `π` of `GL_n(𝔸ᶠ)` has the Satake parameter `t` at `v` exactly if `π` has the
Satake parameter `ᵗt⁻¹` at `v`. -/
@[simp]
theorem hasSatakeParameterAt_smoothDual_iff [π.IsSmooth] :
    HasSatakeParameterAt (V := π.dual.smoothVectors.toSubmodule) π.smoothDual v t ↔
      π.HasSatakeParameterAt v (GeneralLinearGroup.inverseTranspose t) := by
  rw [hasSatakeParameterAt_iff, hasSatakeParameterAt_iff]
  have : CompactSpace (integralGL (v.adicCompletionIntegers F) (v.adicCompletion F) (Fin n)) :=
    compactSpace_integralGL _ continuous_subtypeVal
  exact hasSatakeParameter_smoothDual_comp_iff (by
      rw [Subgroup.coe_map]
      exact (isCompact_iff_compactSpace.2 this).image
        (FiniteAdeleRing.continuous_ofAdicCompletionGL v))
    (U := ⟨_, FiniteAdeleRing.isOpen_range_integralGL F (Fin n)⟩)
    (FiniteAdeleRing.isCompact_range_integralGL F (Fin n))

end Representation
