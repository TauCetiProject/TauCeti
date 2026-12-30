/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Semisimple
public import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Minuscule
public import TauCeti.NumberTheory.HeckeRing.GLn.HeckePolynomial.Satake.Parameters
public import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.Character
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RingTheory.DiscreteValuationRing.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.LinearCharacter
import TauCeti.RingTheory.DiscreteValuationRing.FractionRing

/-!
# The Satake parameter of a representation of `GL_n(K)`

Let `R` be a discrete valuation ring with finite residue field of cardinality `q` and with fraction
field `K`, for example the ring of integers of a nonarchimedean local field. Let `ρ` be a complex
representation of `GL_n(K)` on which the spherical Hecke algebra at `GL_n(R)` acts through a
character `θ`, in the sense that there are nonzero vectors fixed by `GL_n(R)` and the Hecke algebra
acts on all of them through `θ`. An irreducible smooth representation with a nonzero fixed vector
has this property, but neither irreducibility nor smoothness is assumed here.

A *Satake parameter* of `ρ` is a semisimple element `t` of `GL_n(ℂ)` with

`∑ᵢ (-1)ⁱ q^(i(i-1)/2) θ(Tᵢ) X^(n-i) = det(X - q^((n-1)/2) t)`,

where `Tᵢ` is the operator of the double coset of `diag(ϖ, …, ϖ, 1, …, 1)` with `i` entries `ϖ`.
This is the unitary normalization: if `t` is conjugate to `diag(z₁, …, zₙ)`, the identity says
`θ(Tᵢ) = q^(i(n-i)/2) eᵢ(z)`. It exists as soon as `θ` does, and it is unique up to conjugation, so
the conjugacy class of `t` is an invariant of `ρ`.

The determinant of `t` is the scalar by which the scalar matrix `ϖ` acts on the fixed vectors. For
`n = 1` this determines `t`: the character `χ` of `Kˣ = GL₁(K)` has a Satake parameter exactly if it
is trivial on `Rˣ`, and the parameter is `χ(ϖ)`.

## Main definitions

* `Representation.HasSatakeParameter`: `t` is a Satake parameter of `ρ`.

## Main results

* `Representation.hasSatakeParameter_iff`: it suffices to test one uniformizer.
* `Representation.hasSatakeParameter_diagonal_iff`: diagonal parameters in terms of the Hecke
  eigenvalues.
* `Representation.exists_hasSatakeParameter_iff`: existence.
* `Representation.HasSatakeParameter.isConj`, `Representation.HasSatakeParameter.congr_isConj`:
  the parameters of `ρ` form one conjugacy class.
* `Representation.Equiv.hasSatakeParameter_iff`: invariance under isomorphism.
* `Representation.HasSatakeParameter.apply_unitsMap_eq_one_and_det_eq`: the determinant of the
  parameter and the character by which scalar matrices act.
* `Representation.exists_hasSatakeParameter_ofLinearCharacter_iff`: existence for linear characters.
* `Representation.hasSatakeParameter_ofLinearCharacter_det_iff`: the case `n = 1`.
* `Representation.hasSatakeParameter_fin_zero_iff`: the case `n = 0`.

## References

* I. Satake, *Theory of spherical functions on reductive algebraic groups over p-adic fields*.
* B. H. Gross, *On the Satake isomorphism*, §§3 and 6.
* T. Tamagawa, *On the ζ-functions of a division algebra*, for the Hecke polynomial.
-/

public section

open HeckeRing.GLn IsLocalRing Matrix Polynomial TauCeti Subgroup.HeckeFunctionAlgebra

namespace Representation

variable (R : Type*) {K V W : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W] {n : ℕ}

/-- **Satake parameters.** The semisimple element `t` of `GL_n(ℂ)` is a Satake parameter of the
representation `ρ` of `GL_n(K)` if the spherical Hecke algebra acts on the nonzero space of vectors
fixed by `GL_n(R)` through a character whose Hecke polynomial is the characteristic polynomial of
`√q ^ (n - 1) • t`, where `q` is the cardinality of the residue field. -/
structure HasSatakeParameter (ρ : Representation ℂ (GL (Fin n) K) V) (t : GL (Fin n) ℂ) :
    Prop where
  /-- A Satake parameter is semisimple. -/
  isSemisimple : Module.End.IsSemisimple t.val.mulVecLin
  /-- The Hecke algebra acts through a character with the given Hecke polynomial. -/
  exists_hasSphericalCharacter : ∃ θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ,
    ρ.HasSphericalCharacter _ θ ∧ ∀ (ϖ : R) (π : Kˣ), Irreducible ϖ → algebraMap R K ϖ = π →
      glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ)
          (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) =
        ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • t.val).charpoly

variable {R} {ρ : Representation ℂ (GL (Fin n) K) V} {σ : Representation ℂ (GL (Fin n) K) W}
  {t t' : GL (Fin n) ℂ} {ϖ : R} {π : Kˣ}

private theorem sqrt_natCard_ne_zero :
    (√(Nat.card (ResidueField R)) : ℂ) ≠ 0 := by
  simpa using Nat.card_pos.ne'

omit [Finite (ResidueField R)] in
private theorem sqrt_natCard_sq :
    (√(Nat.card (ResidueField R)) : ℂ) ^ 2 = Nat.card (ResidueField R) := by
  rw [← Complex.ofReal_pow, Real.sq_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]

/-- The determinant of a matrix `M` for which the characteristic polynomial of `√q ^ (n - 1) • M` is
a Hecke polynomial: the powers of `q` cancel. -/
private theorem det_eq_of_charpoly_smul_eq_glnHeckePolynomial {M : Matrix (Fin n) (Fin n) ℂ}
    {T : Fin (n + 1) → ℂ} (h : ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • M).charpoly =
      glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ) T) :
    M.det = T (Fin.last n) := by
  have hq : (Nat.card (ResidueField R) : ℂ) ^ n.choose 2 =
      ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1)) ^ n := by
    rw [← sqrt_natCard_sq, ← pow_mul, ← pow_mul, Nat.two_mul_choose_two, mul_comm]
  have hs : (-1 : ℂ) ^ n * (-1) ^ n = 1 := by simp [← mul_pow]
  have hdet := det_eq_sign_charpoly_coeff ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • M)
  rw [h, coeff_zero_glnHeckePolynomial, det_smul, Fintype.card_fin, hq] at hdet
  refine mul_left_cancel₀ (pow_ne_zero n (pow_ne_zero (n - 1) (sqrt_natCard_ne_zero (R := R)))) ?_
  linear_combination hdet + ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1)) ^ n *
    T (Fin.last n) * hs

/-- The defining identity of a Satake parameter may be tested on one uniformizer. -/
theorem hasSatakeParameter_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    ρ.HasSatakeParameter R t ↔ Module.End.IsSemisimple t.val.mulVecLin ∧
      ∃ θ, ρ.HasSphericalCharacter (integralGL R K (Fin n)) θ ∧
        glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ)
            (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) =
          ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • t.val).charpoly := by
  refine ⟨fun ⟨ht, θ, hθ, h⟩ ↦ ⟨ht, θ, hθ, h ϖ π hϖ hπ⟩, fun ⟨ht, θ, hθ, h⟩ ↦
    ⟨ht, θ, hθ, fun ϖ' π' hϖ' hπ' ↦ ?_⟩⟩
  rw [← h]
  congr! 3 with j
  exact DFunLike.coe_injective <| by
    rw [coe_indicatorDoubleCoset, coe_indicatorDoubleCoset,
      doubleCoset_minusculeDiag_eq hϖ hπ hϖ' hπ']

namespace HasSatakeParameter

/-- A conjugate of a Satake parameter is a Satake parameter. -/
theorem congr_isConj (h : ρ.HasSatakeParameter R t) (ht : IsConj t t') :
    ρ.HasSatakeParameter R t' := by
  obtain ⟨hs, θ, hθ, hP⟩ := h
  obtain ⟨g, rfl⟩ := isConj_iff.1 ht
  refine ⟨?_, θ, hθ, fun ϖ π hϖ hπ ↦ (hP ϖ π hϖ hπ).trans ?_⟩
  · exact (GeneralLinearGroup.isSemisimple_conj_iff g t).2 hs
  · rw [← charpoly_units_conj g]
    simp

/-- **The Satake parameter is unique up to conjugation.** -/
theorem isConj (h : ρ.HasSatakeParameter R t) (h' : ρ.HasSatakeParameter R t') : IsConj t t' := by
  obtain ⟨hs, θ, hθ, hP⟩ := h
  obtain ⟨hs', θ', hθ', hP'⟩ := h'
  have := hθ.nontrivial
  obtain rfl := hθ.unique hθ'
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  have hc := pow_ne_zero (n - 1) (sqrt_natCard_ne_zero (R := R))
  exact (GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple t (by rwa [toLin'_apply'])
    (by rwa [toLin'_apply'])).2 <|
      ((Units.mk0 _ hc).charpoly_smul_inj _ _).1 ((hP ϖ π hϖ hπ).symm.trans (hP' ϖ π hϖ hπ))

/-- Isomorphic representations have the same Satake parameters. -/
theorem of_equiv (h : ρ.HasSatakeParameter R t) (e : ρ.Equiv σ) : σ.HasSatakeParameter R t :=
  let ⟨θ, hθ, hP⟩ := h.exists_hasSphericalCharacter
  ⟨h.isSemisimple, θ, hθ.map e, hP⟩

/-- **The determinant of the Satake parameter** is the scalar by which the scalar matrix of a
uniformizer acts on the vectors fixed by `GL_n(R)`. -/
theorem apply_scalar (h : ρ.HasSatakeParameter R t) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) {v : V}
    (hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1) :
    ρ (GeneralLinearGroup.scalar (Fin n) π) v = (GeneralLinearGroup.det t : ℂ) • v := by
  obtain ⟨-, θ, hθ, hP⟩ := h
  have hT := ((hasSphericalCharacter_iff_doubleCosetOperator _ _ _).1 hθ).2
    (minusculeDiag π n n) v hv
  rw [doubleCosetOperator_apply_of_mem_normalizer
    (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π n)) hv,
    minusculeDiag_of_le π le_rfl] at hT
  have hdet := det_eq_of_charpoly_smul_eq_glnHeckePolynomial (hP ϖ π hϖ hπ).symm
  rw [Fin.val_last, minusculeDiag_of_le π le_rfl] at hdet
  rw [hT, GeneralLinearGroup.val_det_apply, hdet]

/-- **The Satake parameter and scalar matrices.** If scalar matrices act on `ρ` through a character
`ω` of `Kˣ` and `ρ` has the Satake parameter `t`, then `ω` is trivial on `Rˣ`, and
`det t = ω(ϖ)` for every uniformizer `ϖ`. -/
theorem apply_unitsMap_eq_one_and_det_eq (h : ρ.HasSatakeParameter R t) {ω : Kˣ →* ℂˣ}
    (hω : ∀ z v, ρ (GeneralLinearGroup.scalar (Fin n) z) v = (ω z : ℂ) • v) (hϖ : Irreducible ϖ)
    (hπ : algebraMap R K ϖ = π) :
    (∀ u : Rˣ, ω (Units.map (algebraMap R K : R →* K) u) = 1) ∧
      GeneralLinearGroup.det t = ω π := by
  obtain ⟨θ, hθ, -⟩ := h.exists_hasSphericalCharacter
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).1
    ((Submodule.nontrivial_iff_ne_bot).1 hθ.nontrivial)
  refine ⟨fun u ↦ Units.ext (smul_left_injective ℂ hv0 ?_),
    Units.ext (smul_left_injective ℂ hv0 ?_)⟩
  · have hu := mem_weightSpace_comp_subgroup_subtype_one_iff.1 hv _
      (⟨GeneralLinearGroup.scalar (Fin n) u, rfl⟩ : _ ∈ integralGL R K (Fin n))
    simpa [GeneralLinearGroup.map_scalar, hω] using hu
  · exact (h.apply_scalar hϖ hπ hv).symm.trans (hω π v)

end HasSatakeParameter

/-- Isomorphic representations have the same Satake parameters. -/
theorem Equiv.hasSatakeParameter_iff (e : ρ.Equiv σ) :
    ρ.HasSatakeParameter R t ↔ σ.HasSatakeParameter R t :=
  ⟨fun h ↦ h.of_equiv e, fun h ↦ h.of_equiv e.symm⟩

/-- **The Satake parameter and the Hecke eigenvalues.** The diagonal matrix with entries `zⱼ` is a
Satake parameter of `ρ` exactly if the Hecke algebra acts on the fixed vectors through a character
with value `√q ^ (i (n - i)) eᵢ(z)` at the `i`-th standard Hecke operator, for `0 ≤ i ≤ n`. -/
theorem hasSatakeParameter_diagonal_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (z : Fin n → ℂˣ) :
    ρ.HasSatakeParameter R (GeneralLinearGroup.diagonal z) ↔
      ∃ θ, ρ.HasSphericalCharacter (integralGL R K (Fin n)) θ ∧ ∀ i : Fin (n + 1),
        θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n i)) =
          (√(Nat.card (ResidueField R)) : ℂ) ^ ((i : ℕ) * (n - i)) *
            (Finset.univ.val.map fun j ↦ (z j : ℂ)).esymm i := by
  have hs : Module.End.IsSemisimple (GeneralLinearGroup.diagonal z).val.mulVecLin :=
    toLin'_apply' (GeneralLinearGroup.diagonal z).val ▸
      isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal (E := 1) (d := fun j ↦ (z j : ℂ)) (by simp)
  rw [hasSatakeParameter_iff hϖ hπ, and_iff_right hs]
  refine exists_congr fun θ ↦ and_congr_right fun _ ↦ ?_
  rw [← glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm
    (sqrt_natCard_ne_zero (R := R)).isUnit, sqrt_natCard_sq, GeneralLinearGroup.coe_diagonal_apply,
    ← diagonal_smul, charpoly_diagonal]
  simp

/-- **Existence of the Satake parameter.** A representation has a Satake parameter exactly if the
spherical Hecke algebra acts on its nonzero space of fixed vectors through a character. -/
theorem exists_hasSatakeParameter_iff :
    (∃ t, ρ.HasSatakeParameter R t) ↔
      ∃ θ, ρ.HasSphericalCharacter (integralGL R K (Fin n)) θ := by
  refine ⟨fun ⟨t, h⟩ ↦ h.exists_hasSphericalCharacter.imp fun _ ↦ And.left, fun ⟨θ, hθ⟩ ↦ ?_⟩
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  have := hθ.nontrivial
  obtain ⟨⟨v, hv⟩, hv0⟩ := exists_ne (0 : weightSpace (ρ.comp (integralGL R K (Fin n)).subtype) 1)
  have hθv (j : ℕ) := ((hasSphericalCharacter_iff_doubleCosetOperator _ _ _).1 hθ).2
    (minusculeDiag π n j) v hv
  have hv0 : v ≠ 0 := fun h ↦ hv0 (Subtype.ext h)
  have h0 : θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n (0 : Fin (n + 1)))) = 1 := by
    refine smul_left_injective ℂ hv0 ?_
    simp only [one_smul]
    rw [← hθv, doubleCosetOperator_apply_of_mem_normalizer _ hv] <;> simp
  have hn : θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n (Fin.last n))) ≠ 0 := fun h ↦ by
    have := hθv n
    rw [doubleCosetOperator_apply_of_mem_normalizer
      (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π n)) hv] at this
    rw [Fin.val_last] at h
    rw [h, zero_smul] at this
    exact hv0 ((ρ.apply_bijective _).injective (this.trans (map_zero _).symm))
  obtain ⟨z, hz, hzT, -⟩ := exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero
    (sqrt_natCard_ne_zero (R := R)).isUnit
    (T := fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) h0 hn
  exact ⟨.diagonal fun j ↦ .mk0 (z j) (hz j),
    (hasSatakeParameter_diagonal_iff hϖ hπ _).2 ⟨θ, hθ, hzT⟩⟩

/-- A linear character `χ` of `GL_n(K)` has a Satake parameter exactly if it is trivial on
`GL_n(R)`. -/
@[simp]
theorem exists_hasSatakeParameter_ofLinearCharacter_iff {χ : GL (Fin n) K →* ℂˣ} :
    (∃ t, (ofLinearCharacter χ).HasSatakeParameter R t) ↔ integralGL R K (Fin n) ≤ χ.ker :=
  exists_hasSatakeParameter_iff.trans exists_hasSphericalCharacter_ofLinearCharacter_iff

omit [IsDomain R] [IsDiscreteValuationRing R] [Finite (ResidueField R)] [IsFractionRing R K] in
/-- Every vector of a representation of the trivial group `GL_0(K)` is fixed, and the double coset
operators act as the identity. -/
private theorem mem_weightSpace_and_doubleCosetOperator_fin_zero
    (ρ : Representation ℂ (GL (Fin 0) K) V) (g : GL (Fin 0) K) (v : V) :
    v ∈ weightSpace (ρ.comp (integralGL R K (Fin 0)).subtype) 1 ∧
      ρ.doubleCosetOperator (integralGL R K (Fin 0)) g v = v := by
  obtain rfl := Subsingleton.elim g 1
  have hv : v ∈ weightSpace (ρ.comp (integralGL R K (Fin 0)).subtype) 1 :=
    mem_weightSpace_comp_subgroup_subtype_one_iff.2 fun k _ ↦ by simp [Subsingleton.elim k 1]
  exact ⟨hv, by simp [doubleCosetOperator_apply_of_mem_normalizer (one_mem _) hv]⟩

/-- **The case `n = 0`.** Every nonzero representation of the trivial group `GL₀(K)` has the unique
element of `GL₀(ℂ)` as its Satake parameter. -/
@[simp]
theorem hasSatakeParameter_fin_zero_iff {ρ : Representation ℂ (GL (Fin 0) K) V}
    {t : GL (Fin 0) ℂ} : ρ.HasSatakeParameter R t ↔ Nontrivial V := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ?_⟩
  · obtain ⟨θ, hθ, -⟩ := h.exists_hasSphericalCharacter
    obtain ⟨x, y, hxy⟩ := hθ.nontrivial
    exact ⟨x, y, Subtype.coe_injective.ne hxy⟩
  obtain ⟨θ, hθ⟩ := exists_hasSphericalCharacter_ofLinearCharacter_iff.2
    (fun _ _ ↦ one_apply _ : integralGL R K (Fin 0) ≤ (1 : GL (Fin 0) K →* ℂˣ).ker)
  -- The character of the trivial line sends every double coset to `1`.
  have hθ1 (g : GL (Fin 0) K) : θ (indicatorDoubleCoset (integralGL R K (Fin 0)) ℂ g) = 1 := by
    obtain ⟨h1, h2⟩ := mem_weightSpace_and_doubleCosetOperator_fin_zero (R := R)
      (ofLinearCharacter 1) g 1
    have := ((hasSphericalCharacter_iff_doubleCosetOperator _ _ _).1 hθ).2 g 1 h1
    rw [h2, smul_eq_mul, mul_one] at this
    exact this.symm
  have h : ρ.HasSphericalCharacter (integralGL R K (Fin 0)) θ := by
    refine (hasSphericalCharacter_iff_doubleCosetOperator _ _ _).2 ⟨?_, fun g v _ ↦ ?_⟩
    · obtain ⟨x, y, hxy⟩ := exists_pair_ne V
      exact ⟨⟨x, (mem_weightSpace_and_doubleCosetOperator_fin_zero ρ 1 x).1⟩,
        ⟨y, (mem_weightSpace_and_doubleCosetOperator_fin_zero ρ 1 y).1⟩,
        fun h ↦ hxy (congrArg Subtype.val h)⟩
    · rw [(mem_weightSpace_and_doubleCosetOperator_fin_zero ρ g v).2, hθ1, one_smul]
  obtain ⟨u, hu⟩ := exists_hasSatakeParameter_iff.2 ⟨θ, h⟩
  exact Subsingleton.elim u t ▸ hu

/-- **The case `n = 1`.** A character `χ` of `Kˣ`, as a representation of `GL₁(K)`, has the Satake
parameter `t` exactly if `χ` is trivial on `Rˣ` and `t = χ(ϖ)`, for any uniformizer `ϖ`. -/
theorem hasSatakeParameter_ofLinearCharacter_det_iff {χ : Kˣ →* ℂˣ} {t : GL (Fin 1) ℂ}
    (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    (ofLinearCharacter (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter R t ↔
      (∀ u : Rˣ, χ (Units.map (algebraMap R K : R →* K) u) = 1) ∧
        GeneralLinearGroup.det t = χ π := by
  have hdet {u : GL (Fin 1) ℂ} (hu : (ofLinearCharacter
      (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter R u) :=
    hu.apply_unitsMap_eq_one_and_det_eq (ω := χ) (fun z v ↦ by simp [ofLinearCharacter_apply]) hϖ hπ
  refine ⟨hdet, fun ⟨h, ht⟩ ↦ ?_⟩
  obtain ⟨u, hu⟩ := exists_hasSatakeParameter_ofLinearCharacter_iff.2 <|
    (integralGL_le_ker_comp_det_iff (ι := Fin 1)).2 <| by
      rintro _ ⟨u, rfl⟩
      exact h u
  exact GeneralLinearGroup.det_injective_of_subsingleton ((hdet hu).2.trans ht.symm) ▸ hu

end Representation
