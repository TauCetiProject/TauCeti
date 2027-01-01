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
import Mathlib.Algebra.Central.Matrix
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.Algebra.CentralSimple.SkolemNoether
import TauCeti.Analysis.Complex.Sqrt
import TauCeti.LinearAlgebra.Eigenspace.Diagonalizable
import TauCeti.LinearAlgebra.JordanChevalley.Matrix
import TauCeti.LinearAlgebra.Matrix.Charpoly.Semisimple
import TauCeti.LinearAlgebra.Matrix.Charpoly.Smul
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Unique
import TauCeti.NumberTheory.HeckeRing.GLn.DiscreteValuationRing.Inversion
import TauCeti.RepresentationTheory.HeckeAlgebra.Spherical.LinearCharacter
import TauCeti.RepresentationTheory.Intertwining.Conj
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

* `HeckeRing.GLn.IsSatakeParameter`: `t` is a Satake parameter of the character `θ`.
* `Representation.HasSatakeParameter`: `t` is a Satake parameter of `ρ`.

## Main results

* `HeckeRing.GLn.exists_isSatakeParameter`, `HeckeRing.GLn.IsSatakeParameter.isConj`: every
  character of the spherical Hecke algebra has a Satake parameter, unique up to conjugation.
* `Representation.HasSphericalCharacter.hasSatakeParameter_iff`: the parameters of `ρ` are those of
  its character.
* `Representation.hasSatakeParameter_iff`: it suffices to test one uniformizer.
* `Representation.hasSatakeParameter_diagonal_iff`: diagonal parameters in terms of the Hecke
  eigenvalues.
* `Representation.exists_hasSatakeParameter_iff`: existence.
* `Representation.HasSatakeParameter.isConj`, `Representation.HasSatakeParameter.congr_isConj`:
  the parameters of `ρ` form one conjugacy class.
* `Representation.HasSatakeParameter.congr_charpoly`: among semisimple matrices they are determined
  by the characteristic polynomial.
* `Representation.Equiv.hasSatakeParameter_iff`: invariance under isomorphism.
* `Representation.hasSatakeParameter_comp_mapEquiv_iff`: invariance under the automorphisms of the
  algebra `M_n(K)`.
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

namespace HeckeRing.GLn

variable (R : Type*) {K : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [Finite (ResidueField R)] [Field K] [Algebra R K] [IsFractionRing R K] {n : ℕ}

/-- **Satake parameters of a character of the spherical Hecke algebra.** The semisimple element `t`
of `GL_n(ℂ)` is a Satake parameter of the character `θ` if the Hecke polynomial of `θ` is the
characteristic polynomial of `√q ^ (n - 1) • t`, where `q` is the cardinality of the residue field.
-/
structure IsSatakeParameter (θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ)
    (t : GL (Fin n) ℂ) : Prop where
  /-- A Satake parameter is semisimple. -/
  isSemisimple : Module.End.IsSemisimple t.val.mulVecLin
  /-- The characteristic polynomial is the Hecke polynomial. -/
  glnHeckePolynomial_eq : ∀ (ϖ : R) (π : Kˣ), Irreducible ϖ → algebraMap R K ϖ = π →
    glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ)
        (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) =
      ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • t.val).charpoly

variable {R} {θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ} {t t' : GL (Fin n) ℂ}
  {ϖ : R} {π : Kˣ}

/-- The defining identity of a Satake parameter may be tested on one uniformizer. -/
theorem isSatakeParameter_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    IsSatakeParameter R θ t ↔ Module.End.IsSemisimple t.val.mulVecLin ∧
      glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ)
          (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) =
        ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • t.val).charpoly := by
  refine ⟨fun ⟨ht, h⟩ ↦ ⟨ht, h ϖ π hϖ hπ⟩, fun ⟨ht, h⟩ ↦ ⟨ht, fun ϖ' π' hϖ' hπ' ↦ ?_⟩⟩
  rw [← h]
  congr! 3 with j
  exact DFunLike.coe_injective <| by
    rw [coe_indicatorDoubleCoset, coe_indicatorDoubleCoset,
      doubleCoset_minusculeDiag_eq hϖ hπ hϖ' hπ']

/-- A conjugate of a Satake parameter of a character is a Satake parameter. -/
theorem IsSatakeParameter.congr_isConj (h : IsSatakeParameter R θ t) (ht : IsConj t t') :
    IsSatakeParameter R θ t' := by
  obtain ⟨g, rfl⟩ := isConj_iff.1 ht
  refine ⟨(GeneralLinearGroup.isSemisimple_conj_iff g t).2 h.isSemisimple, fun ϖ π hϖ hπ ↦
    (h.glnHeckePolynomial_eq ϖ π hϖ hπ).trans ?_⟩
  rw [← charpoly_units_conj g]
  simp

/-- **The Satake parameter of a character is unique up to conjugation.** -/
theorem IsSatakeParameter.isConj (h : IsSatakeParameter R θ t) (h' : IsSatakeParameter R θ t') :
    IsConj t t' := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  have hq : (√(Nat.card (ResidueField R)) : ℂ) ≠ 0 :=
    Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos)
  exact (GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple t
    (by rw [toLin'_apply']; exact h.isSemisimple)
    (by rw [toLin'_apply']; exact h'.isSemisimple)).2 <|
      ((Units.mk0 _ (pow_ne_zero (n - 1) hq)).charpoly_smul_inj _ _).1
        ((h.glnHeckePolynomial_eq ϖ π hϖ hπ).symm.trans (h'.glnHeckePolynomial_eq ϖ π hϖ hπ))

/-- **The Satake parameter of a character and the Hecke eigenvalues.** The diagonal matrix with
entries `zⱼ` is a Satake parameter of `θ` exactly if the value of `θ` at the `i`-th standard Hecke
operator is `√q ^ (i (n - i)) eᵢ(z)`, for `0 ≤ i ≤ n`. -/
theorem isSatakeParameter_diagonal_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π)
    (z : Fin n → ℂˣ) :
    IsSatakeParameter R θ (GeneralLinearGroup.diagonal z) ↔ ∀ i : Fin (n + 1),
      θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n i)) =
        (√(Nat.card (ResidueField R)) : ℂ) ^ ((i : ℕ) * (n - i)) *
          (Finset.univ.val.map fun j ↦ (z j : ℂ)).esymm i := by
  have hs : Module.End.IsSemisimple (GeneralLinearGroup.diagonal z).val.mulVecLin :=
    toLin'_apply' (GeneralLinearGroup.diagonal z).val ▸
      isSemisimple_toLin'_of_inv_mul_mul_eq_diagonal (E := 1) (d := fun j ↦ (z j : ℂ)) (by simp)
  rw [isSatakeParameter_iff hϖ hπ, and_iff_right hs,
    ← glnHeckePolynomial_eq_prod_X_sub_C_iff_eq_pow_mul_esymm
      (Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos)).isUnit,
    Complex.sq_ofReal_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast,
    GeneralLinearGroup.coe_diagonal_apply, ← diagonal_smul, charpoly_diagonal]
  simp

/-- **Every character of the spherical Hecke algebra of `GL_n(K)` has a Satake parameter.** -/
theorem exists_isSatakeParameter (θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ) :
    ∃ t, IsSatakeParameter R θ t := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  have h0 : θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n (0 : Fin (n + 1)))) = 1 := by simp
  have hn : θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n (Fin.last n))) ≠ 0 := by
    -- the double coset of the scalar matrix `π` is invertible in the Hecke algebra
    have h := congrArg θ (indicatorDoubleCoset_mul_inv_of_mem_normalizer
      (K := integralGL R K (Fin n)) (A := ℂ)
      (Subgroup.center_le_normalizer _ (minusculeDiag_self_mem_center π n)))
    rw [map_mul, map_one] at h
    exact left_ne_zero_of_mul (h ▸ one_ne_zero)
  obtain ⟨z, hz, hzT, -⟩ := exists_forall_ne_zero_and_eq_pow_mul_esymm_of_last_ne_zero
    (Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 (Nat.card_pos (α := ResidueField R)))).isUnit
    (T := fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) h0 hn
  exact ⟨.diagonal fun j ↦ .mk0 (z j) (hz j), (isSatakeParameter_diagonal_iff hϖ hπ _).2 hzT⟩

end HeckeRing.GLn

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

/-- The defining identity of a Satake parameter may be tested on one uniformizer. -/
theorem hasSatakeParameter_iff (hϖ : Irreducible ϖ) (hπ : algebraMap R K ϖ = π) :
    ρ.HasSatakeParameter R t ↔ Module.End.IsSemisimple t.val.mulVecLin ∧
      ∃ θ, ρ.HasSphericalCharacter (integralGL R K (Fin n)) θ ∧
        glnHeckePolynomial n (Nat.card (ResidueField R) : ℂ)
            (fun j ↦ θ (indicatorDoubleCoset _ ℂ (minusculeDiag π n j))) =
          ((√(Nat.card (ResidueField R)) : ℂ) ^ (n - 1) • t.val).charpoly := by
  refine ⟨fun ⟨ht, θ, hθ, h⟩ ↦ ⟨ht, θ, hθ, h ϖ π hϖ hπ⟩, fun ⟨ht, θ, hθ, h⟩ ↦ ⟨ht, θ, hθ, ?_⟩⟩
  exact ((isSatakeParameter_iff hϖ hπ).2 ⟨ht, h⟩).glnHeckePolynomial_eq

/-- A Satake parameter of `ρ` is a Satake parameter of the character through which the spherical
Hecke algebra acts on the fixed vectors of `ρ`. -/
theorem hasSatakeParameter_iff_exists_isSatakeParameter :
    ρ.HasSatakeParameter R t ↔
      ∃ θ, ρ.HasSphericalCharacter (integralGL R K (Fin n)) θ ∧ IsSatakeParameter R θ t :=
  ⟨fun ⟨ht, θ, hθ, h⟩ ↦ ⟨θ, hθ, ht, h⟩, fun ⟨θ, hθ, ht, h⟩ ↦ ⟨ht, θ, hθ, h⟩⟩

/-- If the spherical Hecke algebra acts on the fixed vectors of `ρ` through `θ`, then the Satake
parameters of `ρ` are those of `θ`. -/
theorem HasSphericalCharacter.hasSatakeParameter_iff
    {θ : (integralGL R K (Fin n)).HeckeFunctionAlgebra ℂ →ₐ[ℂ] ℂ}
    (hθ : ρ.HasSphericalCharacter _ θ) : ρ.HasSatakeParameter R t ↔ IsSatakeParameter R θ t := by
  have := hθ.nontrivial
  exact hasSatakeParameter_iff_exists_isSatakeParameter.trans
    ⟨fun ⟨_, hθ', h⟩ ↦ hθ.unique hθ' ▸ h, fun h ↦ ⟨θ, hθ, h⟩⟩

namespace HasSatakeParameter

/-- A conjugate of a Satake parameter is a Satake parameter. -/
theorem congr_isConj (h : ρ.HasSatakeParameter R t) (ht : IsConj t t') :
    ρ.HasSatakeParameter R t' := by
  obtain ⟨θ, hθ, h⟩ := hasSatakeParameter_iff_exists_isSatakeParameter.1 h
  exact hθ.hasSatakeParameter_iff.2 (h.congr_isConj ht)

/-- **The Satake parameter is unique up to conjugation.** -/
theorem isConj (h : ρ.HasSatakeParameter R t) (h' : ρ.HasSatakeParameter R t') : IsConj t t' := by
  obtain ⟨θ, hθ, h⟩ := hasSatakeParameter_iff_exists_isSatakeParameter.1 h
  exact h.isConj (hθ.hasSatakeParameter_iff.1 h')

/-- A semisimple matrix with the characteristic polynomial of a Satake parameter is a Satake
parameter. -/
theorem congr_charpoly (h : ρ.HasSatakeParameter R t)
    (ht' : Module.End.IsSemisimple t'.val.mulVecLin) (ht : t.val.charpoly = t'.val.charpoly) :
    ρ.HasSatakeParameter R t' :=
  h.congr_isConj <| (GeneralLinearGroup.isConj_iff_charpoly_eq_of_isSemisimple t
    (by rw [toLin'_apply']; exact h.isSemisimple) (by rwa [toLin'_apply'])).2 ht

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
  rw [doubleCosetOperator_minusculeDiag_apply_of_le ρ π le_rfl hv] at hT
  have hq : (√(Nat.card (ResidueField R)) : ℂ) ≠ 0 :=
    Complex.ofReal_sqrt_ne_zero (Nat.cast_pos.2 Nat.card_pos)
  have hP := (hP ϖ π hϖ hπ).symm
  rw [← Complex.ofReal_natCast, ← Complex.sq_ofReal_sqrt (Nat.cast_nonneg _)] at hP
  have hdet := det_eq_of_charpoly_pow_smul_eq_glnHeckePolynomial hq.isUnit hP
  rw [hT, GeneralLinearGroup.val_det_apply, hdet, Fin.val_last]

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

/-- **Satake parameters are invariant under automorphisms of the algebra `M_n(K)`**: these are inner
by the Skolem–Noether theorem, so they change a representation of `GL_n(K)` into an isomorphic
one. -/
@[simp]
theorem hasSatakeParameter_comp_mapEquiv_iff
    (e : Matrix (Fin n) (Fin n) K ≃ₐ[K] Matrix (Fin n) (Fin n) K) :
    HasSatakeParameter R (ρ.comp (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* GL (Fin n) K)) t ↔
      ρ.HasSatakeParameter R t := by
  obtain ⟨u, hu⟩ : ∃ u : GL (Fin n) K, ∀ x, e x = u.val * x * u⁻¹.val := by
    rcases n.eq_zero_or_pos with rfl | hn
    · exact ⟨1, fun x ↦ Subsingleton.elim _ _⟩
    · have : NeZero n := ⟨hn.ne'⟩
      exact exists_unit_conj_of_algEquiv K e
  have he : (Units.mapEquiv e.toMulEquiv : GL (Fin n) K →* GL (Fin n) K) =
      (MulAut.conj u).toMonoidHom.comp (MonoidHom.id (GL (Fin n) K)) :=
    MonoidHom.ext fun g ↦ Units.ext <| by simp [hu]
  rw [he, ← (ρ.compConjEquiv (MonoidHom.id _) u).hasSatakeParameter_iff, MonoidHom.comp_id]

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
  simp only [hasSatakeParameter_iff_exists_isSatakeParameter, isSatakeParameter_diagonal_iff hϖ hπ]

/-- **Existence of the Satake parameter.** A representation has a Satake parameter exactly if the
spherical Hecke algebra acts on its nonzero space of fixed vectors through a character. -/
theorem exists_hasSatakeParameter_iff :
    (∃ t, ρ.HasSatakeParameter R t) ↔
      ∃ θ, ρ.HasSphericalCharacter (integralGL R K (Fin n)) θ := by
  refine ⟨fun ⟨t, h⟩ ↦ h.exists_hasSphericalCharacter.imp fun _ ↦ And.left, fun ⟨θ, hθ⟩ ↦ ?_⟩
  exact (exists_isSatakeParameter θ).imp fun _ ↦ hθ.hasSatakeParameter_iff.2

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
  have hχ : integralGL R K (Fin 0) ≤ (1 : GL (Fin 0) K →* ℂˣ).ker :=
    fun _ _ ↦ MonoidHom.mem_ker.2 (one_apply _)
  obtain ⟨θ, _⟩ := exists_hasSphericalCharacter_ofLinearCharacter_iff.2 hχ
  have hθ1 (g : GL (Fin 0) K) : θ (indicatorDoubleCoset (integralGL R K (Fin 0)) ℂ g) = 1 := by
    obtain rfl := Subsingleton.elim g 1
    rw [indicatorDoubleCoset_one, map_one]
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

/-- **Powers of an unramified character**: if `χ` has the Satake parameter `s` as a representation
of `GL₁(K)`, then `χ ^ k` has the Satake parameter `s ^ k`. -/
theorem HasSatakeParameter.ofLinearCharacter_zpow {χ : Kˣ →* ℂˣ} {s : GL (Fin 1) ℂ}
    (h : (ofLinearCharacter
      (χ.comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter R s) (k : ℤ) :
    (ofLinearCharacter
      ((χ ^ k).comp (GeneralLinearGroup.det (n := Fin 1)))).HasSatakeParameter R (s ^ k) := by
  obtain ⟨ϖ, π, hϖ, hπ⟩ := IsDiscreteValuationRing.exists_irreducible_algebraMap_eq_unit R K
  rw [hasSatakeParameter_ofLinearCharacter_det_iff hϖ hπ] at h ⊢
  exact ⟨fun u ↦ by simp [h.1 u], by simp [h.2]⟩

end Representation
