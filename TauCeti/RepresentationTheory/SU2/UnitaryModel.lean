/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Compact.PeterWeyl
public import TauCeti.RepresentationTheory.Continuous.Transport
public import TauCeti.RepresentationTheory.SU2.Exhaustion
public import TauCeti.RingTheory.MvPolynomial.BinaryMonomial
import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Form
import TauCeti.RepresentationTheory.Continuous.Unitary.Equivalence
import TauCeti.RepresentationTheory.SU2.Polynomial

/-!
# The unitary model of `Symᵈ(ℂ²)` and the unitary dual of `SU(2)`

`TauCeti.SU2.symPowerModel d` carries `Symᵈ(ℂ²)` onto `ℂ^{d+1}` by the weight basis, whose
`i`-th vector is the monomial `z₁^i z₂^{d-i}`. The standard inner product of `ℂ^{d+1}` is not
`SU(2)`-invariant in these coordinates when `d ≥ 2`. The invariant one is the Bombieri–Weyl
form `TauCeti.polynomialForm` on binary forms of degree `d`, for which the monomials are
orthogonal and `z₁^i z₂^{d-i}` has squared norm `i! (d - i)! / d!`. Up to the factor `√(d!)`
common to all `i`, the invariant norm of `z₁^i z₂^{d-i}` is therefore `√(i! (d - i)!)`
(`TauCeti.SU2.monomialNorm`).

Rescaling the `i`-th coordinate by that norm (`TauCeti.SU2.monomialScale`) makes the basis
orthonormal: the vector `e_i` of the transported model `TauCeti.SU2.unitaryModel d` is the
normalized monomial `z₁^i z₂^{d-i} / √(i! (d - i)!)`, Edmonds's spinor realization `u(j, m)` of
spin `j = d / 2` with magnetic quantum number `m = i - d / 2` (`TauCeti.SU2.magneticWeight`).
This model is unitary, continuous and irreducible, the torus element `diag(e^{iθ}, e^{-iθ})` acts
on `e_i` by `e^{2imθ}`, and the models `d ↦ unitaryModel d` form a skeleton of the unitary dual of
`SU(2)` (`TauCeti.SU2.isIrrepSkeleton_irrepModel`). That skeleton is what the matrix elements
`⟪e_i, T(g) e_k⟫` of the irreducible representations, Wigner's `D`-functions, are read in.

## Main definitions

* `TauCeti.SU2.magneticWeight`: the magnetic quantum number `m = i - d / 2`.
* `TauCeti.SU2.monomialNorm`: the invariant norm `√(i! (d - i)!)` of `z₁^i z₂^{d-i}`.
* `TauCeti.SU2.monomialScale`: the diagonal rescaling `e_i ↦ √(i! (d - i)!) e_i` of `ℂ^{d+1}`.
* `TauCeti.SU2.toBinaryForm`: the model space `ℂ^{d+1}` read as binary forms of degree `d`.
* `TauCeti.SU2.unitaryModel`: `TauCeti.SU2.symPowerModel d` transported by `monomialScale d`.
* `TauCeti.SU2.irrepModel`: the unitary model as a `TauCeti.IrrepModel`.

## Main results

* `TauCeti.SU2.isUnitary_unitaryModel`: the unitary model is unitary.
* `TauCeti.SU2.isIrreducible_unitaryModel`: it is irreducible.
* `TauCeti.SU2.character_unitaryModel`: its character is that of `Symᵈ(ℂ²)`.
* `TauCeti.SU2.unitaryModel_torusExp_single`: the torus acts on `e_i` by `e^{2imθ}`.
* `TauCeti.SU2.unitaryModel_torusExp_pi`: the centre element `torusExp π = -1` acts by the
  scalar `(-1)^d`.
* `TauCeti.SU2.isIrrepSkeleton_irrepModel`: the unitary models form a skeleton of the
  continuous unitary irreducible representations of `SU(2)`.

## References

* A. R. Edmonds, *Angular Momentum in Quantum Mechanics*, Princeton University Press, 1957, §4.1,
  p. 56: the spinor realization `u(j, m) = z₁^{j+m} z₂^{j-m} / √((j+m)! (j-m)!)`.
* N. Ja. Vilenkin and A. U. Klimyk, *Representation of Lie Groups and Special Functions*, Vol. 1,
  Kluwer, 1991, §6.2.3, pp. 278–279: the invariant inner product on `Symᵈ(ℂ²)`.
* A. Wawrzyńczyk, *Group Representations and Special Functions*, Reidel, 1984, §8.2,
  Proposition 8.2.1, p. 284.
-/

public section

open MvPolynomial
open scoped InnerProductSpace Nat

namespace TauCeti

namespace SU2

variable (d : ℕ)

/-! ### The invariant normalization of the weight basis -/

/-- **The magnetic quantum number** `m = i - d / 2` of the index `i` in spin `j = d / 2`. -/
noncomputable def magneticWeight (i : ℕ) : ℝ := i - d / 2

theorem magneticWeight_def (i : ℕ) : magneticWeight d i = i - d / 2 := (rfl)

/-- For integral spin, the magnetic weight is the offset from the central index. -/
theorem magneticWeight_two_mul (l i : ℕ) : magneticWeight (2 * l) i = (i : ℝ) - l := by
  rw [magneticWeight_def]
  push_cast
  ring

/-- The central magnetic weight of an integral spin representation is zero. -/
@[simp] theorem magneticWeight_two_mul_self (l : ℕ) : magneticWeight (2 * l) l = 0 := by
  rw [magneticWeight_two_mul, sub_self]


/-- The magnetic quantum number of the reversed index: `d - j` has the opposite one of `j`. -/
theorem magneticWeight_reflect {d j : ℕ} (hj : j ≤ d) :
    magneticWeight d (d - j) = -magneticWeight d j := by
  rw [magneticWeight_def, magneticWeight_def, Nat.cast_sub hj]
  ring

/-- The magnetic quantum number of the reversed index `Fin.rev j = d - j` is the opposite of that
of `j`. -/
theorem magneticWeight_rev (j : Fin (d + 1)) :
    magneticWeight d (j.rev : ℕ) = -magneticWeight d j := by
  rw [Fin.val_rev, Nat.add_sub_add_right, magneticWeight_reflect (Nat.lt_succ_iff.1 j.isLt)]

/-- Twice the magnetic quantum number of `i` is the weight `2i - d` of the maximal torus on the
`i`-th weight vector. -/
theorem two_mul_magneticWeight (i : Fin (d + 1)) : 2 * magneticWeight d i = weight d i := by
  rw [magneticWeight_def, weight_def]
  push_cast
  ring

/-- **The invariant norm** `√(i! (d - i)!)` of the monomial `z₁^i z₂^{d-i}`, up to the constant
factor `√(d!)` common to all `i`. -/
noncomputable def monomialNorm (i : Fin (d + 1)) : ℝ :=
  Real.sqrt ((i : ℕ)! * (d - i)!)

theorem monomialNorm_def (i : Fin (d + 1)) :
    monomialNorm d i = Real.sqrt ((i : ℕ)! * (d - i)!) :=
  (rfl)

/-- The invariant norms are positive, so `monomialScale` below is invertible. -/
theorem monomialNorm_pos (i : Fin (d + 1)) : 0 < monomialNorm d i :=
  Real.sqrt_pos.2 (by positivity)

/-- The squared invariant norm of `z₁^i z₂^{d-i}` is `i! (d - i)!`. -/
theorem monomialNorm_sq (i : Fin (d + 1)) : monomialNorm d i ^ 2 = (i : ℕ)! * (d - i)! :=
  Real.sq_sqrt (by positivity)

/-- **The diagonal rescaling** `e_i ↦ √(i! (d - i)!) e_i` of `ℂ^{d+1}`, which carries the
weight-basis model of `Symᵈ(ℂ²)` to its unitary model. -/
noncomputable def monomialScale :
    EuclideanSpace ℂ (Fin (d + 1)) ≃L[ℂ] EuclideanSpace ℂ (Fin (d + 1)) :=
  LinearEquiv.toContinuousLinearEquiv <|
    (WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)).trans <|
      (LinearEquiv.piCongrRight fun i ↦ LinearEquiv.smulOfNeZero ℂ ℂ
          (monomialNorm d i : ℂ) (Complex.ofReal_ne_zero.2 (monomialNorm_pos d i).ne')).trans
        (WithLp.linearEquiv 2 ℂ (Fin (d + 1) → ℂ)).symm

/-- `monomialScale d` multiplies the `i`-th coordinate by `√(i! (d - i)!)`. -/
@[simp]
theorem monomialScale_apply (x : EuclideanSpace ℂ (Fin (d + 1))) (i : Fin (d + 1)) :
    monomialScale d x i = monomialNorm d i * x i := by
  simp [monomialScale]

/-- The inverse of `monomialScale d` divides the `i`-th coordinate by `√(i! (d - i)!)`. -/
@[simp]
theorem monomialScale_symm_apply (x : EuclideanSpace ℂ (Fin (d + 1))) (i : Fin (d + 1)) :
    (monomialScale d).symm x i = (monomialNorm d i : ℂ)⁻¹ * x i := by
  simp [monomialScale, Units.smul_def]

@[simp]
theorem monomialScale_single (i : Fin (d + 1)) (a : ℂ) :
    monomialScale d (EuclideanSpace.single i a) =
      (monomialNorm d i : ℂ) • EuclideanSpace.single i a := by
  ext j
  by_cases h : j = i <;> simp [h]

@[simp]
theorem monomialScale_symm_single (i : Fin (d + 1)) (a : ℂ) :
    (monomialScale d).symm (EuclideanSpace.single i a) =
      (monomialNorm d i : ℂ)⁻¹ • EuclideanSpace.single i a := by
  ext j
  by_cases h : j = i <;> simp [h]

/-! ### The model space as binary forms -/

/-- The model space read as binary forms of degree `d`: the `i`-th standard vector is the monomial
`z₁^i z₂^{d-i}`. -/
noncomputable def toBinaryForm :
    EuclideanSpace ℂ (Fin (d + 1)) →ₗ[ℂ] MvPolynomial (Fin 2) ℂ :=
  (homogeneousSubmodule (Fin 2) ℂ d).subtype ∘ₗ
    (symPowerRepEquivPolynomialRep ℂ 2 d).toLinearEquiv.toLinearMap ∘ₗ
      (weightEquiv d).symm.toLinearMap

/-- The `i`-th weight vector is the monomial `z₁^i z₂^{d-i}`, which is
`TauCeti.polynomialMonomial ℂ d (d - i)` in the convention `x ^ (d - j) * y ^ j` of that
declaration. -/
@[simp]
theorem toBinaryForm_single (i : Fin (d + 1)) :
    toBinaryForm d (EuclideanSpace.single i 1) = polynomialMonomial ℂ d (d - i) := by
  have hs : Sym.ofFn (fun l : Fin d ↦ if (l : ℕ) < d - (d - i) then (0 : Fin 2) else 1) =
      (symFinTwoEquiv d).symm i := by
    rw [Equiv.eq_symm_apply, Fin.ext_iff, coe_symFinTwoEquiv_apply, Sym.count_coe_ofFn]
    simp only [ite_eq_left_iff, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, imp_false, not_not]
    rw [Fin.card_filter_val_lt]
    omega
  simp only [toBinaryForm, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.coe_subtype, weightEquiv_symm_single, weightBasis_apply, ← hs,
    Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn, Pi.basisFun_apply]
  exact coe_symPowerRepEquivPolynomialRep_tprod_ite (Nat.sub_le d i)

/-- The `i`-th coordinate of a vector of the model space is the coefficient of `z₁^i z₂^{d-i}` in
the corresponding binary form. -/
theorem coeff_toBinaryForm (x : EuclideanSpace ℂ (Fin (d + 1))) (i : Fin (d + 1)) :
    (toBinaryForm d x).coeff (Finsupp.single 0 (i : ℕ) + Finsupp.single 1 (d - i)) = x i := by
  have hd : ∀ j : Fin (d + 1), d - (d - (j : ℕ)) = j := fun j ↦ Nat.sub_sub_self j.is_le
  conv_lhs => rw [← (EuclideanSpace.basisFun _ ℂ).sum_repr x]
  simp only [map_sum, map_smul, EuclideanSpace.basisFun_apply, EuclideanSpace.basisFun_repr,
    toBinaryForm_single, MvPolynomial.coeff_sum, smul_eq_C_mul, coeff_C_mul,
    coeff_polynomialMonomial, hd, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single i (fun j _ hj ↦ ite_eq_right_iff.2 fun h ↦ (hj ?_).elim) (by simp)]
  · simp
  · have h0 := DFunLike.congr_fun h.2 0
    simp only [add_apply, Finsupp.single_apply] at h0
    simpa [Fin.ext_iff] using h0

/-- In binary forms the weight-basis model acts by substitution. -/
theorem toBinaryForm_symPowerModel (g : SU2) (x : EuclideanSpace ℂ (Fin (d + 1))) :
    toBinaryForm d (symPowerModel d g x) =
      polynomialAction (g : Matrix (Fin 2) (Fin 2) ℂ) (toBinaryForm d x) := by
  simp only [toBinaryForm, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_toLinearMap,
    Submodule.coe_subtype, symPowerModel_apply, LinearEquiv.symm_apply_apply]
  exact coe_symPowerRepEquivPolynomialRep_symPower g _

/-- After rescaling by `monomialScale d`, the standard inner product is `d!` times the
Bombieri–Weyl form of the corresponding binary forms. -/
private theorem inner_monomialScale_monomialScale (x y : EuclideanSpace ℂ (Fin (d + 1))) :
    ⟪monomialScale d x, monomialScale d y⟫_ℂ =
      (d ! : ℂ) * polynomialForm d (toBinaryForm d x) (toBinaryForm d y) := by
  -- both sides are sesquilinear, so it suffices to compare them on the standard basis
  have key :
      ((innerₛₗ ℂ).comp (monomialScale d).toLinearMap).compl₂ (monomialScale d).toLinearMap =
        (d ! : ℂ) • ((polynomialForm d).comp (toBinaryForm d)).compl₂ (toBinaryForm d) := by
    refine LinearMap.ext_basis (EuclideanSpace.basisFun _ ℂ).toBasis
      (EuclideanSpace.basisFun _ ℂ).toBasis fun i j ↦ ?_
    have hij : d - (i : ℕ) = d - j ↔ i = j := by
      rw [Fin.ext_iff]
      omega
    -- both entries vanish off the diagonal, so only the diagonal entries need comparing
    suffices (if i = j then (monomialNorm d j : ℂ) * monomialNorm d i else 0) =
        if i = j then (d ! : ℂ) * (d.choose (d - i) : ℂ)⁻¹ else 0 by
      simpa [monomialScale_single, toBinaryForm_single, polynomialForm_polynomialMonomial,
        EuclideanSpace.inner_single_left, hij, -Complex.coe_smul] using this
    refine if_ctx_congr Iff.rfl (fun h ↦ ?_) fun _ ↦ rfl
    subst h
    have hi : (i : ℕ) ≤ d := Nat.lt_succ_iff.mp i.isLt
    have hc : (d.choose i : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.choose_pos hi).ne'
    rw [Nat.choose_symm hi, ← Complex.ofReal_mul, ← sq, monomialNorm_sq,
      ← Nat.choose_mul_factorial_mul_factorial hi]
    push_cast
    field_simp
  simpa using LinearMap.congr_fun₂ key x y

/-! ### The unitary model -/

/-- **The unitary model of `Symᵈ(ℂ²)`**: `TauCeti.SU2.symPowerModel d` transported by
`monomialScale d`. Its `i`-th standard basis vector is the normalized monomial
`z₁^i z₂^{d-i} / √(i! (d - i)!)`, Edmonds's `u(j, m)` with `j = d / 2` and `m = i - d / 2`. -/
noncomputable def unitaryModel : ContRepresentation ℂ SU2 (EuclideanSpace ℂ (Fin (d + 1))) :=
  (monomialScale d).congr (symPowerModel d)

/-- The action of the unitary model: undo the rescaling, act in the weight basis, rescale. -/
theorem unitaryModel_apply (g : SU2) (x : EuclideanSpace ℂ (Fin (d + 1))) :
    unitaryModel d g x = monomialScale d (symPowerModel d g ((monomialScale d).symm x)) :=
  ContinuousLinearEquiv.congr_apply _ _ _ _

/-- The unitary model is continuous, being a transport of a continuous representation. -/
theorem continuous_unitaryModel : Continuous (unitaryModel d) :=
  (monomialScale d).continuous_congr (continuous_symPowerModel d)

/-- **The unitary model is unitary**: the rescaled standard inner product is a multiple of the
Bombieri–Weyl form, which substitution by a unitary matrix preserves. -/
theorem isUnitary_unitaryModel : (unitaryModel d).IsUnitary :=
  (ContRepresentation.isUnitary_iff_norm_map _).2 fun g ↦
    (LinearMap.norm_map_iff_inner_map_map (unitaryModel d g)).2 fun x y ↦ by
      rw [unitaryModel_apply, unitaryModel_apply, inner_monomialScale_monomialScale,
        toBinaryForm_symPowerModel, toBinaryForm_symPowerModel,
        polynomialForm_polynomialAction_polynomialAction
          (Matrix.mem_specialUnitaryGroup_iff.1 g.property).1,
        ← inner_monomialScale_monomialScale, ContinuousLinearEquiv.apply_symm_apply,
        ContinuousLinearEquiv.apply_symm_apply]

/-- The character of the unitary model of spin `d / 2` is the character of `Symᵈ(ℂ²)`: the
transport by `monomialScale d` does not change the trace. -/
@[simp]
theorem character_unitaryModel :
    ContRepresentation.character (unitaryModel d) (continuous_unitaryModel d) =
      symPowerCharacter d := by
  simp only [unitaryModel, ContinuousLinearEquiv.character_congr, character_symPowerModel]

/-- The unitary model is irreducible, being a transport of `Symᵈ(ℂ²)`. -/
theorem isIrreducible_unitaryModel : (unitaryModel d).toRepresentation.IsIrreducible :=
  (monomialScale d).isIrreducible_congr (isIrreducible_symPowerModel d)

/-- **The torus is diagonal in the unitary model**: `diag(e^{iθ}, e^{-iθ})` multiplies the `i`-th
basis vector by `e^{2imθ}`, with `m = i - d / 2` the magnetic quantum number. -/
theorem unitaryModel_torusExp_single (θ : ℝ) (i : Fin (d + 1)) :
    unitaryModel d (torusExp θ) (EuclideanSpace.single i 1) =
      Complex.exp (2 * magneticWeight d i * θ * Complex.I) • EuclideanSpace.single i 1 := by
  have hz : (Circle.exp θ : ℂ) ^ weight d i =
      Complex.exp (2 * magneticWeight d i * θ * Complex.I) := by
    have hw : ((weight d i : ℤ) : ℂ) = ((2 * magneticWeight d i : ℝ) : ℂ) := by
      rw [two_mul_magneticWeight, Complex.ofReal_intCast]
    rw [Circle.coe_exp, ← Complex.exp_intCast_mul, hw]
    push_cast
    congr 1
    ring
  have hmodel : symPowerModel d (torusExp θ) (EuclideanSpace.single i 1) =
      (Circle.exp θ : ℂ) ^ weight d i • EuclideanSpace.single i 1 := by
    rw [symPowerModel_apply, weightEquiv_symm_single, torusExp_def,
      symPower_torusHom_weightBasis, map_smul, weightEquiv_weightBasis]
  have hn : (monomialNorm d i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (monomialNorm_pos d i).ne'
  rw [unitaryModel_apply, monomialScale_symm_single, map_smul, hmodel, smul_smul, map_smul,
    monomialScale_single, smul_smul, ← hz]
  congr 1
  field_simp

/-- `exp (2 m π i) = (-1)^d` for the magnetic quantum number `m = i - d / 2`. -/
theorem exp_two_mul_magneticWeight_mul_pi_mul_I (i : Fin (d + 1)) :
    Complex.exp (2 * magneticWeight d i * Real.pi * Complex.I) = (-1) ^ d := by
  have h : (2 * magneticWeight d i * Real.pi * Complex.I : ℂ) =
      (i : ℕ) * (2 * Real.pi * Complex.I) - d * (Real.pi * Complex.I) := by
    rw [magneticWeight_def]
    push_cast
    ring
  rw [h, Complex.exp_sub, Complex.exp_natCast_mul, Complex.exp_natCast_mul]
  simp [Complex.exp_two_pi_mul_I, Complex.exp_pi_mul_I, ← inv_pow]

/-- `torusExp π = -1` acts on the unitary model of spin `d / 2` as the scalar `(-1)^d`. -/
theorem unitaryModel_torusExp_pi :
    unitaryModel d (torusExp Real.pi) = ((-1 : ℂ) ^ d) • ContinuousLinearMap.id ℂ _ := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun _ ℂ).toBasis.ext fun k ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply,
    ContinuousLinearMap.coe_coe, smul_apply, ContinuousLinearMap.id_apply,
    unitaryModel_torusExp_single, exp_two_mul_magneticWeight_mul_pi_mul_I]

/-- **The unitary model of `Symᵈ(ℂ²)` as a chosen model** of an irreducible unitary
representation, of dimension `d + 1`. The definition is exposed so that the carrier
`EuclideanSpace ℂ (Fin (irrepModel d).dim)` unfolds to `EuclideanSpace ℂ (Fin (d + 1))`. -/
@[expose] noncomputable def irrepModel : IrrepModel ℂ SU2 where
  dim := d + 1
  rep := unitaryModel d
  continuous_rep := continuous_unitaryModel d
  isUnitary := isUnitary_unitaryModel d
  isIrreducible := isIrreducible_unitaryModel d

@[simp]
theorem irrepModel_dim : (irrepModel d).dim = d + 1 := (rfl)

@[simp]
theorem irrepModel_rep : (irrepModel d).rep = unitaryModel d := (rfl)

-- Rewrite before unfolding the skeleton so the dependent representation projections match.
/-- The character of the skeleton member `irrepModel d` is the character of `Symᵈ(ℂ²)`. -/
theorem character_irrepModel :
    ContRepresentation.character (irrepModel d).rep (irrepModel d).continuous_rep =
      symPowerCharacter d :=
  character_unitaryModel d

/-- **The unitary dual of `SU(2)`.** The unitary models `irrepModel d`, `d : ℕ`, are pairwise
inequivalent, and every continuous unitary irreducible representation of `SU(2)` on a standard
model space is carried onto one of them by a linear isometry equivalence. -/
theorem isIrrepSkeleton_irrepModel : IsIrrepSkeleton irrepModel where
  pairwise_isEmpty_equiv d e hde := ⟨fun f ↦ hde <| by
    have := f.toContinuousLinearEquiv.toLinearEquiv.finrank_eq
    rw [finrank_euclideanSpace_fin, finrank_euclideanSpace_fin] at this
    simpa using this⟩
  exists_unitarilyEquivalent n π hπ hu hirr := by
    -- `π` is algebraically equivalent to some `Symᵈ(ℂ²)`, hence to its unitary model, and an
    -- equivalence of unitary irreducibles can be taken unitary by Schur's lemma
    obtain ⟨d, ⟨f⟩⟩ := exists_nonempty_equiv_symPower π hπ hirr
    obtain ⟨ψ⟩ := ContRepresentation.nonempty_equiv_iff.1
      ⟨(symPowerModel d).congrEquiv (monomialScale d)⟩
    obtain ⟨χ⟩ := (ContRepresentation.nonempty_equiv_iff (π := π) (ρ := unitaryModel d)).2
      ⟨(f.symm.trans (symPowerModelEquiv d)).trans ψ⟩
    exact ⟨d, ContRepresentation.unitarilyEquivalent_of_equiv hu
      (isUnitary_unitaryModel d) hirr χ⟩

end SU2

end TauCeti
