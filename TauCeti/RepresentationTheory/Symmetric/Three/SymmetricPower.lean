/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots
public import TauCeti.LinearAlgebra.SymmetricPower.Basis
public import TauCeti.RepresentationTheory.LinearCharacter.Basic
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Standard
public import TauCeti.RepresentationTheory.SymmetricPower
public import TauCeti.RepresentationTheory.Symmetric.Three.Eigenvector
import TauCeti.Algebra.MonoidAlgebra.Basic
import TauCeti.GroupTheory.Perm.Fin
import TauCeti.LinearAlgebra.LinearMap.Range
import TauCeti.LinearAlgebra.SymmetricPower.Coordinates
import TauCeti.RepresentationTheory.Intertwining

/-!
# Symmetric powers of the standard representation of `S₃`

The symmetric group `S₃` acts on `V₃ = {(z₀, z₁, z₂) : z₀ + z₁ + z₂ = 0}` by
`(g · z)ᵢ = z_{g⁻¹(i)}`; this is `TauCeti.standardRepresentation k (Fin 3)`. Let `ω` be a primitive
cube root of unity in the field `k`, for instance `ω = exp(2πi/3)` in `ℂ`
(`Complex.isPrimitiveRoot_exp`), and let `σ = (0 1)` and `τ = (0 1 2) = finRotate 3`. The vectors

`α = (1, ω, ω²)` and `β = (ω, 1, ω²)`

form a basis of `V₃` in which `τ` is diagonal and `σ` is a permutation:

`τ α = ω² α`, `τ β = ω β`, `σ α = β`, `σ β = α`.

In terms of the eigenvectors `v_ζ = δ₀ + ζ² δ₁ + ζ δ₂` of `τ`
(`TauCeti.symmetricGroupThreeEigenvector`, with `τ v_ζ = ζ v_ζ`), these are `α = v_{ω²}` and
`β = ω v_ω`.

On the symmetric powers this gives the monomial bases `α², αβ, β²` of `Sym² V₃` and
`α³, α²β, αβ², β³` of `Sym³ V₃`, and the explicit equivariant isomorphisms

`1 ⊕ V₃ ≃ Sym² V₃`, `(1, α, β) ↦ (αβ, β², α²)`,

`1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃`, `(1, 1, α, β) ↦ (α³ + β³, α³ - β³, α²β, αβ²)`.

The first factors through the permutation module. Over **any commutative ring**, coordinatewise
multiplication identifies `Sym² V₃` with the permutation module: the inverse takes `eᵢ` to
`(eᵢ - eⱼ)(eᵢ - eₖ)` for the other two indices `j, k`. Only the splitting into the constant
line and `V₃` needs `3` to be a unit. The second isomorphism needs `2 ≠ 0` in `k`, to recover
`α³` and `β³` from `α³ ± β³`; we check it on the generators `σ` and `τ`.

In the class order identity, transposition, `3`-cycle, the characters are computed in
`TauCeti/RepresentationTheory/Symmetric/Three/Character.lean` over every commutative ring, without
a cube root of unity. Over the same rings, the trivial, sign and standard characters give the rows
of the dihedral table in the class order identity, `3`-cycle, transposition.

## Main definitions

* `TauCeti.symmetricGroupThreeAlpha`, `TauCeti.symmetricGroupThreeBeta`: the vectors `α` and `β`.
* `TauCeti.symmetricGroupThreeBasis`: the basis `α, β` of the standard module.
* `TauCeti.symmetricGroupThreeSymSqEquivOfMulAction`: the permutation model of `Sym² V₃`.
* `TauCeti.symmetricGroupThreeSymSqEquiv`: the equivariant isomorphism `1 ⊕ V₃ ≃ Sym² V₃`.
* `TauCeti.symmetricGroupThreeSymCubeEquiv`: the equivariant isomorphism
  `1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃`.

## Main results

* `TauCeti.standardRepresentation_finRotate_symmetricGroupThreeAlpha` and its three companions:
  the action of `τ` and `σ` on `α` and `β`.
* `TauCeti.symmetricPower_two_finRotate_tprod_symmetricGroupThreeAlpha` and its two companions:
  on the monomial basis `α², β², αβ` of `Sym² V₃` the eigenvalues of `τ` are `ω, ω², 1`.
* `TauCeti.symmetricGroupThreeSymSqEquivOfMulAction_symm_single_one`: the inverse permutation
  model on the standard basis.
* `TauCeti.symmetricGroupThreeSymSqEquivOfMulAction_symmetricGroupThreeSymSqEquiv`: the
  normalized splitting in permutation coordinates.
* `TauCeti.symmetricGroupThreeSymSqEquiv_apply_one_zero`,
  `TauCeti.symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha` and their companions: the two
  isomorphisms and their inverses on the generators and on the monomials.

## References

* W. Fulton and J. Harris, *Representation Theory: A First Course*, Springer GTM 129 (1991),
  §1.3 and §2.1.
-/

public section

open MonoidAlgebra Module
open scoped TensorProduct

namespace TauCeti

section Eigenbasis

variable {k : Type*} [Field k] {ω : k}

/-! ### The eigenbasis of the standard module -/

/-- **The vector `α = (1, ω, ω²)` of the standard module of `S₃`**: the eigenvector
`v_{ω²} = δ₀ + ω⁴ δ₁ + ω² δ₂` of `τ = (0 1 2)` for the eigenvalue `ω²`. -/
noncomputable def symmetricGroupThreeAlpha (hω : IsPrimitiveRoot ω 3) :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  symmetricGroupThreeEigenvector (hω.pow_of_coprime 2 (by norm_num))

/-- **The vector `β = (ω, 1, ω²)` of the standard module of `S₃`**: the multiple `ω v_ω` of the
eigenvector `v_ω = δ₀ + ω² δ₁ + ω δ₂` of `τ = (0 1 2)`, which is the image of `α` under the
transposition `(0 1)`. -/
noncomputable def symmetricGroupThreeBeta (hω : IsPrimitiveRoot ω 3) :
    (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  ω • symmetricGroupThreeEigenvector hω

variable (hω : IsPrimitiveRoot ω 3)

/-- The coordinates of `α`. -/
@[simp]
theorem coe_symmetricGroupThreeAlpha :
    (symmetricGroupThreeAlpha hω : MonoidAlgebra k (Fin 3)) =
      single 0 1 + ω • single 1 1 + ω ^ 2 • single 2 1 := by
  rw [symmetricGroupThreeAlpha, coe_symmetricGroupThreeEigenvector, ← pow_mul,
    show ω ^ (2 * 2) = ω by rw [show 2 * 2 = 3 + 1 by rfl, pow_succ, hω.pow_eq_one, one_mul]]

/-- The coordinates of `β`. -/
@[simp]
theorem coe_symmetricGroupThreeBeta :
    (symmetricGroupThreeBeta hω : MonoidAlgebra k (Fin 3)) =
      ω • single 0 1 + single 1 1 + ω ^ 2 • single 2 1 := by
  rw [symmetricGroupThreeBeta, Submodule.coe_smul, coe_symmetricGroupThreeEigenvector]
  linear_combination (norm := module) hω.pow_eq_one • (single 1 1 : MonoidAlgebra k (Fin 3))

/-- **`τ α = ω² α`.** -/
@[simp]
theorem standardRepresentation_finRotate_symmetricGroupThreeAlpha :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeAlpha hω) =
      ω ^ 2 • symmetricGroupThreeAlpha hω :=
  standardRepresentation_finRotate_symmetricGroupThreeEigenvector _

/-- **`τ β = ω β`.** -/
@[simp]
theorem standardRepresentation_finRotate_symmetricGroupThreeBeta :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeBeta hω) =
      ω • symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeBeta, map_smul,
    standardRepresentation_finRotate_symmetricGroupThreeEigenvector]

/-- **`σ α = β`.** -/
@[simp]
theorem standardRepresentation_swap_symmetricGroupThreeAlpha :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) (symmetricGroupThreeAlpha hω) =
      symmetricGroupThreeBeta hω := by
  rw [← toRepresentation_augmentationSubrepresentation,
    Subrepresentation.toRepresentation_apply_coe]
  simp only [coe_symmetricGroupThreeAlpha, coe_symmetricGroupThreeBeta, map_add, map_smul,
    Representation.ofMulAction_single, Equiv.Perm.smul_def, Equiv.swap_apply_left,
    Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne, ne_eq, Fin.reduceEq, not_false_eq_true]
  abel

/-- **`σ β = α`.** -/
@[simp]
theorem standardRepresentation_swap_symmetricGroupThreeBeta :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) (symmetricGroupThreeBeta hω) =
      symmetricGroupThreeAlpha hω := by
  simpa using (standardRepresentation k (Fin 3)).inv_self_apply (Equiv.swap 0 1)
    (symmetricGroupThreeAlpha hω)

/-- The vectors `α` and `β` are linearly independent: they are multiples of the eigenvectors
`v_{ω²}` and `v_ω` of `τ` for the distinct eigenvalues `ω²` and `ω`. -/
private theorem linearIndependent_symmetricGroupThreeAlpha_beta :
    LinearIndependent k ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] := by
  have hne : ω ^ 2 ≠ ω := fun h => hω.ne_one (by norm_num) <|
    (mul_right_inj' (hω.ne_zero (by norm_num))).mp (by rw [← sq, h, mul_one])
  have h := (linearIndependent_symmetricGroupThreeEigenvector
    (hω.pow_of_coprime 2 (by norm_num)) hω hne).units_smul ![1, (hω.isUnit (by norm_num)).unit]
  convert h using 1
  ext i : 1
  fin_cases i <;> simp [symmetricGroupThreeAlpha, symmetricGroupThreeBeta, Units.smul_def]

/-- **The basis `α, β` of the standard module of `S₃`**, in which `τ = (0 1 2)` is diagonal with
eigenvalues `ω², ω` and `σ = (0 1)` exchanges the two vectors. -/
noncomputable def symmetricGroupThreeBasis :
    Basis (Fin 2) k (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  basisOfLinearIndependentOfCardEqFinrank (linearIndependent_symmetricGroupThreeAlpha_beta hω)
    (by rw [finrank_augmentationSubrepresentation]; simp)

/-- The first basis vector is `α`. -/
@[simp]
theorem symmetricGroupThreeBasis_zero :
    symmetricGroupThreeBasis hω 0 = symmetricGroupThreeAlpha hω := by
  simp [symmetricGroupThreeBasis]

/-- The second basis vector is `β`. -/
@[simp]
theorem symmetricGroupThreeBasis_one :
    symmetricGroupThreeBasis hω 1 = symmetricGroupThreeBeta hω := by
  simp [symmetricGroupThreeBasis]

/-- `τ` is diagonal in the basis `α, β`, with eigenvalues `ω², ω`. -/
private theorem standardRepresentation_finRotate_symmetricGroupThreeBasis (i : Fin 2) :
    standardRepresentation k (Fin 3) (finRotate 3) (symmetricGroupThreeBasis hω i) =
      ![ω ^ 2, ω] i • symmetricGroupThreeBasis hω i := by
  fin_cases i <;> simp

/-- `σ` exchanges the two vectors of the basis `α, β`. -/
private theorem standardRepresentation_swap_symmetricGroupThreeBasis (i : Fin 2) :
    standardRepresentation k (Fin 3) (Equiv.swap 0 1) (symmetricGroupThreeBasis hω i) =
      symmetricGroupThreeBasis hω (Equiv.swap 0 1 i) := by
  fin_cases i <;> simp

/-- The basis `α, β` lists `α` and then `β`. -/
theorem coe_symmetricGroupThreeBasis :
    ⇑(symmetricGroupThreeBasis hω) =
      ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] := by
  ext i : 1
  fin_cases i <;> simp

end Eigenbasis

/-! ### The monomial bases of the symmetric powers -/

variable {k : Type*} [Field k] {ω : k} (hω : IsPrimitiveRoot ω 3)

/-- The monomial basis vector of `Symⁿ V₃` indexed by the unordered tuple `Sym.ofFn p` is the
pure symmetric tensor of the basis vectors listed by `p`. -/
private theorem symmetricPower_symmetricGroupThreeBasis_ofFn {n : ℕ} {p : Fin n → Fin 2}
    {m : Fin n → (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule}
    (hm : ∀ i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] (p i) = m i) :
    (symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p) = ⨂ₛ[k] i, m i := by
  rw [Module.Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
    coe_symmetricGroupThreeBasis]
  exact congrArg _ (funext hm)

/-- `τ` acts on the monomial basis vector of `Symⁿ V₃` indexed by `Sym.ofFn p` by the product of
the eigenvalues `ω², ω` listed by `p`. -/
private theorem symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn {n : ℕ}
    (p : Fin n → Fin 2) {c : k} (hc : ∏ i, ![ω ^ 2, ω] (p i) = c) :
    (standardRepresentation k (Fin 3)).symmetricPower n (finRotate 3)
        ((symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p)) =
      c • (symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p) := by
  rw [Basis.symmetricPower_apply, SymmetricPower.tprodOfSym_ofFn,
    Representation.symmetricPower_apply_tprod_of_apply_eq_smul _
      fun i => standardRepresentation_finRotate_symmetricGroupThreeBasis hω (p i), hc]

/-- `σ` sends the monomial basis vector of `Symⁿ V₃` indexed by `Sym.ofFn p` to the one indexed
by `Sym.ofFn q`, for any `q` listing the indices of `p` with `α` and `β` exchanged. -/
private theorem symmetricPower_swap_symmetricGroupThreeBasis_ofFn {n : ℕ}
    (p q : Fin n → Fin 2)
    (hq : (↑(List.ofFn (Equiv.swap 0 1 ∘ p)) : Multiset (Fin 2)) = ↑(List.ofFn q)) :
    (standardRepresentation k (Fin 3)).symmetricPower n (Equiv.swap 0 1)
        ((symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn p)) =
      (symmetricGroupThreeBasis hω).symmetricPower n (Sym.ofFn q) := by
  rw [Representation.symmetricPower_apply,
    (symmetricGroupThreeBasis hω).map_symmetricPower_apply_eq_symmetricPower_map _ _ _
      (standardRepresentation_swap_symmetricGroupThreeBasis hω), Sym.map_ofFn]
  congr 1
  rwa [← Sym.coe_inj, Sym.coe_ofFn, Sym.coe_ofFn]

/-- **`τ α² = ω α²`**: the first eigenvalue of `τ` on the monomial basis `α², β², αβ` of
`Sym² V₃`. -/
theorem symmetricPower_two_finRotate_tprod_symmetricGroupThreeAlpha :
    (standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)
        (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω) =
      ω • (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω) := by
  rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := fun _ => ω ^ 2)
    fun _ => by simp]
  congr 1
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  linear_combination ω * hω.pow_eq_one

/-- **`τ β² = ω² β²`**: the second eigenvalue of `τ` on the monomial basis `α², β², αβ` of
`Sym² V₃`. -/
theorem symmetricPower_two_finRotate_tprod_symmetricGroupThreeBeta :
    (standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)
        (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω) =
      ω ^ 2 • (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω) := by
  rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := fun _ => ω)
    fun _ => by simp]
  simp

/-- **`τ (αβ) = αβ`**: the third eigenvalue of `τ` on the monomial basis `α², β², αβ` of
`Sym² V₃` is `1`. -/
theorem symmetricPower_two_finRotate_tprod_symmetricGroupThreeAlpha_beta :
    (standardRepresentation k (Fin 3)).symmetricPower 2 (finRotate 3)
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i := by
  rw [Representation.symmetricPower_apply_tprod_of_apply_eq_smul _ (c := ![ω ^ 2, ω])
    fun i => by fin_cases i <;> simp]
  simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [← pow_succ, hω.pow_eq_one, one_smul]

/-! ### The symmetric square as a permutation module -/

section Permutation

variable (R : Type*)

/-- Read the three diagonal coordinates after mapping into the symmetric square of `R[Fin 3]`. -/
private noncomputable def symSqCoordMul [CommSemiring R] :
    Sym[R]^2 (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule →ₗ[R]
      MonoidAlgebra R (Fin 3) :=
  (MonoidAlgebra.coeffFunLinearEquiv R).symm.toLinearMap ∘ₗ LinearMap.pi fun i =>
    ((MonoidAlgebra.basis (Fin 3) R).symmetricPower 2).coord (Sym.ofFn fun _ => i) ∘ₗ
      SymmetricPower.map (augmentationSubrepresentation R (Equiv.Perm (Fin 3))
        (Fin 3)).toSubmodule.subtype

private theorem coeff_symSqCoordMul_tprod [CommSemiring R]
    (v : Fin 2 → (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    (i : Fin 3) :
    (symSqCoordMul R (⨂ₛ[R] j, v j)).coeff i =
      (v 0 : MonoidAlgebra R (Fin 3)).coeff i * (v 1 : MonoidAlgebra R (Fin 3)).coeff i := by
  simp [symSqCoordMul, Basis.coord_apply, Fin.prod_univ_two]

variable [CommRing R]

private theorem symSqCoordMul_tprod_single_sub_single (i : Fin 3) :
    symSqCoordMul R (⨂ₛ[R] j : Fin 2,
      (⟨single i 1 - single (i.succAbove j) 1,
        single_sub_single_mem_augmentationSubrepresentation _ _⟩ :
        (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)) =
      single i 1 := by
  ext x
  rw [coeff_symSqCoordMul_tprod]
  by_cases h : x = i
  · simp [h]
  obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
  fin_cases j <;> simp

private theorem symSqCoordMul_bijective : Function.Bijective (symSqCoordMul R) := by
  refine OrzechProperty.bijective_of_surjective_of_finrank_le (symSqCoordMul R) ?_ ?_
  · refine LinearMap.surjective_of_span_range_eq_top _ (MonoidAlgebra.basis (Fin 3) R).span_eq
      fun i => ?_
    rw [MonoidAlgebra.basis_apply]
    exact ⟨_, symSqCoordMul_tprod_single_sub_single R i⟩
  · cases subsingleton_or_nontrivial R
    · simp
    rw [SymmetricPower.finrank_eq, finrank_augmentationSubrepresentation,
      finrank_eq_card_basis (MonoidAlgebra.basis (Fin 3) R)]
    simp [Nat.multichoose_eq]

/-- **`Sym² V₃` is the three-point permutation representation.** The map multiplies coordinates
and so commutes with every permutation. Neither `2` nor `3` need be units in `R`. -/
noncomputable def symmetricGroupThreeSymSqEquivOfMulAction :
    ((standardRepresentation R (Fin 3)).symmetricPower 2).Equiv
      (Representation.ofMulAction R (Equiv.Perm (Fin 3)) (Fin 3)) :=
  .mk (LinearEquiv.ofBijective (symSqCoordMul R) (symSqCoordMul_bijective R)) fun g => by
    refine SymmetricPower.ext fun v => ?_
    ext i
    simp [coeff_symSqCoordMul_tprod]

/-- On a pure symmetric tensor, multiply the two coefficients at each point. -/
@[simp]
theorem coeff_symmetricGroupThreeSymSqEquivOfMulAction_tprod
    (v : Fin 2 → (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    (i : Fin 3) :
    (symmetricGroupThreeSymSqEquivOfMulAction R (⨂ₛ[R] j, v j)).coeff i =
      (v 0 : MonoidAlgebra R (Fin 3)).coeff i * (v 1 : MonoidAlgebra R (Fin 3)).coeff i :=
  coeff_symSqCoordMul_tprod R v i

/-- The inverse takes `eᵢ` to the symmetric product of the differences `eᵢ - eⱼ` for the two
other points `j`, enumerated by `i.succAbove`. -/
@[simp]
theorem symmetricGroupThreeSymSqEquivOfMulAction_symm_single_one (i : Fin 3) :
    (symmetricGroupThreeSymSqEquivOfMulAction R).symm (single i 1) =
      ⨂ₛ[R] j : Fin 2, (⟨single i 1 - single (i.succAbove j) 1,
        single_sub_single_mem_augmentationSubrepresentation _ _⟩ :
        (augmentationSubrepresentation R (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :=
  (symmetricGroupThreeSymSqEquivOfMulAction R).toLinearEquiv.symm_apply_eq.mpr
    (symSqCoordMul_tprod_single_sub_single R i).symm

end Permutation

/-! ### The normalized splitting `1 ⊕ V₃ ≃ Sym² V₃` -/

/-- **`1 ⊕ V₃ ≃ Sym² V₃`.** The equivariant isomorphism from the sum of the trivial and the
standard representation of `S₃` to the symmetric square of the standard representation, sending
the generator `1` of the trivial line to `αβ`, and `α` and `β` to `β²` and `α²`. Coordinatewise
multiplication takes these three monomials to `ω` times the constant vector, `ω² α` and `ω² β`,
respectively, so we scale the two summands before inverting the permutation model. -/
noncomputable def symmetricGroupThreeSymSqEquiv :
    ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
      (standardRepresentation k (Fin 3))).Equiv
      ((standardRepresentation k (Fin 3)).symmetricPower 2) := by
  have h3 : IsUnit (Fintype.card (Fin 3) : k) := by
    rw [Fintype.card_fin]
    exact hω.neZero'.out.isUnit
  refine Representation.Equiv.trans ?_
    ((ofMulActionEquivProdAugmentation k (Equiv.Perm (Fin 3)) (Fin 3) h3).symm.trans
      (symmetricGroupThreeSymSqEquivOfMulAction k).symm)
  have hω0 := hω.ne_zero (by decide)
  refine .mk ((LinearEquiv.smulOfNeZero k k ω hω0).prodCongr
    (LinearEquiv.smulOfNeZero k _ (ω ^ 2) (pow_ne_zero _ hω0))) fun g => ?_
  refine LinearMap.ext fun v => ?_
  simp [Representation.prod_apply_apply]

/-- In permutation coordinates the normalized splitting scales the constant part by `ω` and
the sum-zero part by `ω²`. -/
@[simp]
theorem symmetricGroupThreeSymSqEquivOfMulAction_symmetricGroupThreeSymSqEquiv
    (v : k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symmetricGroupThreeSymSqEquivOfMulAction k (symmetricGroupThreeSymSqEquiv hω v) =
      (ω * v.1) • permutationSum k (Fin 3) + ω ^ 2 • (v.2 : MonoidAlgebra k (Fin 3)) := by
  simp [symmetricGroupThreeSymSqEquiv]

/-- **`1 ↦ αβ`.** -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_apply_one_zero :
    symmetricGroupThreeSymSqEquiv hω (1, 0) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i := by
  apply EquivLike.injective (symmetricGroupThreeSymSqEquivOfMulAction k)
  ext i
  fin_cases i <;> simp
  linear_combination -ω * hω.pow_eq_one

/-- **`α ↦ β²`.** -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_apply_zero_alpha :
    symmetricGroupThreeSymSqEquiv hω (0, symmetricGroupThreeAlpha hω) =
      ⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω := by
  apply EquivLike.injective (symmetricGroupThreeSymSqEquivOfMulAction k)
  ext i
  fin_cases i <;> simp [sq]
  linear_combination hω.pow_eq_one

/-- **`β ↦ α²`.** -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_apply_zero_beta :
    symmetricGroupThreeSymSqEquiv hω (0, symmetricGroupThreeBeta hω) =
      ⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω := by
  simpa [Representation.prod_apply_apply] using
    (symmetricGroupThreeSymSqEquiv hω).toIntertwiningMap.isIntertwining _ _
      (Equiv.swap 0 1) (0, symmetricGroupThreeAlpha hω)

/-- The inverse of `1 ⊕ V₃ ≃ Sym² V₃` sends `αβ` to the generator `1` of the trivial line. -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_symm_tprod_alpha_beta :
    (symmetricGroupThreeSymSqEquiv hω).symm
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω] i) = (1, 0) := by
  rw [← symmetricGroupThreeSymSqEquiv_apply_one_zero, Representation.Equiv.symm_apply_apply]

/-- The inverse of `1 ⊕ V₃ ≃ Sym² V₃` sends `α²` to `β`. -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_symm_tprod_alpha :
    (symmetricGroupThreeSymSqEquiv hω).symm (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeAlpha hω) =
      (0, symmetricGroupThreeBeta hω) := by
  rw [← symmetricGroupThreeSymSqEquiv_apply_zero_beta, Representation.Equiv.symm_apply_apply]

/-- The inverse of `1 ⊕ V₃ ≃ Sym² V₃` sends `β²` to `α`. -/
@[simp]
theorem symmetricGroupThreeSymSqEquiv_symm_tprod_beta :
    (symmetricGroupThreeSymSqEquiv hω).symm (⨂ₛ[k] _ : Fin 2, symmetricGroupThreeBeta hω) =
      (0, symmetricGroupThreeAlpha hω) := by
  rw [← symmetricGroupThreeSymSqEquiv_apply_zero_alpha, Representation.Equiv.symm_apply_apply]

/-! ### The symmetric cube: `1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃` -/

/-- The linear map `1 ⊕ sgn ⊕ V₃ → Sym³ V₃` sending the generators of the trivial and sign lines to
`α³ + β³` and `α³ - β³`, and `α` and `β` to `α²β` and `αβ²`. -/
private noncomputable def symCubeMap :
    k × k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule →ₗ[k]
      Sym[k]^3 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule :=
  (LinearMap.toSpanSingleton k _
      ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) +
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]))).coprod
    ((LinearMap.toSpanSingleton k _
      ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) -
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]))).coprod
      ((symmetricGroupThreeBasis hω).constr k
        ![(symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 1]),
          (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 1, 1])]))

private theorem symCubeMap_trivial (c : k) :
    symCubeMap hω (c, 0) =
      c • ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) +
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1])) := by
  simp [symCubeMap]

private theorem symCubeMap_sign (c : k) :
    symCubeMap hω (0, c, 0) =
      c • ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) -
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1])) := by
  simp [symCubeMap]

private theorem symCubeMap_zero_smul (c : k)
    (v : (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symCubeMap hω (0, 0, c • v) = c • symCubeMap hω (0, 0, v) := by
  rw [← map_smul, Prod.smul_mk, Prod.smul_mk, smul_zero]

private theorem symCubeMap_alpha :
    symCubeMap hω (0, 0, symmetricGroupThreeAlpha hω) =
      (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 1]) := by
  simp [symCubeMap, ← symmetricGroupThreeBasis_zero hω, -symmetricGroupThreeBasis_zero]

private theorem symCubeMap_beta :
    symCubeMap hω (0, 0, symmetricGroupThreeBeta hω) =
      (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 1, 1]) := by
  simp [symCubeMap, ← symmetricGroupThreeBasis_one hω, -symmetricGroupThreeBasis_one]

/-- `α³` and `β³` are the images of `(1/2, 1/2, 0)` and `(1/2, -1/2, 0)`: half the sum and half
the difference of `α³ + β³` and `α³ - β³`. -/
private theorem symCubeMap_inv_two (h2 : (2 : k) ≠ 0) :
    symCubeMap hω (2⁻¹, 2⁻¹, 0) =
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) ∧
      symCubeMap hω (2⁻¹, -2⁻¹, 0) =
        (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]) := by
  have hsplit (a b : k) :
      symCubeMap hω (a, b, 0) = symCubeMap hω (a, 0) + symCubeMap hω (0, b, 0) := by
    rw [← map_add]
    simp
  -- The identities `x = (x + y) / 2 + (x - y) / 2` and `y = (x + y) / 2 - (x - y) / 2`, stated in
  -- an arbitrary vector space so that they are not elaborated against the additive monoid
  -- structure of the symmetric power.
  have hhalf : ∀ {W : Type _} [AddCommGroup W] [Module k W] (x y : W),
      (2 : k)⁻¹ • (x + y) + (2 : k)⁻¹ • (x - y) = x ∧
        (2 : k)⁻¹ • (x + y) + (-(2 : k)⁻¹) • (x - y) = y := by
    intro W _ _ x y
    constructor
    · rw [← smul_add, show x + y + (x - y) = (2 : k) • x by rw [two_smul]; abel,
        inv_smul_smul₀ h2]
    · rw [neg_smul, ← sub_eq_add_neg, ← smul_sub,
        show x + y - (x - y) = (2 : k) • y by rw [two_smul]; abel, inv_smul_smul₀ h2]
  have h := hhalf
    (W := Sym[k]^3 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]))
    ((symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]))
  constructor <;> rw [hsplit, symCubeMap_trivial, symCubeMap_sign]
  exacts [h.1, h.2]

private theorem symCubeMap_surjective (h2 : (2 : k) ≠ 0) : Function.Surjective (symCubeMap hω) := by
  rw [← LinearMap.range_eq_top, eq_top_iff,
    ← ((symmetricGroupThreeBasis hω).symmetricPower 3).span_eq, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  rcases Sym.fin_two_three_cases s with rfl | rfl | rfl | rfl
  · exact ⟨_, (symCubeMap_inv_two hω h2).1⟩
  · exact ⟨(0, 0, symmetricGroupThreeAlpha hω), symCubeMap_alpha hω⟩
  · exact ⟨(0, 0, symmetricGroupThreeBeta hω), symCubeMap_beta hω⟩
  · exact ⟨_, (symCubeMap_inv_two hω h2).2⟩

private theorem symCubeMap_bijective (h2 : (2 : k) ≠ 0) : Function.Bijective (symCubeMap hω) := by
  -- Name the codomain to keep the additive monoid and group structures on `Sym³` aligned.
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (V₂ := Sym[k]^3 (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule)
    ?_ (f := symCubeMap hω)).2 (symCubeMap_surjective hω h2), symCubeMap_surjective hω h2⟩
  rw [Module.finrank_prod, Module.finrank_prod, SymmetricPower.finrank_eq,
    finrank_augmentationSubrepresentation]
  simp [Nat.multichoose_eq]

/-- The sign of `τ = (0 1 2)` is `1`. -/
private theorem coe_signLinearCharacter_finRotate :
    ((signLinearCharacter k (Fin 3) (finRotate 3) : kˣ) : k) = 1 := by
  rw [coe_signLinearCharacter_apply, sign_finRotate]
  norm_num

/-- The sign of `σ = (0 1)` is `-1`. -/
private theorem coe_signLinearCharacter_swap :
    ((signLinearCharacter k (Fin 3) (Equiv.swap 0 1) : kˣ) : k) = -1 := by
  rw [signLinearCharacter_swap (by decide), Units.val_neg, Units.val_one]

/-- `symCubeMap` commutes with `τ` and with `σ`. -/
private theorem symCubeMap_comp {g : Equiv.Perm (Fin 3)}
    (hg : g = finRotate 3 ∨ g = Equiv.swap 0 1) :
    symCubeMap hω ∘ₗ ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
        ((Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).prod
          (standardRepresentation k (Fin 3)))) g =
      (standardRepresentation k (Fin 3)).symmetricPower 3 g ∘ₗ symCubeMap hω := by
  have h3 := hω.pow_eq_one
  have τ000 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 0, 0]
    (c := 1) (by simp [Fin.prod_univ_three]; linear_combination (ω ^ 3 + 1) * h3)
  have τ111 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![1, 1, 1]
    (c := 1) (by simp [Fin.prod_univ_three]; linear_combination h3)
  have τ001 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 0, 1]
    (c := ω ^ 2) (by simp [Fin.prod_univ_three]; linear_combination ω ^ 2 * h3)
  have τ011 := symmetricPower_finRotate_symmetricGroupThreeBasis_ofFn hω ![0, 1, 1]
    (c := ω) (by simp [Fin.prod_univ_three]; linear_combination ω * h3)
  have σ000 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 0, 0] ![1, 1, 1]
    (by decide)
  have σ111 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![1, 1, 1] ![0, 0, 0]
    (by decide)
  have σ001 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 0, 1] ![0, 1, 1]
    (by decide)
  have σ011 := symmetricPower_swap_symmetricGroupThreeBasis_ofFn hω ![0, 1, 1] ![0, 0, 1]
    (by decide)
  refine LinearMap.prod_ext (LinearMap.ext_ring ?_) (LinearMap.prod_ext (LinearMap.ext_ring ?_)
    ((symmetricGroupThreeBasis hω).ext fun i => ?_))
  · rcases hg with rfl | rfl <;>
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, Representation.prod_apply_apply,
        Representation.trivial_apply, map_zero, symCubeMap_trivial, one_smul, map_add, τ000,
        τ111, σ000, σ111]
    exact add_comm _ _
  · rcases hg with rfl | rfl <;>
      simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply,
        Representation.prod_apply_apply, Representation.ofLinearCharacter_apply,
        coe_signLinearCharacter_finRotate, coe_signLinearCharacter_swap, map_zero,
        symCubeMap_sign, mul_one, one_smul, map_sub, τ000, τ111, σ000, σ111]
    exact (neg_one_smul k _).trans (neg_sub _ _)
  · rcases hg with rfl | rfl <;> fin_cases i <;>
      simp only [Fin.zero_eta, Fin.mk_one, symmetricGroupThreeBasis_zero,
        symmetricGroupThreeBasis_one, LinearMap.comp_apply, LinearMap.inr_apply,
        Representation.prod_apply_apply, map_zero,
        standardRepresentation_finRotate_symmetricGroupThreeAlpha,
        standardRepresentation_finRotate_symmetricGroupThreeBeta,
        standardRepresentation_swap_symmetricGroupThreeAlpha,
        standardRepresentation_swap_symmetricGroupThreeBeta, symCubeMap_zero_smul,
        symCubeMap_alpha, symCubeMap_beta, τ001, τ011, σ001, σ011]

/-- **`1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃`.** When `2 ≠ 0` in `k`, the equivariant isomorphism from the sum of
the trivial, the sign and the standard representation of `S₃` to the symmetric cube of the
standard representation, sending the generators of the trivial and sign lines to `α³ + β³` and
`α³ - β³`, and `α` and `β` to `α²β` and `αβ²`. -/
noncomputable def symmetricGroupThreeSymCubeEquiv (h2 : (2 : k) ≠ 0) :
    ((Representation.trivial k (Equiv.Perm (Fin 3)) k).prod
      ((Representation.ofLinearCharacter (signLinearCharacter k (Fin 3))).prod
        (standardRepresentation k (Fin 3)))).Equiv
      ((standardRepresentation k (Fin 3)).symmetricPower 3) :=
  Representation.Equiv.ofClosureEqTop
    (LinearEquiv.ofBijective (symCubeMap hω) (symCubeMap_bijective hω h2))
    closure_finRotate_swap_eq_top (by
      rintro g (rfl | rfl)
      · exact LinearMap.congr_fun (symCubeMap_comp hω (.inl rfl))
      · exact LinearMap.congr_fun (symCubeMap_comp hω (.inr rfl)))

private theorem symmetricGroupThreeSymCubeEquiv_apply (h2 : (2 : k) ≠ 0)
    (v : k × k × (augmentationSubrepresentation k (Equiv.Perm (Fin 3)) (Fin 3)).toSubmodule) :
    symmetricGroupThreeSymCubeEquiv hω h2 v = symCubeMap hω v :=
  Representation.Equiv.ofClosureEqTop_apply _ _ _ _

/-- The basis vector `α³` of the monomial basis of `Sym³ V₃`, as a pure tensor. -/
private theorem symmetricPower_symmetricGroupThreeBasis_three_alpha :
    (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![0, 0, 0]) =
      ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω :=
  symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- The basis vector `β³` of the monomial basis of `Sym³ V₃`, as a pure tensor. -/
private theorem symmetricPower_symmetricGroupThreeBasis_three_beta :
    (symmetricGroupThreeBasis hω).symmetricPower 3 (Sym.ofFn ![1, 1, 1]) =
      ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω :=
  symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- **`1 ↦ α³ + β³`.** -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_one_zero (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (1, 0) =
      (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω) +
        ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_trivial, one_smul,
    symmetricPower_symmetricGroupThreeBasis_three_alpha,
    symmetricPower_symmetricGroupThreeBasis_three_beta]

/-- **`sgn ↦ α³ - β³`**: the generator of the sign line goes to `α³ - β³`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_zero_one_zero (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (0, 1, 0) =
      (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω) -
        ⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_sign, one_smul,
    symmetricPower_symmetricGroupThreeBasis_three_alpha,
    symmetricPower_symmetricGroupThreeBasis_three_beta]

/-- **`α ↦ α²β`.** -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_zero_zero_alpha (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (0, 0, symmetricGroupThreeAlpha hω) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeAlpha hω,
        symmetricGroupThreeBeta hω] i := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_alpha]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- **`β ↦ αβ²`.** -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_apply_zero_zero_beta (h2 : (2 : k) ≠ 0) :
    symmetricGroupThreeSymCubeEquiv hω h2 (0, 0, symmetricGroupThreeBeta hω) =
      ⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω,
        symmetricGroupThreeBeta hω] i := by
  rw [symmetricGroupThreeSymCubeEquiv_apply, symCubeMap_beta]
  exact symmetricPower_symmetricGroupThreeBasis_ofFn hω fun i => by fin_cases i <;> rfl

/-- The inverse of `1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃` sends `α³` to `(1/2, 1/2, 0)`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeAlpha hω) = (2⁻¹, 2⁻¹, 0) := by
  rw [← symmetricPower_symmetricGroupThreeBasis_three_alpha, ← (symCubeMap_inv_two hω h2).1,
    ← symmetricGroupThreeSymCubeEquiv_apply hω h2, Representation.Equiv.symm_apply_apply]

/-- The inverse of `1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃` sends `β³` to `(1/2, -1/2, 0)`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_beta (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] _ : Fin 3, symmetricGroupThreeBeta hω) = (2⁻¹, -2⁻¹, 0) := by
  rw [← symmetricPower_symmetricGroupThreeBasis_three_beta, ← (symCubeMap_inv_two hω h2).2,
    ← symmetricGroupThreeSymCubeEquiv_apply hω h2, Representation.Equiv.symm_apply_apply]

/-- The inverse of `1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃` sends `α²β` to `α`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha_alpha_beta (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeAlpha hω,
          symmetricGroupThreeBeta hω] i) = (0, 0, symmetricGroupThreeAlpha hω) := by
  rw [← symmetricGroupThreeSymCubeEquiv_apply_zero_zero_alpha hω h2,
    Representation.Equiv.symm_apply_apply]

/-- The inverse of `1 ⊕ sgn ⊕ V₃ ≃ Sym³ V₃` sends `αβ²` to `β`. -/
@[simp]
theorem symmetricGroupThreeSymCubeEquiv_symm_tprod_alpha_beta_beta (h2 : (2 : k) ≠ 0) :
    (symmetricGroupThreeSymCubeEquiv hω h2).symm
        (⨂ₛ[k] i, ![symmetricGroupThreeAlpha hω, symmetricGroupThreeBeta hω,
          symmetricGroupThreeBeta hω] i) = (0, 0, symmetricGroupThreeBeta hω) := by
  rw [← symmetricGroupThreeSymCubeEquiv_apply_zero_zero_beta hω h2,
    Representation.Equiv.symm_apply_apply]

end TauCeti
