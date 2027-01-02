/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Character.Twist
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.Symmetric.SignCharacter
public import TauCeti.RepresentationTheory.Symmetric.Specht.StandardBasis
import TauCeti.Algebra.Module.NatInt
import TauCeti.RepresentationTheory.AsModule
import TauCeti.RepresentationTheory.PermutationForm.ScalarExtension
import TauCeti.RepresentationTheory.Subrepresentation.Quotient

/-!
# The dual of a Specht module and the transposed shape

Over every commutative ring `R` the Specht module of `μ` is the dual of the Specht module of the
transposed shape, twisted by the sign: `S^μ ≅ (S^(μᵗ))^* ⊗ sgn`. Over `ℚ` a Specht module is
self-dual, and this becomes the isomorphism `S^μ ⊗ sgn ≅ S^(μᵗ)` of
`TauCeti/RepresentationTheory/Symmetric/Specht/SignTranspose.lean`; over a general ring `S^(μᵗ)`
need not be self-dual, so the dual cannot always be dropped.

Fix a `μ`-tableau `t₀` and let `ε_t` be the sign of the relabeling from `t₀` to `t`. The proof
studies the map `Θ : M^(μᵗ) → M^μ` sending the tabloid `{tᵗ}` to `ε_t e_t`.

* Its range is `S^μ`, and it is equivariant up to the sign.
* The coefficient of `{s}` in `Θ x` is `ε_s ⟨x, e_(sᵗ)⟩` for the tabloid form. This reduces to a
  symmetry of the polytabloid coefficients: both `{s}` in `e_t` and `{tᵗ}` in `e_(sᵗ)` occur exactly
  when some tableau has the rows of `s` and the columns of `t`. Hence the kernel of `Θ` is the
  orthogonal complement of `S^(μᵗ)`.
* Every functional on `S^(μᵗ)` is the pairing with a vector of `M^(μᵗ)`, because the coordinates in
  the basis of standard polytabloids extend to `M^(μᵗ)` (`TauCeti.exists_tabloidForm_eq`).

So `S^μ` and the dual of `S^(μᵗ)` are both the quotient of `M^(μᵗ)` by the same submodule. James
states the theorem over a field; the argument here needs no field.

## Main definitions

* `TauCeti.signPolytabloidMap`: the map `Θ : M^(μᵗ) → M^μ`.
* `TauCeti.spechtSubrepresentationEquivCharTwistSignDualTranspose`: the equivalence
  `S^μ ≅ (S^(μᵗ))^* ⊗ sgn` for a Young diagram `μ`.
* `TauCeti.spechtModuleEquivCharTwistSignDualConjugate`: the same for a partition `μ` of `n`, as
  an equivalence of representations of `Sₙ`.

## Main results

* `TauCeti.YoungTableau.polytabloid_transpose_coeff_tabloid_transpose`: the symmetry of the
  polytabloid coefficients under transposition.
* `TauCeti.range_signPolytabloidMap` and `TauCeti.mem_ker_signPolytabloidMap_iff`: the range and
  the kernel of `Θ`.
* `TauCeti.spechtModuleEquivCharTwistSignDualConjugate_polytabloid_of_rowIndex_eq`: the
  equivalence on polytabloids.
* `TauCeti.spechtModuleEquivCharTwistSignDualConjugate_monoidAlgebraScalarMap`: the equivalence
  commutes with a change of coefficient ring.
* `TauCeti.spechtModule_tensor_sign_iso_iff`: over any commutative ring, `S^μ ⊗ sgn ≅ S^(μᵗ)`
  exactly when `S^(μᵗ)` is self-dual.

## References

* [G. D. James, *The Representation Theory of the Symmetric Groups*][james1978], Theorem 6.7,
  Lemma 8.14 and Theorem 8.15.
-/

public section

namespace TauCeti

open Module

variable {R : Type*} [CommRing R]

namespace YoungTableau

variable {μ : YoungDiagram}

/-- The signs of the relabelings from `t` to `u` and from `u` to `v`, read in `R`, multiply to the
sign of the relabeling from `t` to `v`. -/
private theorem sign_relabelPerm_mul {R : Type*} [Ring R] (t u v : YoungTableau μ) :
    ((Equiv.Perm.sign (relabelPerm t u) : ℤ) : R) * ((Equiv.Perm.sign (relabelPerm u v) : ℤ) : R) =
      ((Equiv.Perm.sign (relabelPerm t v) : ℤ) : R) := by
  rw [← relabelPerm_mul_relabelPerm t u v, map_mul, mul_comm (Equiv.Perm.sign _), Units.val_mul,
    Int.cast_mul]

/-- **The polytabloid coefficients of the transposed shape**: the coefficient of `{tᵗ}` in
`e_(sᵗ)` is the coefficient of `{s}` in `e_t`, up to the sign of the relabeling from `s` to `t`.

Both coefficients vanish unless some tableau `u` has the rows of `s` and the columns of `t`, and
then they are the signs of the relabelings from `s` and from `t` to `u`. -/
theorem polytabloid_transpose_coeff_tabloid_transpose (s t : YoungTableau μ) :
    (polytabloid (R := R) (transpose s)).coeff (tabloid (transpose t)) =
      ((Equiv.Perm.sign (relabelPerm s t) : ℤ) : R) *
        (polytabloid (R := R) t).coeff (tabloid s) := by
  by_cases h : ∃ u, colIndex u = colIndex t ∧ rowIndex u = rowIndex s
  · obtain ⟨u, hut, hus⟩ := h
    rw [← tabloid_eq_iff_rowIndex_eq.mpr hus,
      ← tabloid_eq_iff_rowIndex_eq.mpr (rowIndex_transpose_eq_iff.mpr hut),
      polytabloid_coeff_tabloid_of_colIndex_eq hut,
      polytabloid_coeff_tabloid_of_colIndex_eq (colIndex_transpose_eq_iff.mpr hus),
      relabelPerm_transpose, Equiv.Perm.sign_permCongr, sign_relabelPerm_mul]
  · push Not at h
    rw [polytabloid_coeff_tabloid_eq_zero_of_forall_rowIndex_ne h, mul_zero]
    refine polytabloid_coeff_tabloid_eq_zero_of_forall_rowIndex_ne fun v hv hv' => ?_
    obtain ⟨u, rfl⟩ := transpose_surjective v
    exact h u (rowIndex_transpose_eq_iff.mp hv') (colIndex_transpose_eq_iff.mp hv)

end YoungTableau

open YoungTableau

variable {μ : YoungDiagram}

/-! ### The signed polytabloid map `M^(μᵗ) → M^μ` -/

/-- Every `μᵗ`-tabloid is the tabloid of the transpose of a `μ`-tableau. -/
private theorem tabloid_transpose_surjective :
    Function.Surjective fun t : YoungTableau μ => tabloid (transpose t) :=
  tabloid_surjective.comp transpose_surjective

/-- Linear maps out of `M^(μᵗ)` are determined by their values on the tabloids `{tᵗ}`. -/
private theorem tabloid_transpose_hom_ext {N : Type*} [AddCommMonoid N] [Module R N]
    {f g : (permutationModule (R := R) (shapePartition μ.transpose)).V →ₗ[R] N}
    (h : ∀ t : YoungTableau μ, f (MonoidAlgebra.single (tabloid (transpose t)) 1) =
      g (MonoidAlgebra.single (tabloid (transpose t)) 1)) : f = g :=
  (MonoidAlgebra.basis _ R).ext fun q => by
    obtain ⟨t, rfl⟩ := tabloid_transpose_surjective q
    simpa only [MonoidAlgebra.basis_apply] using h t

variable (R) in
/-- **The signed polytabloid map** `Θ : M^(μᵗ) → M^μ`, sending the tabloid `{tᵗ}` to `ε_t e_t`,
where `ε_t` is the sign of the relabeling from the base tableau `t₀` to `t`
(`TauCeti.signPolytabloidMap_single`). Up to notation this is the map of James's Theorem 6.7.

The definition chooses a tableau for each `μᵗ`-tabloid. The value does not depend on the choice:
two tableaux with `{tᵗ} = {uᵗ}` differ by a column permutation, whose sign scales both `ε_t` and
`e_t`. -/
noncomputable def signPolytabloidMap (t₀ : YoungTableau μ) :
    (permutationModule (R := R) (shapePartition μ.transpose)).V →ₗ[R]
      (permutationModule (R := R) (shapePartition μ)).V :=
  (MonoidAlgebra.basis _ R).constr R fun q =>
    let t := Function.surjInv tabloid_transpose_surjective q
    ((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) • polytabloid (R := R) t

/-- The signed polytabloid map sends the tabloid `{tᵗ}` to `ε_t e_t`. -/
@[simp]
theorem signPolytabloidMap_single (t₀ t : YoungTableau μ) :
    (dsimp% only (signPolytabloidMap R t₀ (MonoidAlgebra.single (tabloid (transpose t)) 1))) =
      ((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) • polytabloid (R := R) t := by
  let u := Function.surjInv tabloid_transpose_surjective (tabloid (transpose t))
  have hut : colIndex u = colIndex t := rowIndex_transpose_eq_iff.mp <|
    tabloid_eq_iff_rowIndex_eq.mp <|
      Function.surjInv_eq tabloid_transpose_surjective (tabloid (transpose t))
  have hu : ((Equiv.Perm.sign (relabelPerm t u) : ℤ) : R) • polytabloid (R := R) u =
      polytabloid t := by
    simpa only [relabel_relabelPerm] using
      sign_smul_polytabloid_relabel_of_mem_colSubgroup (R := R)
        (relabelPerm_mem_colSubgroup_iff.mpr hut)
  rw [signPolytabloidMap, ← MonoidAlgebra.basis_apply, Basis.constr_basis, ← hu, smul_smul,
    sign_relabelPerm_mul]

/-- The signed polytabloid map sends `ε_t {tᵗ}` to the polytabloid `e_t`. -/
private theorem signPolytabloidMap_sign_smul_single (t₀ t : YoungTableau μ) :
    signPolytabloidMap R t₀ (((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) •
      MonoidAlgebra.single (tabloid (transpose t)) 1) = polytabloid t := by
  rw [map_smul, signPolytabloidMap_single, intCast_units_smul_smul_self]

/-- **The coefficients of the signed polytabloid map**: the coefficient of `{s}` in `Θ x` is `ε_s`
times the pairing of `x` with the polytabloid `e_(sᵗ)`. -/
theorem signPolytabloidMap_coeff_tabloid (t₀ s : YoungTableau μ)
    (x : (permutationModule (R := R) (shapePartition μ.transpose)).V) :
    (signPolytabloidMap R t₀ x).coeff (tabloid s) =
      ((Equiv.Perm.sign (relabelPerm t₀ s) : ℤ) : R) *
        tabloidForm (R := R) (shapePartition μ.transpose) x (polytabloid (transpose s)) := by
  have h : tabloidForm (R := R) (shapePartition μ) (MonoidAlgebra.single (tabloid s) 1) ∘ₗ
        signPolytabloidMap R t₀ = ((Equiv.Perm.sign (relabelPerm t₀ s) : ℤ) : R) •
      tabloidForm (R := R) (shapePartition μ.transpose) (polytabloid (transpose s)) :=
    tabloid_transpose_hom_ext fun t => by
      rw [LinearMap.comp_apply, signPolytabloidMap_single, map_smul]
      simp only [LinearMap.smul_apply, permutationForm_single_left, permutationForm_single_right,
        one_mul, mul_one, polytabloid_transpose_coeff_tabloid_transpose, smul_eq_mul, ← mul_assoc,
        sign_relabelPerm_mul]
  simpa only [LinearMap.comp_apply, permutationForm_single_left, one_mul, LinearMap.smul_apply,
    smul_eq_mul, permutationForm_comm x] using LinearMap.congr_fun h x

/-- Changing the base tableau multiplies the signed polytabloid map by a sign. -/
theorem signPolytabloidMap_eq_sign_smul (t₀ t₁ : YoungTableau μ) :
    signPolytabloidMap R t₁ =
      ((Equiv.Perm.sign (relabelPerm t₁ t₀) : ℤ) : R) • signPolytabloidMap R t₀ :=
  tabloid_transpose_hom_ext fun t => by
    rw [LinearMap.smul_apply, signPolytabloidMap_single, signPolytabloidMap_single, smul_smul,
      sign_relabelPerm_mul]

/-- The range of the signed polytabloid map `M^(μᵗ) → M^μ` is the Specht module `S^μ`. -/
theorem range_signPolytabloidMap (t₀ : YoungTableau μ) :
    LinearMap.range (signPolytabloidMap R t₀) =
      (spechtSubrepresentation (R := R) μ).toSubmodule := by
  rw [spechtSubrepresentation_toSubmodule]
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · rw [LinearMap.range_eq_map, ← (MonoidAlgebra.basis _ R).span_eq, Submodule.map_span_le]
    rintro _ ⟨q, rfl⟩
    obtain ⟨t, rfl⟩ := tabloid_transpose_surjective q
    rw [MonoidAlgebra.basis_apply, signPolytabloidMap_single]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)
  · rintro _ ⟨t, rfl⟩
    exact ⟨_, signPolytabloidMap_sign_smul_single t₀ t⟩

/-- The kernel of the signed polytabloid map `M^(μᵗ) → M^μ` is the orthogonal complement of the
Specht module `S^(μᵗ)` for the tabloid form. -/
theorem mem_ker_signPolytabloidMap_iff (t₀ : YoungTableau μ)
    {x : (permutationModule (R := R) (shapePartition μ.transpose)).V} :
    x ∈ LinearMap.ker (signPolytabloidMap R t₀) ↔
      ∀ w ∈ (spechtSubrepresentation (R := R) μ.transpose).toSubmodule,
        tabloidForm (R := R) (shapePartition μ.transpose) x w = 0 := by
  have hu (t : YoungTableau μ) : IsUnit ((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) :=
    (Units.isUnit _).map (Int.castRingHom R)
  refine LinearMap.mem_ker.trans (Iff.trans ?_ spechtSubrepresentation_le_ker_iff.symm)
  rw [transpose_surjective.forall]
  constructor
  · intro h t
    rw [← (hu t).mul_right_eq_zero, ← signPolytabloidMap_coeff_tabloid, h]
    simp
  · intro h
    refine MonoidAlgebra.ext (Finsupp.ext fun q => ?_)
    obtain ⟨s, rfl⟩ := tabloid_surjective q
    rw [signPolytabloidMap_coeff_tabloid, h, mul_zero]
    simp

/-- The signed polytabloid map is equivariant up to the sign character, the symmetric groups on the
labels of `μ` and of `μᵗ` being identified. -/
theorem signPolytabloidMap_apply_permCongr (t₀ : YoungTableau μ) (σ : Equiv.Perm (Fin μ.card))
    (x : (permutationModule (R := R) (shapePartition μ.transpose)).V) :
    signPolytabloidMap R t₀ ((permutationModule (R := R) (shapePartition μ.transpose)).ρ
        ((finCongr (YoungDiagram.card_transpose μ).symm).permCongr σ) x) =
      ((Equiv.Perm.sign σ : ℤ) : R) •
        (permutationModule (R := R) (shapePartition μ)).ρ σ (signPolytabloidMap R t₀ x) := by
  have h : signPolytabloidMap R t₀ ∘ₗ (permutationModule (R := R) (shapePartition μ.transpose)).ρ
        ((finCongr (YoungDiagram.card_transpose μ).symm).permCongr σ) =
      ((Equiv.Perm.sign σ : ℤ) : R) •
        (permutationModule (R := R) (shapePartition μ)).ρ σ ∘ₗ signPolytabloidMap R t₀ :=
    tabloid_transpose_hom_ext fun t => by
      have h1 : (permutationModule (R := R) (shapePartition μ.transpose)).ρ
          ((finCongr (YoungDiagram.card_transpose μ).symm).permCongr σ)
            (MonoidAlgebra.single (tabloid (transpose t)) 1) =
          MonoidAlgebra.single (tabloid (transpose (relabel σ t))) 1 := by
        rw [Representation.ofMulAction_single, transpose_relabel, tabloid_relabel]
      simp only [LinearMap.comp_apply, h1, LinearMap.smul_apply]
      rw [signPolytabloidMap_single, signPolytabloidMap_single, polytabloid_relabel, map_smul]
      simp only [relabelPerm_relabel, map_mul, Units.val_mul, Int.cast_mul, mul_smul]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply] using LinearMap.congr_fun h x

/-- The signed polytabloid map commutes with a change of coefficient ring. -/
@[simp]
theorem signPolytabloidMap_monoidAlgebraScalarMap (S : Type*) [CommRing S] [Algebra R S]
    (t₀ : YoungTableau μ) (x : (permutationModule (R := R) (shapePartition μ.transpose)).V) :
    (dsimp% only (signPolytabloidMap S t₀ (monoidAlgebraScalarMap R S _ x))) =
      monoidAlgebraScalarMap R S _ (signPolytabloidMap R t₀ x) := by
  have h : (signPolytabloidMap S t₀).restrictScalars R ∘ₗ monoidAlgebraScalarMap R S _ =
      monoidAlgebraScalarMap R S _ ∘ₗ signPolytabloidMap R t₀ :=
    tabloid_transpose_hom_ext fun t => by
      simp only [LinearMap.comp_apply, LinearMap.restrictScalars_apply,
        monoidAlgebraScalarMap_single, map_one]
      rw [signPolytabloidMap_single, signPolytabloidMap_single]
      simp only [Int.cast_smul_eq_zsmul, map_zsmul, monoidAlgebraScalarMap_polytabloid]
  simpa only [LinearMap.comp_apply, LinearMap.restrictScalars_apply] using LinearMap.congr_fun h x

/-- The pairing of `M^μ` with the Specht module `S^μ` by the tabloid form. -/
private noncomputable def tabloidPairing (μ : YoungDiagram) :
    (permutationModule (R := R) (shapePartition μ)).V →ₗ[R]
      Module.Dual R (spechtSubrepresentation (R := R) μ).toSubmodule :=
  (tabloidForm (R := R) (shapePartition μ)).domRestrict₂ (spechtSubrepresentation μ).toSubmodule

private theorem tabloidPairing_apply (μ : YoungDiagram)
    (x : (permutationModule (R := R) (shapePartition μ)).V)
    (w : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    tabloidPairing μ x w = tabloidForm (R := R) (shapePartition μ) x w :=
  LinearMap.domRestrict₂_apply _ _ x w

/-! ### The Specht module as a twisted dual -/

variable (R μ) in
/-- The sign twist of the permutation module `M^(μᵗ)`, as a representation of the symmetric group on
the labels of `μ`: the common source of the two maps with targets `S^μ` and `(S^(μᵗ))^* ⊗ sgn`. -/
private noncomputable abbrev charTwistSignPermutationTranspose :
    Representation R (Equiv.Perm (Fin μ.card))
      (permutationModule (R := R) (shapePartition μ.transpose)).V :=
  Representation.charTwist (signLinearCharacter R (Fin μ.card))
    ((permutationModule (R := R) (shapePartition μ.transpose)).ρ.comp
      ((finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom : _ →* _))

/-- The signed polytabloid map as an intertwining map `M^(μᵗ) ⊗ sgn → S^μ`. -/
private noncomputable def signPolytabloidIntertwiningMap (t₀ : YoungTableau μ) :
    (charTwistSignPermutationTranspose R μ).IntertwiningMap
      (spechtSubrepresentation (R := R) μ).toRepresentation :=
  .codRestrict ((signPolytabloidMap R t₀).intertwiningMap_of_isIntertwiningMap _
      (permutationModule (R := R) (shapePartition μ)).ρ fun σ x => by
        rw [Representation.charTwist_apply_apply, coe_signLinearCharacter_apply, map_smul,
          MonoidHom.comp_apply, MonoidHom.coe_ofClass, Equiv.permCongrHom_coe,
          signPolytabloidMap_apply_permCongr, intCast_units_smul_smul_self])
    _ fun x => (range_signPolytabloidMap (R := R) t₀).le (LinearMap.mem_range_self _ x)

private theorem coe_signPolytabloidIntertwiningMap_apply (t₀ : YoungTableau μ)
    (x : (permutationModule (R := R) (shapePartition μ.transpose)).V) :
    (signPolytabloidIntertwiningMap t₀ x :
      (permutationModule (R := R) (shapePartition μ)).V) = signPolytabloidMap R t₀ x :=
  Representation.IntertwiningMap.codRestrict_apply_coe _ _ _ x

variable (R μ) in
/-- The pairing by the tabloid form as an intertwining map `M^(μᵗ) ⊗ sgn → (S^(μᵗ))^* ⊗ sgn`. -/
private noncomputable def tabloidPairingIntertwiningMap :
    (charTwistSignPermutationTranspose R μ).IntertwiningMap
      (Representation.charTwist (signLinearCharacter R (Fin μ.card))
        (Representation.dual ((spechtSubrepresentation (R := R) μ.transpose).toRepresentation.comp
          ((finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom : _ →* _)))) :=
  (tabloidPairing μ.transpose).intertwiningMap_of_isIntertwiningMap _ _ fun σ x => by
    rw [Representation.charTwist_apply_apply, Representation.charTwist_apply_apply, map_smul]
    refine congrArg _ (LinearMap.ext fun w => ?_)
    rw [Representation.dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply,
      tabloidPairing_apply, tabloidPairing_apply, MonoidHom.comp_apply, MonoidHom.comp_apply,
      map_inv, Subrepresentation.coe_toRepresentation_apply, permutationForm_ofMulAction_left]

private theorem tabloidPairingIntertwiningMap_apply
    (x : (permutationModule (R := R) (shapePartition μ.transpose)).V) :
    tabloidPairingIntertwiningMap R μ x = tabloidPairing μ.transpose x :=
  LinearMap.toIntertwiningMap _ _ _ _ x

private theorem signPolytabloidIntertwiningMap_surjective (t₀ : YoungTableau μ) :
    Function.Surjective (signPolytabloidIntertwiningMap (R := R) t₀) := fun v => by
  obtain ⟨x, hx⟩ := (range_signPolytabloidMap (R := R) t₀).ge v.property
  exact ⟨x, Subtype.ext ((coe_signPolytabloidIntertwiningMap_apply t₀ x).trans hx)⟩

private theorem tabloidPairingIntertwiningMap_surjective :
    Function.Surjective (tabloidPairingIntertwiningMap R μ) := fun φ => by
  obtain ⟨x, hx⟩ := exists_tabloidForm_eq μ.transpose φ
  refine ⟨x, (tabloidPairingIntertwiningMap_apply x).trans (LinearMap.ext fun w => ?_)⟩
  rw [tabloidPairing_apply, hx]

/-- Both maps out of `M^(μᵗ) ⊗ sgn` have the orthogonal complement of `S^(μᵗ)` as kernel. -/
private theorem ker_signPolytabloidIntertwiningMap (t₀ : YoungTableau μ) :
    (signPolytabloidIntertwiningMap (R := R) t₀).ker = (tabloidPairingIntertwiningMap R μ).ker := by
  ext x
  have hΘ : signPolytabloidIntertwiningMap t₀ x = 0 ↔ signPolytabloidMap R t₀ x = 0 := by
    rw [← coe_signPolytabloidIntertwiningMap_apply, ZeroMemClass.coe_eq_zero]
  have hpair : tabloidPairingIntertwiningMap R μ x = 0 ↔
      ∀ w ∈ (spechtSubrepresentation (R := R) μ.transpose).toSubmodule,
        tabloidForm (R := R) (shapePartition μ.transpose) x w = 0 := by
    rw [tabloidPairingIntertwiningMap_apply, LinearMap.ext_iff, Subtype.forall]
    refine forall₂_congr fun w hw => ?_
    rw [tabloidPairing_apply, LinearMap.zero_apply]
  simp only [Representation.IntertwiningMap.ker_toSubmodule, LinearMap.mem_ker,
    Representation.IntertwiningMap.toLinearMap_apply, hΘ, hpair]
  rw [← LinearMap.mem_ker, mem_ker_signPolytabloidMap_iff]

/-- **The Specht module is the sign twist of the dual of the Specht module of the transposed
shape**, `S^μ ≅ (S^(μᵗ))^* ⊗ sgn`, over every commutative ring. The symmetric groups on the labels
of `μ` and of `μᵗ` are identified along `YoungDiagram.card_transpose`.

The equivalence sends `Θ x` to the pairing with `x` on `S^(μᵗ)`, where `Θ` is
`TauCeti.signPolytabloidMap`: both maps are surjective, and they have the same kernel. It depends on
the base tableau `t₀` through a sign only
(`TauCeti.spechtSubrepresentationEquivCharTwistSignDualTranspose_eq_sign_smul`). -/
noncomputable def spechtSubrepresentationEquivCharTwistSignDualTranspose (t₀ : YoungTableau μ) :
    (spechtSubrepresentation (R := R) μ).toRepresentation.Equiv
      (Representation.charTwist (signLinearCharacter R (Fin μ.card))
        (Representation.dual ((spechtSubrepresentation (R := R) μ.transpose).toRepresentation.comp
          ((finCongr (YoungDiagram.card_transpose μ).symm).permCongrHom : _ →* _)))) :=
  Representation.IntertwiningMap.equivOfSurjectiveOfKerEq
    (signPolytabloidIntertwiningMap t₀) (tabloidPairingIntertwiningMap R μ)
    (signPolytabloidIntertwiningMap_surjective t₀) tabloidPairingIntertwiningMap_surjective
    (ker_signPolytabloidIntertwiningMap t₀)

/-- If `v = Θ x` for the signed polytabloid map `Θ`, then the functional attached to `v` is the
pairing with `x`. -/
theorem spechtSubrepresentationEquivCharTwistSignDualTranspose_apply_of_signPolytabloidMap_eq
    (t₀ : YoungTableau μ) {x : (permutationModule (R := R) (shapePartition μ.transpose)).V}
    {v : (spechtSubrepresentation (R := R) μ).toSubmodule}
    (hx : signPolytabloidMap R t₀ x = v)
    (w : (spechtSubrepresentation (R := R) μ.transpose).toSubmodule) :
    spechtSubrepresentationEquivCharTwistSignDualTranspose t₀ v w =
      tabloidForm (R := R) (shapePartition μ.transpose) x w := by
  obtain rfl : signPolytabloidIntertwiningMap t₀ x = v :=
    Subtype.ext ((coe_signPolytabloidIntertwiningMap_apply t₀ x).trans hx)
  rw [spechtSubrepresentationEquivCharTwistSignDualTranspose,
    Representation.IntertwiningMap.equivOfSurjectiveOfKerEq_apply,
    tabloidPairingIntertwiningMap_apply, tabloidPairing_apply]

/-- Changing the base tableau multiplies the equivalence `S^μ ≅ (S^(μᵗ))^* ⊗ sgn` by a sign. -/
theorem spechtSubrepresentationEquivCharTwistSignDualTranspose_eq_sign_smul (t₀ t₁ : YoungTableau μ)
    (v : (spechtSubrepresentation (R := R) μ).toSubmodule) :
    spechtSubrepresentationEquivCharTwistSignDualTranspose t₁ v =
      ((Equiv.Perm.sign (relabelPerm t₁ t₀) : ℤ) : R) •
        spechtSubrepresentationEquivCharTwistSignDualTranspose t₀ v := by
  obtain ⟨x, hx⟩ := (range_signPolytabloidMap (R := R) t₀).ge v.property
  have hx' :
      signPolytabloidMap R t₁ (((Equiv.Perm.sign (relabelPerm t₁ t₀) : ℤ) : R) • x) = v := by
    rw [signPolytabloidMap_eq_sign_smul t₀ t₁, map_smul, LinearMap.smul_apply,
      intCast_units_smul_smul_self, hx]
  refine LinearMap.ext fun w => ?_
  rw [spechtSubrepresentationEquivCharTwistSignDualTranspose_apply_of_signPolytabloidMap_eq t₁ hx',
    LinearMap.smul_apply,
    spechtSubrepresentationEquivCharTwistSignDualTranspose_apply_of_signPolytabloidMap_eq t₀ hx,
    map_smul, LinearMap.smul_apply]

/-- The functional on `S^(μᵗ)` attached to the polytabloid `e_t` reads off the coefficient of the
tabloid `{tᵗ}`, up to the sign of the relabeling from `t₀` to `t`. -/
@[simp]
theorem spechtSubrepresentationEquivCharTwistSignDualTranspose_polytabloid (t₀ t : YoungTableau μ)
    (w : (spechtSubrepresentation (R := R) μ.transpose).toSubmodule) :
    (dsimp% only (spechtSubrepresentationEquivCharTwistSignDualTranspose t₀
        ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩ w)) =
      ((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) *
        (w : (permutationModule (R := R) (shapePartition μ.transpose)).V).coeff
          (tabloid (transpose t)) := by
  rw [spechtSubrepresentationEquivCharTwistSignDualTranspose_apply_of_signPolytabloidMap_eq t₀
    (signPolytabloidMap_sign_smul_single t₀ t) w, map_smul, LinearMap.smul_apply,
    permutationForm_single_left, one_mul, smul_eq_mul]

/-- **The equivalence `S^μ ≅ (S^(μᵗ))^* ⊗ sgn` commutes with a change of coefficient ring**: if
extending coefficients from `R` to `S` carries `v` to `v'` and `w` to `w'`, then the value at `w'`
of the functional attached to `v'` is the image in `S` of the value at `w` of the one attached to
`v`. -/
theorem spechtSubrepresentationEquivCharTwistSignDualTranspose_monoidAlgebraScalarMap (S : Type*)
    [CommRing S] [Algebra R S] (t₀ : YoungTableau μ)
    {v : (spechtSubrepresentation (R := R) μ).toSubmodule}
    {w : (spechtSubrepresentation (R := R) μ.transpose).toSubmodule}
    {v' : (spechtSubrepresentation (R := S) μ).toSubmodule}
    {w' : (spechtSubrepresentation (R := S) μ.transpose).toSubmodule}
    (hv : monoidAlgebraScalarMap R S _ (v : (permutationModule (shapePartition μ)).V) =
      (v' : (permutationModule (shapePartition μ)).V))
    (hw : monoidAlgebraScalarMap R S _ (w : (permutationModule (shapePartition μ.transpose)).V) =
      (w' : (permutationModule (shapePartition μ.transpose)).V)) :
    spechtSubrepresentationEquivCharTwistSignDualTranspose t₀ v' w' =
      algebraMap R S (spechtSubrepresentationEquivCharTwistSignDualTranspose t₀ v w) := by
  obtain ⟨x, hx⟩ := (range_signPolytabloidMap (R := R) t₀).ge v.property
  have hx' : signPolytabloidMap S t₀ (monoidAlgebraScalarMap R S _ x) = v' := by
    rw [signPolytabloidMap_monoidAlgebraScalarMap, hx, hv]
  rw [spechtSubrepresentationEquivCharTwistSignDualTranspose_apply_of_signPolytabloidMap_eq t₀ hx,
    spechtSubrepresentationEquivCharTwistSignDualTranspose_apply_of_signPolytabloidMap_eq t₀ hx',
    ← hw, permutationForm_monoidAlgebraScalarMap]

/-! ### Partitions of `n` -/

section Partition

variable {n : ℕ}

/-- The equivalence `spechtSubrepresentationEquivCharTwistSignDualTranspose`, with the transposed
diagram known only up to an equation and both symmetric groups identified with `Sₙ`. -/
private noncomputable def spechtModuleEquivCharTwistSignDualConjugateAux {D E : YoungDiagram}
    (h : D.transpose = E) (hD : n = D.card) (hE : n = E.card) (t₀ : YoungTableau D) :
    Representation.Equiv ((spechtSubrepresentation (R := R) D).toRepresentation.comp
        (finCongr hD).permCongrHom.toMonoidHom)
      (Representation.charTwist (signLinearCharacter R (Fin n))
        (Representation.dual ((spechtSubrepresentation (R := R) E).toRepresentation.comp
          (finCongr hE).permCongrHom.toMonoidHom))) := by
  subst h
  refine .mk (spechtSubrepresentationEquivCharTwistSignDualTranspose t₀).toLinearEquiv fun σ => ?_
  have hcast : ((finCongr (YoungDiagram.card_transpose D).symm).permCongrHom : _ →* _)
      ((finCongr hD).permCongrHom.toMonoidHom σ) = (finCongr hE).permCongrHom.toMonoidHom σ :=
    Equiv.ext fun k => Fin.ext (by simp)
  have hsign : Equiv.Perm.sign ((finCongr hD).permCongrHom.toMonoidHom σ) = Equiv.Perm.sign σ := by
    rw [MulEquiv.coe_toMonoidHom, Equiv.permCongrHom_coe, Equiv.Perm.sign_permCongr]
  have h := (spechtSubrepresentationEquivCharTwistSignDualTranspose (R := R) t₀).isIntertwining'
    ((finCongr hD).permCongrHom.toMonoidHom σ)
  simp only [Representation.charTwist_apply, coe_signLinearCharacter_apply, hsign,
    Representation.dual_apply, MonoidHom.comp_apply, map_inv, hcast] at h ⊢
  exact h

/-- Along the equation `D.transpose = D.transpose` the auxiliary equivalence is
`spechtSubrepresentationEquivCharTwistSignDualTranspose`. -/
private theorem spechtModuleEquivCharTwistSignDualConjugateAux_rfl_apply {D : YoungDiagram}
    (hD : n = D.card) (hE : n = D.transpose.card) (t₀ : YoungTableau D)
    (v : (spechtSubrepresentation (R := R) D).toSubmodule) :
    spechtModuleEquivCharTwistSignDualConjugateAux rfl hD hE t₀ v =
      spechtSubrepresentationEquivCharTwistSignDualTranspose t₀ v :=
  Representation.Equiv.mk_apply _ v

private theorem spechtModuleEquivCharTwistSignDualConjugateAux_eq_sign_smul {D E : YoungDiagram}
    (h : D.transpose = E) (hD : n = D.card) (hE : n = E.card) (t₀ t₁ : YoungTableau D)
    (v : (spechtSubrepresentation (R := R) D).toSubmodule) :
    spechtModuleEquivCharTwistSignDualConjugateAux h hD hE t₁ v =
      ((Equiv.Perm.sign (relabelPerm t₁ t₀) : ℤ) : R) •
        spechtModuleEquivCharTwistSignDualConjugateAux h hD hE t₀ v := by
  subst h
  rw [spechtModuleEquivCharTwistSignDualConjugateAux_rfl_apply,
    spechtModuleEquivCharTwistSignDualConjugateAux_rfl_apply]
  exact spechtSubrepresentationEquivCharTwistSignDualTranspose_eq_sign_smul t₀ t₁ v

private theorem spechtModuleEquivCharTwistSignDualConjugateAux_polytabloid_of_rowIndex_eq
    {D E : YoungDiagram} (h : D.transpose = E) (hD : n = D.card) (hE : n = E.card)
    (t₀ t : YoungTableau D) (u : YoungTableau E)
    (hu : ∀ k, rowIndex u k = colIndex t (Fin.cast (hE.symm.trans hD) k))
    (w : (spechtSubrepresentation (R := R) E).toSubmodule) :
    spechtModuleEquivCharTwistSignDualConjugateAux h hD hE t₀
        ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩ w =
      ((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) *
        (w : (permutationModule (R := R) (shapePartition E)).V).coeff (tabloid u) := by
  subst h
  have hut : tabloid u = tabloid (transpose t) :=
    tabloid_eq_iff_rowIndex_eq.mpr <| funext fun k => (hu k).trans (rowIndex_transpose t k).symm
  rw [hut, spechtModuleEquivCharTwistSignDualConjugateAux_rfl_apply,
    spechtSubrepresentationEquivCharTwistSignDualTranspose_polytabloid]

private theorem spechtModuleEquivCharTwistSignDualConjugateAux_monoidAlgebraScalarMap (S : Type*)
    [CommRing S] [Algebra R S] {D E : YoungDiagram} (h : D.transpose = E)
    (hD : n = D.card) (hE : n = E.card) (t₀ : YoungTableau D)
    {v : (spechtSubrepresentation (R := R) D).toSubmodule}
    {w : (spechtSubrepresentation (R := R) E).toSubmodule}
    {v' : (spechtSubrepresentation (R := S) D).toSubmodule}
    {w' : (spechtSubrepresentation (R := S) E).toSubmodule}
    (hv : monoidAlgebraScalarMap R S _ (v : (permutationModule (shapePartition D)).V) =
      (v' : (permutationModule (shapePartition D)).V))
    (hw : monoidAlgebraScalarMap R S _ (w : (permutationModule (shapePartition E)).V) =
      (w' : (permutationModule (shapePartition E)).V)) :
    spechtModuleEquivCharTwistSignDualConjugateAux h hD hE t₀ v' w' =
      algebraMap R S (spechtModuleEquivCharTwistSignDualConjugateAux h hD hE t₀ v w) := by
  subst h
  rw [spechtModuleEquivCharTwistSignDualConjugateAux_rfl_apply,
    spechtModuleEquivCharTwistSignDualConjugateAux_rfl_apply]
  exact spechtSubrepresentationEquivCharTwistSignDualTranspose_monoidAlgebraScalarMap S t₀ hv hw

/-- **The Specht module of a partition is the sign twist of the dual of the Specht module of the
conjugate partition**, `S^μ ≅ (S^(μᵗ))^* ⊗ sgn` as representations of `Sₙ` over every commutative
ring. It depends on the base tableau `t₀` through a sign only
(`TauCeti.spechtModuleEquivCharTwistSignDualConjugate_eq_sign_smul`). -/
noncomputable def spechtModuleEquivCharTwistSignDualConjugate (μ : n.Partition)
    (t₀ : YoungTableau (YoungDiagram.ofPartition μ)) :
    Representation.Equiv (spechtModule (R := R) μ).ρ
      (Representation.charTwist (signLinearCharacter R (Fin n))
        (Representation.dual (spechtModule (R := R) μ.conjugate).ρ)) :=
  spechtModuleEquivCharTwistSignDualConjugateAux (YoungDiagram.ofPartition_conjugate μ).symm
    (YoungDiagram.card_ofPartition μ).symm (YoungDiagram.card_ofPartition μ.conjugate).symm t₀

/-- Changing the base tableau multiplies the equivalence `S^μ ≅ (S^(μᵗ))^* ⊗ sgn` of
representations of `Sₙ` by a sign. -/
theorem spechtModuleEquivCharTwistSignDualConjugate_eq_sign_smul (μ : n.Partition)
    (t₀ t₁ : YoungTableau (YoungDiagram.ofPartition μ)) (v : spechtModule (R := R) μ) :
    spechtModuleEquivCharTwistSignDualConjugate μ t₁ v =
      ((Equiv.Perm.sign (relabelPerm t₁ t₀) : ℤ) : R) •
        spechtModuleEquivCharTwistSignDualConjugate μ t₀ v := by
  rw [spechtModuleEquivCharTwistSignDualConjugate, spechtModuleEquivCharTwistSignDualConjugate]
  exact spechtModuleEquivCharTwistSignDualConjugateAux_eq_sign_smul _ _ _ t₀ t₁ v

/-- The functional on `S^(μᵗ)` attached to the polytabloid `e_t` reads off the coefficient of the
tabloid whose rows are the columns of `t`, up to the sign of the relabeling from `t₀` to `t`. The
tabloid is given by any tableau `u` of the conjugate shape with those rows. -/
theorem spechtModuleEquivCharTwistSignDualConjugate_polytabloid_of_rowIndex_eq (μ : n.Partition)
    (t₀ t : YoungTableau (YoungDiagram.ofPartition μ))
    (u : YoungTableau (YoungDiagram.ofPartition μ.conjugate))
    (hu : ∀ k, rowIndex u k = colIndex t (Fin.cast (by simp) k))
    (w : spechtModule (R := R) μ.conjugate) :
    spechtModuleEquivCharTwistSignDualConjugate μ t₀
        ⟨polytabloid t, polytabloid_mem_spechtSubrepresentation t⟩ w =
      ((Equiv.Perm.sign (relabelPerm t₀ t) : ℤ) : R) *
        (w : (permutationModule (R := R)
          (shapePartition (YoungDiagram.ofPartition μ.conjugate))).V).coeff (tabloid u) := by
  rw [spechtModuleEquivCharTwistSignDualConjugate]
  exact spechtModuleEquivCharTwistSignDualConjugateAux_polytabloid_of_rowIndex_eq _ _ _ t₀ t u hu w

/-- **The equivalence `S^μ ≅ (S^(μᵗ))^* ⊗ sgn` of representations of `Sₙ` commutes with a change of
coefficient ring**, in the sense of
`TauCeti.spechtSubrepresentationEquivCharTwistSignDualTranspose_monoidAlgebraScalarMap`. -/
theorem spechtModuleEquivCharTwistSignDualConjugate_monoidAlgebraScalarMap (S : Type*) [CommRing S]
    [Algebra R S] (μ : n.Partition) (t₀ : YoungTableau (YoungDiagram.ofPartition μ))
    {v : spechtModule (R := R) μ} {w : spechtModule (R := R) μ.conjugate}
    {v' : spechtModule (R := S) μ} {w' : spechtModule (R := S) μ.conjugate}
    (hv : monoidAlgebraScalarMap R S _
        (v : (permutationModule (shapePartition (YoungDiagram.ofPartition μ))).V) =
      (v' : (permutationModule (shapePartition (YoungDiagram.ofPartition μ))).V))
    (hw : monoidAlgebraScalarMap R S _
        (w : (permutationModule (shapePartition (YoungDiagram.ofPartition μ.conjugate))).V) =
      (w' : (permutationModule (shapePartition (YoungDiagram.ofPartition μ.conjugate))).V)) :
    spechtModuleEquivCharTwistSignDualConjugate μ t₀ v' w' =
      algebraMap R S (spechtModuleEquivCharTwistSignDualConjugate μ t₀ v w) := by
  rw [spechtModuleEquivCharTwistSignDualConjugate, spechtModuleEquivCharTwistSignDualConjugate]
  exact spechtModuleEquivCharTwistSignDualConjugateAux_monoidAlgebraScalarMap S _ _ _ t₀ hv hw

variable (R) in
open CategoryTheory MonoidalCategory in
/-- **The sign twist of `S^μ` is isomorphic to `S^(μᵗ)` exactly when `S^(μᵗ)` is self-dual.**
Twisting both sides of `TauCeti.spechtModuleEquivCharTwistSignDualConjugate` by the sign identifies
`S^μ ⊗ sgn` with the contragredient of `S^(μᵗ)`. The self-duality need not come from the tabloid
form. -/
theorem spechtModule_tensor_sign_iso_iff (μ : n.Partition) :
    Nonempty (spechtModule (R := R) μ ⊗ FDRep.ofLinearCharacter (signLinearCharacter R (Fin n)) ≅
      spechtModule (R := R) μ.conjugate) ↔
    Nonempty (Representation.Equiv (spechtModule (R := R) μ.conjugate).ρ
      (Representation.dual (spechtModule (R := R) μ.conjugate).ρ)) := by
  obtain ⟨t⟩ := YoungTableau.nonempty (YoungDiagram.ofPartition μ)
  have e := (spechtModuleEquivCharTwistSignDualConjugate (R := R) μ t).charTwist
    (signLinearCharacter R (Fin n))
  rw [Representation.charTwist_charTwist, signLinearCharacter_mul_self,
    Representation.charTwist_one] at e
  let signRep := Representation.ofLinearCharacter (signLinearCharacter R (Fin n))
  have tensor := FDRep.tprodEquiv (spechtModule (R := R) μ) (FDRep.of signRep)
  rw [FDRep.of_ρ' signRep] at tensor
  let tensorToDual := tensor.trans <|
    (Representation.tprodOfLinearCharacterEquivCharTwist _ _).trans e
  rw [FDRep.ofLinearCharacter_def, nonempty_fdRepIso_iff]
  exact Nonempty.congr (fun i => i.symm.trans tensorToDual) (fun j => tensorToDual.trans j.symm)

end Partition

end TauCeti
