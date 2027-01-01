/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Polynomial.Taylor
public import TauCeti.FieldTheory.Finite.Card
public import TauCeti.LinearAlgebra.SymmetricPower.FinTwo
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Map
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Borel
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Basic
public import TauCeti.RepresentationTheory.ClassicalGroups.SymmetricPower.Polynomial
public import TauCeti.RingTheory.MvPolynomial.PolynomialOperator
public import TauCeti.RepresentationTheory.ClassicalGroups.Determinant
public import TauCeti.RepresentationTheory.Character.Twist

/-!
# Borel cohomology of symmetric powers of a plane

Let `F` be a finite field of order `p ^ r`, `B` an upper-triangular subgroup of `GL₂(F)` whose
diagonal entries lie in a subgroup `T` of the diagonal torus, and let `k < p` and `j : ℤ`.
The group `B` acts on `Symᵏ(E²) ⊗ detʲ` over a field `E` containing `F`. This module builds
the Borel subgroups, the polynomial model of the symmetric power, and the explicit torus and
unipotent actions used in the resonance argument. The companion module
`TauCeti.RepresentationTheory.GL2.BorelCohomology.Vanishing` proves the resulting vanishing of
`H¹(B, Symᵏ ⊗ detʲ)`, and of `H¹(G, Symᵏ ⊗ detʲ)` for every `B ≤ G ≤ GL₂(F)` with
`p ∤ [G : B]`.
-/

public section

open TauCeti Matrix Polynomial
open scoped TensorProduct

namespace TauCeti.GL2

variable {F : Type*} [Field F]

/-- The Borel subgroup of `GL₂(F)` whose diagonal entries lie in a subgroup `T` of the diagonal
torus `Fˣ × Fˣ`. -/
def borelSubgroup (T : Subgroup (Fˣ × Fˣ)) : Subgroup (GL (Fin 2) F) :=
  (T.comap (GL2Borel.diag (R := F))).map (GL2Borel F).subtype

/-- Membership in the Borel subgroup attached to `T`. -/
theorem mem_borelSubgroup_iff {T : Subgroup (Fˣ × Fˣ)} {g : GL (Fin 2) F} :
    g ∈ borelSubgroup T ↔ ∃ hg : g ∈ GL2Borel F, GL2Borel.diag ⟨g, hg⟩ ∈ T := by
  constructor
  · intro h
    rcases Subgroup.mem_map.1 h with ⟨b, hb, hbg⟩
    rw [Subgroup.mem_comap] at hb
    have hg : g ∈ GL2Borel F := hbg ▸ b.property
    have hb' : (⟨g, hg⟩ : GL2Borel F) = b := Subtype.ext hbg.symm
    exact ⟨hg, hb' ▸ hb⟩
  · rintro ⟨hg, hT⟩
    exact Subgroup.mem_map.2 ⟨⟨g, hg⟩, by simpa using hT, rfl⟩

/-- The diagonal torus maps into the Borel subgroup attached to `T`. -/
def torusToBorel {T : Subgroup (Fˣ × Fˣ)} (t : T) : borelSubgroup T :=
  ⟨(GL2Borel.torusHom t.val : GL (Fin 2) F), by
    refine (mem_borelSubgroup_iff).2 ⟨(GL2Borel.torusHom t.val).property, ?_⟩
    rw [GL2Borel.diag_torusHom]
    exact t.property⟩

/-- The underlying matrix of `torusToBorel` is `GL2Borel.torusHom`. -/
@[simp]
theorem coe_torusToBorel {T : Subgroup (Fˣ × Fˣ)} (t : T) :
    ((torusToBorel t : borelSubgroup T) : GL (Fin 2) F) = GL2Borel.torusHom t.val :=
  (rfl)

/-- The diagonal torus maps homomorphically into the Borel subgroup attached to `T`. -/
def torusToBorelHom (T : Subgroup (Fˣ × Fˣ)) : T →* borelSubgroup T where
  toFun := torusToBorel
  map_one' := by apply Subtype.ext; simp [coe_torusToBorel]
  map_mul' t s := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, coe_torusToBorel, map_mul]

/-- `torusToBorelHom` agrees with `torusToBorel` on elements. -/
@[simp]
theorem torusToBorelHom_apply {T : Subgroup (Fˣ × Fˣ)} (t : T) :
    torusToBorelHom T t = torusToBorel t :=
  (rfl)

/-- The upper unipotent matrix `!![1, x; 0, 1]` lies in every Borel subgroup attached to `T`. -/
def unipotentToBorel (T : Subgroup (Fˣ × Fˣ)) (x : F) : borelSubgroup T :=
  ⟨Matrix.GeneralLinearGroup.upperRightHom x, by
    refine (mem_borelSubgroup_iff).2
      ⟨GL2Borel.upperRightHom_mem (R := F) x, ?_⟩
    have h : (⟨Matrix.GeneralLinearGroup.upperRightHom x,
        GL2Borel.upperRightHom_mem (R := F) x⟩ : GL2Borel F) = GL2Borel.unipotentHom x :=
      Subtype.ext (GL2Borel.coe_unipotentHom x).symm
    rw [h, GL2Borel.diag_unipotentHom]
    exact T.one_mem⟩

/-- The underlying matrix of `unipotentToBorel` is the upper-right elementary matrix. -/
@[simp]
theorem coe_unipotentToBorel {T : Subgroup (Fˣ × Fˣ)} (x : F) :
    ((unipotentToBorel T x : borelSubgroup T) : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.upperRightHom x :=
  (rfl)

/-- The unipotent element attached to `0` is the identity. -/
@[simp]
theorem unipotentToBorel_zero (T : Subgroup (Fˣ × Fˣ)) :
    unipotentToBorel T 0 = 1 := by
  apply Subtype.ext
  simp [coe_unipotentToBorel]

/-- The unipotent embedding is additive in its parameter. -/
theorem unipotentToBorel_add (T : Subgroup (Fˣ × Fˣ)) (x y : F) :
    unipotentToBorel T (x + y) = unipotentToBorel T x * unipotentToBorel T y := by
  apply Subtype.ext
  simp only [coe_unipotentToBorel, Subgroup.coe_mul]
  exact Matrix.GeneralLinearGroup.upperRightHom.map_add_eq_mul x y

/-- Every element of the Borel subgroup attached to `T` is a diagonal element from `T` times an
upper unipotent element. -/
theorem exists_torus_mul_unipotent {T : Subgroup (Fˣ × Fˣ)} (g : borelSubgroup T) :
    ∃ (t : T) (x : F), g = torusToBorel t * unipotentToBorel T x := by
  obtain ⟨hg, hT⟩ := (mem_borelSubgroup_iff).1 g.property
  let b : GL2Borel F := ⟨g.val, hg⟩
  let x : F := (((GL2Borel.diag b).1⁻¹ : Fˣ) : F) *
    ((g.val : Matrix (Fin 2) (Fin 2) F) 0 1)
  refine ⟨⟨GL2Borel.diag b, hT⟩, x, ?_⟩
  apply Subtype.ext
  have hbval := congrArg (fun y : GL2Borel F => (y : GL (Fin 2) F))
    (GL2Borel.eq_torusHom_mul_unipotentHom b)
  simp only [Subgroup.coe_mul, coe_torusToBorel, coe_unipotentToBorel,
    GL2Borel.coe_unipotentHom] at hbval ⊢
  exact hbval

/-- Conjugation by a diagonal element scales the parameter of an upper unipotent element by the
ratio of the diagonal entries. -/
theorem torus_conj_unipotent {T : Subgroup (Fˣ × Fˣ)} (t : T) (x : F) :
    torusToBorel t * unipotentToBorel T x * (torusToBorel t)⁻¹ =
      unipotentToBorel T ((((t.val.1 / t.val.2 : Fˣ) : F)) * x) := by
  apply Subtype.ext
  have h00 : (((GL2Borel.torusHom t.val : GL2Borel F) : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 0 0 = ((t.val.1 : Fˣ) : F) := by
    rw [GL2Borel.coe_torusHom_eq_diagonal]
    simp
  have h11 : (((GL2Borel.torusHom t.val : GL2Borel F) : GL (Fin 2) F) :
      Matrix (Fin 2) (Fin 2) F) 1 1 = ((t.val.2 : Fˣ) : F) := by
    rw [GL2Borel.coe_torusHom_eq_diagonal]
    simp
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_torusToBorel, coe_unipotentToBorel]
  rw [Matrix.GeneralLinearGroup.upperRightHom_conj_of_upperTriangular
    (GL2Borel.apply_one_zero (GL2Borel.torusHom t.val)) x, h00, h11]
  congr 1
  simp [div_eq_mul_inv]


section PolynomialModel

open Polynomial

variable {E : Type*} [Field E]

/-- The linear map `Symᵏ(E²) → E[X]` sending the `m`-th monomial `e₀^{k-m} e₁^m` to `X^m`. -/
noncomputable def symToPoly (k : ℕ) : Sym[E]^k(Fin 2 → E) →ₗ[E] E[X] :=
  (symFinTwoBasis E k).constr E fun j => (X : E[X]) ^ (j : ℕ)

/-- The value of `symToPoly` on a monomial basis vector. -/
@[simp]
theorem symToPoly_symFinTwoMonomial (k : ℕ) (j : Fin (k + 1)) :
    symToPoly (E := E) k (symFinTwoMonomial E k j) = X ^ (j : ℕ) := by
  rw [← symFinTwoBasis_apply]
  exact (symFinTwoBasis E k).constr_basis E (fun j : Fin (k + 1) => (X : E[X]) ^ (j : ℕ)) j

/-- `symToPoly` maps the symmetric power into polynomials of degree at most `k`. -/
theorem natDegree_symToPoly_le (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    (symToPoly (E := E) k v).natDegree ≤ k := by
  conv_lhs => rw [← (symFinTwoBasis E k).sum_repr v]
  rw [map_sum]
  simp only [map_smul, symFinTwoBasis_apply, symToPoly_symFinTwoMonomial]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
  refine (Polynomial.natDegree_smul_le ((symFinTwoBasis E k).repr v j) _).trans ?_
  exact (Polynomial.natDegree_X_pow_le j).trans (Nat.lt_succ_iff.mp j.isLt)

/-- The inverse of `symToPoly` on polynomials of degree at most `k`. -/
noncomputable def polyToSym (k : ℕ) (P : E[X]) : Sym[E]^k(Fin 2 → E) :=
  ∑ j : Fin (k + 1), P.coeff (j : ℕ) • symFinTwoBasis E k j

/-- The linear map underlying `polyToSym`. -/
noncomputable def polyToSymₗ (k : ℕ) : E[X] →ₗ[E] Sym[E]^k(Fin 2 → E) where
  toFun := polyToSym k
  map_add' P Q := by
    simp [polyToSym, add_smul, Finset.sum_add_distrib]
  map_smul' r P := by
    simp [polyToSym, mul_smul, Finset.smul_sum]

/-- `polyToSymₗ` agrees with `polyToSym`. -/
@[simp]
theorem polyToSymₗ_apply (k : ℕ) (P : E[X]) : polyToSymₗ k P = polyToSym k P :=
  (rfl)

/-- `polyToSym` is a right inverse of `symToPoly` on polynomials of degree at most `k`. -/
theorem symToPoly_polyToSym (k : ℕ) {P : E[X]} (hP : P.natDegree ≤ k) :
    symToPoly (E := E) k (polyToSym k P) = P := by
  ext n
  have hsum : symToPoly (E := E) k (polyToSym k P) =
      ∑ j : Fin (k + 1), P.coeff (j : ℕ) • (X : E[X]) ^ (j : ℕ) := by
    simp only [polyToSym, map_sum, map_smul, symFinTwoBasis_apply, symToPoly_symFinTwoMonomial]
  rw [hsum]
  have hcoeff :
      (∑ j : Fin (k + 1), P.coeff (j : ℕ) • (X : E[X]) ^ (j : ℕ)).coeff n =
        ∑ j : Fin (k + 1), if n = (j : ℕ) then P.coeff (j : ℕ) else 0 := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow, smul_eq_mul,
      mul_ite, mul_one, mul_zero]
  rw [hcoeff]
  by_cases hn : n ≤ k
  · let j₀ : Fin (k + 1) := ⟨n, Nat.lt_succ_of_le hn⟩
    rw [Finset.sum_eq_single j₀]
    · simp [j₀]
    · intro j _ hj
      have hne : n ≠ (j : ℕ) := by
        intro h
        apply hj
        have hjval : (j : ℕ) = (j₀ : ℕ) := h.symm.trans (by simp [j₀])
        exact Fin.ext hjval
      simp [hne]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  · have hn' : k < n := Nat.lt_of_not_le hn
    have hcoeffzero : P.coeff n = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (Nat.lt_of_le_of_lt hP hn')
    rw [hcoeffzero, Finset.sum_eq_zero]
    intro j _
    have hne : n ≠ (j : ℕ) := by
      have := j.isLt
      omega
    simp [hne]

/-- `polyToSym` is a left inverse of `symToPoly`. -/
theorem polyToSym_symToPoly (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    polyToSym k (symToPoly (E := E) k v) = v := by
  have hsum : symToPoly (E := E) k v =
      ∑ j : Fin (k + 1), (symFinTwoBasis E k).repr v j • (X : E[X]) ^ (j : ℕ) := by
    conv_lhs => rw [← (symFinTwoBasis E k).sum_repr v]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symFinTwoBasis_apply, map_smul, symToPoly_symFinTwoMonomial]
  rw [polyToSym, hsum]
  have hcoeff (i : Fin (k + 1)) :
      (∑ j : Fin (k + 1), (symFinTwoBasis E k).repr v j • (X : E[X]) ^ (j : ℕ)).coeff (i : ℕ) =
        (symFinTwoBasis E k).repr v i := by
    rw [← Polynomial.lcoeff_apply, map_sum]
    simp only [Polynomial.lcoeff_apply]
    have hsum' :
        (∑ j : Fin (k + 1), ((symFinTwoBasis E k).repr v j • (X : E[X]) ^ (j : ℕ)).coeff (i : ℕ)) =
          ∑ j : Fin (k + 1),
            if (i : ℕ) = (j : ℕ) then (symFinTwoBasis E k).repr v j else 0 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      split_ifs with hij
      · simp
      · simp
    rw [hsum', Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      have hne : (i : ℕ) ≠ (j : ℕ) := fun h => hji (Fin.ext h).symm
      simp [hne]
    · intro hi
      exact (hi (Finset.mem_univ _)).elim
  simp only [hcoeff]
  exact (symFinTwoBasis E k).sum_repr v

/-- The polynomial model of `Symᵏ(E²)`: a linear equivalence with the polynomials of degree at
most `k`. -/
noncomputable def symPolyEquiv (k : ℕ) :
    Sym[E]^k(Fin 2 → E) ≃ₗ[E] Polynomial.degreeLE E k where
  toFun v := ⟨symToPoly k v, Polynomial.mem_degreeLE.mpr (by
    simpa using (Polynomial.degree_le_natDegree (p := symToPoly k v)).trans
      (by exact_mod_cast natDegree_symToPoly_le k v))⟩
  invFun P := polyToSym k (P : E[X])
  map_add' v w := by
    apply Subtype.ext
    simp
  map_smul' c v := by
    apply Subtype.ext
    simp [symToPoly]
  left_inv v := polyToSym_symToPoly k v
  right_inv P := by
    apply Subtype.ext
    exact symToPoly_polyToSym k (Polynomial.natDegree_le_of_degree_le
      (Polynomial.mem_degreeLE.mp P.property))

end PolynomialModel


section Representation

variable {F E : Type*} [Field F] [Field E]

/-- The Borel subgroup of `GL₂(F)` attached to `T`, mapped entrywise into `GL₂(E)` along `φ`. -/
noncomputable def borelMap (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) :
    borelSubgroup T →* GL (Fin 2) E :=
  (Matrix.GeneralLinearGroup.map φ).comp (borelSubgroup T).subtype

/-- `borelMap` applies `φ` to the entries of a Borel matrix. -/
@[simp]
theorem borelMap_apply (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (g : borelSubgroup T) :
    borelMap φ T g = Matrix.GeneralLinearGroup.map φ g.val :=
  (rfl)

/-- The symmetric-power representation of the Borel subgroup on `Symᵏ(E²)`. -/
noncomputable def borelSymRep (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) :
    Representation E (borelSubgroup T) (Sym[E]^k(Fin 2 → E)) :=
  (symPowerRep E 2 k).comp (borelMap φ T)

/-- The determinant character of the Borel subgroup, valued in `Eˣ`. -/
noncomputable def borelDetChar (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) :
    borelSubgroup T →* Eˣ :=
  (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)).comp (borelMap φ T)

/-- The representation `Symᵏ(E²) ⊗ detʲ` of the Borel subgroup. -/
noncomputable def borelCoeffRep (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Representation E (borelSubgroup T) (Sym[E]^k(Fin 2 → E)) :=
  Representation.charTwist ((borelDetChar φ T) ^ j) (borelSymRep φ T k)

/-- The image of the diagonal torus under `borelMap`. -/
theorem borelMap_torus (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (t : T) :
    borelMap φ T (torusToBorel t) =
      GeneralLinearGroup.diagonal
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) := by
  rw [borelMap_apply, coe_torusToBorel, GL2Borel.coe_torusHom_eq_diagonal, map_diagGL]

/-- The image of the upper unipotent subgroup under `borelMap`. -/
theorem borelMap_unipotent (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (x : F) :
    borelMap φ T (unipotentToBorel T x) =
      Matrix.GeneralLinearGroup.upperRightHom (φ x) := by
  rw [borelMap_apply, coe_unipotentToBorel, Matrix.GeneralLinearGroup.map_upperRightHom]

/-- The determinant character of the diagonal torus. -/
theorem borelDetChar_torus (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (t : T) :
    borelDetChar φ T (torusToBorel t) =
      Units.map (φ : F →* E) (t.val.1 * t.val.2) := by
  rw [borelDetChar, MonoidHom.comp_apply, borelMap_torus, TauCeti.det_diagGL]
  simp [Fin.prod_univ_two]



/-- Dehomogenize a binary form of degree `k` by setting the first variable to `1`, giving a
polynomial of degree at most `k`. -/
noncomputable def binaryFormToPoly (k : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin 2) E k →ₗ[E] E[X] where
  toFun P := MvPolynomial.aeval (fun i : Fin 2 => if i = 0 then (1 : E[X]) else X)
    (P : MvPolynomial (Fin 2) E)
  map_add' P Q := by simp
  map_smul' c P := by simp

/-- Dehomogenizing the binary monomial `x^(k-i) y^i` gives `X^i`. -/
theorem binaryFormToPoly_polynomialMonomial (k i : ℕ) (hi : i ≤ k) :
    binaryFormToPoly (E := E) k
      ⟨polynomialMonomial E k i, polynomialMonomial_mem_homogeneousSubmodule E k i⟩ =
        X ^ i := by
  dsimp only [binaryFormToPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [polynomialMonomial_of_le hi]
  simp

/-- The `m`-th monomial basis vector of `Symᵏ(E²)` is the pure symmetric tensor with `k - m`
copies of the first standard vector and `m` copies of the second. -/
theorem symFinTwoBasis_eq_tprod_basis (k : ℕ) (m : Fin (k + 1)) :
    symFinTwoBasis E k m =
      ⨂ₛ[E] l : Fin k,
        (Pi.single (if (l : ℕ) < k - (m : ℕ) then 0 else 1) (1 : E) : Fin 2 → E) := by
  rw [symFinTwoBasis_apply, symFinTwoMonomial_eq_symmetricPower]
  have hsym : Sym.ofFn (fun l : Fin k => if (l : ℕ) < k - (m : ℕ) then (0 : Fin 2) else 1) =
      (symFinTwoEquiv k).symm ⟨k - (m : ℕ), by omega⟩ := by
    apply (symFinTwoEquiv k).injective
    rw [Equiv.apply_symm_apply]
    apply Fin.ext
    rw [coe_symFinTwoEquiv_apply, Sym.count_coe_ofFn]
    have hfilt : (Finset.univ.filter fun i : Fin k =>
        (if (i : ℕ) < k - (m : ℕ) then (0 : Fin 2) else 1) = 0) =
        (Finset.univ.filter fun i : Fin k => (i : ℕ) < k - (m : ℕ)) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases h : (i : ℕ) < k - (m : ℕ)
      · simp [h]
      · simp [h]
    rw [hfilt, Fin.card_filter_val_lt, min_eq_right (Nat.sub_le k m)]
  conv_lhs => rw [Module.Basis.symmetricPower_apply]
  rw [← hsym, SymmetricPower.tprodOfSym_ofFn]
  simp [Pi.basisFun_apply]

/-- The symmetric-power basis vector is sent to the binary monomial by the polynomial model. -/
theorem symPowerRepEquivPolynomialRep_symFinTwoBasis (k : ℕ) (m : Fin (k + 1)) :
    symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m) =
      ⟨polynomialMonomial E k m, polynomialMonomial_mem_homogeneousSubmodule E k m⟩ := by
  apply Subtype.ext
  rw [symFinTwoBasis_eq_tprod_basis]
  exact coe_symPowerRepEquivPolynomialRep_tprod_ite (Nat.lt_succ_iff.mp m.isLt)

/-- `symToPoly` is the dehomogenization of the binary-form model of a symmetric power. -/
theorem symToPoly_eq_binaryFormToPoly_symPowerRep (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k v =
      binaryFormToPoly (E := E) k (symPowerRepEquivPolynomialRep E 2 k v) := by
  rw [← (symFinTwoBasis E k).sum_repr v]
  have hR : symPowerRepEquivPolynomialRep E 2 k
      (∑ j : Fin (k + 1), (symFinTwoBasis E k).repr v j • symFinTwoBasis E k j) =
      ∑ j : Fin (k + 1), (symFinTwoBasis E k).repr v j •
        symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k j) := by
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul]
  rw [hR]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [symFinTwoBasis_apply, symToPoly_symFinTwoMonomial]
  rw [← symFinTwoBasis_apply (R := E) k j, symPowerRepEquivPolynomialRep_symFinTwoBasis]
  rw [binaryFormToPoly_polynomialMonomial k (j : ℕ) (Nat.lt_succ_iff.mp j.isLt)]



section ActionOnPolynomials

/-- The upper transvection equals the standard transvection matrix. -/
theorem upperRightHom_eq_transvection (t : E) :
    (Matrix.GeneralLinearGroup.upperRightHom t : Matrix (Fin 2) (Fin 2) E) =
      Matrix.transvection (0 : Fin 2) 1 t := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.GeneralLinearGroup.upperRightHom, Matrix.transvection]

/-- The Taylor expansion of `X^k` as a binomial sum. -/
theorem taylor_X_pow_expand (k : ℕ) (t : E) :
    Polynomial.taylor t (X ^ k) =
      ∑ r ∈ Finset.range (k + 1), ((k.choose r : E) * t ^ r) • X ^ (k - r) := by
  rw [Polynomial.taylor_X_pow]
  rw [(commute_X (C t : E[X])).add_pow]
  rw [← Finset.sum_range_reflect (fun r : ℕ => ((k.choose r : E) * t ^ r) • X ^ (k - r)) (k + 1)]
  refine Finset.sum_congr rfl fun r hr => ?_
  have hr' : r ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  have hsub : k - (k - r) = r := Nat.sub_sub_self hr'
  rw [show k + 1 - 1 - r = k - r by omega, hsub, Nat.choose_symm hr']
  rw [Polynomial.smul_eq_C_mul]
  simp only [map_mul, map_pow, map_natCast]
  ring

/-- Evaluating a binary monomial at `x = 1` gives `X^i`. -/
theorem aeval_dehomog_polynomialMonomial (k i : ℕ) (hi : i ≤ k) :
    MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then (1 : E[X]) else X)
      (polynomialMonomial E k i) = X ^ i := by
  rw [polynomialMonomial_of_le hi]
  simp

/-- The polynomial model of the symmetric power intertwines the upper unipotent action with
translation. On a monomial basis vector this is the binomial theorem. -/
theorem symToPoly_symPowerRep_upperRightHom_basis (k : ℕ) (t : E) (m : Fin (k + 1)) :
    symToPoly (E := E) k (symPowerRep E 2 k
        (Matrix.GeneralLinearGroup.upperRightHom t) (symFinTwoBasis E k m)) =
      Polynomial.taylor t (X ^ (m : ℕ)) := by
  rw [symToPoly_eq_binaryFormToPoly_symPowerRep]
  have hrep : symPowerRepEquivPolynomialRep E 2 k
      (symPowerRep E 2 k (Matrix.GeneralLinearGroup.upperRightHom t) (symFinTwoBasis E k m)) =
      polynomialRep (Fin 2) E k (Matrix.GeneralLinearGroup.upperRightHom t)
        (symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m)) := by
    apply Subtype.ext
    rw [coe_symPowerRepEquivPolynomialRep_symPowerRep, coe_polynomialRep_apply]
  rw [hrep, symPowerRepEquivPolynomialRep_symFinTwoBasis]
  dsimp only [binaryFormToPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [coe_polynomialRep_apply, upperRightHom_eq_transvection,
    polynomialAction_transvection_zero_one_polynomialMonomial t (Nat.lt_succ_iff.mp m.isLt)]
  rw [map_sum]
  simp only [map_smul]
  have hterm (r : ℕ) :
      (MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then (1 : E[X]) else X))
        (polynomialMonomial E k ((m : ℕ) - r)) = X ^ ((m : ℕ) - r) :=
    aeval_dehomog_polynomialMonomial k ((m : ℕ) - r)
      (le_trans (Nat.sub_le _ _) (Nat.lt_succ_iff.mp m.isLt))
  simp_rw [hterm]
  rw [taylor_X_pow_expand (m : ℕ) t]
  refine (Finset.sum_subset (s₁ := Finset.range ((m : ℕ) + 1))
    (s₂ := Finset.range (k + 1))
    (f := fun r : ℕ => (((m : ℕ).choose r : E) * t ^ r) • (X : E[X]) ^ ((m : ℕ) - r)) ?_ ?_).symm
  · intro x hx
    simp only [Finset.mem_range] at hx ⊢
    have := m.isLt
    omega
  · intro r hr hrm
    have hgt : (m : ℕ) < r := by
      simp only [Finset.mem_range] at hr hrm
      omega
    rw [Nat.choose_eq_zero_of_lt hgt]
    simp

/-- The symmetric-power action of a diagonal matrix on a monomial basis vector. -/
theorem symToPoly_symPowerRep_diagonal_basis (k : ℕ) (u : Fin 2 → Eˣ) (m : Fin (k + 1)) :
    symToPoly (E := E) k (symPowerRep E 2 k
        (GeneralLinearGroup.diagonal u) (symFinTwoBasis E k m)) =
      (((u 0 ^ (k - (m : ℕ)) * u 1 ^ (m : ℕ) : Eˣ) : E)) • X ^ (m : ℕ) := by
  rw [symToPoly_eq_binaryFormToPoly_symPowerRep]
  have hrep : symPowerRepEquivPolynomialRep E 2 k
      (symPowerRep E 2 k (GeneralLinearGroup.diagonal u) (symFinTwoBasis E k m)) =
      polynomialRep (Fin 2) E k (GeneralLinearGroup.diagonal u)
        (symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m)) := by
    apply Subtype.ext
    rw [coe_symPowerRepEquivPolynomialRep_symPowerRep, coe_polynomialRep_apply]
  rw [hrep, symPowerRepEquivPolynomialRep_symFinTwoBasis]
  have hpoly : polynomialRep (Fin 2) E k (GeneralLinearGroup.diagonal u)
      ⟨polynomialMonomial E k (m : ℕ),
        polynomialMonomial_mem_homogeneousSubmodule E k (m : ℕ)⟩ =
      (((u 0 ^ (k - (m : ℕ)) * u 1 ^ (m : ℕ) : Eˣ) : E)) •
        ⟨polynomialMonomial E k (m : ℕ),
          polynomialMonomial_mem_homogeneousSubmodule E k (m : ℕ)⟩ := by
    apply Subtype.ext
    rw [coe_polynomialRep_apply, Submodule.coe_smul]
    have hdiag : (GeneralLinearGroup.diagonal u : Matrix (Fin 2) (Fin 2) E) =
        Matrix.diagonal (fun i => (u i : E)) :=
      GeneralLinearGroup.coe_diagonal_apply u
    rw [hdiag]
    have hcast : (((u 0 ^ (k - (m : ℕ)) * u 1 ^ (m : ℕ) : Eˣ) : E)) =
        (u 0 : E) ^ (k - (m : ℕ)) * (u 1 : E) ^ (m : ℕ) := by
      simp [Units.val_mul, Units.val_pow_eq_pow_val]
    rw [hcast]
    exact polynomialAction_diagonal_polynomialMonomial (R := E) (d := k) (i := (m : ℕ))
      (fun i => (u i : E))
  rw [hpoly, map_smul, binaryFormToPoly_polynomialMonomial k (m : ℕ) (Nat.lt_succ_iff.mp m.isLt)]

/-- Coefficient extraction on the monomial basis of `Symᵏ(E²)`. -/
theorem symToPoly_coeff (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symToPoly (E := E) k v).coeff m =
      if h : m ≤ k then ((symFinTwoBasis E k).repr v ⟨m, Nat.lt_succ_of_le h⟩) else 0 := by
  conv_lhs => rw [← (symFinTwoBasis E k).sum_repr v]
  have hsum : (symToPoly (E := E) k
      (∑ j : Fin (k + 1), (symFinTwoBasis E k).repr v j • symFinTwoBasis E k j)).coeff m =
      ∑ j : Fin (k + 1), if m = (j : ℕ) then ((symFinTwoBasis E k).repr v j) else 0 := by
    rw [map_sum]
    simp only [map_smul]
    rw [← Polynomial.lcoeff_apply, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [symFinTwoBasis_apply, map_smul, Polynomial.lcoeff_apply, symToPoly_symFinTwoMonomial]
    simp [Polynomial.coeff_X_pow, smul_eq_mul]
  rw [hsum]
  by_cases hm : m ≤ k
  · let j₀ : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    rw [Finset.sum_eq_single j₀]
    · simp [hm, j₀]
    · intro j _ hj
      have hne : m ≠ (j : ℕ) := by
        intro h
        apply hj
        apply Fin.ext
        exact h.symm
      simp [hne]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  · have hcoeff : (∑ j : Fin (k + 1),
        if m = (j : ℕ) then ((symFinTwoBasis E k).repr v j) else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : m ≠ (j : ℕ) := by
        have := j.isLt
        omega
      simp [hne]
    rw [hcoeff]
    simp [hm]

/-- Coefficient extraction for a linear combination of monomial basis vectors. -/
theorem coeff_sum_basis (k : ℕ) (a : Fin (k + 1) → E) (m : ℕ) :
    (∑ x : Fin (k + 1), a x • (X : E[X]) ^ (x : ℕ)).coeff m =
      if h : m ≤ k then a ⟨m, Nat.lt_succ_of_le h⟩ else 0 := by
  rw [← Polynomial.lcoeff_apply, map_sum]
  have hterm (j : Fin (k + 1)) :
      (Polynomial.lcoeff E m) (a j • (X : E[X]) ^ (j : ℕ)) =
        if m = (j : ℕ) then a j else 0 := by
    rw [map_smul, Polynomial.lcoeff_apply, Polynomial.coeff_X_pow]
    simp [smul_eq_mul]
  simp_rw [hterm]
  by_cases hm : m ≤ k
  · let j₀ : Fin (k + 1) := ⟨m, Nat.lt_succ_of_le hm⟩
    rw [Finset.sum_eq_single j₀]
    · simp [hm, j₀]
    · intro j _ hj
      have hne : m ≠ (j : ℕ) := by
        intro h
        apply hj
        apply Fin.ext
        exact h.symm
      simp [hne]
    · intro hj
      exact (hj (Finset.mem_univ _)).elim
  · have hcoeff : (∑ j : Fin (k + 1), if m = (j : ℕ) then a j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      have hne : m ≠ (j : ℕ) := by
        have := j.isLt
        omega
      simp [hne]
    rw [hcoeff]
    simp [hm]

/-- `symToPoly` is injective. -/
theorem symToPoly_injective (k : ℕ) :
    Function.Injective (symToPoly (E := E) k) := fun a b h => by
  rw [← polyToSym_symToPoly k a, ← polyToSym_symToPoly k b, h]

/-- On a monomial basis vector, the diagonal action scales by the corresponding monomial weight. -/
theorem symToPoly_symPowerRep_diagonal_basis_eq_smul (k : ℕ) (u : Fin 2 → Eˣ)
    (m : Fin (k + 1)) :
    symPowerRep E 2 k (GeneralLinearGroup.diagonal u) (symFinTwoBasis E k m) =
      (((u 0 ^ (k - (m : ℕ)) * u 1 ^ (m : ℕ) : Eˣ) : E)) • symFinTwoBasis E k m := by
  apply symToPoly_injective k
  rw [map_smul, symToPoly_symPowerRep_diagonal_basis]
  rw [symFinTwoBasis_apply, symToPoly_symFinTwoMonomial]

/-- `symToPoly` of the diagonal action is the sum of weighted monomial terms. -/
theorem symToPoly_symPowerRep_diagonal_eq_sum (k : ℕ) (u : Fin 2 → Eˣ)
    (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k (symPowerRep E 2 k (GeneralLinearGroup.diagonal u) v) =
      ∑ x : Fin (k + 1),
        (((symFinTwoBasis E k).repr v x) *
          (((u 0 ^ (k - (x : ℕ)) * u 1 ^ (x : ℕ) : Eˣ) : E))) • (X : E[X]) ^ (x : ℕ) := by
  conv_lhs => rw [← (symFinTwoBasis E k).sum_repr v]
  rw [map_sum, map_sum]
  simp only [map_smul]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [symToPoly_symPowerRep_diagonal_basis]
  rw [smul_smul]

/-- Coefficient formula for the diagonal action on a symmetric power. -/
theorem symToPoly_symPowerRep_diagonal_coeff (k : ℕ) (u : Fin 2 → Eˣ)
    (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symToPoly (E := E) k (symPowerRep E 2 k
        (GeneralLinearGroup.diagonal u) v)).coeff m =
      if m ≤ k then
        (((u 0 ^ (k - m) * u 1 ^ m : Eˣ) : E)) * (symToPoly (E := E) k v).coeff m
      else 0 := by
  by_cases hm : m ≤ k
  · rw [symToPoly_symPowerRep_diagonal_eq_sum, coeff_sum_basis]
    simp only [hm, ↓reduceDIte]
    rw [symToPoly_coeff]
    simp [hm]
    ring
  · rw [symToPoly_coeff]
    simp [hm]


/-- The polynomial model intertwines the upper unipotent action on every vector with translation. -/
theorem symToPoly_symPowerRep_upperRightHom (k : ℕ) (t : E)
    (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k (symPowerRep E 2 k
        (Matrix.GeneralLinearGroup.upperRightHom t) v) =
      Polynomial.taylor t (symToPoly (E := E) k v) := by
  conv_lhs => rw [← (symFinTwoBasis E k).sum_repr v]
  conv_rhs => rw [← (symFinTwoBasis E k).sum_repr v]
  simp only [map_sum, map_smul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [symToPoly_symPowerRep_upperRightHom_basis]
  congr 1
  rw [symFinTwoBasis_apply, symToPoly_symFinTwoMonomial]

end ActionOnPolynomials



/-- The determinant character `det^j` of `GL₂(F)` with values in `Eˣ` along `φ`. -/
noncomputable def gl2MapDetChar (φ : F →+* E) : GL (Fin 2) F →* Eˣ :=
  (Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)).comp
    (Matrix.GeneralLinearGroup.map φ)

/-- The representation `Symᵏ(E²) ⊗ detʲ` of `GL₂(F)` through `φ`. -/
noncomputable def gl2CoeffMapRep (φ : F →+* E) (k : ℕ) (j : ℤ) :
    Representation E (GL (Fin 2) F) (Sym[E]^k(Fin 2 → E)) :=
  Representation.charTwist ((gl2MapDetChar φ) ^ j)
    ((symPowerRep E 2 k).comp (Matrix.GeneralLinearGroup.map φ))

/-- The Borel coefficient representation is the restriction of `gl2CoeffMapRep`. -/
theorem borelCoeffRep_eq_comp (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    borelCoeffRep φ T k j =
      (gl2CoeffMapRep φ k j).comp (borelSubgroup T).subtype := by
  rw [borelCoeffRep, gl2CoeffMapRep, Representation.charTwist_comp]
  congr 1

section BorelCoeffAction

variable {F E : Type*} [Field F] [Field E]

/-- The determinant character is trivial on the unipotent radical. -/
theorem borelDetChar_unipotent (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (x : F) :
    borelDetChar φ T (unipotentToBorel T x) = 1 := by
  rw [borelDetChar, MonoidHom.comp_apply, borelMap_unipotent]
  apply Units.ext
  simp [Matrix.GeneralLinearGroup.det, Matrix.GeneralLinearGroup.upperRightHom,
    Matrix.det_fin_two]

/-- The symmetric-power action on a unipotent element is the upper-right transvection. -/
theorem borelSymRep_unipotent (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (x : F) :
    borelSymRep φ T k (unipotentToBorel T x) =
      symPowerRep E 2 k (Matrix.GeneralLinearGroup.upperRightHom (φ x)) := by
  rw [borelSymRep, MonoidHom.comp_apply, borelMap_unipotent]

/-- On polynomials, the unipotent action is translation by `φ x`. -/
theorem symToPoly_borelCoeffRep_unipotent (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (x : F) (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k (borelCoeffRep φ T k j (unipotentToBorel T x) v) =
      Polynomial.taylor (φ x) (symToPoly (E := E) k v) := by
  have hdet : borelDetChar φ T (unipotentToBorel T x) = 1 :=
    borelDetChar_unipotent φ T x
  rw [borelCoeffRep, Representation.charTwist_apply_apply]
  have hchar : (((borelDetChar φ T) ^ j) (unipotentToBorel T x) : E) = 1 := by
    rw [pow_apply, hdet]
    simp
  rw [hchar, one_smul, borelSymRep_unipotent]
  exact symToPoly_symPowerRep_upperRightHom k (φ x) v

/-- On a diagonal torus element, the symmetric-power action is the diagonal action. -/
theorem borelSymRep_torus (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (t : T) :
    borelSymRep φ T k (torusToBorel t) =
      symPowerRep E 2 k (GeneralLinearGroup.diagonal
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i))) := by
  rw [borelSymRep, MonoidHom.comp_apply, borelMap_torus]

/-- The `j`-th power of the determinant character on a diagonal element is `(t₁ t₂)ʲ`. -/
theorem borelDetChar_torus_zpow (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (j : ℤ) (t : T) :
    (((borelDetChar φ T) ^ j) (torusToBorel t) : E) =
      ((Units.map (φ : F →* E) ((t.val.1 * t.val.2) ^ j) : Eˣ) : E) := by
  rw [pow_apply, borelDetChar_torus]
  rw [← map_zpow (Units.map (φ : F →* E)) (t.val.1 * t.val.2) j]

/-- The scalar by which `Symᵏ ⊗ detʲ` acts on the `m`-th monomial is `t₁^(k-m+j) t₂^(m+j)`. -/
theorem torus_scalar_eq (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) (t : T)
    (m : ℕ) (hm : m ≤ k) :
    ((Units.map (φ : F →* E) ((t.val.1 * t.val.2) ^ j) : Eˣ) : E) *
      (((Units.map (φ : F →* E) t.val.1) ^ (k - m) *
        (Units.map (φ : F →* E) t.val.2) ^ m : Eˣ) : E) =
    φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) := by
  have h1 : ((Units.map (φ : F →* E) ((t.val.1 * t.val.2) ^ j) : Eˣ) : E) =
      (φ : F →* E) (((t.val.1 * t.val.2) ^ j : Fˣ) : F) := by
    simp [Units.coe_map]
  rw [h1]
  have h2 : (((Units.map (φ : F →* E) t.val.1) ^ (k - m) *
        (Units.map (φ : F →* E) t.val.2) ^ m : Eˣ) : E) =
      (φ : F →* E) (((t.val.1 ^ (k - m) * t.val.2 ^ m : Fˣ) : F)) := by
    simp [Units.coe_map, Units.val_mul, Units.val_pow_eq_pow_val, map_mul, map_pow]
  rw [h2]
  have hunit : ((t.val.1 * t.val.2) ^ j * t.val.1 ^ (k - m) * t.val.2 ^ m : Fˣ) =
      t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) := by
    rw [← zpow_natCast t.val.1 (k - m), ← zpow_natCast t.val.2 m]
    have hkm : ((k - m : ℕ) : ℤ) = (k : ℤ) - m := by
      have := Nat.cast_sub hm (R := ℤ)
      simpa using this
    rw [hkm, mul_zpow, zpow_add t.val.1 ((k : ℤ) - m) j, zpow_add t.val.2 (m : ℤ) j]
    simp only [mul_assoc, mul_comm, mul_left_comm]
  rw [← map_mul]
  have harg2 : (((t.val.1 * t.val.2) ^ j : Fˣ) : F) *
      (((t.val.1 ^ (k - m) * t.val.2 ^ m : Fˣ) : F)) =
      (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) := by
    rw [← Units.val_mul]
    congr 1
    simpa [mul_assoc] using hunit
  rw [harg2]
  rfl

/-- Coefficient formula for a diagonal Borel element acting on a polynomial. -/
theorem symToPoly_borelCoeffRep_torus_coeff (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (t : T) (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symToPoly (E := E) k (borelCoeffRep φ T k j (torusToBorel t) v)).coeff m =
      if m ≤ k then
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (symToPoly (E := E) k v).coeff m
      else 0 := by
  rw [borelCoeffRep, Representation.charTwist_apply_apply, map_smul]
  rw [Polynomial.smul_eq_C_mul, Polynomial.coeff_C_mul]
  rw [borelSymRep_torus, symToPoly_symPowerRep_diagonal_coeff]
  rw [borelDetChar_torus_zpow]
  by_cases hm : m ≤ k
  · simp only [hm, ↓reduceIte]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    have hscalar := torus_scalar_eq (φ := φ) (T := T) (k := k) (j := j) t m hm
    rw [← mul_assoc, hscalar]
  · simp [hm]

end BorelCoeffAction



section FiniteTorus

variable {F E : Type*} [Field F] [Field E] {p r : ℕ} [Fact p.Prime]

/-- The order of a subgroup of the diagonal torus over a finite field of order `p ^ r` is
invertible in any field of characteristic `p` containing `F`. -/
theorem isUnit_natCard_borelTorus (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) : IsUnit (Nat.card T : E) := by
  have hp : p.Prime := Fact.out
  have hFin : Finite F := Nat.finite_of_card_ne_zero (by rw [hF]; exact pow_ne_zero r hp.ne_zero)
  have : Finite F := hFin
  have hcharF : CharP F p := TauCeti.FiniteField.charP_of_natCard_eq_prime_pow hF
  have : CharP F p := hcharF
  have : CharP E p := charP_of_injective_ringHom φ.injective p
  have hnotdvd : ¬ p ∣ Nat.card T := by
    intro hpT
    have hdvd : Nat.card T ∣ Nat.card (Fˣ × Fˣ) := Subgroup.card_subgroup_dvd_card T
    rw [Nat.card_prod, Nat.card_units, hF] at hdvd
    have hp2 : p ∣ (p ^ r - 1) * (p ^ r - 1) := hpT.trans hdvd
    have hp2square : p ∣ (p ^ r - 1) ^ 2 := by simpa [sq] using hp2
    have hp1' : p ∣ p ^ r - 1 := hp.dvd_of_dvd_pow hp2square
    have hr0 : r ≠ 0 := by
      rintro rfl
      have h1 : Nat.card F = 1 := by simpa using hF
      have hgt : 1 < Nat.card F := Finite.one_lt_card
      omega
    have hppow : p ∣ p ^ r := dvd_pow_self p hr0
    have hsub : p ∣ p ^ r - (p ^ r - 1) := Nat.dvd_sub hppow hp1'
    have h1 : p ^ r - (p ^ r - 1) = 1 := by
      have : 1 ≤ p ^ r := Nat.one_le_pow r p hp.one_lt.le
      omega
    rw [h1] at hsub
    exact hp.not_dvd_one hsub
  rw [isUnit_iff_ne_zero]
  rw [Ne, CharP.cast_eq_zero_iff E p]
  exact hnotdvd

end FiniteTorus


section UnipotentInvariants

variable {F E : Type*} [Field F] [Field E]

/-- The subspace of vectors of `Symᵏ(E²) ⊗ detʲ` fixed by the upper unipotent radical. -/
def unipotentInvariantSubmodule (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Submodule E (Sym[E]^k(Fin 2 → E)) where
  carrier := {w | ∀ x : F, borelCoeffRep φ T k j (unipotentToBorel T x) w = w}
  zero_mem' := by
    intro x
    exact map_zero _
  add_mem' := by
    intro w1 w2 h1 h2 x
    rw [map_add, h1 x, h2 x]
  smul_mem' := by
    intro c w hw x
    rw [map_smul, hw x]

/-- Membership in the unipotent-invariant submodule is invariance under every unipotent element. -/
@[simp]
theorem mem_unipotentInvariantSubmodule_iff {φ : F →+* E} {T : Subgroup (Fˣ × Fˣ)}
    {k : ℕ} {j : ℤ} {w : Sym[E]^k(Fin 2 → E)} :
    w ∈ unipotentInvariantSubmodule φ T k j ↔
      ∀ x : F, borelCoeffRep φ T k j (unipotentToBorel T x) w = w :=
  Iff.rfl

end UnipotentInvariants

end Representation

end TauCeti.GL2
