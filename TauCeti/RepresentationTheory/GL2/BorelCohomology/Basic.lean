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
import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.UpperUnitriangular.FinTwo
import TauCeti.SetTheory.Cardinal.Finite
import TauCeti.LinearAlgebra.Basis.Diagonal
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.SymmetricPower
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Combinatorics
import TauCeti.RepresentationTheory.ClassicalGroups.Weight.Tensor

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

/-- `borelSubgroup T` is the image of the preimage of `T` under the diagonal projection. -/
theorem borelSubgroup_eq_map (T : Subgroup (Fˣ × Fˣ)) :
    borelSubgroup T = (T.comap (GL2Borel.diag (R := F))).map (GL2Borel F).subtype :=
  (rfl)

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

/-- The diagonal torus maps homomorphically into the Borel subgroup attached to `T`. -/
def torusToBorel (T : Subgroup (Fˣ × Fˣ)) : T →* borelSubgroup T where
  toFun t := ⟨(GL2Borel.torusHom t.val : GL (Fin 2) F), by
    refine (mem_borelSubgroup_iff).2 ⟨(GL2Borel.torusHom t.val).property, ?_⟩
    rw [GL2Borel.diag_torusHom]
    exact t.property⟩
  map_one' := by apply Subtype.ext; simp
  map_mul' t s := by
    apply Subtype.ext
    simp only [Subgroup.coe_mul, map_mul]

/-- The underlying matrix of `torusToBorel` is `GL2Borel.torusHom`. -/
@[simp]
theorem coe_torusToBorel (T : Subgroup (Fˣ × Fˣ)) (t : T) :
    ((torusToBorel T t : borelSubgroup T) : GL (Fin 2) F) = GL2Borel.torusHom t.val :=
  (rfl)

/-- The upper unipotent matrix `!![1, x; 0, 1]` lies in every Borel subgroup attached to `T`,
as an additive character valued in that subgroup. -/
def unipotentToBorel (T : Subgroup (Fˣ × Fˣ)) : AddChar F (borelSubgroup T) where
  toFun x := ⟨Matrix.GeneralLinearGroup.upperRightHom x, by
    refine (mem_borelSubgroup_iff).2
      ⟨GL2Borel.upperRightHom_mem (R := F) x, ?_⟩
    have h : (⟨Matrix.GeneralLinearGroup.upperRightHom x,
        GL2Borel.upperRightHom_mem (R := F) x⟩ : GL2Borel F) = GL2Borel.unipotentHom x :=
      Subtype.ext (GL2Borel.coe_unipotentHom x).symm
    rw [h, GL2Borel.diag_unipotentHom]
    exact T.one_mem⟩
  map_zero_eq_one' := Subtype.ext Matrix.GeneralLinearGroup.upperRightHom.map_zero_eq_one
  map_add_eq_mul' x y :=
    Subtype.ext (Matrix.GeneralLinearGroup.upperRightHom.map_add_eq_mul x y)

/-- The underlying matrix of `unipotentToBorel` is the upper-right elementary matrix. -/
@[simp]
theorem coe_unipotentToBorel (T : Subgroup (Fˣ × Fˣ)) (x : F) :
    ((unipotentToBorel T x : borelSubgroup T) : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.upperRightHom x :=
  (rfl)

/-- Every element of the Borel subgroup attached to `T` is a diagonal element from `T` times an
upper unipotent element. -/
theorem exists_torus_mul_unipotent {T : Subgroup (Fˣ × Fˣ)} (g : borelSubgroup T) :
    ∃ (t : T) (x : F), g = torusToBorel T t * unipotentToBorel T x := by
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
    torusToBorel T t * unipotentToBorel T x * (torusToBorel T t)⁻¹ =
      unipotentToBorel T ((((t.val.1 / t.val.2 : Fˣ) : F)) * x) := by
  apply Subtype.ext
  have h := congrArg (fun y : GL2Borel F => (y : GL (Fin 2) F))
    (GL2Borel.unipotentHom_eq_conj t.val x)
  simp only [Subgroup.coe_mul, Subgroup.coe_inv, coe_torusToBorel, coe_unipotentToBorel,
    GL2Borel.coe_unipotentHom] at h ⊢
  exact h.symm


section PolynomialModel

open Polynomial

variable {E : Type*} [Field E]

/-- The polynomial model of `Symᵏ(E²)`: the linear equivalence mapping the `m`-th monomial
basis vector `e₀^{k-m} e₁^m` to `X^m`, of degree at most `k`. -/
noncomputable def symPolyEquiv (k : ℕ) :
    Sym[E]^k(Fin 2 → E) ≃ₗ[E] Polynomial.degreeLE E k :=
  ((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
      (Equiv.refl (Fin (k + 1)))).trans
    (LinearEquiv.ofEq _ _ Polynomial.degreeLT_succ_eq_degreeLE)

/-- The linear map `Symᵏ(E²) → E[X]` sending the `m`-th monomial `e₀^{k-m} e₁^m` to `X^m`. -/
noncomputable def symToPoly (k : ℕ) : Sym[E]^k(Fin 2 → E) →ₗ[E] E[X] :=
  (Polynomial.degreeLE E k).subtype.comp (symPolyEquiv k).toLinearMap

/-- The inverse of `symToPoly` on polynomials of degree at most `k`, extended to all polynomials
by reading off the first `k + 1` coefficients. -/
noncomputable def polyToSym (k : ℕ) (P : E[X]) : Sym[E]^k(Fin 2 → E) :=
  (symFinTwoBasis E k).equivFun.symm fun j => P.coeff (j : ℕ)

/-- `symToPoly` is the coercion of `symPolyEquiv` to polynomials. -/
theorem symToPoly_apply (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k v = ((symPolyEquiv k v : Polynomial.degreeLE E k) : E[X]) :=
  (rfl)

/-- Coefficient extraction on the monomial basis of `Symᵏ(E²)`. -/
theorem symToPoly_coeff (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symToPoly (E := E) k v).coeff m =
      if h : m ≤ k then ((symFinTwoBasis E k).repr v ⟨m, Nat.lt_succ_of_le h⟩) else 0 := by
  rw [symToPoly_apply]
  have hval : ((symPolyEquiv k v : Polynomial.degreeLE E k) : E[X]) =
      (((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
        (Equiv.refl (Fin (k + 1))) v : Polynomial.degreeLT E (k + 1)) : E[X]) := rfl
  rw [hval]
  have hrepr : ∀ w : Sym[E]^k(Fin 2 → E),
      (Polynomial.degreeLT.basis E (k + 1)).repr
        ((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
          (Equiv.refl (Fin (k + 1))) w) = (symFinTwoBasis E k).repr w := by
    intro w
    conv_lhs => rw [← (symFinTwoBasis E k).sum_repr w]
    ext i
    simp only [map_sum, map_smul, Module.Basis.equiv_apply, Equiv.refl_apply,
      Module.Basis.repr_self, Finsupp.smul_single', Finsupp.single_apply,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true, mul_one, sum_apply]
  by_cases hm : m ≤ k
  · have hlt : m < k + 1 := Nat.lt_succ_of_le hm
    simp only [hm, ↓reduceDIte]
    rw [← Polynomial.degreeLT.basis_repr (R := E) (n := k + 1) (i := ⟨m, hlt⟩)]
    rw [hrepr]
  · have hge : k + 1 ≤ m := by omega
    simp only [hm, ↓reduceDIte]
    have hdeg : (((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
        (Equiv.refl (Fin (k + 1))) v : Polynomial.degreeLT E (k + 1)) : E[X]).degree < k + 1 := by
      have hp := ((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
        (Equiv.refl (Fin (k + 1))) v : Polynomial.degreeLT E (k + 1)).property
      simpa using (Polynomial.mem_degreeLT.1 hp)
    exact Polynomial.coeff_eq_zero_of_degree_lt (hdeg.trans_le (by exact_mod_cast hge))

/-- The value of `symToPoly` on a monomial basis vector. -/
@[simp]
theorem symToPoly_symFinTwoMonomial (k : ℕ) (j : Fin (k + 1)) :
    symToPoly (E := E) k (symFinTwoMonomial E k j) = X ^ (j : ℕ) := by
  rw [← symFinTwoBasis_apply]
  rw [symToPoly_apply]
  change (((symFinTwoBasis E k).equiv (Polynomial.degreeLT.basis E (k + 1))
    (Equiv.refl (Fin (k + 1))) (symFinTwoBasis E k j) : Polynomial.degreeLT E (k + 1)) : E[X]) = _
  rw [Module.Basis.equiv_apply, Polynomial.degreeLT.basis_val]
  simp

/-- `symToPoly` maps the symmetric power into polynomials of degree at most `k`. -/
theorem natDegree_symToPoly_le (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    (symToPoly (E := E) k v).natDegree ≤ k := by
  rw [symToPoly_apply]
  exact Polynomial.natDegree_le_of_degree_le
    (Polynomial.mem_degreeLE.mp (symPolyEquiv k v).property)

/-- `polyToSym` is a right inverse of `symToPoly` on polynomials of degree at most `k`. -/
theorem symToPoly_polyToSym (k : ℕ) {P : E[X]} (hP : P.natDegree ≤ k) :
    symToPoly (E := E) k (polyToSym (E := E) k P) = P := by
  ext n
  rw [symToPoly_coeff]
  have hrepr : (symFinTwoBasis E k).repr (polyToSym (E := E) k P) =
      fun j : Fin (k + 1) => P.coeff (j : ℕ) := by
    ext j
    rw [← Module.Basis.equivFun_apply]
    change (symFinTwoBasis E k).equivFun (polyToSym (E := E) k P) j = P.coeff (j : ℕ)
    unfold polyToSym
    exact congrFun ((symFinTwoBasis E k).equivFun.apply_symm_apply
      (fun j : Fin (k + 1) => P.coeff (j : ℕ))) j
  by_cases hn : n ≤ k
  · simp only [hn, ↓reduceDIte]
    have := congrFun hrepr ⟨n, Nat.lt_succ_of_le hn⟩
    simpa using this
  · simp only [hn, ↓reduceDIte]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt
      (Nat.lt_of_le_of_lt hP (Nat.lt_of_not_le hn))).symm

/-- `polyToSym` is a left inverse of `symToPoly`. -/
theorem polyToSym_symToPoly (k : ℕ) (v : Sym[E]^k(Fin 2 → E)) :
    polyToSym (E := E) k (symToPoly (E := E) k v) = v := by
  have hc : (fun j : Fin (k + 1) => (symToPoly (E := E) k v).coeff (j : ℕ)) =
      (symFinTwoBasis E k).equivFun v := by
    funext j
    rw [symToPoly_coeff]
    have hj : (j : ℕ) ≤ k := Nat.lt_succ_iff.mp j.isLt
    simp [hj, Module.Basis.equivFun_apply]
  rw [polyToSym, hc, LinearEquiv.symm_apply_apply]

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

/-- The representation `Symᵏ(E²) ⊗ detʲ` of `GL₂(F)` through `φ`. -/
noncomputable def gl2CoeffMapRep (φ : F →+* E) (k : ℕ) (j : ℤ) :
    Representation E (GL (Fin 2) F) (Sym[E]^k(Fin 2 → E)) :=
  (Representation.charTwist
    ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
    (symPowerRep E 2 k)).comp (Matrix.GeneralLinearGroup.map φ)

/-- The representation `Symᵏ(E²) ⊗ detʲ` of the Borel subgroup, as the restriction of
`gl2CoeffMapRep`. -/
noncomputable def borelCoeffRep (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ) :
    Representation E (borelSubgroup T) (Sym[E]^k(Fin 2 → E)) :=
  (gl2CoeffMapRep φ k j).comp (borelSubgroup T).subtype

/-- `borelCoeffRep` acts on a Borel element through `gl2CoeffMapRep`. -/
theorem borelCoeffRep_apply (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (k : ℕ) (j : ℤ)
    (g : borelSubgroup T) :
    borelCoeffRep φ T k j g = gl2CoeffMapRep φ k j g :=
  (rfl)

/-- The image of the diagonal torus under `borelMap`. -/
theorem borelMap_torus (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (t : T) :
    borelMap φ T (torusToBorel T t) =
      GeneralLinearGroup.diagonal
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) := by
  rw [borelMap_apply, coe_torusToBorel, GL2Borel.coe_torusHom_eq_diagonal, map_diagGL]

/-- The image of the upper unipotent subgroup under `borelMap`. -/
theorem borelMap_unipotent (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ)) (x : F) :
    borelMap φ T (unipotentToBorel T x) =
      Matrix.GeneralLinearGroup.upperRightHom (φ x) := by
  rw [borelMap_apply, coe_unipotentToBorel, Matrix.GeneralLinearGroup.map_upperRightHom]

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

/-- The symmetric-power basis vector is sent to the binary monomial by the polynomial model. -/
theorem symPowerRepEquivPolynomialRep_symFinTwoBasis (k : ℕ) (m : Fin (k + 1)) :
    symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m) =
      ⟨polynomialMonomial E k m, polynomialMonomial_mem_homogeneousSubmodule E k m⟩ := by
  apply Subtype.ext
  rw [symFinTwoBasis_apply, symFinTwoMonomial_eq_tprod]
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
        (symPowerRepEquivPolynomialRep E 2 k (symFinTwoBasis E k m)) :=
    Representation.IntertwiningMap.isIntertwining _ _
      (symPowerRepEquivPolynomialRep E 2 k).toIntertwiningMap
      (Matrix.GeneralLinearGroup.upperRightHom t) (symFinTwoBasis E k m)
  rw [hrep, symPowerRepEquivPolynomialRep_symFinTwoBasis]
  dsimp only [binaryFormToPoly, LinearMap.coe_mk, AddHom.coe_mk]
  rw [coe_polynomialRep_apply,
    show (Matrix.GeneralLinearGroup.upperRightHom t : Matrix (Fin 2) (Fin 2) E) =
      Matrix.transvection (0 : Fin 2) 1 t by
        rw [upperRightHom_eq_transvectionUnit (R := E) t, coe_transvectionUnit]]
  change MvPolynomial.aeval (fun j : Fin 2 => if j = 0 then (1 : E[X]) else X)
      (polynomialAction (Matrix.transvection (0 : Fin 2) 1 t) (polynomialMonomial E k (m : ℕ))) =
    Polynomial.taylor t (X ^ (m : ℕ))
  rw [polynomialMonomial_of_le (Nat.lt_succ_iff.mp m.isLt)]
  simp only [map_mul, map_pow]
  rw [polynomialAction_transvection_X (a := (0 : Fin 2)) (b := (1 : Fin 2)) t 0,
    polynomialAction_transvection_X (a := (0 : Fin 2)) (b := (1 : Fin 2)) t 1]
  simp only [show (0 : Fin 2) ≠ 1 by decide, ite_false, ite_true, add_zero]
  simp only [Polynomial.taylor_X_pow]
  simp [MvPolynomial.aeval_X]

/-- `symToPoly` is injective. -/
theorem symToPoly_injective (k : ℕ) :
    Function.Injective (symToPoly (E := E) k) := fun a b h => by
  rw [← polyToSym_symToPoly k a, ← polyToSym_symToPoly k b, h]

/-- The monomial basis vector of degree `m` in `Symᵏ(E²)` has weight `(k - m, m)`. -/
private theorem symFinTwoBasis_mem_weightSpace (k : ℕ) (m : Fin (k + 1)) :
    symFinTwoBasis E k m ∈
      weightSpace (symPowerRep E 2 k)
        ![((k - (m : ℕ) : ℕ) : ℤ), (m : ℤ)] := by
  have h := basis_mem_weightSpace_symPowerRep (k := E) (n := 2) (d := k)
    ((symFinTwoEquiv k).symm ⟨k - (m : ℕ), by omega⟩)
  rw [weightOfMultiset_symFinTwoEquiv_symm] at h
  have hsub : k - (k - (m : ℕ)) = (m : ℕ) := Nat.sub_sub_self (Nat.lt_succ_iff.mp m.isLt)
  simpa [symFinTwoBasis_apply, symFinTwoMonomial_eq_symmetricPower, hsub] using h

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



section BorelCoeffAction

variable {F E : Type*} [Field F] [Field E]

/-- On polynomials, the unipotent action is translation by `φ x`. -/
theorem symToPoly_borelCoeffRep_unipotent (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (x : F) (v : Sym[E]^k(Fin 2 → E)) :
    symToPoly (E := E) k (borelCoeffRep φ T k j (unipotentToBorel T x) v) =
      Polynomial.taylor (φ x) (symToPoly (E := E) k v) := by
  have hmap : Matrix.GeneralLinearGroup.map φ
      ((unipotentToBorel T x : borelSubgroup T) : GL (Fin 2) F) =
      Matrix.GeneralLinearGroup.upperRightHom (φ x) := by
    rw [← borelMap_apply φ T (unipotentToBorel T x), borelMap_unipotent]
  rw [borelCoeffRep, gl2CoeffMapRep, MonoidHom.comp_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply, hmap, Representation.charTwist_apply_apply]
  have hdet : Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)
      (Matrix.GeneralLinearGroup.upperRightHom (φ x)) = 1 := by
    rw [upperRightHom_eq_transvectionUnit (R := E) (φ x), det_transvectionUnit]
  have hchar : (((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
      (Matrix.GeneralLinearGroup.upperRightHom (φ x)) : E) = 1 := by
    rw [pow_apply, hdet]
    simp
  rw [hchar, one_smul]
  exact symToPoly_symPowerRep_upperRightHom k (φ x) v

/-- The `m`-th monomial basis vector of `Symᵏ(E²)` has weight `(k - m, m)` after twisting by
`det^j`. -/
private theorem symFinTwoBasis_mem_weightSpace_charTwist (k : ℕ) (j : ℤ) (m : Fin (k + 1)) :
    symFinTwoBasis E k m ∈
      weightSpace (Representation.charTwist
        ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
        (symPowerRep E 2 k))
        ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] := by
  rw [weightSpace_charTwist_detPow]
  have hvec : (![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] : Fin 2 → ℤ) - (fun _ => j) =
      ![((k - (m : ℕ) : ℕ) : ℤ), (m : ℤ)] := by
    ext i
    fin_cases i <;> simp
  rw [hvec]
  exact symFinTwoBasis_mem_weightSpace (E := E) k m

/-- The twisted diagonal action on a monomial basis vector scales by the shifted weight. -/
private theorem charTwist_diagGL_symFinTwoBasis (k : ℕ) (j : ℤ) (u : Fin 2 → Eˣ)
    (m : Fin (k + 1)) :
    (Representation.charTwist
        ((Matrix.GeneralLinearGroup.det (n := Fin 2) (R := E)) ^ j)
        (symPowerRep E 2 k)) (GeneralLinearGroup.diagonal u) (symFinTwoBasis E k m) =
      ((weightChar E ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j] u : Eˣ) : E) •
        symFinTwoBasis E k m :=
  apply_of_mem_weightSpace (symFinTwoBasis_mem_weightSpace_charTwist (E := E) k j m) u

private theorem torus_weightChar_eq (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (t : T) (m : Fin (k + 1)) :
    ((weightChar E
        ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j]
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) : Eˣ) : E) =
      φ (((t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) *
        t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) := by
  have hk : ((k - (m : ℕ) : ℕ) : ℤ) = (k : ℤ) - (m : ℕ) := by
    exact Nat.cast_sub (Nat.lt_succ_iff.mp m.isLt)
  have hchar : weightChar E
      ![((k - (m : ℕ) : ℕ) : ℤ) + j, (m : ℤ) + j]
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) =
      Units.map (φ : F →* E)
        (t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) * t.val.2 ^ ((m : ℤ) + j)) := by
    rw [weightChar_apply, torusCharacter_def, Fin.prod_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [hk, ← map_zpow (Units.map (φ : F →* E)) t.val.1,
      ← map_zpow (Units.map (φ : F →* E)) t.val.2, ← map_mul]
  rw [hchar]
  simp [Units.coe_map]

/-- The `m`-th monomial basis vector is an eigenvector for every diagonal Borel element. -/
theorem borelCoeffRep_torus_symFinTwoBasis (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (t : T) (m : Fin (k + 1)) :
    borelCoeffRep φ T k j (torusToBorel T t) (symFinTwoBasis E k m) =
      φ (((t.val.1 ^ ((k : ℤ) - (m : ℕ) + j) *
        t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) • symFinTwoBasis E k m := by
  rw [borelCoeffRep, gl2CoeffMapRep, MonoidHom.comp_apply, MonoidHom.comp_apply,
    Subgroup.subtype_apply]
  have hmap : Matrix.GeneralLinearGroup.map φ
      ((torusToBorel T t : borelSubgroup T) : GL (Fin 2) F) =
      GeneralLinearGroup.diagonal
        (fun i : Fin 2 => Units.map (φ : F →* E) (![t.val.1, t.val.2] i)) := by
    rw [← borelMap_apply φ T (torusToBorel T t), borelMap_torus]
  rw [hmap, charTwist_diagGL_symFinTwoBasis]
  congr 1
  exact torus_weightChar_eq φ T k j t m

/-- On a basis coordinate, a diagonal Borel element multiplies by the weight of that coordinate. -/
private theorem borelCoeffRep_torus_repr (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (t : T) (v : Sym[E]^k(Fin 2 → E)) (r : Fin (k + 1)) :
    (symFinTwoBasis E k).repr (borelCoeffRep φ T k j (torusToBorel T t) v) r =
      φ (((t.val.1 ^ ((k : ℤ) - (r : ℕ) + j) *
        t.val.2 ^ (((r : ℕ) : ℤ) + j) : Fˣ) : F)) * (symFinTwoBasis E k).repr v r :=
  (symFinTwoBasis E k).repr_apply_eq_mul_of_apply_eq_smul (symFinTwoBasis E k)
    (fun i => borelCoeffRep_torus_symFinTwoBasis φ T k j t i) v r

/-- Coefficient formula for a diagonal Borel element acting on a polynomial. -/
theorem symToPoly_borelCoeffRep_torus_coeff (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) (t : T) (v : Sym[E]^k(Fin 2 → E)) (m : ℕ) :
    (symToPoly (E := E) k (borelCoeffRep φ T k j (torusToBorel T t) v)).coeff m =
      if m ≤ k then
        φ (((t.val.1 ^ ((k : ℤ) - m + j) * t.val.2 ^ ((m : ℤ) + j) : Fˣ) : F)) *
          (symToPoly (E := E) k v).coeff m
      else 0 := by
  by_cases hm : m ≤ k
  · simp only [symToPoly_coeff, hm, ↓reduceDIte]
    exact borelCoeffRep_torus_repr φ T k j t v ⟨m, Nat.lt_succ_of_le hm⟩
  · rw [symToPoly_coeff, symToPoly_coeff]
    simp [hm]

end BorelCoeffAction



section FiniteTorus

variable {F E : Type*} [Field F] [Field E] {p r : ℕ} [Fact p.Prime]

/-- The order of a subgroup of the diagonal torus over a finite field of order `p ^ r` is
invertible in any field of characteristic `p` containing `F`. -/
theorem isUnit_natCard_borelTorus (φ : F →+* E) (hF : Nat.card F = p ^ r)
    (T : Subgroup (Fˣ × Fˣ)) : IsUnit (Nat.card T : E) := by
  have hp : p.Prime := Fact.out
  have : Finite F := TauCeti.finite_of_natCard_eq_pow hp.ne_zero hF
  have hdvd : Nat.card T ∣ Nat.card (Fˣ × Fˣ) := Subgroup.card_subgroup_dvd_card T
  rw [Nat.card_prod] at hdvd
  have hFunit : IsUnit (Nat.card Fˣ : F) := by
    rw [isUnit_iff_ne_zero]
    exact TauCeti.FiniteField.natCast_natCard_units_ne_zero F
  have hEunit : IsUnit (Nat.card Fˣ : E) := by
    have hcast : (Nat.card Fˣ : E) = φ (Nat.card Fˣ : F) := by simp
    rw [hcast]
    exact hFunit.map φ
  have hEunit2 : IsUnit ((Nat.card Fˣ * Nat.card Fˣ : ℕ) : E) := by
    rw [Nat.cast_mul]
    exact hEunit.mul hEunit
  exact isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hEunit2

end FiniteTorus


section UnipotentInvariants

variable {F E : Type*} [Field F] [Field E]

/-- The subspace of vectors of `Symᵏ(E²) ⊗ detʲ` fixed by the upper unipotent radical. -/
noncomputable def unipotentInvariantSubmodule (φ : F →+* E) (T : Subgroup (Fˣ × Fˣ))
    (k : ℕ) (j : ℤ) :
    Submodule E (Sym[E]^k(Fin 2 → E)) :=
  (Representation.invariants
    ((borelCoeffRep φ T k j).comp (unipotentToBorel T).toMonoidHom :
      Representation E (Multiplicative F) (Sym[E]^k(Fin 2 → E))))

/-- Membership in the unipotent-invariant submodule is invariance under every unipotent element. -/
@[simp]
theorem mem_unipotentInvariantSubmodule_iff {φ : F →+* E} {T : Subgroup (Fˣ × Fˣ)}
    {k : ℕ} {j : ℤ} {w : Sym[E]^k(Fin 2 → E)} :
    w ∈ unipotentInvariantSubmodule φ T k j ↔
      ∀ x : F, borelCoeffRep φ T k j (unipotentToBorel T x) w = w := by
  simp only [unipotentInvariantSubmodule, Representation.mem_invariants]
  constructor
  · intro hw x
    simpa using hw (Multiplicative.ofAdd x)
  · intro hw g
    simpa using hw (Multiplicative.toAdd g)

end UnipotentInvariants

end Representation

end TauCeti.GL2
