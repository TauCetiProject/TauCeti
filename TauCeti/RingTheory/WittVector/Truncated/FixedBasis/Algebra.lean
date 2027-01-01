/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import TauCeti.RingTheory.WittVector.Truncated.FixedBasis.Basic
import TauCeti.RingTheory.WittVector.Truncated.Frobenius
import TauCeti.RingTheory.WittVector.Truncated.MvPolynomial
import TauCeti.RingTheory.WittVector.Truncated.Units
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.Data.Matrix.Transition
import TauCeti.LinearAlgebra.Matrix.Defs
import TauCeti.LinearAlgebra.Matrix.Nonsingular.Inverse
import TauCeti.RingTheory.RingHom.FaithfullyFlat
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Smooth.Flat

/-!
# Coordinate algebras of fixed bases over truncated Witt vectors

A matrix over `W_n(R)` determines a functor of invertible matrices fixed by its coordinate power
operator. In characteristic `p` these are the fixed bases of the corresponding Frobenius operator.
We represent this functor by imposing the fixed-basis equations and the equations for an inverse
matrix on the generic Witt coordinates.
The representing API extends the length-one construction
`Matrix.FrobeniusFixedBasisAlgebra` in `TauCeti.RingTheory.Etale.FrobeniusFixedBasis`,
using inverse coordinates in place of determinant localization.

When `p ^ a` vanishes in `R`, raising coordinates to `p ^ a` kills differences across square-zero
quotients of coefficient algebras. Applying the operator to any lift of a fixed basis gives the
unique fixed lift.

If `R` has characteristic `p`, the Frobenius iterate `a` is positive, and `A` is invertible, the
basis algebra is finite and faithfully flat over `R`. On a faithfully flat cover with a fixed
basis, a change between fixed bases has Frobenius-fixed Witt coordinates by
`RingHom.map_matrix_inv_mul_eq_self_of_mul_map_eq`. Those coordinates are integral, which gives
finiteness by faithfully flat descent.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Lemma 3.2.6,
  and *Relative p-adic Hodge theory, II: Imperfect period rings*, Appendix A.
-/

public section

noncomputable section

open MvPolynomial TruncatedWittVector

namespace Matrix

universe u v

variable {p n : ℕ} [Fact p.Prime] {R : Type u} [CommRing R]
  {ι : Type v} [Fintype ι] {κ : Type*}

/-- Raise every Witt coordinate to `p ^ a`, then multiply by the coefficient extension of
`A`. Over an algebra of characteristic `p` this is the Witt Frobenius operator with matrix `A`. -/
def wittFrobeniusMul (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S : Type*} [CommRing S] [Algebra R S]
    (Y : Matrix ι κ (TruncatedWittVector p n S)) : Matrix ι κ (TruncatedWittVector p n S) :=
  A.map (TruncatedWittVector.map (p := p) n (algebraMap R S)) *
    Y.map (fun x ↦ TruncatedWittVector.mk p fun k ↦ x.coeff k ^ (p ^ a))

theorem wittFrobeniusMul_def (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S : Type*} [CommRing S] [Algebra R S]
    (Y : Matrix ι κ (TruncatedWittVector p n S)) :
    A.wittFrobeniusMul a Y = A.map (TruncatedWittVector.map (p := p) n (algebraMap R S)) *
      Y.map (fun x ↦ TruncatedWittVector.mk p fun k ↦ x.coeff k ^ (p ^ a)) :=
  (rfl)

/-- The Witt Frobenius operator commutes with coefficient maps. -/
@[simp]
theorem wittFrobeniusMul_map (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    (f : S →ₐ[R] T) (Y : Matrix ι κ (TruncatedWittVector p n S)) :
    A.wittFrobeniusMul a (Y.map (TruncatedWittVector.map (p := p) n (f : S →+* T))) =
      (A.wittFrobeniusMul a Y).map (TruncatedWittVector.map (p := p) n (f : S →+* T)) := by
  rw [wittFrobeniusMul_def, wittFrobeniusMul_def, Matrix.map_mul]
  congr 1
  · ext i j k
    simp
  · ext i j k
    simp

/-- In characteristic `p`, the coordinate formula agrees with the Witt map of iterated
Frobenius. -/
theorem wittFrobeniusMul_eq_map_iterateFrobenius
    (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S : Type*} [CommRing S] [Algebra R S] [CharP S p]
    (Y : Matrix ι κ (TruncatedWittVector p n S)) :
    A.wittFrobeniusMul a Y = A.map (TruncatedWittVector.map (p := p) n (algebraMap R S)) *
      Y.map (TruncatedWittVector.map (p := p) n (iterateFrobenius S p a)) := by
  rw [wittFrobeniusMul_def]
  congr 1
  ext i j k
  simp [iterateFrobenius_def]

variable [DecidableEq ι] (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)

private theorem mapMatrix_wittFrobeniusMul
    {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    (f : S →ₐ[R] T) (Y : Matrix ι ι (TruncatedWittVector p n S)) :
    (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (A.wittFrobeniusMul a Y) =
      A.wittFrobeniusMul a ((TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix Y) := by
  simpa only [RingHom.mapMatrix_apply, AlgHom.toRingHom_eq_coe] using
    (wittFrobeniusMul_map A a f Y).symm

local notation "P" => MvPolynomial (((ι × ι) ⊕ (ι × ι)) × Fin n) R
local notation "U" => genericMatrix p n R ι ι Sum.inl
local notation "V" => genericMatrix p n R ι ι Sum.inr

private def fixedBasisRelation (x : ((ι × ι) ⊕ (ι × ι)) × Fin n) : P :=
  match x with
  | (.inl (i, j), k) => ((A.wittFrobeniusMul a (U : Matrix ι ι (TruncatedWittVector p n P)) - U :
      Matrix ι ι (TruncatedWittVector p n P)) i j).coeff k
  | (.inr (i, j), k) => ((U * V - 1 : Matrix ι ι (TruncatedWittVector p n P)) i j).coeff k

/-- The coefficient algebra of bases fixed by a specified Witt Frobenius matrix. Its coordinates
are the Witt components of a matrix and its inverse, subject to the fixed and inverse equations. -/
def WittFrobeniusFixedBasisAlgebra : Type (max u v) :=
  P ⧸ Ideal.span (Set.range (fixedBasisRelation A a))
deriving CommRing, Algebra R

namespace WittFrobeniusFixedBasisAlgebra

local notation "B" => A.WittFrobeniusFixedBasisAlgebra a

private def quotientMap : P →ₐ[R] B := Ideal.Quotient.mkₐ _ _

private theorem quotientMap_relation (x : ((ι × ι) ⊕ (ι × ι)) × Fin n) :
    quotientMap A a (fixedBasisRelation A a x) = 0 := by
  -- The basis algebra is the quotient by the ideal generated by these relations.
  exact Ideal.Quotient.mk_span_range (fixedBasisRelation A a) x

private theorem quotientMap_surjective : Function.Surjective (quotientMap A a) :=
  Ideal.Quotient.mkₐ_surjective R (Ideal.span (Set.range (fixedBasisRelation A a)))

/-- The tautological matrix of fixed vectors over the fixed-basis algebra. -/
def universalMatrix : Matrix ι ι (TruncatedWittVector p n B) :=
  (TruncatedWittVector.map (p := p) n (quotientMap A a).toRingHom).mapMatrix U

private def inverseMatrix : Matrix ι ι (TruncatedWittVector p n B) :=
  (TruncatedWittVector.map (p := p) n (quotientMap A a).toRingHom).mapMatrix V

/-- The tautological matrix is fixed by the Witt Frobenius operator. -/
@[simp]
theorem wittFrobeniusMul_universalMatrix :
    A.wittFrobeniusMul a (universalMatrix A a) = universalMatrix A a := by
  refine sub_eq_zero.mp ?_
  rw [universalMatrix, ← mapMatrix_wittFrobeniusMul, ← map_sub]
  ext i j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, TruncatedWittVector.map_coeff,
    Matrix.zero_apply, coeff_zero]
  exact quotientMap_relation A a (.inl (i, j), k)

private theorem universalMatrix_mul_inverseMatrix :
    universalMatrix A a * inverseMatrix A a = 1 := by
  refine sub_eq_zero.mp ?_
  rw [universalMatrix, inverseMatrix, ← map_mul, ← map_one
    ((TruncatedWittVector.map (p := p) n (quotientMap A a).toRingHom).mapMatrix), ← map_sub]
  ext i j k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, TruncatedWittVector.map_coeff,
    Matrix.zero_apply, coeff_zero]
  exact quotientMap_relation A a (.inr (i, j), k)

/-- The tautological matrix is invertible. -/
theorem isUnit_universalMatrix : IsUnit (universalMatrix A a) :=
  .of_mul_eq_one _ (universalMatrix_mul_inverseMatrix A a)

variable {A a}
variable {S : Type*} [CommRing S] [Algebra R S]

/-- An algebra map out of the fixed-basis algebra sends the tautological basis to a fixed basis. -/
theorem wittFrobeniusMul_map_universalMatrix (f : B →ₐ[R] S) :
    A.wittFrobeniusMul a ((TruncatedWittVector.map (p := p) n (f : B →+* S)).mapMatrix
      (universalMatrix A a)) =
      (TruncatedWittVector.map (p := p) n (f : B →+* S)).mapMatrix (universalMatrix A a) := by
  simp only [RingHom.mapMatrix_apply, wittFrobeniusMul_map, wittFrobeniusMul_universalMatrix]

/-- Maps out of the fixed-basis algebra are determined by the image of its tautological matrix. -/
@[ext]
theorem algHom_ext {f g : B →ₐ[R] S}
    (h : (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (universalMatrix A a) =
      (TruncatedWittVector.map (p := p) n g.toRingHom).mapMatrix (universalMatrix A a)) :
    f = g := by
  have inv : (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (inverseMatrix A a) =
      (TruncatedWittVector.map (p := p) n g.toRingHom).mapMatrix (inverseMatrix A a) := by
    apply ((isUnit_universalMatrix A a).map
      (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix).mul_left_cancel
    rw [← map_mul, universalMatrix_mul_inverseMatrix, map_one, h, ← map_mul,
      universalMatrix_mul_inverseMatrix, map_one]
  apply (AlgHom.cancel_right (quotientMap_surjective A a)).mp
  apply (matrixProdAlgHomEquiv p n R ι ι ι ι).injective
  apply Prod.ext
  · simpa only [← genericMatrix_inl_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      TruncatedWittVector.map_comp, RingHom.mapMatrix_apply, Matrix.map_map, RingHom.coe_comp,
      universalMatrix] using h
  · simpa only [← genericMatrix_inr_map, AlgHom.toRingHom_eq_coe, AlgHom.comp_toRingHom,
      TruncatedWittVector.map_comp, RingHom.mapMatrix_apply, Matrix.map_map, RingHom.coe_comp,
      inverseMatrix] using inv

/-- Evaluate the fixed-basis coordinates at an invertible, Frobenius-fixed matrix. -/
def lift (Y : Matrix ι ι (TruncatedWittVector p n S)) (hY : A.wittFrobeniusMul a Y = Y)
    (hunit : IsUnit Y) : B →ₐ[R] S := by
  refine Ideal.Quotient.liftₐ _ ((matrixProdAlgHomEquiv p n R ι ι ι ι).symm
    (Y, ↑(hunit.unit⁻¹))) ?_
  intro z hz
  let f : P →ₐ[R] S := (matrixProdAlgHomEquiv p n R ι ι ι ι).symm (Y, ↑(hunit.unit⁻¹))
  have hU : (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix U = Y :=
    (genericMatrix_inl_map p n R f).trans (congrArg Prod.fst (Equiv.apply_symm_apply _ _))
  have hV : (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix V = ↑(hunit.unit⁻¹) :=
    (genericMatrix_inr_map p n R f).trans (congrArg Prod.snd (Equiv.apply_symm_apply _ _))
  refine RingHom.mem_ker.mp ((Ideal.span_le.mpr ?_ :
    Ideal.span _ ≤ RingHom.ker f.toRingHom) hz)
  rintro _ ⟨⟨⟨i, j⟩ | ⟨i, j⟩, k⟩, rfl⟩
  · have hs : (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix
        (A.wittFrobeniusMul a (U : Matrix ι ι (TruncatedWittVector p n P)) - U) = 0 := by
      rw [map_sub, mapMatrix_wittFrobeniusMul, hU, hY, sub_self]
    apply RingHom.mem_ker.mpr
    simpa only [fixedBasisRelation, RingHom.mapMatrix_apply, Matrix.map_apply,
      TruncatedWittVector.map_coeff, AlgHom.coe_toRingHom, Matrix.zero_apply, coeff_zero] using
      congrArg (fun M ↦ (M i j).coeff k) hs
  · have hs : (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (U * V - 1) = 0 := by
      rw [map_sub, map_mul, map_one, hU, hV, IsUnit.mul_val_inv, sub_self]
    apply RingHom.mem_ker.mpr
    simpa only [fixedBasisRelation, RingHom.mapMatrix_apply, Matrix.map_apply,
      TruncatedWittVector.map_coeff, AlgHom.coe_toRingHom, Matrix.zero_apply, coeff_zero] using
      congrArg (fun M ↦ (M i j).coeff k) hs

/-- Evaluation sends the tautological matrix to the given fixed basis. -/
@[simp]
theorem map_universalMatrix_lift (Y : Matrix ι ι (TruncatedWittVector p n S))
    (hY : A.wittFrobeniusMul a Y = Y) (hunit : IsUnit Y) :
    (universalMatrix A a).map
      (TruncatedWittVector.map (p := p) n (lift Y hY hunit : B →+* S)) = Y := by
  ext i j k
  simp only [universalMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
    TruncatedWittVector.map_coeff, genericMatrix_apply, coeff_generic]
  -- Read both ring homomorphisms as algebra homomorphisms to apply the quotient lift formula.
  change lift Y hY hunit (quotientMap A a (X (.inl (i, j), k))) = _
  suffices hh : (lift Y hY hunit).comp (quotientMap A a) =
      (matrixProdAlgHomEquiv p n R ι ι ι ι).symm (Y, ↑(hunit.unit⁻¹)) by
    rw [← AlgHom.comp_apply, hh, matrixProdAlgHomEquiv_symm_apply_X_inl]
  unfold lift quotientMap
  apply Ideal.Quotient.liftₐ_comp

/-- Evaluating a coordinate of the tautological basis reads the corresponding
coordinate of the given fixed basis. -/
@[simp]
theorem lift_universalMatrix_coeff (Y : Matrix ι ι (TruncatedWittVector p n S))
    (hY : A.wittFrobeniusMul a Y = Y) (hunit : IsUnit Y) (i j : ι) (k : Fin n) :
    lift Y hY hunit ((universalMatrix A a i j).coeff k) = (Y i j).coeff k := by
  simpa only [Matrix.map_apply, TruncatedWittVector.map_coeff, AlgHom.coe_toRingHom] using
    congrArg (fun M ↦ (M i j).coeff k) (map_universalMatrix_lift Y hY hunit)

/-- The representing bijection between algebra maps and fixed bases. -/
def homEquiv :
    (B →ₐ[R] S) ≃ {Y : Matrix ι ι (TruncatedWittVector p n S) //
      A.wittFrobeniusMul a Y = Y ∧ IsUnit Y} where
  toFun f := ⟨_, wittFrobeniusMul_map_universalMatrix f, (isUnit_universalMatrix A a).map
    (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix⟩
  invFun Y := lift Y Y.property.1 Y.property.2
  left_inv f := algHom_ext (map_universalMatrix_lift _ (wittFrobeniusMul_map_universalMatrix f)
    ((isUnit_universalMatrix A a).map (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix))
  right_inv Y := Subtype.ext (map_universalMatrix_lift Y.val Y.property.1 Y.property.2)

@[simp]
theorem homEquiv_apply_coe (f : B →ₐ[R] S) :
    (homEquiv f).val =
      (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (universalMatrix A a) :=
  (rfl)

@[simp]
theorem homEquiv_symm_apply (Y : {Y : Matrix ι ι (TruncatedWittVector p n S) //
    A.wittFrobeniusMul a Y = Y ∧ IsUnit Y}) :
    homEquiv.symm Y = lift Y Y.property.1 Y.property.2 :=
  (rfl)


/-- Postcomposition of algebra maps acts on fixed bases by applying the coefficient map. -/
theorem homEquiv_comp {T : Type*} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (f : B →ₐ[R] S) :
    (homEquiv (g.comp f)).val =
      (TruncatedWittVector.map (p := p) n g.toRingHom).mapMatrix (homEquiv f).val := by
  ext i j k
  simp

private theorem comp_lift_eq {T : Type*} [CommRing T] [Algebra R T]
    (g : S →ₐ[R] T) (f : B →ₐ[R] T) (Y : Matrix ι ι (TruncatedWittVector p n S))
    (hY : A.wittFrobeniusMul a Y = Y) (hu : IsUnit Y)
    (h : (TruncatedWittVector.map (p := p) n g.toRingHom).mapMatrix Y = (homEquiv f).val) :
    g.comp (lift Y hY hu) = f := by
  apply homEquiv.injective
  apply Subtype.ext
  rw [homEquiv_comp, ← homEquiv_symm_apply (⟨Y, hY, hu⟩ : {Y //
    A.wittFrobeniusMul a Y = Y ∧ IsUnit Y}), Equiv.apply_symm_apply]
  exact h

variable (A a)

/-- The fixed-basis algebra is presented by finitely many Witt-coordinate equations. -/
instance : Algebra.FinitePresentation R B :=
  Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_range (fixedBasisRelation A a)))

section Etale

private theorem wittFrobeniusMul_eq_of_quotient_eq
    (hq : ((p ^ a : ℕ) : R) = 0) (I : Ideal S) (hI : I ^ 2 = ⊥)
    {X Y : Matrix ι ι (TruncatedWittVector p n S)}
    (h : (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix X =
      (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix Y) :
    A.wittFrobeniusMul a X = A.wittFrobeniusMul a Y := by
  have hqS : ((p ^ a : ℕ) : S) = 0 := by
    simpa only [map_natCast, map_zero] using congrArg (algebraMap R S) hq
  rw [wittFrobeniusMul_def, wittFrobeniusMul_def]
  congr 1
  ext i j k
  have he := congrArg (fun M ↦ (M i j).coeff k) h
  have hmem : (X i j).coeff k - (Y i j).coeff k ∈ I := Ideal.Quotient.eq.mp
    (by simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, TruncatedWittVector.map_coeff]
      using he)
  have hz := Ideal.pow_eq_zero_of_mem hI le_rfl hmem
  obtain ⟨c, hc⟩ := add_pow_expansion ((Y i j).coeff k) ((X i j).coeff k - (Y i j).coeff k) (p ^ a)
  rw [add_comm ((Y i j).coeff k), sub_add_cancel] at hc
  simpa only [Matrix.map_apply, TruncatedWittVector.coeff_mk, hqS, hz, zero_mul, mul_zero,
    add_zero] using hc

private theorem existsUnique_fixedBasis_lift (hq : ((p ^ a : ℕ) : R) = 0)
    (I : Ideal S) (hI : I ^ 2 = ⊥)
    (Y : Matrix ι ι (TruncatedWittVector p n (S ⧸ I)))
    (hY : A.wittFrobeniusMul a Y = Y) (hunit : IsUnit Y) :
    ∃! X : Matrix ι ι (TruncatedWittVector p n S),
      (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix X = Y ∧
        A.wittFrobeniusMul a X = X ∧ IsUnit X := by
  let q := (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix
    (m := ι)
  obtain ⟨Z, hZ⟩ : ∃ Z, q Z = Y :=
    Matrix.map_surjective
      (TruncatedWittVector.map_surjective (p := p) n _ Ideal.Quotient.mk_surjective) Y
  let X := A.wittFrobeniusMul a Z
  have hX : q X = Y := by
    calc
      q X = A.wittFrobeniusMul a (q Z) := by
        simpa only [q, X, Ideal.Quotient.mkₐ_toRingHom] using
          mapMatrix_wittFrobeniusMul A a (Ideal.Quotient.mkₐ R I) Z
      _ = Y := (congrArg (A.wittFrobeniusMul a) hZ).trans hY
  have : IsLocalHom (Ideal.Quotient.mk I) :=
    ⟨fun _ h ↦ (IsNilpotent.isUnit_quotient_mk_iff ⟨2, hI⟩).mp h⟩
  refine ⟨X, ⟨hX, wittFrobeniusMul_eq_of_quotient_eq A a hq I hI (hX.trans hZ.symm),
    IsUnit.of_map q X (hX.symm ▸ hunit)⟩, ?_⟩
  rintro T ⟨hT, hfixed, -⟩
  exact hfixed.symm.trans (wittFrobeniusMul_eq_of_quotient_eq A a hq I hI (hT.trans hZ.symm))

/-- The basis algebra is étale when `p ^ a` vanishes in `R`. Over a square-zero extension of
coefficient algebras, applying the coordinate power operator to any lift gives the unique fixed
lift. -/
theorem etale (hq : ((p ^ a : ℕ) : R) = 0) : Algebra.Etale R B := by
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, inferInstance⟩
  intro S _ _ I hI
  rw [Function.bijective_iff_existsUnique]
  intro f
  let j := Ideal.Quotient.mkₐ R I
  obtain ⟨X, ⟨hX, hfixed, hunit⟩, huniq⟩ :=
    existsUnique_fixedBasis_lift A a hq I hI (homEquiv f).val
      (homEquiv f).property.1 (homEquiv f).property.2
  refine ⟨lift X hfixed hunit, comp_lift_eq j f X hfixed hunit ?_, ?_⟩
  · simpa only [j, Ideal.Quotient.mkₐ_toRingHom] using hX
  intro g hg
  apply homEquiv.injective
  apply Subtype.ext
  have he := (homEquiv_comp j g).symm.trans (congrArg (fun t ↦ (homEquiv t).val) hg)
  exact (huniq (homEquiv g).val
    ⟨by simpa only [j, Ideal.Quotient.mkₐ_toRingHom] using he, (homEquiv g).property⟩).trans
    (map_universalMatrix_lift X hfixed hunit).symm


end Etale

section Finite

open TensorProduct Algebra.TensorProduct

variable [CharP R p]

private theorem exists_fixedBasis (ha : a ≠ 0) (hA : IsUnit A) :
    ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S) (_ : Module.FaithfullyFlat R S),
      ∃ (Y : Matrix ι ι (TruncatedWittVector p n S)), IsUnit Y ∧ A.wittFrobeniusMul a Y = Y := by
  obtain ⟨S, _, _, _, _, _, _, Y, hu, hy⟩ :=
    Matrix.exists_etale_frobeniusFixedBasis ha A hA
  exact ⟨S, inferInstance, inferInstance, inferInstance, Y, hu,
    (wittFrobeniusMul_eq_map_iterateFrobenius A a Y).trans hy⟩

omit [CharP R p] in
/-- Suppose `T` has characteristic `p` and the Frobenius iterate `a` is positive. Given a fixed
basis over `S`, any invertible fixed matrix `Z` over `T` lifts to an invertible matrix over the
integral closure of `S` in `T`. -/
private theorem exists_integral_fixedBasis_lift {T : Type*} [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [CharP T p] (ha : a ≠ 0)
    (Y : (Matrix ι ι (TruncatedWittVector p n S))ˣ) (hY : A.wittFrobeniusMul a Y.val = Y.val)
    (Z : (Matrix ι ι (TruncatedWittVector p n T))ˣ) (hZ : A.wittFrobeniusMul a Z.val = Z.val) :
    let C := integralClosure S T
    ∃ X : (Matrix ι ι (TruncatedWittVector p n C))ˣ,
      (TruncatedWittVector.map (p := p) n C.val.toRingHom).mapMatrix X.val = Z.val := by
  intro C
  let f := (TruncatedWittVector.map (p := p) n (algebraMap S T)).mapMatrix (m := ι)
  let YT : (Matrix ι ι (TruncatedWittVector p n T))ˣ := Units.map f Y
  let σ := TruncatedWittVector.map (p := p) n (iterateFrobenius T p a)
  let AT := A.map (TruncatedWittVector.map (p := p) n (algebraMap R T))
  have hY' : A.wittFrobeniusMul a (f Y.val) = f Y.val := by
    have hmap := mapMatrix_wittFrobeniusMul A a (IsScalarTower.toAlgHom R S T) Y.val
    rw [AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom] at hmap
    exact hmap.symm.trans (congrArg f hY)
  let j := TruncatedWittVector.map (p := p) n C.val.toRingHom
  have hlift (x : TruncatedWittVector p n T) (hx : ∀ _ : Unit, σ x = x) :
      ∃ y : TruncatedWittVector p n C, y ∈ (⊤ : Subsemiring (TruncatedWittVector p n C)) ∧
        j y = x := by
    refine ⟨TruncatedWittVector.mk p (fun k ↦
      ⟨_, x.isIntegral_coeff_of_map_iterateFrobenius_eq ha (hx ()) k⟩), Subsemiring.mem_top _, ?_⟩
    ext k
    simp [j]
  have hYT : YT.val = f Y.val := by
    simp only [YT, Units.coe_map, MonoidHom.coe_ofClass]
  have hM : AT * YT.val.map σ = YT.val := by
    rw [hYT]
    exact (wittFrobeniusMul_eq_map_iterateFrobenius A a (f Y.val)).symm.trans hY'
  have hN : AT * Z.val.map σ = Z.val :=
    (wittFrobeniusMul_eq_map_iterateFrobenius A a Z.val).symm.trans hZ
  have hj : Function.Injective j := TruncatedWittVector.map_injective n _ Subtype.val_injective
  obtain ⟨L, M, -, -, hL, -, _, hLM⟩ := Matrix.exists_transition_matrix_of_mul_map_eq
    (G := Unit) (ι := j) (S := ⊤) (σ := fun _ ↦ σ) (R := fun _ ↦ AT)
    (M := YT) (N := Z) hj (fun _ ↦ hM) (fun _ ↦ hN) hlift
  have hunit : IsUnit L := .of_mul_eq_one M hLM
  let g := (TruncatedWittVector.map (p := p) n (algebraMap S C)).mapMatrix (m := ι)
  refine ⟨Units.map g Y * hunit.unit, ?_⟩
  have hjg : j.mapMatrix (g Y.val) = f Y.val := by
    ext i k l
    simp [j, g, f, C]
  calc
    _ = j.mapMatrix (g Y.val) * L.map j := by
      simp only [j, Units.val_mul, map_mul, Units.coe_map, MonoidHom.coe_ofClass,
        hunit.unit_spec, RingHom.mapMatrix_apply]
    _ = Z.val := by
      rw [hjg, hL, ← hYT, ← Matrix.mul_assoc, YT.mul_inv, Matrix.one_mul]

private theorem finite_tensorProduct_of_fixedBasis (ha : a ≠ 0)
    (Y : (Matrix ι ι (TruncatedWittVector p n S))ˣ) (hY : A.wittFrobeniusMul a Y.val = Y.val) :
    Module.Finite S (S ⊗[R] B) := by
  nontriviality (S ⊗[R] B)
  let T := S ⊗[R] B
  let : CharP T p := TauCeti.charP_of_ringHom_of_prime (algebraMap R T) p
  let f : B →ₐ[R] T := includeRight
  let Z := (homEquiv f).property.2.unit
  have hZ : A.wittFrobeniusMul a Z.val = Z.val := by
    simpa only [Z, IsUnit.unit_spec] using (homEquiv f).property.1
  obtain ⟨X, hX⟩ := exists_integral_fixedBasis_lift A a ha Y hY Z hZ
  let C := integralClosure S T
  let j := (C.val.restrictScalars R : C →ₐ[R] T)
  have hX' : (TruncatedWittVector.map (p := p) n j.toRingHom).mapMatrix X.val = Z.val := by
    simpa only [j, AlgHom.toRingHom_eq_coe, AlgHom.coe_restrictScalars] using hX
  have hfixed : A.wittFrobeniusMul a X.val = X.val := by
    apply Matrix.map_injective
      (TruncatedWittVector.map_injective n j.toRingHom Subtype.val_injective)
    have h := mapMatrix_wittFrobeniusMul A a j X.val
    rw [hX', hZ, ← hX'] at h
    simpa only [RingHom.mapMatrix_apply] using h
  have he := comp_lift_eq j f X.val hfixed X.isUnit
    (hX'.trans (IsUnit.unit_spec (homEquiv f).property.2))
  have : Algebra.IsIntegral S T := integralClosure_eq_top_iff.mp (top_le_iff.mp (by
    rw [← adjoin_one_tmul_image_eq_top (A := S) Set.univ (Algebra.adjoin_univ R B)]
    apply Algebra.adjoin_le
    rintro _ ⟨b, -, rfl⟩
    have hval : ((lift X.val hfixed X.isUnit b : C) : T) =
        (includeRight : B →ₐ[R] S ⊗[R] B) b := by
      simpa only [AlgHom.comp_apply, j, AlgHom.restrictScalars_apply, Subalgebra.val_apply, f]
        using DFunLike.congr_fun he b
    have hb : (includeRight : B →ₐ[R] S ⊗[R] B) b ∈ C := by
      rw [← hval]
      exact (lift X.val hfixed X.isUnit b).property
    rw [includeRight_apply] at hb
    exact hb))
  exact Algebra.IsIntegral.finite

/-- In characteristic `p`, the basis algebra of an invertible Witt Frobenius matrix for a
positive Frobenius iterate is finite. -/
theorem finite (ha : a ≠ 0) (hA : IsUnit A) : Module.Finite R B := by
  obtain ⟨S, _, _, _, Y, hu, hy⟩ := exists_fixedBasis A a ha hA
  have : Module.Finite S (S ⊗[R] B) := finite_tensorProduct_of_fixedBasis A a ha hu.unit
    (by simpa only [IsUnit.unit_spec] using hy)
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

/-- In characteristic `p`, the basis algebra of an invertible Witt Frobenius matrix for a
positive Frobenius iterate is faithfully flat. -/
theorem faithfullyFlat (ha : a ≠ 0) (hA : IsUnit A) :
    Module.FaithfullyFlat R B := by
  obtain ⟨S, _, _, _, Y, hu, hy⟩ := exists_fixedBasis A a ha hA
  let f := lift Y hy hu
  have hq : ((p ^ a : ℕ) : R) = 0 := by
    rw [Nat.cast_pow, CharP.cast_eq_zero, zero_pow ha]
  have := etale A a hq
  rw [← RingHom.faithfullyFlat_algebraMap_iff]
  refine RingHom.FaithfullyFlat.of_flat_of_comap_comp_surjective (g := f.toRingHom)
    (RingHom.flat_algebraMap_iff.mpr inferInstance) ?_
  exact f.comp_algebraMap.symm ▸ (show Function.Surjective (PrimeSpectrum.comap (algebraMap R S))
    from PrimeSpectrum.comap_surjective_of_faithfullyFlat)

end Finite

end WittFrobeniusFixedBasisAlgebra

end Matrix
