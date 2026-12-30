/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Basic
import TauCeti.RingTheory.WittVector.Truncated.FixedBasis.Basic
import TauCeti.RingTheory.WittVector.Truncated.MvPolynomial
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.Smooth.Flat

/-!
# Coordinate algebras of fixed bases over truncated Witt vectors

An invertible Frobenius matrix over `W_n(R)` determines a functor of fixed bases on
characteristic-`p` coefficient algebras. We represent it by imposing the fixed-basis equations and
the equations for an inverse matrix on the generic Witt coordinates.

A positive iterate of Frobenius kills differences across square-zero quotients of coefficient
algebras. Applying the Frobenius operator to any lift of a fixed basis gives the unique fixed lift.

After extending coefficients to a cover with a fixed basis, a change between fixed bases has
Frobenius-fixed Witt coordinates. Those coordinates are integral, which gives finiteness of the
basis algebra by faithfully flat descent.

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
  {ι : Type v} [Fintype ι] [DecidableEq ι]

/-- Raise every Witt coordinate to `p ^ a`, then multiply by the coefficient extension of
`A`. Over an algebra of characteristic `p` this is the Witt Frobenius operator with matrix `A`. -/
def wittFrobeniusMul (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S : Type*} [CommRing S] [Algebra R S]
    (Y : Matrix ι ι (TruncatedWittVector p n S)) : Matrix ι ι (TruncatedWittVector p n S) :=
  (TruncatedWittVector.map (p := p) n (algebraMap R S)).mapMatrix A *
    Y.map (fun x ↦ TruncatedWittVector.mk p fun k ↦ x.coeff k ^ (p ^ a))

theorem wittFrobeniusMul_def (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S : Type*} [CommRing S] [Algebra R S]
    (Y : Matrix ι ι (TruncatedWittVector p n S)) :
    A.wittFrobeniusMul a Y = (TruncatedWittVector.map (p := p) n (algebraMap R S)).mapMatrix A *
      Y.map (fun x ↦ TruncatedWittVector.mk p fun k ↦ x.coeff k ^ (p ^ a)) :=
  (rfl)

/-- The Witt Frobenius operator commutes with coefficient maps. -/
theorem map_wittFrobeniusMul (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)
    {S T : Type*} [CommRing S] [Algebra R S] [CommRing T] [Algebra R T]
    (f : S →ₐ[R] T) (Y : Matrix ι ι (TruncatedWittVector p n S)) :
    (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (A.wittFrobeniusMul a Y) =
      A.wittFrobeniusMul a ((TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix Y) := by
  rw [wittFrobeniusMul_def, map_mul, wittFrobeniusMul_def]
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
    (Y : Matrix ι ι (TruncatedWittVector p n S)) :
    A.wittFrobeniusMul a Y = (TruncatedWittVector.map (p := p) n (algebraMap R S)).mapMatrix A *
      (TruncatedWittVector.map (p := p) n (iterateFrobenius S p a)).mapMatrix Y := by
  rw [wittFrobeniusMul_def]
  congr 1
  ext i j k
  simp [iterateFrobenius_def]

variable (A : Matrix ι ι (TruncatedWittVector p n R)) (a : ℕ)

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

/-- The tautological matrix of fixed vectors over the fixed-basis algebra. -/
def universalMatrix : Matrix ι ι (TruncatedWittVector p n B) :=
  (TruncatedWittVector.map (p := p) n (quotientMap A a).toRingHom).mapMatrix U

private def inverseMatrix : Matrix ι ι (TruncatedWittVector p n B) :=
  (TruncatedWittVector.map (p := p) n (quotientMap A a).toRingHom).mapMatrix V

private theorem quotientMap_relation (x : ((ι × ι) ⊕ (ι × ι)) × Fin n) :
    quotientMap A a (fixedBasisRelation A a x) = 0 :=
  Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_range_self x))

/-- The tautological matrix is fixed by the Witt Frobenius operator. -/
@[simp]
theorem wittFrobeniusMul_universalMatrix :
    A.wittFrobeniusMul a (universalMatrix A a) = universalMatrix A a := by
  refine sub_eq_zero.mp ?_
  have h := map_wittFrobeniusMul A a (quotientMap A a)
    (U : Matrix ι ι (TruncatedWittVector p n P))
  rw [universalMatrix, ← h, ← map_sub]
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
    A.wittFrobeniusMul a ((TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix
      (universalMatrix A a)) =
      (TruncatedWittVector.map (p := p) n f.toRingHom).mapMatrix (universalMatrix A a) := by
  rw [← map_wittFrobeniusMul, wittFrobeniusMul_universalMatrix]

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
  refine Ideal.Quotient.algHom_ext R (MvPolynomial.algHom_ext fun ⟨index, k⟩ ↦ ?_)
  rcases index with ⟨i, j⟩ | ⟨i, j⟩
  · have hh := congrArg (fun M ↦ (M i j).coeff k) h
    simp only [universalMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      TruncatedWittVector.map_coeff, genericMatrix_apply, coeff_generic] at hh
    exact hh
  · have hh := congrArg (fun M ↦ (M i j).coeff k) inv
    simp only [inverseMatrix, RingHom.mapMatrix_apply, Matrix.map_apply,
      TruncatedWittVector.map_coeff, genericMatrix_apply, coeff_generic] at hh
    exact hh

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
      rw [map_sub, map_wittFrobeniusMul, hU, hY, sub_self]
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
  calc
    _ = (matrixProdAlgHomEquiv p n R ι ι ι ι).symm (Y, ↑(hunit.unit⁻¹)) (X (.inl (i, j), k)) :=
      rfl
    _ = _ := matrixProdAlgHomEquiv_symm_apply_X_inl p n R _ i j k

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

variable (A a)

/-- The fixed-basis algebra is presented by finitely many Witt-coordinate equations. -/
instance : Algebra.FinitePresentation R B :=
  Algebra.FinitePresentation.quotient
    (Submodule.fg_span (Set.finite_range (fixedBasisRelation A a)))

section Etale

variable [CharP R p]

private theorem wittFrobeniusMul_eq_of_quotient_eq (ha : a ≠ 0) (I : Ideal S) (hI : I ^ 2 = ⊥)
    {X Y : Matrix ι ι (TruncatedWittVector p n S)}
    (h : (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix X =
      (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix Y) :
    A.wittFrobeniusMul a X = A.wittFrobeniusMul a Y := by
  nontriviality S
  have hp : (p : S) = 0 := by
    rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]
  let : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  have hq : 2 ≤ p ^ a := by
    exact (Nat.one_lt_pow ha (Fact.out : p.Prime).one_lt)
  rw [wittFrobeniusMul_eq_map_iterateFrobenius, wittFrobeniusMul_eq_map_iterateFrobenius]
  congr 1
  ext i j k
  have he := congrArg (fun M ↦ (M i j).coeff k) h
  have hmem : (X i j).coeff k - (Y i j).coeff k ∈ I := Ideal.Quotient.eq.mp
    (by simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, TruncatedWittVector.map_coeff]
      using he)
  have hz : ((X i j).coeff k - (Y i j).coeff k) ^ (p ^ a) = 0 := by
    rw [← Ideal.mem_bot, ← hI]
    exact Ideal.pow_le_pow_right hq (Ideal.pow_mem_pow hmem _)
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, TruncatedWittVector.map_coeff]
  apply sub_eq_zero.mp
  rw [← map_sub, iterateFrobenius_def]
  exact hz

private theorem isUnit_of_quotient_isUnit [NeZero n] (hp : (p : S) = 0)
    (I : Ideal S) (hI : I ^ 2 = ⊥)
    (X : Matrix ι ι (TruncatedWittVector p n S))
    (hX : IsUnit ((TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix X)) :
    IsUnit X := by
  nontriviality S
  let : CharP S p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  rw [Matrix.isUnit_iff_isUnit_det, TruncatedWittVector.isUnit_iff_isUnit_coeff_zero]
  apply (IsNilpotent.isUnit_quotient_mk_iff (I := I) ⟨2, hI⟩).mp
  have hdet := (Matrix.isUnit_iff_isUnit_det _).mp hX
  rw [← RingHom.map_det] at hdet
  simpa only [TruncatedWittVector.constantCoeff_apply, TruncatedWittVector.map_coeff] using
    hdet.map (TruncatedWittVector.constantCoeff (p := p) (n := n))

private theorem existsUnique_fixedBasis_lift [NeZero n] (ha : a ≠ 0)
    (I : Ideal S) (hI : I ^ 2 = ⊥)
    (Y : Matrix ι ι (TruncatedWittVector p n (S ⧸ I)))
    (hY : A.wittFrobeniusMul a Y = Y) (hunit : IsUnit Y) :
    ∃! X : Matrix ι ι (TruncatedWittVector p n S),
      (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix X = Y ∧
        A.wittFrobeniusMul a X = X ∧ IsUnit X := by
  let q := (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix
    (m := ι)
  choose z hz using fun i j ↦
    TruncatedWittVector.map_surjective n _ Ideal.Quotient.mk_surjective (Y i j)
  let Z := Matrix.of z
  have hZ : q Z = Y := Matrix.ext fun i j ↦ hz i j
  let X := A.wittFrobeniusMul a Z
  have hX : q X = Y := by
    calc
      q X = A.wittFrobeniusMul a (q Z) := map_wittFrobeniusMul A a (Ideal.Quotient.mkₐ R I) Z
      _ = Y := (congrArg (A.wittFrobeniusMul a) hZ).trans hY
  have hp : (p : S) = 0 := by
    rw [← map_natCast (algebraMap R S), CharP.cast_eq_zero, map_zero]
  have hXu : IsUnit (q X) := by rw [hX]; exact hunit
  refine ⟨X, ⟨hX, wittFrobeniusMul_eq_of_quotient_eq A a ha I hI (hX.trans hZ.symm),
    isUnit_of_quotient_isUnit hp I hI X hXu⟩, ?_⟩
  rintro T ⟨hT, hfixed, -⟩
  exact hfixed.symm.trans (wittFrobeniusMul_eq_of_quotient_eq A a ha I hI (hT.trans hZ.symm))

/-- The basis algebra is étale. Over a square-zero extension of coefficient algebras,
the unique fixed lift is obtained by applying the Frobenius operator to any lift. -/
theorem etale [NeZero n] (ha : a ≠ 0) : Algebra.Etale R B := by
  refine ⟨Algebra.FormallyEtale.iff_comp_bijective.mpr ?_, inferInstance⟩
  intro S _ _ I hI
  constructor
  · intro f g h
    apply algHom_ext
    let j := Ideal.Quotient.mkₐ R I
    have he := (homEquiv_comp j f).symm.trans
      ((congrArg (fun t ↦ (homEquiv t).val) h).trans (homEquiv_comp j g))
    exact (homEquiv f).property.1.symm.trans <|
      (wittFrobeniusMul_eq_of_quotient_eq A a ha I hI he).trans (homEquiv g).property.1
  · intro f
    obtain ⟨X, ⟨hX, hfixed, hunit⟩, _⟩ :=
      existsUnique_fixedBasis_lift A a ha I hI (homEquiv f).val
        (homEquiv f).property.1 (homEquiv f).property.2
    refine ⟨lift X hfixed hunit, algHom_ext ?_⟩
    have hh := map_universalMatrix_lift X hfixed hunit
    have eq := congrArg (TruncatedWittVector.map (p := p) n (Ideal.Quotient.mk I)).mapMatrix hh
    ext i j k
    simpa [-map_universalMatrix_lift] using congrArg (fun M ↦ (M i j).coeff k) (eq.trans hX)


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

private theorem witt_coordinates_integral {T : Type*} [CommRing T] [Algebra S T] [CharP T p]
    (ha : a ≠ 0) (Y : Matrix ι ι (TruncatedWittVector p n T))
    (hY : (TruncatedWittVector.map (p := p) n (iterateFrobenius T p a)).mapMatrix Y = Y)
    (i j : ι) (k : Fin n) : IsIntegral S ((Y i j).coeff k) := by
  have hq : 1 < p ^ a := Nat.one_lt_pow ha (Fact.out : p.Prime).one_lt
  have hpow : (Y i j).coeff k ^ (p ^ a) = (Y i j).coeff k := by
    simpa [iterateFrobenius_def] using congrArg (fun M ↦ (M i j).coeff k) hY
  refine ⟨Polynomial.X ^ (p ^ a) - Polynomial.X, Polynomial.monic_X_pow_sub ?_, ?_⟩
  · exact Polynomial.degree_X_le.trans_lt (by exact_mod_cast hq)
  · simp [hpow]

omit [CharP R p] in
/-- Over a coefficient extension with a fixed basis, the coordinates of any other fixed basis
are obtained by multiplying by a matrix of Frobenius-fixed coefficients. -/
private theorem exists_integral_fixedBasis_lift {T : Type*} [CommRing T] [Algebra R T]
    [Algebra S T] [IsScalarTower R S T] [CharP T p] (ha : a ≠ 0)
    (Y : (Matrix ι ι (TruncatedWittVector p n S))ˣ) (hY : A.wittFrobeniusMul a Y.val = Y.val)
    (Z : (Matrix ι ι (TruncatedWittVector p n T))ˣ) (hZ : A.wittFrobeniusMul a Z.val = Z.val) :
    let C := integralClosure S T
    ∃ X : (Matrix ι ι (TruncatedWittVector p n C))ˣ,
      (TruncatedWittVector.map (p := p) n C.val.toRingHom).mapMatrix X.val = Z.val := by
  intro C
  let f := (TruncatedWittVector.map (p := p) n (algebraMap S T)).mapMatrix (m := ι)
  let σ := (TruncatedWittVector.map (p := p) n (iterateFrobenius T p a)).mapMatrix (m := ι)
  let W := (Units.map f Y)⁻¹ * Z
  have hW : Units.map f Y * W = Z := by simp [W]
  have hY' : A.wittFrobeniusMul a (f Y.val) = f Y.val := by
    exact (map_wittFrobeniusMul A a (IsScalarTower.toAlgHom R S T) Y.val).symm.trans
      (congrArg f hY)
  have hσW : σ W.val = W.val := by
    apply (Units.map f Y).isUnit.mul_left_cancel
    let AT := (TruncatedWittVector.map (p := p) n (algebraMap R T)).mapMatrix A
    have hz : AT * σ Z.val = Z.val :=
      (wittFrobeniusMul_eq_map_iterateFrobenius A a Z.val).symm.trans hZ
    have hy : AT * σ (f Y.val) = f Y.val :=
      (wittFrobeniusMul_eq_map_iterateFrobenius A a (f Y.val)).symm.trans hY'
    have hw : f Y.val * W.val = Z.val := congrArg Units.val hW
    calc
      f Y.val * σ W.val = AT * σ (f Y.val * W.val) := by rw [map_mul, ← mul_assoc, hy]
      _ = f Y.val * W.val := by rw [hw, hz]
  have hσInv : σ (W⁻¹).val = (W⁻¹).val := by
    have he : Units.map σ W = W := Units.ext hσW
    exact congrArg (fun unit : (Matrix ι ι (TruncatedWittVector p n T))ˣ ↦ (unit⁻¹).val) he
  let j := (TruncatedWittVector.map (p := p) n C.val.toRingHom).mapMatrix (m := ι)
  let L : Matrix ι ι (TruncatedWittVector p n C) :=
    .of fun i k ↦ TruncatedWittVector.mk p fun l ↦
      ⟨_, witt_coordinates_integral (S := S) a ha W.val hσW i k l⟩
  let M : Matrix ι ι (TruncatedWittVector p n C) :=
    .of fun i k ↦ TruncatedWittVector.mk p fun l ↦
      ⟨_, witt_coordinates_integral (S := S) a ha (W⁻¹).val hσInv i k l⟩
  have hL : j L = W.val := by ext i k l; simp [j, L, C]
  have hM : j M = (W⁻¹).val := by ext i k l; simp [j, M, C]
  have hj : Function.Injective j :=
    Matrix.map_injective (TruncatedWittVector.map_injective n _ Subtype.val_injective)
  have hunit : IsUnit L := .of_mul_eq_one M (hj (by rw [map_mul, hL, hM, Units.mul_inv, map_one]))
  let g := (TruncatedWittVector.map (p := p) n (algebraMap S C)).mapMatrix (m := ι)
  refine ⟨Units.map g Y * hunit.unit, ?_⟩
  have hjg : j (g Y.val) = f Y.val := by
    ext i k l
    simp [j, g, f, C]
  -- Express the lift through the local matrix map to apply the two comparison equations.
  change j ((Units.map g Y * hunit.unit).val) = Z.val
  rw [Units.val_mul, map_mul, hunit.unit_spec, hL]
  exact (congrArg (· * W.val) hjg).trans (congrArg Units.val hW)

private theorem finite_tensorProduct_of_fixedBasis (ha : a ≠ 0)
    (Y : (Matrix ι ι (TruncatedWittVector p n S))ˣ) (hY : A.wittFrobeniusMul a Y.val = Y.val) :
    Module.Finite S (S ⊗[R] B) := by
  nontriviality (S ⊗[R] B)
  let T := S ⊗[R] B
  have hp : (p : T) = 0 := by
    rw [← map_natCast (algebraMap R T), CharP.cast_eq_zero, map_zero]
  let : CharP T p := (CharP.charP_iff_prime_eq_zero Fact.out).mpr hp
  let f : B →ₐ[R] T := includeRight
  let Z := (homEquiv f).property.2.unit
  have hZ : A.wittFrobeniusMul a Z.val = Z.val := by
    simpa only [Z, IsUnit.unit_spec] using (homEquiv f).property.1
  obtain ⟨X, hX⟩ := exists_integral_fixedBasis_lift A a ha Y hY Z hZ
  let C := integralClosure S T
  let j := (C.val.restrictScalars R : C →ₐ[R] T)
  have hX' : (TruncatedWittVector.map (p := p) n j.toRingHom).mapMatrix X.val = Z.val := hX
  have hfixed : A.wittFrobeniusMul a X.val = X.val := by
    apply Matrix.map_injective
      (TruncatedWittVector.map_injective n j.toRingHom Subtype.val_injective)
    have h := map_wittFrobeniusMul A a j X.val
    rw [hX', hZ] at h
    exact h.trans hX'.symm
  have he : j.comp (lift X.val hfixed X.isUnit) = f := by
    apply algHom_ext
    have eq := congrArg (TruncatedWittVector.map (p := p) n j.toRingHom).mapMatrix
      (map_universalMatrix_lift X.val hfixed X.isUnit)
    ext i k l
    simpa [Z, TruncatedWittVector.map_coeff, -map_universalMatrix_lift] using
      congrArg (fun M ↦ (M i k).coeff l) (eq.trans hX)
  have : Algebra.IsIntegral S T := ⟨fun x ↦ by
    suffices h : x ∈ C from h
    induction x using TensorProduct.inductionOn with
    | tmul s b =>
      have h := DFunLike.congr_fun he b
      have hb : f b ∈ C := h ▸ (lift X.val hfixed X.isUnit b).property
      simpa only [f, T, includeRight_apply, Algebra.TensorProduct.algebraMap_apply, tmul_mul_tmul,
        Algebra.algebraMap_self_apply, mul_one, one_mul] using C.mul_mem (C.algebraMap_mem s) hb
    | add x y hx hy => exact C.add_mem hx hy⟩
  exact Algebra.IsIntegral.finite

/-- The basis algebra of an invertible Witt Frobenius matrix is finite. -/
theorem finite (ha : a ≠ 0) (hA : IsUnit A) : Module.Finite R B := by
  obtain ⟨S, _, _, _, Y, hu, hy⟩ := exists_fixedBasis A a ha hA
  have : Module.Finite S (S ⊗[R] B) := finite_tensorProduct_of_fixedBasis A a ha hu.unit
    (by simpa only [IsUnit.unit_spec] using hy)
  exact Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S

/-- The basis algebra of an invertible Witt Frobenius matrix is faithfully flat. -/
theorem faithfullyFlat [NeZero n] (ha : a ≠ 0) (hA : IsUnit A) :
    Module.FaithfullyFlat R B := by
  obtain ⟨S, _, _, _, Y, hu, hy⟩ := exists_fixedBasis A a ha hA
  let f := lift Y hy hu
  have := etale A a ha
  apply Module.FaithfullyFlat.of_comap_surjective
  have hsurj : Function.Surjective (PrimeSpectrum.comap (algebraMap R S)) :=
    PrimeSpectrum.comap_surjective_of_faithfullyFlat
  have hf : f.toRingHom.comp (algebraMap R B) = algebraMap R S := RingHom.ext f.commutes
  rw [← hf, PrimeSpectrum.comap_comp] at hsurj
  exact Function.Surjective.of_comp hsurj

end Finite

end WittFrobeniusFixedBasisAlgebra

end Matrix
