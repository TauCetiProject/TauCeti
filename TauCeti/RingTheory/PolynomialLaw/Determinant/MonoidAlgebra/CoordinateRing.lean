/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.PolynomialLaw.Determinant.CoordinateRing
public import TauCeti.RingTheory.PolynomialLaw.Determinant.MonoidAlgebra.CoefficientChange

/-!
# Determinants with coefficients in an algebra as points of the coordinate ring

Let `A` be a commutative semiring, `G` a monoid and `B` a commutative `A`-algebra. A
`d`-dimensional `B`-valued determinant `E` on `B[G]` restricts to an `A`-polynomial law
`A[G] → B`: over a commutative `A`-algebra `S`, it evaluates `E` on `(B ⊗[A] S)[G]`. This law is
multiplicative and homogeneous of degree `d`, so it is classified by an `A`-algebra map
`Z_A(A[G], d) → B` out of the determinant coordinate ring.

This classifying map is natural in `B` (postcomposing with an algebra map `B → B'` classifies the
coefficient change of `E`), it is injective in `E`, and for `B = A` it is the classifying map of
`TauCeti.Determinant.CoordinateRing.algHomEquivDeterminant`. Thus determinants over the quotients
of `A` that are compatible under reduction give compatible algebra maps out of the single ring
`Z_A(A[G], d)`, which can be assembled in an inverse limit.

## Main declarations

* `TauCeti.Determinant.restrictScalarsLaw A E`: the `A`-polynomial law `A[G] → B` of `E`, with
  value on `A[G]` given by `TauCeti.Determinant.ground_restrictScalarsLaw`.
* `TauCeti.Determinant.classifyingAlgHom A E`: the `A`-algebra map
  `Z_A(A[G], d) → B` classifying it, with value on the classes `γ_d(x)` given by
  `TauCeti.Determinant.classifyingAlgHom_apply_ground_gamma`.
* `TauCeti.Determinant.comp_classifyingAlgHom`: naturality under coefficient change.
* `TauCeti.Determinant.classifyingAlgHom_self`: for `B = A`, the classifying map of the
  determinant coordinate ring.
* `TauCeti.Determinant.classifyingAlgHom_injective`: `E` is determined by its classifying map.

## References

* [G. Chenevier, *The p-adic analytic space of pseudocharacters of a profinite group and
  pseudorepresentations over arbitrary rings*, Remark 1.4, Proposition 1.6 and the proof of
  Lemma 3.2](https://arxiv.org/abs/0809.0415)
-/

public section

noncomputable section

universe u

open TensorProduct MonoidAlgebra

namespace TauCeti.Determinant

section Law

variable {A : Type u} [CommSemiring A] {G : Type*} [Monoid G] {d : ℕ}

/-- The ring map `S ⊗[A] A[G] → (B ⊗[A] S)[G]`: identify `S ⊗[A] A[G]` with `S[G]` and include
the coefficients in `B ⊗[A] S`. -/
private def toTensorMonoidAlgebra (B S : Type*) [CommSemiring B] [Algebra A B] [CommSemiring S]
    [Algebra A S] : S ⊗[A] MonoidAlgebra A G →+* MonoidAlgebra (B ⊗[A] S) G :=
  (mapRingHom G ((Algebra.TensorProduct.includeRight : S →ₐ[A] B ⊗[A] S) : S →+* B ⊗[A] S)).comp
    (tensorCommAlgEquivL A S G : S ⊗[A] MonoidAlgebra A G →+* MonoidAlgebra S G)

private theorem toTensorMonoidAlgebra_apply (B S : Type*) [CommSemiring B] [Algebra A B]
    [CommSemiring S] [Algebra A S] (y : S ⊗[A] MonoidAlgebra A G) :
    toTensorMonoidAlgebra B S y =
      mapRingHom G ((Algebra.TensorProduct.includeRight : S →ₐ[A] B ⊗[A] S) : S →+* B ⊗[A] S)
        (tensorCommAlgEquivL A S G y) :=
  (rfl)

/-- `toTensorMonoidAlgebra` is natural in `S`. -/
private theorem toTensorMonoidAlgebra_rTensor (B : Type*) [CommSemiring B] [Algebra A B]
    {S S' : Type*} [CommSemiring S] [Algebra A S] [CommSemiring S'] [Algebra A S']
    (φ : S →ₐ[A] S') (y : S ⊗[A] MonoidAlgebra A G) :
    toTensorMonoidAlgebra B S' (φ.toLinearMap.rTensor _ y) =
      mapRingHom G (Algebra.TensorProduct.map (AlgHom.id B B) φ : B ⊗[A] S →+* B ⊗[A] S')
        (toTensorMonoidAlgebra B S y) := by
  -- Including `S'` after `φ` is `B ⊗ φ` after including `S`, checked on elements.
  have h : ((Algebra.TensorProduct.includeRight : S' →ₐ[A] B ⊗[A] S') : S' →+* B ⊗[A] S').comp
      (φ : S →+* S') =
      (Algebra.TensorProduct.map (AlgHom.id B B) φ : B ⊗[A] S →+* B ⊗[A] S').comp
        ((Algebra.TensorProduct.includeRight : S →ₐ[A] B ⊗[A] S) : S →+* B ⊗[A] S) :=
    RingHom.ext fun s ↦ by simp
  rw [toTensorMonoidAlgebra_apply, toTensorMonoidAlgebra_apply, tensorCommAlgEquivL_rTensor,
    ← RingHom.comp_apply, ← mapRingHom_comp, ← RingHom.comp_apply, ← mapRingHom_comp, h]

/-- `toTensorMonoidAlgebra` turns scalars `s` from `S` into scalars `1 ⊗ s`. -/
private theorem toTensorMonoidAlgebra_smul (B : Type*) [CommSemiring B] [Algebra A B]
    {S : Type*} [CommSemiring S] [Algebra A S] (s : S) (y : S ⊗[A] MonoidAlgebra A G) :
    toTensorMonoidAlgebra B S (s • y) = ((1 : B) ⊗ₜ[A] s) • toTensorMonoidAlgebra B S y := by
  rw [toTensorMonoidAlgebra_apply, toTensorMonoidAlgebra_apply,
    _root_.map_smul (tensorCommAlgEquivL A S G)]
  induction tensorCommAlgEquivL A S G y using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [smul_add, _root_.map_add, hx, hy]
  | single g t => simp [MonoidAlgebra.smul_single]

variable {B : Type*} [CommSemiring B] [Algebra A B]

/-- Evaluating `E` on `(B ⊗[A] S)[G]` and reading the result in `S ⊗[A] B` is natural in `S`. -/
private theorem rTensor_comm_evalMonoidAlgebra (E : Determinant B (MonoidAlgebra B G) d)
    {S S' : Type*} [CommSemiring S] [Algebra A S] [CommSemiring S'] [Algebra A S']
    (φ : S →ₐ[A] S') (y : S ⊗[A] MonoidAlgebra A G) :
    φ.toLinearMap.rTensor B (Algebra.TensorProduct.comm A B S
      (E.evalMonoidAlgebra (of B G) (B ⊗[A] S) (toTensorMonoidAlgebra B S y))) =
      Algebra.TensorProduct.comm A B S' (E.evalMonoidAlgebra (of B G) (B ⊗[A] S')
        (toTensorMonoidAlgebra B S' (φ.toLinearMap.rTensor _ y))) := by
  -- The algebra maps `comm` and `B ⊗ φ` have the linear maps of the same name underneath.
  have hcomm (z : B ⊗[A] S) : Algebra.TensorProduct.comm A B S z = TensorProduct.comm A B S z :=
    rfl
  have hcomm' (z : B ⊗[A] S') :
      Algebra.TensorProduct.comm A B S' z = TensorProduct.comm A B S' z := rfl
  have hmap (z : B ⊗[A] S) :
      Algebra.TensorProduct.map (AlgHom.id B B) φ z = φ.toLinearMap.lTensor B z := rfl
  rw [toTensorMonoidAlgebra_rTensor, ← map_evalMonoidAlgebra, hcomm, hcomm', hmap,
    LinearMap.rTensor_comm]

variable (A)

/-- The `A`-polynomial law `A[G] → B` of a `B`-valued determinant `E` on `B[G]`: over a
commutative `A`-algebra `S`, it sends `∑ s_g ⊗ g ∈ S ⊗[A] A[G]` to the value of `E` at
`∑ (1 ⊗ s_g) g ∈ (B ⊗[A] S)[G]`, read in `S ⊗[A] B`. -/
def restrictScalarsLaw (E : Determinant B (MonoidAlgebra B G) d) :
    MonoidAlgebra A G →ₚₗ[A] B where
  toFun' S _ _ y := Algebra.TensorProduct.comm A B S
    (E.evalMonoidAlgebra (of B G) (B ⊗[A] S) (toTensorMonoidAlgebra B S y))
  isCompat' {S} _ _ {S'} _ _ φ := by
    ext y
    exact rTensor_comm_evalMonoidAlgebra E φ y

variable {A}

/-- Over a commutative `A`-algebra `S`, the law `restrictScalarsLaw A E` evaluates `E` on
`(B ⊗[A] S)[G]`, after identifying `S ⊗[A] A[G]` with `S[G]`. -/
theorem restrictScalarsLaw_toFun' (E : Determinant B (MonoidAlgebra B G) d) (S : Type u)
    [CommSemiring S] [Algebra A S] (y : S ⊗[A] MonoidAlgebra A G) :
    (restrictScalarsLaw A E).toFun' S y = Algebra.TensorProduct.comm A B S
      (E.evalMonoidAlgebra (of B G) (B ⊗[A] S)
        (mapRingHom G ((Algebra.TensorProduct.includeRight : S →ₐ[A] B ⊗[A] S) : S →+* B ⊗[A] S)
          (tensorCommAlgEquivL A S G y))) :=
  (rfl)

/-- Over a commutative `A`-algebra `S` in any universe, the law `restrictScalarsLaw A E` evaluates
`E` on `(B ⊗[A] S)[G]`, after identifying `S ⊗[A] A[G]` with `S[G]`. -/
theorem restrictScalarsLaw_toFun (E : Determinant B (MonoidAlgebra B G) d) (S : Type*)
    [CommSemiring S] [Algebra A S] (y : S ⊗[A] MonoidAlgebra A G) :
    (restrictScalarsLaw A E).toFun S y = Algebra.TensorProduct.comm A B S
      (E.evalMonoidAlgebra (of B G) (B ⊗[A] S)
        (mapRingHom G ((Algebra.TensorProduct.includeRight : S →ₐ[A] B ⊗[A] S) : S →+* B ⊗[A] S)
          (tensorCommAlgEquivL A S G y))) := by
  -- Lift `y` to a polynomial ring in the universe of `A`, where the law is given by `toFun'`.
  obtain ⟨n, ψ, p, rfl⟩ := PolynomialLaw.exists_lift y
  rw [← PolynomialLaw.isCompat_apply, ← PolynomialLaw.toFun'_eq_toFun, restrictScalarsLaw_toFun',
    ← toTensorMonoidAlgebra_apply, rTensor_comm_evalMonoidAlgebra, toTensorMonoidAlgebra_apply]

/-- On an element `x` of `A[G]` itself, the restricted law of `E` is the value of `E` at the image
of `x` in `B[G]`. -/
@[simp]
theorem ground_restrictScalarsLaw (E : Determinant B (MonoidAlgebra B G) d)
    (x : MonoidAlgebra A G) :
    (restrictScalarsLaw A E).ground x = E (mapRingHom G (algebraMap A B) x) := by
  -- The algebra equivalences `comm` and `rid` have the linear ones of the same name underneath.
  have hcomm (z : B ⊗[A] A) :
      Algebra.TensorProduct.comm A B A z = TensorProduct.comm A B A z := rfl
  have hrid (z : B ⊗[A] A) : Algebra.TensorProduct.rid A B B z = TensorProduct.rid A B z := rfl
  have hx : mapRingHom G (((Algebra.TensorProduct.rid A B B).toAlgHom : B ⊗[A] A →ₐ[B] B) :
        B ⊗[A] A →+* B)
      (mapRingHom G ((Algebra.TensorProduct.includeRight : A →ₐ[A] B ⊗[A] A) : A →+* B ⊗[A] A)
        (tensorCommAlgEquivL A A G (1 ⊗ₜ[A] x))) = mapRingHom G (algebraMap A B) x := by
    rw [tensorCommAlgEquivL_one_tmul, ← coe_mapRingHom]
    simp only [← RingHom.comp_apply, ← mapRingHom_comp]
    congr 2
    ext a
    simp [Algebra.algebraMap_eq_smul_one]
  have hlift : MonoidAlgebra.lift B (MonoidAlgebra B G) G (of B G) = AlgHom.id B _ := by
    have hof : (AlgHom.id B (MonoidAlgebra B G) : MonoidAlgebra B G →* MonoidAlgebra B G).comp
        (of B G) = of B G :=
      MonoidHom.ext fun g ↦ by simp
    rw [MonoidAlgebra.lift_unique' (AlgHom.id B (MonoidAlgebra B G)), hof]
  rw [PolynomialLaw.ground_apply, restrictScalarsLaw_toFun', hcomm, TensorProduct.lid_comm, ← hrid,
    ← hx, ← AlgEquiv.coe_toAlgHom, map_evalMonoidAlgebra, evalMonoidAlgebra_self, hlift,
    AlgHom.id_apply]

/-- The restricted law of a `d`-dimensional determinant is homogeneous of degree `d`. -/
theorem isHomogeneousOfDegree_restrictScalarsLaw (E : Determinant B (MonoidAlgebra B G) d) :
    (restrictScalarsLaw A E).IsHomogeneousOfDegree d := by
  rw [PolynomialLaw.isHomogeneousOfDegree_iff]
  intro S _ _ s y
  simp only [restrictScalarsLaw_toFun', ← toTensorMonoidAlgebra_apply]
  rw [toTensorMonoidAlgebra_smul, evalMonoidAlgebra_smul]
  simp [Algebra.smul_def]

/-- The restricted law of a determinant is multiplicative. -/
theorem isMultiplicative_restrictScalarsLaw (E : Determinant B (MonoidAlgebra B G) d) :
    (restrictScalarsLaw A E).IsMultiplicative where
  toFun'_one S _ _ := by simp only [restrictScalarsLaw_toFun', _root_.map_one]
  toFun'_mul x y := by simp only [restrictScalarsLaw_toFun', _root_.map_mul]

/-- Restricting a coefficient change along `ψ : B →ₐ[A] B'` postcomposes the law with `ψ`. -/
theorem restrictScalarsLaw_coefficientChange {B' : Type*} [CommSemiring B'] [Algebra A B']
    (ψ : B →ₐ[A] B') (E : Determinant B (MonoidAlgebra B G) d) :
    restrictScalarsLaw A (E.coefficientChange (ψ : B →+* B')) =
      ψ.toLinearMap.toPolynomialLaw.comp (restrictScalarsLaw A E) := by
  ext S _ _ y
  -- `B' ⊗[A] S` is a `B`-algebra through `ψ`, and `ψ ⊗ S` is a map of `B`-algebras.
  let : Algebra B (B' ⊗[A] S) := ((algebraMap B' (B' ⊗[A] S)).comp (ψ : B →+* B')).toAlgebra
  let ψS : B ⊗[A] S →ₐ[B] B' ⊗[A] S :=
    { (Algebra.TensorProduct.map ψ (AlgHom.id A S) : B ⊗[A] S →+* B' ⊗[A] S) with
      commutes' := fun b ↦ by simp [RingHom.algebraMap_toAlgebra] }
  have hψS_apply (z : B ⊗[A] S) : ψS z = Algebra.TensorProduct.map ψ (AlgHom.id A S) z := rfl
  have hψS : mapRingHom G (ψS : B ⊗[A] S →+* B' ⊗[A] S)
      (mapRingHom G ((Algebra.TensorProduct.includeRight : S →ₐ[A] B ⊗[A] S) : S →+* B ⊗[A] S)
        (tensorCommAlgEquivL A S G y)) =
      mapRingHom G ((Algebra.TensorProduct.includeRight : S →ₐ[A] B' ⊗[A] S) : S →+* B' ⊗[A] S)
        (tensorCommAlgEquivL A S G y) := by
    rw [← RingHom.comp_apply, ← mapRingHom_comp]
    congr 3
    ext s
    simp [hψS_apply]
  rw [PolynomialLaw.comp_toFun', Function.comp_apply, LinearMap.toPolynomialLaw_toFun',
    restrictScalarsLaw_toFun', restrictScalarsLaw_toFun', evalMonoidAlgebra_coefficientChange,
    ← hψS, ← map_evalMonoidAlgebra]
  induction E.evalMonoidAlgebra (of B G) (B ⊗[A] S) _ using TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.map_add, hx, hy]
  | tmul b s => simp [hψS_apply]

/-- For `B = A`, the restricted law of a determinant is its own law. -/
@[simp]
theorem restrictScalarsLaw_self (D : Determinant A (MonoidAlgebra A G) d) :
    restrictScalarsLaw A D = D.toLaw := by
  ext S _ _ y
  rw [restrictScalarsLaw_toFun', ← map_evalMonoidAlgebra, evalMonoidAlgebra_of_tensorCommAlgEquivL,
    PolynomialLaw.toFun'_eq_toFun]
  induction D.toLaw.toFun S y using TensorProduct.inductionOn with
  | add x y hx hy => simp only [_root_.map_add, hx, hy]
  | tmul s a => simp [TensorProduct.smul_tmul']

/-- A determinant on `B[G]` is determined by its restricted `A`-polynomial law. -/
theorem restrictScalarsLaw_injective :
    Function.Injective (restrictScalarsLaw A : Determinant B (MonoidAlgebra B G) d → _) := by
  intro E E' h
  refine ext_evalMonoidAlgebra fun T _ _ x ↦ ?_
  let : Algebra A T := ((algebraMap B T).comp (algebraMap A B)).toAlgebra
  have : IsScalarTower A B T := IsScalarTower.of_algebraMap_eq' rfl
  -- Multiplication `B ⊗[A] T → T` is a map of `B`-algebras, left inverse to `1 ⊗ ·`.
  let μ : B ⊗[A] T →ₐ[B] T :=
    Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId B T) (AlgHom.id A T)
  have hμ : mapRingHom G (μ : B ⊗[A] T →+* T)
      (mapRingHom G ((Algebra.TensorProduct.includeRight : T →ₐ[A] B ⊗[A] T) : T →+* B ⊗[A] T)
        x) = x := by
    rw [← RingHom.comp_apply, ← mapRingHom_comp]
    convert congrArg (· x) (mapRingHom_id (M := G) (R := T))
    ext t
    simp [μ]
  have h' := congrArg (fun f ↦ f.toFun T ((tensorCommAlgEquivL A T G).symm x)) h
  simp only [restrictScalarsLaw_toFun, AlgEquiv.apply_symm_apply,
    (Algebra.TensorProduct.comm A B T).injective.eq_iff] at h'
  rw [← hμ, ← map_evalMonoidAlgebra, ← map_evalMonoidAlgebra, h']

end Law

section Classifying

variable (A : Type u) [CommSemiring A] {B : Type*} [CommSemiring B] [Algebra A B]
  {G : Type*} [Monoid G] {d : ℕ}

/-- The `A`-algebra map `Z_A(A[G], d) → B` classifying a `B`-valued determinant `E` on `B[G]`,
through its restricted `A`-polynomial law `A[G] → B`. -/
def classifyingAlgHom (E : Determinant B (MonoidAlgebra B G) d) :
    CoordinateRing A (MonoidAlgebra A G) d →ₐ[A] B :=
  (CoordinateRing.algHomEquiv A (MonoidAlgebra A G) d B).symm
    ⟨restrictScalarsLaw A E, isHomogeneousOfDegree_restrictScalarsLaw E,
      isMultiplicative_restrictScalarsLaw E⟩

variable {A}

/-- The law classified by `classifyingAlgHom A E`, its composition with the universal law, is the
restricted law of `E`. -/
@[simp]
theorem classifyingAlgHom_comp_gamma (E : Determinant B (MonoidAlgebra B G) d) :
    (classifyingAlgHom A E).toLinearMap.toPolynomialLaw.comp
      (CoordinateRing.gamma A (MonoidAlgebra A G) d) = restrictScalarsLaw A E := by
  rw [classifyingAlgHom, CoordinateRing.algHomEquiv_symm_comp_gamma]

/-- The classifying map of `E` sends the class of `γ_d(x)` to the value at `x` of the restricted
law of `E`, which is the value of `E` at the image of `x` in `B[G]`
(`ground_restrictScalarsLaw`). -/
@[simp]
theorem classifyingAlgHom_apply_ground_gamma (E : Determinant B (MonoidAlgebra B G) d)
    (x : MonoidAlgebra A G) :
    classifyingAlgHom A E ((CoordinateRing.gamma A (MonoidAlgebra A G) d).ground x) =
      (restrictScalarsLaw A E).ground x :=
  CoordinateRing.algHomEquiv_symm_apply_ground_gamma _ x

/-- The classifying map is natural in the coefficients: postcomposing with `ψ : B →ₐ[A] B'`
classifies the coefficient change of `E` along `ψ`. -/
@[simp]
theorem comp_classifyingAlgHom {B' : Type*} [CommSemiring B'] [Algebra A B'] (ψ : B →ₐ[A] B')
    (E : Determinant B (MonoidAlgebra B G) d) :
    ψ.comp (classifyingAlgHom A E) = classifyingAlgHom A (E.coefficientChange (ψ : B →+* B')) := by
  refine (CoordinateRing.algHomEquiv A (MonoidAlgebra A G) d B').injective (Subtype.ext ?_)
  rw [CoordinateRing.algHomEquiv_comp, CoordinateRing.coe_algHomEquiv_apply,
    CoordinateRing.coe_algHomEquiv_apply, classifyingAlgHom_comp_gamma,
    classifyingAlgHom_comp_gamma, restrictScalarsLaw_coefficientChange]

/-- For `B = A`, the classifying map of a determinant is the one of
`CoordinateRing.algHomEquivDeterminant`. -/
theorem classifyingAlgHom_self (D : Determinant A (MonoidAlgebra A G) d) :
    classifyingAlgHom A D =
      (CoordinateRing.algHomEquivDeterminant A (MonoidAlgebra A G) d).symm D := by
  refine ((CoordinateRing.algHomEquivDeterminant A (MonoidAlgebra A G) d).eq_symm_apply).2 ?_
  refine Determinant.ext ?_
  rw [CoordinateRing.toLaw_algHomEquivDeterminant_apply, classifyingAlgHom_comp_gamma,
    restrictScalarsLaw_self]

/-- A determinant on `B[G]` is determined by its classifying map. -/
theorem classifyingAlgHom_injective :
    Function.Injective (classifyingAlgHom A : Determinant B (MonoidAlgebra B G) d → _) := by
  intro E E' h
  apply restrictScalarsLaw_injective (A := A)
  rw [← classifyingAlgHom_comp_gamma, h, classifyingAlgHom_comp_gamma]

end Classifying

end TauCeti.Determinant
