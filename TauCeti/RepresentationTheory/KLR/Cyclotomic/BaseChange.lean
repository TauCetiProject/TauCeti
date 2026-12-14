/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.BaseChange
public import TauCeti.RepresentationTheory.KLR.Cyclotomic.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Projective
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.TensorProduct.Finite
public import Mathlib.RingTheory.TensorProduct.Free

/-!
# Scalar extension of cyclotomic quiver Hecke algebras

The cyclotomic relation `y₁ ^ Λ(i₁) * e(i) = 0` involves no coefficients, so the coefficient
change `QuiverHeckeAlgebra.map f hP` of quiver Hecke algebras, along `f : k →+* k'` with
`hP : P.map f = P'`, descends to the cyclotomic quotients of a fixed weight `Λ`. This gives
`CyclotomicQuiverHeckeAlgebra.map f hP : R^Λₙ(P) →+* R^Λₙ(P')`. For a commutative `k`-algebra `k'`,
`CyclotomicQuiverHeckeAlgebra.baseChangeAlgEquiv hP` identifies `k' ⊗[k] R^Λₙ(P)` with
`R^Λₙ(P')`, over arbitrary commutative rings and with no flatness hypothesis: tensoring is
right exact, so it commutes with the quotient by the cyclotomic ideal.

Hence finite generation, projectivity and freeness of `R^Λₙ(P)` as a `k`-module pass to
`R^Λₙ(P')` as a `k'`-module (`CyclotomicQuiverHeckeAlgebra.finite_of_map`,
`CyclotomicQuiverHeckeAlgebra.projective_of_map` and `CyclotomicQuiverHeckeAlgebra.free_of_map`).
Combined with `TauCeti.KLR.Parameters.map_universal_specialization`, this is how such
statements, proved over a universal parameter ring, reach every commutative ring and every
specialization of the parameters.

## References

* S.-J. Kang and M. Kashiwara, *Categorification of highest weight modules via
  Khovanov–Lauda–Rouquier algebras*, §4, for the cyclotomic quotient over a graded base ring.
* The construction follows `TauCeti.RepresentationTheory.KLR.BaseChange`, its analogue for
  the quiver Hecke algebra.
-/

public section

noncomputable section

namespace TauCeti.KLR.CyclotomicQuiverHeckeAlgebra

open QuiverHeckeAlgebra
open scoped TensorProduct

variable {I k k' k'' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k'] [CommRing k'']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'} {P'' : Parameters A k''}
  {n : ℕ} {Λ : I → ℕ}

section Map

-- The composite of coefficient change with the cyclotomic quotient map, as a `k`-algebra
-- homomorphism; it satisfies the cyclotomic relation of the source.
private def coefficientMkAlgHom (f : k →+* k') (hP : P.map f = P') :
    letI : Algebra k (CyclotomicQuiverHeckeAlgebra P' n Λ) := Algebra.compHom _ f
    QuiverHeckeAlgebra P n →ₐ[k] CyclotomicQuiverHeckeAlgebra P' n Λ :=
  letI : Algebra k (CyclotomicQuiverHeckeAlgebra P' n Λ) := Algebra.compHom _ f
  { (mkAlgHom (Λ := Λ)).toRingHom.comp (QuiverHeckeAlgebra.map f hP) with
    commutes' := fun a => by
      simp [Algebra.compHom_algebraMap_apply] }

private theorem coefficientMkAlgHom_apply (f : k →+* k') (hP : P.map f = P')
    (z : QuiverHeckeAlgebra P n) :
    coefficientMkAlgHom (Λ := Λ) f hP z = mkAlgHom (QuiverHeckeAlgebra.map f hP z) := (rfl)

private theorem coefficientMkAlgHom_cyclotomic (f : k →+* k') (hP : P.map f = P')
    (r : Fin n) (hr : (r : ℕ) = 0) (i : Fin n → I) :
    coefficientMkAlgHom (Λ := Λ) f hP (y r) ^ Λ (i r) * coefficientMkAlgHom f hP (e i) = 0 := by
  simp only [coefficientMkAlgHom_apply, QuiverHeckeAlgebra.map_y, QuiverHeckeAlgebra.map_e]
  exact mkAlgHom_y_pow_mul_mkAlgHom_e r hr i

/-- Change coefficients along `f : k →+* k'` in the cyclotomic quotient of weight `Λ`, from
parameters `P` to parameters `P' = P.map f`. It is induced by `QuiverHeckeAlgebra.map f hP`. -/
def map (f : k →+* k') (hP : P.map f = P') :
    CyclotomicQuiverHeckeAlgebra P n Λ →+* CyclotomicQuiverHeckeAlgebra P' n Λ :=
  letI : Algebra k (CyclotomicQuiverHeckeAlgebra P' n Λ) := Algebra.compHom _ f
  (lift (coefficientMkAlgHom f hP) (coefficientMkAlgHom_cyclotomic f hP)).toRingHom

/-- Coefficient change commutes with the cyclotomic quotient maps. -/
@[simp]
theorem map_mkAlgHom (f : k →+* k') (hP : P.map f = P') (z : QuiverHeckeAlgebra P n) :
    map (Λ := Λ) f hP (mkAlgHom z) = mkAlgHom (QuiverHeckeAlgebra.map f hP z) := by
  let : Algebra k (CyclotomicQuiverHeckeAlgebra P' n Λ) := Algebra.compHom _ f
  exact lift_mkAlgHom (coefficientMkAlgHom f hP) (coefficientMkAlgHom_cyclotomic f hP) z

/-- Coefficient change acts on scalars by the given ring homomorphism. -/
@[simp]
theorem map_algebraMap (f : k →+* k') (hP : P.map f = P') (a : k) :
    map (Λ := Λ) f hP (algebraMap k (CyclotomicQuiverHeckeAlgebra P n Λ) a) =
      algebraMap k' _ (f a) := by
  rw [← (mkAlgHom (P := P) (n := n) (Λ := Λ)).commutes, map_mkAlgHom,
    QuiverHeckeAlgebra.map_algebraMap, AlgHom.commutes]

/-- Coefficient change is semilinear for the given ring homomorphism. -/
@[simp]
theorem map_smul (f : k →+* k') (hP : P.map f = P') (a : k)
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    map f hP (a • z) = f a • map f hP z := by
  simp only [Algebra.smul_def, map_mul, map_algebraMap]

/-- Changing coefficients along the identity does nothing. -/
@[simp]
theorem map_id : map (n := n) (Λ := Λ) (RingHom.id k) P.map_id = RingHom.id _ := by
  apply ringHom_ext <;> simp

/-- Successive changes of coefficients agree with their composite. -/
theorem map_comp (f : k →+* k') (g : k' →+* k'') (hf : P.map f = P') (hg : P'.map g = P'') :
    map (n := n) (Λ := Λ) (g.comp f) (by rw [← Parameters.map_map, hf, hg]) =
      (map g hg).comp (map f hf) := by
  apply ringHom_ext <;> simp

/-- Successive coefficient changes on an element combine into a single change. -/
@[simp]
theorem map_map (f : k →+* k') (g : k' →+* k'') (hf : P.map f = P') (hg : P'.map g = P'')
    (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    map g hg (map f hf z) = map (g.comp f) (by rw [← Parameters.map_map, hf, hg]) z := by
  rw [map_comp f g hf hg, RingHom.comp_apply]

end Map

section ScalarExtension

variable [Algebra k k'] (hP : P.map (algebraMap k k') = P')

-- Restrict scalars only inside the comparison construction. The low priority keeps the
-- canonical scalar action whenever both coefficient rings coincide.
private local instance (priority := low) coefficientAlgebra :
    Algebra k (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  Algebra.compHom _ (algebraMap k k')

private local instance coefficientScalarTower :
    IsScalarTower k k' (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  IsScalarTower.of_algebraMap_eq' rfl

private def coefficientCyclotomicAlgHom :
    CyclotomicQuiverHeckeAlgebra P n Λ →ₐ[k] CyclotomicQuiverHeckeAlgebra P' n Λ where
  __ := map (algebraMap k k') hP
  commutes' a := (map_algebraMap _ hP a).trans (IsScalarTower.algebraMap_apply k k' _ a).symm

/-- The scalar-extension comparison sends `a ⊗ z` to `a` times the coefficient image of `z`. -/
def baseChangeAlgHom :
    k' ⊗[k] CyclotomicQuiverHeckeAlgebra P n Λ →ₐ[k'] CyclotomicQuiverHeckeAlgebra P' n Λ :=
  AlgHom.liftEquiv k k' _ _ (coefficientCyclotomicAlgHom hP)

/-- The scalar-extension comparison on pure tensors. -/
@[simp]
theorem baseChangeAlgHom_tmul (a : k') (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    baseChangeAlgHom hP (a ⊗ₜ[k] z) = a • map (algebraMap k k') hP z :=
  AlgHom.liftEquiv_tmul (coefficientCyclotomicAlgHom hP) a z

-- The quiver Hecke algebra for `P'` maps to `k' ⊗[k] R^Λₙ(P)` through the scalar-extension
-- equivalence of quiver Hecke algebras followed by the quotient map on the right factor.
private def baseChangeInverseAux :
    QuiverHeckeAlgebra P' n →ₐ[k'] k' ⊗[k] CyclotomicQuiverHeckeAlgebra P n Λ :=
  (Algebra.TensorProduct.map (AlgHom.id k' k') mkAlgHom).comp
    (QuiverHeckeAlgebra.baseChangeAlgEquiv hP).symm.toAlgHom

private theorem baseChangeInverseAux_e (i : Fin n → I) :
    baseChangeInverseAux (Λ := Λ) hP (e i) = 1 ⊗ₜ[k] mkAlgHom (e i) := by
  simp [baseChangeInverseAux]

private theorem baseChangeInverseAux_y (r : Fin n) :
    baseChangeInverseAux (Λ := Λ) hP (y r) = 1 ⊗ₜ[k] mkAlgHom (y r) := by
  simp [baseChangeInverseAux]

private theorem baseChangeInverseAux_psi (r : Fin (n - 1)) :
    baseChangeInverseAux (Λ := Λ) hP (psi r) = 1 ⊗ₜ[k] mkAlgHom (psi r) := by
  simp [baseChangeInverseAux]

private theorem baseChangeInverseAux_cyclotomic (r : Fin n) (hr : (r : ℕ) = 0)
    (i : Fin n → I) :
    baseChangeInverseAux (Λ := Λ) hP (y r) ^ Λ (i r) * baseChangeInverseAux hP (e i) = 0 := by
  rw [baseChangeInverseAux_y, baseChangeInverseAux_e, Algebra.TensorProduct.tmul_pow,
    Algebra.TensorProduct.tmul_mul_tmul, one_pow, one_mul, mkAlgHom_y_pow_mul_mkAlgHom_e r hr i,
    TensorProduct.tmul_zero]

private def baseChangeInverse :
    CyclotomicQuiverHeckeAlgebra P' n Λ →ₐ[k'] k' ⊗[k] CyclotomicQuiverHeckeAlgebra P n Λ :=
  lift (baseChangeInverseAux hP) (baseChangeInverseAux_cyclotomic hP)

private theorem baseChangeInverse_mkAlgHom (z : QuiverHeckeAlgebra P' n) :
    baseChangeInverse (Λ := Λ) hP (mkAlgHom z) = baseChangeInverseAux hP z :=
  lift_mkAlgHom _ _ z

/-- Scalar extension commutes with the cyclotomic quotient over arbitrary commutative rings:
`k' ⊗[k] R^Λₙ(P) ≃ R^Λₙ(P')` when `P'` is the coefficient change of `P`. No flatness or
nontriviality hypothesis is needed. -/
def baseChangeAlgEquiv :
    k' ⊗[k] CyclotomicQuiverHeckeAlgebra P n Λ ≃ₐ[k'] CyclotomicQuiverHeckeAlgebra P' n Λ :=
  AlgEquiv.ofAlgHom (baseChangeAlgHom hP) (baseChangeInverse hP)
    (by
      apply hom_ext
      apply QuiverHeckeAlgebra.hom_ext <;> intros <;>
        simp [baseChangeInverse_mkAlgHom, baseChangeInverseAux_e, baseChangeInverseAux_y,
          baseChangeInverseAux_psi])
    (by
      apply Algebra.TensorProduct.ext_ring
      apply hom_ext
      apply QuiverHeckeAlgebra.hom_ext <;> intros <;>
        simp [baseChangeInverse_mkAlgHom, baseChangeInverseAux_e, baseChangeInverseAux_y,
          baseChangeInverseAux_psi])

/-- The scalar-extension equivalence is the canonical comparison map. -/
@[simp]
theorem baseChangeAlgEquiv_toAlgHom :
    (baseChangeAlgEquiv (n := n) (Λ := Λ) hP).toAlgHom = baseChangeAlgHom hP :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- On pure tensors, the equivalence multiplies the coefficient image by the left factor. -/
@[simp]
theorem baseChangeAlgEquiv_tmul (a : k') (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    baseChangeAlgEquiv hP (a ⊗ₜ[k] z) = a • map (algebraMap k k') hP z := by
  rw [← AlgEquiv.toAlgHom_apply, baseChangeAlgEquiv_toAlgHom, baseChangeAlgHom_tmul]

/-- The inverse equivalence sends the class of a quiver Hecke element for `P'` to the class of
its preimage under the scalar-extension equivalence of quiver Hecke algebras. -/
@[simp]
theorem baseChangeAlgEquiv_symm_mkAlgHom (z : QuiverHeckeAlgebra P' n) :
    (baseChangeAlgEquiv (Λ := Λ) hP).symm (mkAlgHom z) =
      Algebra.TensorProduct.map (AlgHom.id k' k') mkAlgHom
        ((QuiverHeckeAlgebra.baseChangeAlgEquiv hP).symm z) := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, baseChangeInverse_mkAlgHom,
    baseChangeInverseAux, AlgHom.comp_apply, AlgEquiv.toAlgHom_apply]

/-- The inverse equivalence recovers the tensor with one of any coefficient image. -/
@[simp]
theorem baseChangeAlgEquiv_symm_map (z : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (baseChangeAlgEquiv hP).symm (map (algebraMap k k') hP z) = 1 ⊗ₜ[k] z := by
  apply (baseChangeAlgEquiv hP).injective
  simp

include hP in
/-- Finite generation of a cyclotomic quotient as a module over its coefficient ring passes to
every scalar extension. -/
theorem finite_of_map [Module.Finite k (CyclotomicQuiverHeckeAlgebra P n Λ)] :
    Module.Finite k' (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  .equiv (baseChangeAlgEquiv hP).toLinearEquiv

include hP in
/-- Projectivity of a cyclotomic quotient as a module over its coefficient ring passes to
every scalar extension. -/
theorem projective_of_map [Module.Projective k (CyclotomicQuiverHeckeAlgebra P n Λ)] :
    Module.Projective k' (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  .of_equiv (baseChangeAlgEquiv hP).toLinearEquiv

include hP in
/-- Freeness of a cyclotomic quotient as a module over its coefficient ring passes to every
scalar extension. -/
theorem free_of_map [Module.Free k (CyclotomicQuiverHeckeAlgebra P n Λ)] :
    Module.Free k' (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
  .of_equiv (baseChangeAlgEquiv hP).toLinearEquiv

end ScalarExtension

section SurjectiveScalarExtension

variable [Algebra k k'] (hP : P.map (algebraMap k k') = P')
  (hf : Function.Surjective (algebraMap k k'))
  [Module k (CyclotomicQuiverHeckeAlgebra P' n Λ)]
  [IsScalarTower k k' (CyclotomicQuiverHeckeAlgebra P' n Λ)]

/-- Along a surjective coefficient map `k → k'`, the cyclotomic quotient for `P'` is the
cyclotomic quotient for `P` modulo the kernel of the coefficient map times the algebra. No
flatness or nontriviality hypothesis is needed. -/
def quotientKerEquiv :
    (CyclotomicQuiverHeckeAlgebra P n Λ ⧸
      (RingHom.ker (algebraMap k k') • ⊤ : Submodule k (CyclotomicQuiverHeckeAlgebra P n Λ)))
      ≃ₗ[k] CyclotomicQuiverHeckeAlgebra P' n Λ :=
  (TensorProduct.quotTensorEquivQuotSMul _ _).symm ≪≫ₗ
    TensorProduct.congr
      (AlgEquiv.ofCommutes (RingHom.quotientKerEquivOfSurjective hf)
        (RingHom.quotientKerEquivOfSurjective_apply_mk hf)).toLinearEquiv
      (LinearEquiv.refl k _) ≪≫ₗ
    (baseChangeAlgEquiv (Λ := Λ) hP).toLinearEquiv.restrictScalars k

/-- On a quotient representative, the comparison changes coefficients. -/
@[simp]
theorem quotientKerEquiv_mk (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    quotientKerEquiv hP hf (Submodule.Quotient.mk x) = map (algebraMap k k') hP x := by
  simp only [quotientKerEquiv, LinearEquiv.trans_apply,
    TensorProduct.quotTensorEquivQuotSMul_symm_mk, LinearEquiv.restrictScalars_apply]
  simp

/-- The inverse comparison sends a coefficient image back to its quotient class. -/
@[simp]
theorem quotientKerEquiv_symm_map (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    (quotientKerEquiv hP hf).symm (map (algebraMap k k') hP x) = Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, quotientKerEquiv_mk]

end SurjectiveScalarExtension

section SurjectiveMap

variable (f : k →+* k') (hP : P.map f = P') (hf : Function.Surjective f)

include hf in
/-- Coefficient change along a surjective ring homomorphism is surjective. -/
theorem map_surjective : Function.Surjective (map (n := n) (Λ := Λ) f hP) := by
  let : Algebra k k' := f.toAlgebra
  let : Module k (CyclotomicQuiverHeckeAlgebra P' n Λ) := Module.compHom _ f
  have : IsScalarTower k k' (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
    ⟨fun a b z => mul_smul (f a) b z⟩
  intro y
  obtain ⟨z, rfl⟩ := (quotientKerEquiv (n := n) (Λ := Λ) hP hf).surjective y
  obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ z
  exact ⟨x, (quotientKerEquiv_mk hP hf x).symm⟩

include hf in
/-- Coefficient change along a surjective ring homomorphism kills exactly the submodule
generated by the kernel of that homomorphism. -/
theorem map_eq_zero_iff (x : CyclotomicQuiverHeckeAlgebra P n Λ) :
    map f hP x = 0 ↔
      x ∈ (RingHom.ker f • ⊤ : Submodule k (CyclotomicQuiverHeckeAlgebra P n Λ)) := by
  let : Algebra k k' := f.toAlgebra
  let : Module k (CyclotomicQuiverHeckeAlgebra P' n Λ) := Module.compHom _ f
  have : IsScalarTower k k' (CyclotomicQuiverHeckeAlgebra P' n Λ) :=
    ⟨fun a b z => mul_smul (f a) b z⟩
  have h : map f hP x = quotientKerEquiv hP hf (Submodule.Quotient.mk x) :=
    (quotientKerEquiv_mk hP hf x).symm
  rw [h, _root_.map_eq_zero_iff _ (quotientKerEquiv hP hf).injective]
  exact Submodule.Quotient.mk_eq_zero _

end SurjectiveMap

/-- Extending scalars along the identity gives the tensor product's left unit equivalence. -/
@[simp]
theorem baseChangeAlgEquiv_self_eq_lid (hP : P.map (algebraMap k k) = P) :
    baseChangeAlgEquiv (n := n) (Λ := Λ) hP =
      Algebra.TensorProduct.lid k (CyclotomicQuiverHeckeAlgebra P n Λ) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext_ring
  apply hom_ext
  apply QuiverHeckeAlgebra.hom_ext <;> intros <;> simp

end TauCeti.KLR.CyclotomicQuiverHeckeAlgebra
