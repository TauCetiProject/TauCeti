/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.KLR.Presentation
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# Scalar extension of the quiver Hecke algebra

The quiver Hecke relations involve the coefficient ring only through the parameter polynomials
`Q i j` and their braid divided differences, and both commute with change of coefficients.
Hence a ring homomorphism `f : k →+* k'` induces `QuiverHeckeAlgebra.map f hP`, from the algebra
with parameters `P` to the algebra with parameters `P'`, whenever `hP : P.map f = P'`. It fixes
sequence idempotents, dots and crossings. For a commutative `k`-algebra `k'`,
`QuiverHeckeAlgebra.baseChangeAlgEquiv hP` identifies `k' ⊗[k] QuiverHeckeAlgebra P n` with
`QuiverHeckeAlgebra P' n`.

The equality `hP` is kept as a hypothesis rather than writing `P.map f` in the target, so that
the comparison applies directly to a given family of parameters. In particular, every quiver
Hecke algebra is the scalar extension of the one over the universal coefficient ring, using
`TauCeti.KLR.Parameters.map_universal_specialization`; this is how statements proved over that
integral domain reach arbitrary commutative rings. The comparison uses the presentation alone,
and requires neither flatness nor a faithful polynomial representation.

## References

* R. Rouquier, *Quiver Hecke algebras and 2-Lie algebras*, §3.2.2, for the relations and their
  coefficients.
* The construction follows `TauCeti.Algebra.NilHecke.BaseChange`, its nilHecke analogue.
-/

public section

noncomputable section

namespace TauCeti.KLR.QuiverHeckeAlgebra

open scoped TensorProduct

variable {I k k' k'' : Type*} [Fintype I] [DecidableEq I] [CommRing k] [CommRing k'] [CommRing k'']
  {A : SymmetrizableDatum I} {P : Parameters A k} {P' : Parameters A k'} {P'' : Parameters A k''}
  {n : ℕ}

section Relations

variable {B : Type*} [Ring B] [Algebra k B] [Algebra k k'] [Algebra k' B] [IsScalarTower k k' B]
  {E : (Fin n → I) → B} {Y : Fin n → B} {Ψ : Fin (n - 1) → B}

/-- Generators in a `k'`-algebra satisfy the relations for the coefficient change of `P` along
`k → k'` exactly when they satisfy the relations for `P`. -/
theorem relations_map_algebraMap_iff :
    Relations (P := P.map (algebraMap k k')) E Y Ψ ↔ Relations (P := P) E Y Ψ := by
  constructor
  · intro h
    exact { h with
      quadratic := fun r i => by simpa using h.quadratic r i
      braid := fun hrs i => by simpa using h.braid hrs i }
  · intro h
    exact { h with
      quadratic := fun r i => by simpa using h.quadratic r i
      braid := fun hrs i => by simpa using h.braid hrs i }

end Relations

/-- Change coefficients along `f : k →+* k'`, from parameters `P` to parameters `P' = P.map f`.
Sequence idempotents, dots and crossings are fixed. -/
def map (f : k →+* k') (hP : P.map f = P') :
    QuiverHeckeAlgebra P n →+* QuiverHeckeAlgebra P' n := by
  letI : Algebra k k' := f.toAlgebra
  letI : Algebra k (QuiverHeckeAlgebra P' n) := Algebra.compHom _ f
  haveI : IsScalarTower k k' (QuiverHeckeAlgebra P' n) := IsScalarTower.of_algebraMap_eq' rfl
  have h : Relations (P := P.map f) (e (P := P') (n := n)) y psi := hP ▸ relations
  exact (lift e y psi (relations_map_algebraMap_iff.mp h)).toRingHom

-- Unfold coefficient change once, with the same auxiliary scalar actions as in its definition.
private theorem map_apply (f : k →+* k') (hP : P.map f = P') (z : QuiverHeckeAlgebra P n) :
    map f hP z = (letI : Algebra k k' := f.toAlgebra
      letI : Algebra k (QuiverHeckeAlgebra P' n) := Algebra.compHom _ f
      haveI : IsScalarTower k k' (QuiverHeckeAlgebra P' n) := IsScalarTower.of_algebraMap_eq' rfl
      lift e y psi (relations_map_algebraMap_iff.mp
        (hP ▸ relations : Relations (P := P.map f) (e (P := P') (n := n)) y psi))) z := rfl

/-- Coefficient change fixes the sequence idempotents. -/
@[simp]
theorem map_e (f : k →+* k') (hP : P.map f = P') (i : Fin n → I) :
    map f hP (e i) = e i := by
  let : Algebra k (QuiverHeckeAlgebra P' n) := Algebra.compHom _ f
  rw [map_apply]
  exact lift_e _ i

/-- Coefficient change fixes the dots. -/
@[simp]
theorem map_y (f : k →+* k') (hP : P.map f = P') (r : Fin n) :
    map f hP (y r) = y r := by
  let : Algebra k (QuiverHeckeAlgebra P' n) := Algebra.compHom _ f
  rw [map_apply]
  exact lift_y _ r

/-- Coefficient change fixes the crossings. -/
@[simp]
theorem map_psi (f : k →+* k') (hP : P.map f = P') (r : Fin (n - 1)) :
    map f hP (psi r) = psi r := by
  let : Algebra k (QuiverHeckeAlgebra P' n) := Algebra.compHom _ f
  rw [map_apply]
  exact lift_psi _ r

/-- Coefficient change acts on scalars by the given ring homomorphism. -/
@[simp]
theorem map_algebraMap (f : k →+* k') (hP : P.map f = P') (a : k) :
    map f hP (algebraMap k (QuiverHeckeAlgebra P n) a) = algebraMap k' _ (f a) := by
  let : Algebra k (QuiverHeckeAlgebra P' n) := Algebra.compHom _ f
  rw [map_apply]
  exact AlgHom.commutes _ a

/-- Coefficient change is semilinear for the given ring homomorphism. -/
@[simp]
theorem map_smul (f : k →+* k') (hP : P.map f = P') (a : k) (z : QuiverHeckeAlgebra P n) :
    map f hP (a • z) = f a • map f hP z := by
  simp only [Algebra.smul_def, map_mul, map_algebraMap]

/-- Changing coefficients along the identity does nothing. -/
@[simp]
theorem map_id : map (n := n) (RingHom.id k) P.map_id = RingHom.id _ := by
  apply ringHom_ext <;> simp

/-- Successive changes of coefficients agree with their composite. -/
theorem map_comp (f : k →+* k') (g : k' →+* k'') (hf : P.map f = P') (hg : P'.map g = P'') :
    map (n := n) (g.comp f) (by rw [← Parameters.map_map, hf, hg]) =
      (map g hg).comp (map f hf) := by
  apply ringHom_ext <;> simp

/-- Successive coefficient changes on an element combine into a single change. -/
@[simp]
theorem map_map (f : k →+* k') (g : k' →+* k'') (hf : P.map f = P') (hg : P'.map g = P'')
    (z : QuiverHeckeAlgebra P n) :
    map g hg (map f hf z) = map (g.comp f) (by rw [← Parameters.map_map, hf, hg]) z := by
  rw [map_comp f g hf hg, RingHom.comp_apply]

section ScalarExtension

variable [Algebra k k'] (hP : P.map (algebraMap k k') = P')

-- Restrict scalars only inside the comparison construction. The low priority keeps the
-- canonical scalar action whenever both coefficient rings coincide.
private local instance (priority := low) coefficientAlgebra :
    Algebra k (QuiverHeckeAlgebra P' n) :=
  Algebra.compHom _ (algebraMap k k')

private local instance coefficientScalarTower : IsScalarTower k k' (QuiverHeckeAlgebra P' n) :=
  IsScalarTower.of_algebraMap_eq' rfl

private def coefficientAlgHom : QuiverHeckeAlgebra P n →ₐ[k] QuiverHeckeAlgebra P' n where
  __ := map (algebraMap k k') hP
  commutes' a := (map_algebraMap _ hP a).trans (IsScalarTower.algebraMap_apply k k' _ a).symm

/-- The scalar-extension comparison sends `a ⊗ z` to `a` times the coefficient image of `z`. -/
def baseChangeAlgHom : k' ⊗[k] QuiverHeckeAlgebra P n →ₐ[k'] QuiverHeckeAlgebra P' n :=
  AlgHom.liftEquiv k k' _ _ (coefficientAlgHom hP)

/-- The scalar-extension comparison on pure tensors. -/
@[simp]
theorem baseChangeAlgHom_tmul (a : k') (z : QuiverHeckeAlgebra P n) :
    baseChangeAlgHom hP (a ⊗ₜ[k] z) = a • map (algebraMap k k') hP z :=
  AlgHom.liftEquiv_tmul (coefficientAlgHom hP) a z

include hP in
private theorem relations_includeRight :
    Relations (P := P')
      (Algebra.TensorProduct.includeRight (R := k) (A := k') ∘ e (P := P) (n := n))
      (Algebra.TensorProduct.includeRight ∘ y) (Algebra.TensorProduct.includeRight ∘ psi) :=
  hP ▸ relations_map_algebraMap_iff.mpr
    (relations.map (Algebra.TensorProduct.includeRight (R := k) (A := k')))

private def baseChangeInverse : QuiverHeckeAlgebra P' n →ₐ[k'] k' ⊗[k] QuiverHeckeAlgebra P n :=
  lift _ _ _ (relations_includeRight hP)

private theorem baseChangeInverse_e (i : Fin n → I) :
    baseChangeInverse hP (e i) = (1 : k') ⊗ₜ[k] e i := lift_e _ i

private theorem baseChangeInverse_y (r : Fin n) :
    baseChangeInverse hP (y r) = (1 : k') ⊗ₜ[k] y r := lift_y _ r

private theorem baseChangeInverse_psi (r : Fin (n - 1)) :
    baseChangeInverse hP (psi r) = (1 : k') ⊗ₜ[k] psi r := lift_psi _ r

/-- Scalar extension commutes with the presented quiver Hecke algebra over arbitrary commutative
rings: `k' ⊗[k] R(P) ≃ R(P')` when `P'` is the coefficient change of `P`. No flatness or
nontriviality hypothesis is needed. -/
def baseChangeAlgEquiv : k' ⊗[k] QuiverHeckeAlgebra P n ≃ₐ[k'] QuiverHeckeAlgebra P' n :=
  AlgEquiv.ofAlgHom (baseChangeAlgHom hP) (baseChangeInverse hP)
    (by
      apply hom_ext <;> intros <;>
        simp [baseChangeInverse_e, baseChangeInverse_y, baseChangeInverse_psi])
    (by
      apply Algebra.TensorProduct.ext_ring
      apply hom_ext <;> intros <;>
        simp [baseChangeInverse_e, baseChangeInverse_y, baseChangeInverse_psi])

/-- The scalar-extension equivalence is the canonical comparison map. -/
@[simp]
theorem baseChangeAlgEquiv_toAlgHom :
    (baseChangeAlgEquiv (n := n) hP).toAlgHom = baseChangeAlgHom hP :=
  AlgEquiv.toAlgHom_ofAlgHom _ _ _ _

/-- On pure tensors, the equivalence multiplies the coefficient image by the left factor. -/
@[simp]
theorem baseChangeAlgEquiv_tmul (a : k') (z : QuiverHeckeAlgebra P n) :
    baseChangeAlgEquiv hP (a ⊗ₜ[k] z) = a • map (algebraMap k k') hP z := by
  rw [← AlgEquiv.toAlgHom_apply, baseChangeAlgEquiv_toAlgHom, baseChangeAlgHom_tmul]

/-- The inverse equivalence sends a sequence idempotent to its tensor with one. -/
@[simp]
theorem baseChangeAlgEquiv_symm_e (i : Fin n → I) :
    (baseChangeAlgEquiv hP).symm (e i) = 1 ⊗ₜ[k] e i := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, baseChangeInverse_e]

/-- The inverse equivalence sends a dot to its tensor with one. -/
@[simp]
theorem baseChangeAlgEquiv_symm_y (r : Fin n) :
    (baseChangeAlgEquiv hP).symm (y r) = 1 ⊗ₜ[k] y r := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, baseChangeInverse_y]

/-- The inverse equivalence sends a crossing to its tensor with one. -/
@[simp]
theorem baseChangeAlgEquiv_symm_psi (r : Fin (n - 1)) :
    (baseChangeAlgEquiv hP).symm (psi r) = 1 ⊗ₜ[k] psi r := by
  rw [baseChangeAlgEquiv, AlgEquiv.ofAlgHom_symm_apply, baseChangeInverse_psi]

/-- The inverse equivalence recovers the tensor with one of any coefficient image. -/
@[simp]
theorem baseChangeAlgEquiv_symm_map (z : QuiverHeckeAlgebra P n) :
    (baseChangeAlgEquiv hP).symm (map (algebraMap k k') hP z) = 1 ⊗ₜ[k] z := by
  apply (baseChangeAlgEquiv hP).injective
  simp

end ScalarExtension

/-- Extending scalars along the identity gives the tensor product's left unit equivalence. -/
@[simp]
theorem baseChangeAlgEquiv_self_eq_lid (hP : P.map (algebraMap k k) = P) :
    baseChangeAlgEquiv (n := n) hP = Algebra.TensorProduct.lid k (QuiverHeckeAlgebra P n) := by
  apply AlgEquiv.coe_toAlgHom_injective
  apply Algebra.TensorProduct.ext_ring
  apply hom_ext <;> intros <;> simp

end TauCeti.KLR.QuiverHeckeAlgebra
