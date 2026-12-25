/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Adjoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.CounitPoints
public import TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.Algebra.AlgebraicGroup.Representation.Comodule.Dual
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.Hom
import TauCeti.Algebra.AlgebraicGroup.Representation.TensorProduct
import TauCeti.Algebra.AlgebraicGroup.Tangent.Conjugation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Equivariance
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Comodule
import TauCeti.Algebra.AlgebraicGroup.Tangent.Exponential.Naturality
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.Equivariance

/-!
# Weil–Deligne parameters with values in an affine group

Let `G` be an affine group over a field `E`, given by its coordinate Hopf algebra `H`, and let `W`
be a group with a topology and a degree homomorphism `deg`, such as the Weil group of a local field
with residue field of cardinality `q`. A **Weil–Deligne parameter with values in `G`** is a pair
`(φ, N)` of a homomorphism `φ : W → G(E)` with open kernel and a nilpotent tangent vector
`N ∈ Lie G` at the identity such that

`Ad(φ(w)) N = q ^ deg w • N`.

Nilpotent means that the invariant derivation of `H` attached to `N` is locally nilpotent, that is
that `N` acts nilpotently on every finite-dimensional representation of `G`. No semisimplicity
of `φ` is assumed.

The group `G` need not be connected. For a local Langlands parameter it is the L-group, the
semidirect product of the dual group by a finite Galois group `Γ`, and `φ` includes the projection
to `Γ`. That the projection is the given one is a condition on `φ` which is not part of the data
here. The structure `TauCeti.CrossedWeilDeligneParameter` keeps `Γ` separate and records a crossed
cocycle instead of `φ`. Its group, module and cone are arbitrary, whereas here they come from an
affine group, so that a parameter can be composed with the algebraic representations of `G`.

The **composite** with a finite-dimensional algebraic representation `ρ : G → GL(M)`, a comodule `M`
over `H`, is the linear parameter `ρ ∘ (φ, N) = (M, ρ ∘ φ, dρ(N))`. It is functorial in `ρ` and
compatible with direct sums, tensor products and duals. For `G = GLₙ` this is the composition of
`TauCeti.RepresentationTheory.WeilDeligne.AlgebraicComposition`.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter`: Weil–Deligne parameters with values in an affine group.
* `TauCeti.GroupWeilDeligneParameter.comp`: the composite with an algebraic representation.
* `TauCeti.GroupWeilDeligneParameter.compMap`: the morphism of composites given by a morphism of
  representations.
* `TauCeti.GroupWeilDeligneParameter.conj`: the conjugate of a parameter by a point of the group.
* `TauCeti.GroupWeilDeligneParameter.map`: the image of a parameter under a morphism of groups.
* `TauCeti.GroupWeilDeligneParameter.ofLinear`: the parameter with values in `GLₙ` of a linear
  parameter with a basis.

## Main results

* `TauCeti.GroupWeilDeligneParameter.comp_prod`, `.comp_tensor`, `.comp_dual`: composites with
  direct sums, tensor products and duals of representations.
* `TauCeti.GroupWeilDeligneParameter.compConjIso`: conjugate parameters have isomorphic composites.
* `TauCeti.GroupWeilDeligneParameter.map_comp`: the composite of an image is the composite with the
  restricted representation.
* `TauCeti.GroupWeilDeligneParameter.ofLinear_comp`: the comparison for `GLₙ`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1.
* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
-/

public section

noncomputable section

namespace TauCeti

open Comodule WithConv
open scoped TensorProduct

variable {E W H : Type*} [Field E] [Group W] [TopologicalSpace W] [CommRing H] [HopfAlgebra E H]

variable (E W H) in
/-- A **Weil–Deligne parameter with values in the affine group `G`** with coordinate Hopf algebra
`H` over `E`: a homomorphism `φ : W → G(E)` with open kernel and a tangent vector `N` at the
identity, whose invariant derivation is locally nilpotent, with `Ad(φ(w)) N = q ^ deg w • N`. -/
@[ext]
structure GroupWeilDeligneParameter (deg : W →* Multiplicative ℤ) (q : ℕ) where
  /-- The homomorphism to the points of the group. -/
  φ : W →* WithConv (H →ₐ[E] E)
  /-- The homomorphism has open kernel. -/
  isOpen_ker : IsOpen (φ.ker : Set W)
  /-- The monodromy, a tangent vector at the identity. -/
  N : Derivation E H (Bialgebra.CounitAlgebra E H E)
  /-- The monodromy is nilpotent. -/
  exists_iterate_N (h : H) : ∃ n, (Bialgebra.leftInvariantDerivation N)^[n] h = 0
  /-- An element `w` scales the monodromy by `q ^ deg w`. -/
  adDerivation_N (w : W) :
    Derivation.adDerivation E ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (φ w)) N =
      (q : E) ^ (deg w).toAdd • N

namespace GroupWeilDeligneParameter

variable [SeparatelyContinuousMul W] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### Composition with an algebraic representation -/

section Comp

variable (D : GroupWeilDeligneParameter E W H deg q) (M : Type*) [AddCommGroup M] [Module E M]
  [Comodule E H M] [FiniteDimensional E M]

/-- **The composite `ρ ∘ (φ, N) = (M, ρ ∘ φ, dρ(N))`** of a parameter with values in an affine group
with an algebraic representation `ρ` on `M`. -/
def comp : WeilDeligneParameter E W M deg q where
  r := (basePointsRepresentation M).comp D.φ
  isOpen_ker := Subgroup.isOpen_mono
    ((D.φ.ker_le_comap _).trans (MonoidHom.comap_ker _ _).le) D.isOpen_ker
  N := differential (R := E) (H := H) (M := M) D.N
  isNilpotent_N :=
    isNilpotent_differential_of_finite_of_forall_exists_iterate_leftInvariantDerivation_eq_zero
      D.exists_iterate_N
  conj_N w := by
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, map_inv,
      basePointsRepresentation_mul_differential_mul, D.adDerivation_N, map_smul]

/-- An element `w` acts on the composite by `ρ(φ(w))`. -/
@[simp]
theorem comp_r (w : W) : (D.comp M).r w = basePointsRepresentation M (D.φ w) :=
  (rfl)

/-- The monodromy of the composite is `dρ(N)`. -/
@[simp]
theorem comp_N : (D.comp M).N = differential (R := E) (H := H) (M := M) D.N :=
  (rfl)

variable {M} {M' M'' : Type*} [AddCommGroup M'] [Module E M'] [Comodule E H M']
  [FiniteDimensional E M'] [AddCommGroup M''] [Module E M''] [Comodule E H M'']
  [FiniteDimensional E M'']

/-- **Composition is functorial in the representation**: a morphism of algebraic representations is
a morphism between the composites. -/
def compMap (f : Comodule.Hom E H M M') : WeilDeligneParameter.Hom (D.comp M) (D.comp M') where
  toLinearMap := f.toLinearMap
  isIntertwining' w := LinearMap.ext fun m ↦ f.map_basePointsRepresentation (D.φ w) m
  comp_N := LinearMap.ext fun m ↦ f.map_differential D.N m

@[simp]
theorem compMap_apply (f : Comodule.Hom E H M M') (m : M) : D.compMap f m = f m :=
  (rfl)

/-- The identity of a representation gives the identity of the composite. -/
-- Simplify before `ComoduleCat.ofHom_id` rewrites the identity in categorical form.
@[simp↓]
theorem compMap_id :
    D.compMap (Comodule.Hom.id (R := E) (C := H) (M := M)) = WeilDeligneParameter.Hom.id _ :=
  WeilDeligneParameter.Hom.ext (LinearMap.ext fun m ↦
    (Comodule.Hom.id_apply E H M m).trans (WeilDeligneParameter.Hom.id_apply m).symm)

/-- A composite of morphisms of representations gives the composite of the morphisms. -/
@[simp]
theorem compMap_comp (g : Comodule.Hom E H M' M'') (f : Comodule.Hom E H M M') :
    D.compMap (g.comp f) = (D.compMap g).comp (D.compMap f) :=
  WeilDeligneParameter.Hom.ext (LinearMap.ext fun m ↦ by simp)

variable (M M')

/-- The composite with a direct sum of representations is the direct sum of the composites. -/
theorem comp_prod :
    letI : Comodule E H (M × M') := Comodule.Prod
    D.comp (M × M') = (D.comp M).prod (D.comp M') := by
  let _ : Comodule E H (M × M') := Comodule.Prod
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (LinearMap.ext fun x ↦ ?_)
  · rw [WeilDeligneParameter.prod_r, Representation.prod_apply, comp_r, comp_r, comp_r,
      basePointsRepresentation_prod]
  · rw [WeilDeligneParameter.prod_N, comp_N, comp_N, comp_N, differential_prod,
      LinearMap.prodMap_apply]

/-- The composite with a tensor product of representations is the tensor product of the
composites. -/
theorem comp_tensor :
    letI : Comodule E H (M ⊗[E] M') := Comodule.tensor _ _ _ _
    D.comp (M ⊗[E] M') = (D.comp M).tensor (D.comp M') := by
  let _ : Comodule E H (M ⊗[E] M') := Comodule.tensor _ _ _ _
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ TensorProduct.ext' fun x y ↦ ?_) ?_
  · rw [WeilDeligneParameter.tensor_r, Representation.tprod_apply, TensorProduct.map_tmul, comp_r,
      comp_r, comp_r, basePointsRepresentation_tensor_tmul]
  · rw [WeilDeligneParameter.tensor_N, comp_N, comp_N, comp_N, differential_tensor]

/-- The composite with the dual of a representation is the dual of the composite. -/
theorem comp_dual :
    letI : Comodule E H (Module.Dual E M) := Comodule.dual _ _ _
    D.comp (Module.Dual E M) = (D.comp M).dual := by
  let _ : Comodule E H (Module.Dual E M) := Comodule.dual _ _ _
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ LinearMap.ext fun l ↦
    LinearMap.ext fun x ↦ ?_) (LinearMap.ext fun l ↦ LinearMap.ext fun x ↦ ?_)
  · rw [WeilDeligneParameter.dual_r, Representation.dual_apply, comp_r, comp_r, map_inv,
      basePointsRepresentation_dual_apply, Module.Dual.transpose_apply, LinearMap.comp_apply]
  · rw [WeilDeligneParameter.dual_N, comp_N, comp_N, differential_dual_apply, LinearMap.neg_apply,
      LinearMap.neg_apply, LinearMap.dualMap_apply]

end Comp

/-! ### Conjugation -/

section Conj

variable (D : GroupWeilDeligneParameter E W H deg q)

/-- The **conjugate** `(g φ g⁻¹, Ad(g) N)` of a parameter by a point `g` of the group. -/
def conj (g : WithConv (H →ₐ[E] E)) : GroupWeilDeligneParameter E W H deg q where
  φ := (MulAut.conj g : WithConv (H →ₐ[E] E) →* WithConv (H →ₐ[E] E)).comp D.φ
  isOpen_ker := Subgroup.isOpen_mono
    ((D.φ.ker_le_comap _).trans (MonoidHom.comap_ker _ _).le) D.isOpen_ker
  N := Derivation.adDerivation E ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm g) D.N
  exists_iterate_N := by
    have h := exists_iterate_leftInvariantDerivation_eq_zero_pointConjugation g D.N
      D.exists_iterate_N
    rwa [derivationComp_pointConjugationBialgEquiv,
      Derivation.mapValue_ofId_eq_pointInCounitAlgebra,
      Derivation.pointInCounitAlgebra_eq_pointsMulEquiv_symm] at h
  adDerivation_N w := by
    simp only [← Derivation.adRepresentation_apply, ← mul_apply_eq_comp, ← map_mul,
      MonoidHom.comp_apply, MonoidHom.coe_ofClass, MulAut.conj_apply, inv_mul_cancel_right]
    rw [map_mul, map_mul, mul_apply_eq_comp, Derivation.adRepresentation_apply _ D.N,
      D.adDerivation_N, map_smul]

@[simp]
theorem conj_φ (g : WithConv (H →ₐ[E] E)) (w : W) : (D.conj g).φ w = g * D.φ w * g⁻¹ :=
  MulAut.conj_apply g (D.φ w)

@[simp]
theorem conj_N (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).N =
      Derivation.adDerivation E ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm g) D.N :=
  (rfl)

@[simp]
theorem conj_one : D.conj 1 = D :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) <| by
    rw [conj_N, map_one, ← Derivation.adRepresentation_apply, map_one, one_apply_eq_self]

theorem conj_mul (g h : WithConv (H →ₐ[E] E)) : D.conj (g * h) = (D.conj h).conj g :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp [mul_assoc]) <| by
    simp only [conj_N, map_mul, ← Derivation.adRepresentation_apply, mul_apply_eq_comp]

/-- **Conjugate parameters have isomorphic composites**: for an algebraic representation `ρ` on `M`,
the automorphism `ρ(g)` is an isomorphism from the composite of `D` to that of its conjugate
by `g`. -/
def compConjIso (g : WithConv (H →ₐ[E] E)) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] :
    WeilDeligneParameter.Iso (D.comp M) ((D.conj g).comp M) :=
  WeilDeligneParameter.Iso.ofBijective
    { toLinearMap := basePointsRepresentation M g
      isIntertwining' w := by
        rw [comp_r, comp_r, conj_φ, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, ← map_mul,
          ← map_mul, inv_mul_cancel_right]
      comp_N := by
        rw [comp_N, comp_N, conj_N, ← basePointsRepresentation_mul_differential_mul,
          ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp, mul_assoc _ _ (_ : Module.End E M),
          ← map_mul, inv_mul_cancel, map_one, mul_one] }
    ((Module.End.isUnit_iff _).1 ((Group.isUnit g).map (basePointsRepresentation M)))

@[simp]
theorem compConjIso_apply (g : WithConv (H →ₐ[E] E)) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] (m : M) :
    D.compConjIso g M m = basePointsRepresentation M g m :=
  congrFun (WeilDeligneParameter.Iso.coe_ofBijective _ _) m

end Conj

/-! ### Morphisms of groups -/

section Map

variable {H' H'' : Type*} [CommRing H'] [HopfAlgebra E H'] [CommRing H''] [HopfAlgebra E H'']

/-- **The image of a parameter under a morphism of affine groups** `G → G'`, given by the bialgebra
map `f` of coordinate algebras: the homomorphism is composed with the morphism on points, and the
monodromy is mapped by its differential. -/
def map (f : H' →ₐc[E] H) (D : GroupWeilDeligneParameter E W H deg q) :
    GroupWeilDeligneParameter E W H' deg q where
  φ := (BialgHom.mapDomain f).comp D.φ
  isOpen_ker := Subgroup.isOpen_mono
    ((D.φ.ker_le_comap _).trans (MonoidHom.comap_ker _ _).le) D.isOpen_ker
  N := derivationComp f D.N
  exists_iterate_N :=
    f.exists_iterate_leftInvariantDerivation_derivationComp_eq_zero D.N D.exists_iterate_N
  adDerivation_N w := by
    have h := derivationComp_adDerivation (B := E) f
      ((Bialgebra.CounitAlgebra.pointsMulEquiv E H E).symm (D.φ w)) D.N
    rw [D.adDerivation_N, map_smul] at h
    rw [h, MonoidHom.comp_apply, Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply]

variable (f : H' →ₐc[E] H) (D : GroupWeilDeligneParameter E W H deg q)

@[simp]
theorem map_φ (w : W) : (D.map f).φ w = BialgHom.mapDomain f (D.φ w) :=
  (rfl)

@[simp]
theorem map_N : (D.map f).N = derivationComp f D.N :=
  (rfl)

@[simp]
theorem map_id : D.map (BialgHom.id E H) = D :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) (by simp)

/-- The image under a composite of morphisms is the image of the image. -/
@[simp]
theorem map_map (f' : H'' →ₐc[E] H') : (D.map f).map f' = D.map (f.comp f') :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦
    (DFunLike.congr_fun (BialgHom.mapDomain_comp f f') (D.φ w)).symm) <| by
    rw [map_N, map_N, map_N, derivationComp_comp, LinearMap.comp_apply]

/-- The image of a conjugate is the conjugate of the image. -/
theorem map_conj (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).map f = (D.map f).conj (BialgHom.mapDomain f g) :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by
    rw [map_φ, conj_φ, conj_φ, map_φ, map_mul, map_mul, map_inv]) <| by
    rw [map_N, conj_N, derivationComp_adDerivation,
      Bialgebra.CounitAlgebra.mapDomain_pointsMulEquiv_symm_apply, conj_N, map_N]

/-- **Composition is associative**: the composite of the image of `D` under `G → G'` with a
representation of `G'` is the composite of `D` with the representation restricted to `G`. -/
theorem map_comp (M : Type*) [AddCommGroup M] [Module E M] [Comodule E H' M]
    [FiniteDimensional E M] :
    letI : Comodule E H M := Corestrict f.toCoalgHom
    D.comp M = (D.map f).comp M := by
  let _ : Comodule E H M := Corestrict f.toCoalgHom
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) (LinearMap.ext fun m ↦ ?_)
  · rw [comp_r, comp_r, map_φ, ← basePointsRepresentation_corestrict]
  · rw [comp_N, comp_N, map_N, differential_corestrict]

end Map

/-! ### Linear parameters -/

section OfLinear

open GeneralLinear

attribute [local instance 100] LieRing.ofAssociativeRing

variable {V : Type*} [AddCommGroup V] [Module E V] {n : ℕ}

/-- **The parameter with values in `GLₙ` of a linear parameter** with a basis of its space. -/
def ofLinear (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) :
    GroupWeilDeligneParameter E W (coordinateHopfAlgebra E n) deg q where
  φ := (GeneralLinear.pointsMulEquiv (R := E) (A := E) n).symm.toMonoidHom.comp (D.matrixHom b)
  isOpen_ker := Subgroup.isOpen_mono
    ((D.ker_r_le_ker_matrixHom b).trans
      (((D.matrixHom b).ker_le_comap _).trans (MonoidHom.comap_ker _ _).le)) D.isOpen_ker
  N := (tangentLieEquivMatrix (R := E) (B := E) n).symm (LinearMap.toMatrix b b D.N)
  exists_iterate_N := by
    refine exists_iterate_leftInvariantDerivation_eq_zero n _ ?_
    rw [← tangentLieEquivMatrix_apply, LieEquiv.apply_symm_apply]
    exact D.isNilpotent_N.map (LinearMap.toMatrixAlgEquiv b)
  adDerivation_N w := by
    have hX (X : Matrix (Fin n) (Fin n) E) :
        tangentMatrix n ((tangentLieEquivMatrix (R := E) (B := E) n).symm X) = X := by
      rw [← tangentLieEquivMatrix_apply, LieEquiv.apply_symm_apply]
    apply (tangentLinearEquivMatrix (R := E) (B := E) n).injective
    rw [tangentLinearEquivMatrix_apply, tangentLinearEquivMatrix_apply, tangentMatrix_adDerivation,
      map_smul, hX, counitPointsMulEquiv_pointsMulEquiv_symm, MonoidHom.comp_apply,
      MulEquiv.coe_toMonoidHom, MulEquiv.apply_symm_apply, ← map_inv,
      WeilDeligneParameter.coe_matrixHom, WeilDeligneParameter.coe_matrixHom,
      ← LinearMap.toMatrix_mul, ← LinearMap.toMatrix_mul, D.conj_N, map_smul]

@[simp]
theorem ofLinear_φ (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) (w : W) :
    (ofLinear D b).φ w = generalLinearToPoint n (D.matrixHom b w) :=
  pointsMulEquiv_symm_apply n _

@[simp]
theorem ofLinear_N (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) :
    (ofLinear D b).N =
      (tangentLieEquivMatrix (R := E) (B := E) n).symm (LinearMap.toMatrix b b D.N) :=
  (rfl)

/-- **For `GLₙ` the two compositions agree**: the composite of the parameter with values in `GLₙ` of
a linear parameter `D` with an algebraic representation is the composite of `D` with it. -/
@[simp]
theorem ofLinear_comp (D : WeilDeligneParameter E W V deg q)
    (b : Module.Basis (Fin n) E V) (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E (coordinateHopfAlgebra E n) M] [FiniteDimensional E M] :
    (ofLinear D b).comp M = D.algebraicComp b M :=
  WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by
      rw [comp_r, ofLinear_φ, WeilDeligneParameter.algebraicComp_r, matrixAction_apply])
    (by rw [comp_N, ofLinear_N, WeilDeligneParameter.algebraicComp_N, matrixDifferential_apply])

end OfLinear

end GroupWeilDeligneParameter

end TauCeti
