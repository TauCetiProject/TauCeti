/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Representation
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Basis
public import TauCeti.RepresentationTheory.WeilDeligne.Geometric.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Adjoint.Basic
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.MixedPoint
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Unipotent.Exponential
import TauCeti.LinearAlgebra.Matrix.ToLin

/-!
# Composition of a Weil–Deligne parameter with an algebraic representation

Let `(V, r, N)` be a raw Weil–Deligne parameter over a field `E` on a space with a basis of `n`
vectors, and let `ρ : GLₙ → GL(M)` be a finite-dimensional algebraic representation, that is, a
comodule `M` over the coordinate Hopf algebra of `GLₙ`, with differential `dρ`. The **composite**
is the parameter

`ρ ∘ (r, N) = (M, ρ ∘ r, dρ(N))`,

where `r(w)` and `N` are read as matrices in the basis. These matrices form a Weil–Deligne parameter
with values in `GLₙ` (`TauCeti.GroupWeilDeligneParameter.ofLinear`), because the invariant vector
field of a nilpotent matrix is locally nilpotent, and `ρ ∘ (r, N)` is the composite of this
parameter with `ρ`. Its functoriality in `ρ` and its compatibility with direct sums, tensor products
and duals are therefore the statements for a general affine group in
`TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic`. Over a field of characteristic zero
the monodromy is determined by `ρ(exp(tN)) = exp(t dρ(N))`.

The composite is also functorial for isomorphisms of parameters: an isomorphism given by an
invertible matrix `g` induces the isomorphism `ρ(g)`. In particular, the choice of the basis matters
only up to isomorphism.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.ofLinear`: the parameter with values in `GLₙ` of a linear
  parameter with a basis.
* `TauCeti.WeilDeligneParameter.algebraicComp`: the parameter `ρ ∘ (r, N)`.
* `TauCeti.WeilDeligneParameter.Iso.algebraicComp`: the isomorphism `ρ(g)` given by an isomorphism
  `g` of parameters.
* `TauCeti.WeilDeligneParameter.algebraicCompStandardIso`: composition with the standard
  representation is the identity, up to isomorphism.

## Main results

* `TauCeti.WeilDeligneParameter.exp_smul_algebraicComp_N`: `ρ(exp(tN)) = exp(t dρ(N))`.
* `TauCeti.WeilDeligneParameter.algebraicComp_algebraicComp`: associativity.
* `TauCeti.WeilDeligneParameter.IsFrobeniusSemisimple.algebraicComp`: composition preserves
  Frobenius semisimplicity.
* `TauCeti.WeilDeligneParameter.isGeometric_algebraicComp_r`: composition preserves geometricity.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.1, p. 568.
-/

public section

noncomputable section

namespace TauCeti

open GeneralLinear Comodule

variable {E W V V' : Type*} [Field E] [Group W] [TopologicalSpace W] [SeparatelyContinuousMul W]
  [AddCommGroup V] [Module E V] [AddCommGroup V'] [Module E V']
  {deg : W →* Multiplicative ℤ} {q n : ℕ}

namespace WeilDeligneParameter

omit [SeparatelyContinuousMul W] in
/-- The matrices of the Weil action in a basis, as a homomorphism to the invertible matrices. -/
def matrixHom (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) :
    W →* Matrix.GeneralLinearGroup (Fin n) E :=
  (Units.map (LinearMap.toMatrixAlgEquiv b : Module.End E V →* Matrix (Fin n) (Fin n) E)).comp
    D.r.toHomUnits

omit [SeparatelyContinuousMul W] in
@[simp]
theorem coe_matrixHom (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V)
    (w : W) : (D.matrixHom b w : Matrix (Fin n) (Fin n) E) = LinearMap.toMatrix b b (D.r w) :=
  LinearMap.coe_unitsMap_toMatrixAlgEquiv b _

omit [SeparatelyContinuousMul W] in
/-- The kernel of the Weil action acts trivially on coordinates. -/
theorem ker_r_le_ker_matrixHom (D : WeilDeligneParameter E W V deg q)
    (b : Module.Basis (Fin n) E V) : D.r.ker ≤ (D.matrixHom b).ker := fun w hw ↦ by
  rw [MonoidHom.mem_ker]
  ext i j
  simp [MonoidHom.mem_ker.1 hw]

end WeilDeligneParameter

namespace GroupWeilDeligneParameter

section OfLinear

attribute [local instance 100] LieRing.ofAssociativeRing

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
    rw [tangentMatrix_tangentLieEquivMatrix_symm]
    exact D.isNilpotent_N.map (LinearMap.toMatrixAlgEquiv b)
  adDerivation_N w := by
    apply (tangentLinearEquivMatrix (R := E) (B := E) n).injective
    simp [← map_inv, ← LinearMap.toMatrix_mul, D.conj_N]

@[simp]
theorem ofLinear_φ (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) (w : W) :
    (ofLinear D b).φ w = generalLinearToPoint n (D.matrixHom b w) :=
  pointsMulEquiv_symm_apply n _

@[simp]
theorem ofLinear_N (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) :
    (ofLinear D b).N =
      (tangentLieEquivMatrix (R := E) (B := E) n).symm (LinearMap.toMatrix b b D.N) :=
  (rfl)

end OfLinear

end GroupWeilDeligneParameter

namespace WeilDeligneParameter

section Composition

variable (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V)
  (M : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebra E n) M]
  [FiniteDimensional E M]

/-- **The composite `ρ ∘ (r, N) = (M, ρ ∘ r, dρ(N))`** of a parameter with an algebraic
representation `ρ : GLₙ → GL(M)`, given by a comodule `M` over the coordinate Hopf algebra. The Weil
action and the monodromy are read as matrices in the basis `b`. This is an abbreviation for the
composite of the parameter with values in `GLₙ`, to which the general lemmas on
`TauCeti.GroupWeilDeligneParameter.algebraicComp` apply. -/
abbrev algebraicComp : WeilDeligneParameter E W M deg q :=
  (GroupWeilDeligneParameter.ofLinear D b).algebraicComp M

/-- An element `w` acts on the composite by `ρ(r(w))`. -/
-- The priority puts this lemma before the one for a general group, which would unfold `ofLinear`.
@[simp high]
theorem algebraicComp_r (w : W) :
    (D.algebraicComp b M).r w = matrixAction M (D.matrixHom b w) := by
  rw [GroupWeilDeligneParameter.algebraicComp_r, GroupWeilDeligneParameter.ofLinear_φ,
    matrixAction_apply]

/-- The monodromy of the composite is `dρ(N)`. -/
-- The priority puts this lemma before the one for a general group, which would unfold `ofLinear`.
@[simp high]
theorem algebraicComp_N :
    (D.algebraicComp b M).N = matrixDifferential M (LinearMap.toMatrix b b D.N) := by
  rw [GroupWeilDeligneParameter.algebraicComp_N, GroupWeilDeligneParameter.ofLinear_N,
    matrixDifferential_apply]

/-- The kernel of the Weil action of the composite contains that of the parameter. -/
theorem ker_r_le_ker_algebraicComp_r : D.r.ker ≤ (D.algebraicComp b M).r.ker := fun w hw ↦ by
  rw [MonoidHom.mem_ker, algebraicComp_r,
    MonoidHom.mem_ker.1 (D.ker_r_le_ker_matrixHom b hw), map_one]

/-- **The monodromy of the composite through exponentials**: `ρ(exp(tN)) = exp(t dρ(N))` for every
`t` in the coefficient field. -/
theorem exp_smul_algebraicComp_N [Algebra ℚ E] [Module ℚ V] [Module ℚ M] (t : E) :
    IsNilpotent.exp (t • (D.algebraicComp b M).N) =
      matrixAction M (Units.map
        (LinearMap.toMatrixAlgEquiv b : Module.End E V →* Matrix (Fin n) (Fin n) E)
        (expSMulHom E D.isNilpotent_N (Multiplicative.ofAdd t))) := by
  have hN : IsNilpotent (LinearMap.toMatrix b b D.N) :=
    D.isNilpotent_N.map (LinearMap.toMatrixAlgEquiv b)
  rw [algebraicComp_N, ← matrixAction_expSMulHom M hN (isNilpotent_matrixDifferential M hN)]
  refine congrArg (matrixAction M) (Units.ext ?_)
  rw [LinearMap.coe_unitsMap_toMatrixAlgEquiv, coe_expSMulHom, coe_expSMulHom, toAdd_ofAdd,
    ← map_smul, ← LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    ← LinearMap.toMatrixAlgEquiv_eq_toMatrix, IsNilpotent.map_exp (D.isNilpotent_N.smul t)]

/-- **Composition preserves Frobenius semisimplicity**, over a perfect field. -/
theorem IsFrobeniusSemisimple.algebraicComp [PerfectField E]
    {D : WeilDeligneParameter E W V deg q} (h : D.IsFrobeniusSemisimple) :
    (D.algebraicComp b M).IsFrobeniusSemisimple :=
  (isFrobeniusSemisimple_def _).2 fun w hw ↦ by
    rw [algebraicComp_r]
    refine isSemisimple_matrixAction M ((LinearEquiv.isSemisimple_iff (D.r w) _ b.equivFun
      (LinearMap.ext fun v ↦ ?_)).1 (h.isSemisimple hw))
    rw [coe_matrixHom]
    exact (LinearMap.toMatrix_mulVec_repr b b (D.r w) v).symm

/-- **Composition preserves geometricity.** For `q' > 1`, if every eigenvalue of every `r(w)` is a
Weil `q'`-number of some integer weight, then so is every eigenvalue of every `ρ(r(w))`, for every
algebraic representation `ρ` of `GLₙ`. -/
theorem isGeometric_algebraicComp_r [FiniteDimensional E V] [Algebra ℚ E]
    {D : WeilDeligneParameter E W V deg q} {q' : ℝ} (hq : 1 < q') (h : D.r.IsGeometric q') :
    (D.algebraicComp b M).r.IsGeometric q' :=
  Representation.isGeometric_iff.mpr fun w ↦ by
    rw [algebraicComp_r, matrixAction_apply, Comodule.isMixed_basePointsRepresentation_iff]
    refine ((isMixedPoint_iff_isMixed_mulVecLin hq).mpr ?_).isMixed_endOfPoint M
    refine (isMixed_iff_of_charpoly_eq ?_).mpr (h.isMixed w)
    rw [pointToGeneralLinear_generalLinearToPoint, coe_matrixHom, Matrix.charpoly_mulVecLin,
      LinearMap.charpoly_toMatrix]

end Composition

section Functoriality

variable (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V)
  {M M' M'' : Type*} [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebra E n) M]
  [FiniteDimensional E M] [AddCommGroup M'] [Module E M']
  [Comodule E (coordinateHopfAlgebra E n) M'] [FiniteDimensional E M']
  [AddCommGroup M''] [Module E M''] [Comodule E (coordinateHopfAlgebra E n) M'']
  [FiniteDimensional E M'']

variable {D} {D' : WeilDeligneParameter E W V' deg q} {b} (b' : Module.Basis (Fin n) E V')

variable (b M) in
/-- **An isomorphism `g` of parameters induces the isomorphism `ρ(g)`** of the composites with an
algebraic representation `ρ`, where `g` is read as a matrix in bases of the two spaces. For the
identity of one parameter and two bases, this is the independence of the basis. -/
def Iso.algebraicComp (f : Iso D D') : Iso (D.algebraicComp b M) (D'.algebraicComp b' M) :=
  Iso.ofBijective
    { toLinearMap := matrixAction M (LinearEquiv.toMatrixGL b b' f.toLinearEquiv)
      isIntertwining' w := by
        rw [algebraicComp_r, algebraicComp_r, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp,
          ← map_mul, ← map_mul]
        refine congrArg (matrixAction M) (Units.ext ?_)
        rw [Units.val_mul, Units.val_mul, coe_matrixHom, coe_matrixHom,
          LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b b' (f.comp_r w)]
      comp_N := by
        rw [algebraicComp_N, algebraicComp_N, ← Module.End.mul_eq_comp, ← Module.End.mul_eq_comp]
        exact matrixAction_mul_matrixDifferential_of_mul_eq M
          (LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b b' f.comp_N) }
    ((Module.End.isUnit_iff _).1 ((Group.isUnit _).map (matrixAction M)))

variable (M) in
/-- The isomorphism of composites given by an isomorphism `g` of parameters is `ρ(g)`. -/
@[simp]
theorem Iso.algebraicComp_apply (f : Iso D D') (m : M) :
    f.algebraicComp b M b' m =
      matrixAction M (LinearEquiv.toMatrixGL b b' f.toLinearEquiv) m :=
  congrFun (Iso.coe_ofBijective _ _) m

variable (b M) in
/-- The identity of a parameter, read in one basis, induces the identity of the composite. -/
@[simp]
theorem Iso.algebraicComp_refl :
    (Iso.refl D).algebraicComp b M b = Iso.refl (D.algebraicComp b M) := by
  ext1
  refine LinearEquiv.ext fun m ↦ ?_
  simp

variable {V'' : Type*} [AddCommGroup V''] [Module E V''] {D'' : WeilDeligneParameter E W V'' deg q}

variable (b M) in
/-- A composite of isomorphisms of parameters induces the composite of the isomorphisms. -/
theorem Iso.algebraicComp_trans (f : Iso D D') (g : Iso D' D'')
    (b'' : Module.Basis (Fin n) E V'') :
    (f.trans g).algebraicComp b M b'' =
      (f.algebraicComp b M b').trans (g.algebraicComp b' M b'') := by
  ext1
  refine LinearEquiv.ext fun m ↦ ?_
  simp [LinearEquiv.toMatrixGL_trans b b' b'']

variable (b M) in
/-- The inverse of an isomorphism of parameters induces the inverse isomorphism. -/
@[simp]
theorem Iso.algebraicComp_symm (f : Iso D D') :
    (f.algebraicComp b M b').symm = f.symm.algebraicComp b' M b := by
  rw [← (f.algebraicComp b M b').symm.trans_refl, ← Iso.algebraicComp_refl, ← f.self_trans_symm,
    Iso.algebraicComp_trans b M b', ← Iso.trans_assoc, Iso.symm_trans_self, Iso.refl_trans]

end Functoriality

section Standard

attribute [local instance] standardComodule

variable (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V)

/-- **Composition with the standard representation of `GLₙ` is the identity**: the coordinates in
the basis are an isomorphism onto the composite. -/
def algebraicCompStandardIso : Iso D (D.algebraicComp b (Fin n → E)) :=
  Iso.ofBijective
    { toLinearMap := b.equivFun.toLinearMap
      isIntertwining' w := LinearMap.ext fun v ↦ by
        rw [algebraicComp_r, matrixAction_standardComodule, coe_matrixHom]
        exact (LinearMap.toMatrix_mulVec_repr b b (D.r w) v).symm
      comp_N := LinearMap.ext fun v ↦ by
        rw [algebraicComp_N, matrixDifferential_standardComodule]
        exact (LinearMap.toMatrix_mulVec_repr b b D.N v).symm }
    b.equivFun.bijective

@[simp]
theorem algebraicCompStandardIso_apply (v : V) :
    D.algebraicCompStandardIso b v = b.equivFun v :=
  congrFun (Iso.coe_ofBijective _ _) v

end Standard

section Associativity

variable (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V)
  {M : Type*} [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebra E n) M]
  [FiniteDimensional E M] {m : ℕ} (c : Module.Basis (Fin m) E M)
  (M' : Type*) [AddCommGroup M'] [Module E M'] [Comodule E (coordinateHopfAlgebra E m) M']
  [FiniteDimensional E M']

/-- **Composition is associative.** Composing with `ρ : GLₙ → GL(M) ≅ GLₘ` and then with an
algebraic representation of `GLₘ` is composing with the composite, the corestricted comodule. -/
theorem algebraicComp_algebraicComp :
    letI : Comodule E (coordinateHopfAlgebra E n) M' :=
      Corestrict (coordinateBialgHom (H := coordinateHopfAlgebra E n) c).toCoalgHom
    (D.algebraicComp b M).algebraicComp c M' = D.algebraicComp b M' := by
  let _ : Comodule E (coordinateHopfAlgebra E n) M' :=
    Corestrict (coordinateBialgHom (H := coordinateHopfAlgebra E n) c).toCoalgHom
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [algebraicComp_r, algebraicComp_r, matrixAction_corestrict c]
    refine congrArg _ (Units.ext ?_)
    rw [coe_matrixHom, algebraicComp_r, LinearMap.coe_unitsMap_toMatrixAlgEquiv,
      MonoidHom.coe_toHomUnits]
  · rw [algebraicComp_N, algebraicComp_N, algebraicComp_N, matrixDifferential_corestrict c]

end Associativity

end WeilDeligneParameter

end TauCeti
