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
import TauCeti.Algebra.AlgebraicGroup.Representation.Kernel
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.Topology.Algebra.Group.OpenKerHom.Basic

/-!
# Composition of a Weil–Deligne parameter with an algebraic representation

Let `(V, r, N)` be a raw Weil–Deligne parameter over a field `E` on a space with a basis of `n`
vectors, and let `ρ : GLₙ → GL(M)` be a finite-dimensional algebraic representation, that is, a
comodule `M` over the coordinate Hopf algebra of `GLₙ`, with differential `dρ`. The matrices of
`r(w)` and `N` in the basis form a Weil–Deligne parameter with values in `GLₙ`
(`TauCeti.GroupWeilDeligneParameter.ofLinear`), because the invariant vector field of a nilpotent
matrix is locally nilpotent. The **composite**

`ρ ∘ (r, N) = (M, ρ ∘ r, dρ(N))`,

is the composite `(ofLinear D b).algebraicComp M` of this parameter with `ρ`. Its functoriality in
`ρ` and its compatibility with direct sums, tensor products and duals are the statements for a
general affine group in `TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Basic`. This file
describes it through matrices. Over a field of characteristic zero the monodromy is determined by
`ρ(exp(tN)) = exp(t dρ(N))`.

The composite is also functorial for isomorphisms of parameters: an isomorphism given by an
invertible matrix `g` induces the isomorphism `ρ(g)`. In particular, the choice of the basis matters
only up to isomorphism.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.ofLinear`: the parameter with values in `GLₙ` of a linear
  parameter with a basis.
* `TauCeti.WeilDeligneParameter.Iso.algebraicComp`: the isomorphism `ρ(g)` given by an isomorphism
  `g` of parameters.
* `TauCeti.WeilDeligneParameter.algebraicCompStandardIso`: composition with the standard
  representation is the identity, up to isomorphism.

## Main results

* `TauCeti.GroupWeilDeligneParameter.ofLinear_eq_conj_of_iso`: isomorphic linear parameters, in any
  bases, give conjugate parameters with values in `GLₙ`.
* `TauCeti.GroupWeilDeligneParameter.ofLinear_algebraicComp_r`, `.ofLinear_algebraicComp_N`: the
  Weil action and the monodromy of the composite in terms of matrices.
* `TauCeti.GroupWeilDeligneParameter.finite_image_ofLinear_algebraicComp_r_ker`: composition
  preserves finiteness of the inertia image.
* `TauCeti.GroupWeilDeligneParameter.exp_smul_ofLinear_algebraicComp_N`:
  `ρ(exp(tN)) = exp(t dρ(N))`.
* `TauCeti.GroupWeilDeligneParameter.ofLinear_algebraicComp_eq_map`: for a parameter with values in
  any affine group `G`, the composite with `ρ : G → GL(M) ≅ GLₙ` is the image under `ρ`.
* `TauCeti.GroupWeilDeligneParameter.ofLinear_algebraicComp_algebraicComp`: associativity.
* `TauCeti.WeilDeligneParameter.IsFrobeniusSemisimple.algebraicComp`: composition preserves
  Frobenius semisimplicity.
* `TauCeti.GroupWeilDeligneParameter.isGeometric_ofLinear_algebraicComp_r`: composition preserves
  geometricity.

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

omit [SeparatelyContinuousMul W] in
/-- The matrices of a parameter have finite inertia image if the parameter has. -/
theorem finite_image_matrixHom_ker (D : WeilDeligneParameter E W V deg q)
    (b : Module.Basis (Fin n) E V) (hI : (D.r '' (deg.ker : Set W)).Finite) :
    (D.matrixHom b '' (deg.ker : Set W)).Finite := by
  refine Set.Finite.of_finite_image ((hI.image (LinearMap.toMatrix b b)).subset ?_)
    Units.val_injective.injOn
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact ⟨_, ⟨w, hw, rfl⟩, (D.coe_matrixHom b w).symm⟩

end WeilDeligneParameter

namespace GroupWeilDeligneParameter

section OfLinear

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **The parameter with values in `GLₙ` of a linear parameter** with a basis of its space. -/
def ofLinear (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V) :
    GroupWeilDeligneParameter E W (coordinateHopfAlgebra E n) deg q where
  φ := (GeneralLinear.pointsMulEquiv (R := E) (A := E) n).symm.toMonoidHom.comp (D.matrixHom b)
  isOpen_ker := MonoidHom.isOpen_ker_comp_left
    (Subgroup.isOpen_mono (D.ker_r_le_ker_matrixHom b) D.isOpen_ker) _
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

/-- **Isomorphic linear parameters give conjugate parameters with values in `GLₙ`**, in any bases of
the two spaces: the conjugating point is the matrix of the isomorphism. For the identity of one
parameter and two bases, this is the effect of a change of basis. -/
theorem ofLinear_eq_conj_of_iso {D : WeilDeligneParameter E W V deg q}
    {D' : WeilDeligneParameter E W V' deg q} (f : WeilDeligneParameter.Iso D D')
    (b : Module.Basis (Fin n) E V) (b' : Module.Basis (Fin n) E V') :
    ofLinear D' b' = (ofLinear D b).conj
      (generalLinearToPoint n (LinearEquiv.toMatrixGL b b' f.toLinearEquiv)) := by
  refine GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [ofLinear_φ, conj_φ, ofLinear_φ, ← generalLinearToPoint_inv, ← generalLinearToPoint_mul,
      ← generalLinearToPoint_mul]
    refine congrArg _ (eq_mul_inv_of_mul_eq (Units.ext ?_))
    rw [Units.val_mul, Units.val_mul, WeilDeligneParameter.coe_matrixHom,
      WeilDeligneParameter.coe_matrixHom,
      LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b b' (f.comp_r w)]
  · apply (tangentLinearEquivMatrix (R := E) (B := E) n).injective
    rw [tangentLinearEquivMatrix_apply, tangentLinearEquivMatrix_apply, conj_N,
      tangentMatrix_adDerivation, counitPointsMulEquiv_pointsMulEquiv_symm,
      ← pointsMulEquiv_symm_apply, MulEquiv.apply_symm_apply, ofLinear_N, ofLinear_N,
      tangentMatrix_tangentLieEquivMatrix_symm, tangentMatrix_tangentLieEquivMatrix_symm,
      LinearEquiv.toMatrixGL_mul_toMatrix_of_comp_eq b b' f.comp_N, Units.mul_inv_cancel_right]

end OfLinear

/-! ### The composite of a linear parameter with an algebraic representation -/

section Composition

variable (D : WeilDeligneParameter E W V deg q) (b : Module.Basis (Fin n) E V)
  (M : Type*) [AddCommGroup M] [Module E M] [Comodule E (coordinateHopfAlgebra E n) M]
  [FiniteDimensional E M]

/-- An element `w` acts on the composite `ρ ∘ (r, N)` by `ρ(r(w))`. -/
theorem ofLinear_algebraicComp_r (w : W) :
    ((ofLinear D b).algebraicComp M).r w = matrixAction M (D.matrixHom b w) := by
  simp

/-- The monodromy of the composite `ρ ∘ (r, N)` is `dρ(N)`. -/
theorem ofLinear_algebraicComp_N :
    ((ofLinear D b).algebraicComp M).N = matrixDifferential M (LinearMap.toMatrix b b D.N) := by
  simp

/-- The kernel of the Weil action of the composite contains that of the parameter. -/
theorem ker_r_le_ker_ofLinear_algebraicComp_r :
    D.r.ker ≤ ((ofLinear D b).algebraicComp M).r.ker := fun w hw ↦ by
  rw [MonoidHom.mem_ker, ofLinear_algebraicComp_r,
    MonoidHom.mem_ker.1 (D.ker_r_le_ker_matrixHom b hw), map_one]

/-- The composite of a parameter with finite inertia image has finite inertia image. -/
theorem finite_image_ofLinear_algebraicComp_r_ker (hI : (D.r '' (deg.ker : Set W)).Finite) :
    (((ofLinear D b).algebraicComp M).r '' (deg.ker : Set W)).Finite := by
  refine finite_image_algebraicComp_r_ker M ?_
  simpa only [Set.image_image, ← ofLinear_φ] using
    (D.finite_image_matrixHom_ker b hI).image (generalLinearToPoint (R := E) n)

/-- **The monodromy of the composite through exponentials**: `ρ(exp(tN)) = exp(t dρ(N))` for every
`t` in the coefficient field. -/
theorem exp_smul_ofLinear_algebraicComp_N [Algebra ℚ E] [Module ℚ V] [Module ℚ M] (t : E) :
    IsNilpotent.exp (t • ((ofLinear D b).algebraicComp M).N) =
      matrixAction M (Units.map
        (LinearMap.toMatrixAlgEquiv b : Module.End E V →* Matrix (Fin n) (Fin n) E)
        (expSMulHom E D.isNilpotent_N (Multiplicative.ofAdd t))) := by
  have hN : IsNilpotent (LinearMap.toMatrix b b D.N) :=
    D.isNilpotent_N.map (LinearMap.toMatrixAlgEquiv b)
  rw [ofLinear_algebraicComp_N,
    ← matrixAction_expSMulHom M hN (isNilpotent_matrixDifferential M hN)]
  refine congrArg (matrixAction M) (Units.ext ?_)
  rw [LinearMap.coe_unitsMap_toMatrixAlgEquiv, coe_expSMulHom, coe_expSMulHom, toAdd_ofAdd,
    ← map_smul, ← LinearMap.toMatrixAlgEquiv_eq_toMatrix,
    ← LinearMap.toMatrixAlgEquiv_eq_toMatrix, IsNilpotent.map_exp (D.isNilpotent_N.smul t)]

/-- **Composition preserves Frobenius semisimplicity**, over a perfect field. -/
theorem _root_.TauCeti.WeilDeligneParameter.IsFrobeniusSemisimple.algebraicComp [PerfectField E]
    {D : WeilDeligneParameter E W V deg q} (h : D.IsFrobeniusSemisimple) :
    ((ofLinear D b).algebraicComp M).IsFrobeniusSemisimple :=
  (WeilDeligneParameter.isFrobeniusSemisimple_def _).2 fun w hw ↦ by
    rw [ofLinear_algebraicComp_r]
    refine isSemisimple_matrixAction M ((LinearEquiv.isSemisimple_iff (D.r w) _ b.equivFun
      (LinearMap.ext fun v ↦ ?_)).1 (h.isSemisimple hw))
    rw [WeilDeligneParameter.coe_matrixHom]
    exact (LinearMap.toMatrix_mulVec_repr b b (D.r w) v).symm

/-- **Composition preserves geometricity.** For `q' > 1`, if every eigenvalue of every `r(w)` is a
Weil `q'`-number of some integer weight, then so is every eigenvalue of every `ρ(r(w))`, for every
algebraic representation `ρ` of `GLₙ`. -/
theorem isGeometric_ofLinear_algebraicComp_r [FiniteDimensional E V] [Algebra ℚ E]
    {D : WeilDeligneParameter E W V deg q} {q' : ℝ} (hq : 1 < q') (h : D.r.IsGeometric q') :
    ((ofLinear D b).algebraicComp M).r.IsGeometric q' :=
  Representation.isGeometric_iff.mpr fun w ↦ by
    rw [ofLinear_algebraicComp_r, matrixAction_apply, Comodule.isMixed_basePointsRepresentation_iff]
    refine ((isMixedPoint_iff_isMixed_mulVecLin hq).mpr ?_).isMixed_endOfPoint M
    refine (isMixed_iff_of_charpoly_eq ?_).mpr (h.isMixed w)
    rw [pointToGeneralLinear_generalLinearToPoint, WeilDeligneParameter.coe_matrixHom,
      Matrix.charpoly_mulVecLin, LinearMap.charpoly_toMatrix]

end Composition

end GroupWeilDeligneParameter

namespace WeilDeligneParameter

open GroupWeilDeligneParameter (ofLinear ofLinear_algebraicComp_r ofLinear_algebraicComp_N)

section Functoriality

variable {D : WeilDeligneParameter E W V deg q} {D' : WeilDeligneParameter E W V' deg q}
  {b : Module.Basis (Fin n) E V} {M : Type*} [AddCommGroup M] [Module E M]
  [Comodule E (coordinateHopfAlgebra E n) M] [FiniteDimensional E M]
  (b' : Module.Basis (Fin n) E V')

variable (b M) in
/-- **An isomorphism `g` of parameters induces the isomorphism `ρ(g)`** of the composites with an
algebraic representation `ρ`, where `g` is read as a matrix in bases of the two spaces. For the
identity of one parameter and two bases, this is the independence of the basis. -/
def Iso.algebraicComp (f : Iso D D') :
    Iso ((ofLinear D b).algebraicComp M) ((ofLinear D' b').algebraicComp M) :=
  -- The two parameters with values in `GLₙ` are conjugate, so this is `algebraicCompConjIso`.
  let c := (ofLinear D b).algebraicCompConjIso
    (generalLinearToPoint n (LinearEquiv.toMatrixGL b b' f.toLinearEquiv)) M
  have hc : c.toLinearEquiv.toLinearMap =
      matrixAction M (LinearEquiv.toMatrixGL b b' f.toLinearEquiv) :=
    LinearMap.ext fun m ↦ by
      rw [LinearEquiv.coe_toLinearMap, coe_toLinearEquiv,
        GroupWeilDeligneParameter.algebraicCompConjIso_apply, matrixAction_apply]
  Iso.ofBijective
    { toLinearMap := matrixAction M (LinearEquiv.toMatrixGL b b' f.toLinearEquiv)
      isIntertwining' w := by
        rw [GroupWeilDeligneParameter.ofLinear_eq_conj_of_iso f b b', ← hc]
        exact c.comp_r w
      comp_N := by
        rw [GroupWeilDeligneParameter.ofLinear_eq_conj_of_iso f b b', ← hc]
        exact c.comp_N }
    (by simpa [← hc] using c.toLinearEquiv.bijective)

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
    (Iso.refl D).algebraicComp b M b = Iso.refl ((ofLinear D b).algebraicComp M) := by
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
def algebraicCompStandardIso : Iso D ((ofLinear D b).algebraicComp (Fin n → E)) :=
  Iso.ofBijective
    { toLinearMap := b.equivFun.toLinearMap
      isIntertwining' w := LinearMap.ext fun v ↦ by
        rw [ofLinear_algebraicComp_r, matrixAction_standardComodule, coe_matrixHom]
        exact (LinearMap.toMatrix_mulVec_repr b b (D.r w) v).symm
      comp_N := LinearMap.ext fun v ↦ by
        rw [ofLinear_algebraicComp_N, matrixDifferential_standardComodule]
        exact (LinearMap.toMatrix_mulVec_repr b b D.N v).symm }
    b.equivFun.bijective

@[simp]
theorem algebraicCompStandardIso_apply (v : V) :
    D.algebraicCompStandardIso b v = b.equivFun v :=
  congrFun (Iso.coe_ofBijective _ _) v

end Standard

end WeilDeligneParameter

namespace GroupWeilDeligneParameter

section Associativity

variable {H : Type*} [CommRing H] [HopfAlgebra E H] (D : GroupWeilDeligneParameter E W H deg q)
  {M : Type*} [AddCommGroup M] [Module E M] [Comodule E H M] [FiniteDimensional E M]
  (c : Module.Basis (Fin n) E M)

/-- **The composite with `ρ : G → GL(M) ≅ GLₙ`, read in a basis of `M`, is the image under `ρ`**, as
a parameter with values in `GLₙ`. -/
theorem ofLinear_algebraicComp_eq_map :
    ofLinear (D.algebraicComp M) c = D.map (coordinateBialgHom (H := H) c) := by
  refine GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · apply (pointsMulEquiv (R := E) n).injective
    ext i j
    rw [ofLinear_φ, ← pointsMulEquiv_symm_apply (R := E) n, MulEquiv.apply_symm_apply, map_φ,
      BialgHom.mapDomain_apply, AlgHom.pointsMulEquiv_comp_coordinateBialgHom,
      WeilDeligneParameter.coe_matrixHom, Matrix.map_apply, coefficientMatrix_apply,
      LinearMap.toMatrix_apply, algebraicComp_r]
    exact (apply_matrixCoefficient (D.φ w) (c.coord i) (c j)).symm
  · apply (tangentLinearEquivMatrix (R := E) (B := E) n).injective
    rw [tangentLinearEquivMatrix_apply, tangentLinearEquivMatrix_apply, ofLinear_N,
      tangentMatrix_tangentLieEquivMatrix_symm, map_N,
      _root_.Derivation.tangentMatrix_comp_coordinateBialgHom, algebraicComp_N]

/-- **Composition is associative.** Composing a parameter with values in `G` with
`ρ : G → GL(M) ≅ GLₙ` and then with an algebraic representation of `GLₙ` is composing with the
composite, the corestricted comodule. -/
theorem ofLinear_algebraicComp_algebraicComp (M' : Type*) [AddCommGroup M'] [Module E M']
    [Comodule E (coordinateHopfAlgebra E n) M'] [FiniteDimensional E M'] :
    letI : Comodule E H M' := Corestrict (coordinateBialgHom (H := H) c).toCoalgHom
    (ofLinear (D.algebraicComp M) c).algebraicComp M' = D.algebraicComp M' := by
  rw [ofLinear_algebraicComp_eq_map, map_algebraicComp_eq_algebraicComp_corestrict]

end Associativity

end GroupWeilDeligneParameter

end TauCeti
