/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.BaseChange.CentralPoint
public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.BaseChange
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Adjoint
import TauCeti.Algebra.AlgebraicGroup.BaseChange.Naturality
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.BaseChange
import TauCeti.Algebra.AlgebraicGroup.Tangent.Representation.BaseChange
import TauCeti.Algebra.Bialgebra.ComoduleAlgebra.HopfModule.RestrictScalars

/-!
# Change of coefficients for Weil–Deligne parameters with values in an affine group

Let `(φ, N)` be a Weil–Deligne parameter with values in an affine group `G` over a field `E`
(`TauCeti.GroupWeilDeligneParameter`), and let `E → E'` be a homomorphism of fields. Its **scalar
extension** is the parameter with values in the base change `G_{E'}`, with coordinate algebra
`E' ⊗[E] H`, given by the composite of `φ` with `G(E) → G_{E'}(E')` and by the image of `N` under
`Lie G → Lie G_{E'}`. Here `Lie G_{E'}` is the space of `E'`-valued tangent vectors of `G` at the
identity (`TauCeti.tangentBaseChangeLieEquiv`). If the cotangent space of `G` at the identity is
finite-dimensional, it is `E' ⊗ Lie G`; the results on the adjoint representation assume this, and
the others do not. The composite with the base change `E' ⊗[E] M` of a representation is the scalar
extension of the composite with `M` (`TauCeti.GroupWeilDeligneParameter.algebraicComp_baseChange`).

The field `E'` is any field with the structure of an `E`-algebra. For an isomorphism `γ : E → E'`,
such as an automorphism of an algebraically closed field or an isomorphism from an algebraic closure
of `ℚ_ℓ` to `ℂ`, take the algebra structure given by `γ`. Then the scalar extension is the
*transport* of the group, the homomorphism and the monodromy along `γ`, and the results below say
that the conditions defined by Weil numbers do not see `γ`:

* `(φ, N)` is geometric exactly when its transport is, and the weights on `E' ⊗[E] M` are the
  weights on `M`;
* `(φ, N)` is pure exactly when its transport is.

The second statement needs an argument if `E'` is larger than `E`, since not every representation of
`G_{E'}` comes from one of `G`. Every finite-dimensional representation `M` of `G_{E'}` is a
quotient of the base change of a finite-dimensional representation of `G`. The same holds for its
dual, so `M` also embeds in the dual of such a base change. Purity passes to an object that is at
once a quotient and a subobject of pure ones
(`TauCeti.WeilDeligneParameter.IsPure.of_surjective_of_injective`). This does not use that `G` is
linearly reductive, although purity does not pass to quotients or subobjects separately.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.baseChange E' D`: the scalar extension of `D` to `E'`.
* `TauCeti.GroupWeilDeligneParameter.baseChangeAdjointCompIso`: the scalar extension of the
  composite with the adjoint representation is the adjoint composite of the scalar extension, if the
  cotangent space of `G` at the identity is finite-dimensional.

## Main results

* `TauCeti.GroupWeilDeligneParameter.algebraicComp_baseChange`: composition with representations
  commutes with scalar extension.
* `TauCeti.GroupWeilDeligneParameter.baseChange_map`,
  `TauCeti.GroupWeilDeligneParameter.baseChange_conj`,
  `TauCeti.GroupWeilDeligneParameter.baseChange_centralTwist`: scalar extension commutes with
  morphisms of groups, with conjugation and with central twists.
* `TauCeti.GroupWeilDeligneParameter.isGeometricHom_baseChange_φ_iff`,
  `TauCeti.GroupWeilDeligneParameter.weightMultiset_algebraicComp_baseChange_r`: scalar extension
  preserves and reflects geometric parameters, and preserves weights.
* `TauCeti.GroupWeilDeligneParameter.isPure_baseChange_iff`: scalar extension preserves and reflects
  purity, for an arbitrary affine group.
* `TauCeti.GroupWeilDeligneParameter.isPure_adjointComp_baseChange_iff`: scalar extension preserves
  and reflects purity of the composite with the adjoint representation, for an affine group whose
  cotangent space at the identity is finite-dimensional.

## References

* D. Ciubotaru, M. Harris, *On the generalized Ramanujan and Arthur conjectures over function
  fields*, arXiv:2311.15300, §2.3, Definitions 2.5 and 2.6.
* J. C. Jantzen, *Representations of Algebraic Groups*, I.2, for representations of a base change.
-/

public section

noncomputable section

open WithConv
open scoped TensorProduct

namespace TauCeti.GroupWeilDeligneParameter

open Comodule

universe u v w

section Basic

variable {E W H : Type*} [Field E] [Group W] [TopologicalSpace W] [CommRing H] [HopfAlgebra E H]
  {deg : W →* Multiplicative ℤ} {q : ℕ} (E' : Type*) [Field E'] [Algebra E E']

/-- The **scalar extension** of a parameter `(φ, N)` with values in an affine group `G` over `E`
along a homomorphism of fields `E → E'`: the parameter with values in the base change of `G` to `E'`
given by the images of `φ` and `N`. For an isomorphism `E → E'` it is the transport of `(φ, N)`. -/
def baseChange (D : GroupWeilDeligneParameter E W H deg q) :
    GroupWeilDeligneParameter E' W (E' ⊗[E] H) deg q where
  φ := (AlgHom.pointsBaseChange E').comp D.φ
  isOpen_ker := by
    rw [MonoidHom.ker_comp_of_injective _ _ (AlgHom.pointsBaseChange_injective E')]
    exact D.isOpen_ker
  N := tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId E E') D.N)
  exists_iterate_N := by
    rw [Bialgebra.leftInvariantDerivation_tangentBaseChangeLieEquiv_mapValue]
    exact Derivation.exists_iterate_baseChange_eq_zero D.exists_iterate_N
  adDerivation_N w := by
    rw [MonoidHom.comp_apply, Derivation.adDerivation_pointsBaseChange, D.adDerivation_N, map_smul,
      ← algebraMap_smul E', map_smul, map_zpow₀, map_natCast]

variable (D : GroupWeilDeligneParameter E W H deg q)

@[simp]
theorem baseChange_φ : (D.baseChange E').φ = (AlgHom.pointsBaseChange E').comp D.φ :=
  (rfl)

@[simp]
theorem baseChange_N : (D.baseChange E').N =
    tangentBaseChangeLieEquiv (Derivation.mapValue (Algebra.ofId E E') D.N) :=
  (rfl)

/-- A parameter is determined by its scalar extension. -/
theorem baseChange_injective : Function.Injective
    (baseChange E' : GroupWeilDeligneParameter E W H deg q → _) := fun D D' h ↦ by
  refine GroupWeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ AlgHom.pointsBaseChange_injective E' ?_)
    (Derivation.ext fun x ↦ (Bialgebra.CounitAlgebra.algEquivSelf E H E).injective <|
      (algebraMap E E').injective ?_)
  · exact DFunLike.congr_fun (congrArg GroupWeilDeligneParameter.φ h) w
  · have hN := Derivation.congr_fun
      (tangentBaseChangeLieEquiv.injective (congrArg GroupWeilDeligneParameter.N h)) x
    simpa only [Derivation.mapValue_apply, Bialgebra.CounitAlgebra.algEquivSelf_map,
      Algebra.ofId_apply] using congrArg (Bialgebra.CounitAlgebra.algEquivSelf E H E') hN

/-- Scalar extension preserves and reflects finiteness of the inertia image. -/
theorem finite_image_baseChange_φ_ker_iff :
    ((D.baseChange E').φ '' (deg.ker : Set W)).Finite ↔ (D.φ '' (deg.ker : Set W)).Finite := by
  rw [baseChange_φ, MonoidHom.coe_comp, Set.image_comp,
    Set.finite_image_iff (AlgHom.pointsBaseChange_injective E').injOn]

variable [SeparatelyContinuousMul W]

/-- The scalar extension of the image of a parameter under a morphism of affine groups is the image
of its scalar extension under the base change of the morphism. -/
theorem baseChange_map {H' : Type*} [CommRing H'] [HopfAlgebra E H'] (f : H' →ₐc[E] H) :
    (D.map f).baseChange E' =
      (D.baseChange E').map (Bialgebra.TensorProduct.map (BialgHom.id E' E') f) :=
  GroupWeilDeligneParameter.ext
    (MonoidHom.ext fun w ↦ by
      rw [baseChange_φ, map_φ, baseChange_φ, MonoidHom.comp_apply, MonoidHom.comp_apply, map_φ,
        BialgHom.mapDomain_pointsBaseChange]) <| by
    rw [baseChange_N, map_N, map_N, baseChange_N, Derivation.mapValue_derivationComp,
      BialgHom.tangentBaseChangeLieEquiv_derivationComp]

/-- The scalar extension of a conjugate is the conjugate of the scalar extension. -/
theorem baseChange_conj (g : WithConv (H →ₐ[E] E)) :
    (D.conj g).baseChange E' = (D.baseChange E').conj (AlgHom.pointsBaseChange E' g) :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) <| by
    rw [baseChange_N, conj_N, conj_N, baseChange_N, Derivation.adDerivation_pointsBaseChange]

/-- The scalar extension of a central twist is the twist of the scalar extension by the image of the
twisting homomorphism in the centre of the base change. -/
theorem baseChange_centralTwist (z : W →* HopfAlgebra.center E H E) (hz : IsOpen (z.ker : Set W)) :
    (D.centralTwist z hz).baseChange E' =
      (D.baseChange E').centralTwist ((HopfAlgebra.centerPointsBaseChange E').comp z) (by
        rwa [MonoidHom.ker_comp_of_injective _ _
          (HopfAlgebra.centerPointsBaseChange_injective E')]) :=
  GroupWeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by simp) <| by
    rw [baseChange_N, centralTwist_N, centralTwist_N, baseChange_N]

/-- **Composition with representations commutes with scalar extension**: the composite of the scalar
extension of `D` with the base change of a representation `M` is the scalar extension of the
composite of `D` with `M`. -/
@[simp]
theorem algebraicComp_baseChange (M : Type*) [AddCommGroup M] [Module E M] [Comodule E H M]
    [FiniteDimensional E M] :
    letI := Comodule.baseChange (R := E) (H := H) (M := M) E'
    (D.baseChange E').algebraicComp (E' ⊗[E] M) = (D.algebraicComp M).baseChange E' := by
  let _ := Comodule.baseChange (R := E) (H := H) (M := M) E'
  refine WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ ?_) ?_
  · rw [algebraicComp_r, baseChange_φ, MonoidHom.comp_apply,
      basePointsRepresentation_pointsBaseChange, WeilDeligneParameter.baseChange_r,
      Representation.baseChange_apply, algebraicComp_r]
  · rw [algebraicComp_N, baseChange_N, differential_tangentBaseChangeLieEquiv_mapValue,
      WeilDeligneParameter.baseChange_N, algebraicComp_N]

end Basic

/-! ### Weights -/

section Weights

variable {E : Type u} {E' : Type v} {W H : Type*} [Field E] [Algebra ℚ E] [Field E'] [Algebra ℚ E']
  [Algebra E E'] [Group W] [TopologicalSpace W] [CommRing H] [HopfAlgebra E H]
  {deg : W →* Multiplicative ℤ} {q : ℕ} {D : GroupWeilDeligneParameter E W H deg q}

/-- **Geometricity is invariant under scalar extension**, in particular under transport along an
isomorphism of coefficient fields. -/
theorem isGeometricHom_baseChange_φ_iff {q' : ℝ} :
    HopfAlgebra.IsGeometricHom (D.baseChange E').φ q' ↔ HopfAlgebra.IsGeometricHom D.φ q' := by
  rw [baseChange_φ, HopfAlgebra.isGeometricHom_pointsBaseChange_comp_iff]

variable [SeparatelyContinuousMul W]

/-- **Scalar extension preserves weights**: the weights of `w` on the composite of the scalar
extension of `D` with the base change of a representation `M` are its weights on the composite of
`D` with `M`. -/
theorem weightMultiset_algebraicComp_baseChange_r (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] (q' : ℝ) (w : W) :
    letI := Comodule.baseChange (R := E) (H := H) (M := M) E'
    weightMultiset q' (((D.baseChange E').algebraicComp (E' ⊗[E] M)).r w) =
      weightMultiset q' ((D.algebraicComp M).r w) := by
  rw [algebraicComp_baseChange, WeilDeligneParameter.baseChange_r, Representation.baseChange_apply,
    weightMultiset_baseChange]

/-- The composite of a scalar extension with a base-changed representation is pure of the same
weights as the original composite. -/
theorem isPure_algebraicComp_baseChange_iff (M : Type*) [AddCommGroup M] [Module E M]
    [Comodule E H M] [FiniteDimensional E M] {n : ℤ} :
    letI := Comodule.baseChange (R := E) (H := H) (M := M) E'
    ((D.baseChange E').algebraicComp (E' ⊗[E] M)).IsPure n ↔ (D.algebraicComp M).IsPure n := by
  rw [algebraicComp_baseChange, WeilDeligneParameter.isPure_baseChange_iff]

/-- For a pure parameter `D`, the composite of its scalar extension with any representation `M` of
the base-changed group is a quotient of a parameter pure of weight `0`: the representation `M` is a
quotient of a base-changed one. -/
private theorem IsPure.exists_hom_surjective_algebraicComp_baseChange (h : D.IsPure) (M : Type w)
    [AddCommGroup M] [Module E' M] [Comodule E' (E' ⊗[E] H) M] [FiniteDimensional E' M] :
    ∃ (V : Type (max v w)) (_ : AddCommGroup V) (_ : Module E' V) (_ : FiniteDimensional E' V)
      (D₁ : WeilDeligneParameter E' W V deg q) (p : D₁.Hom ((D.baseChange E').algebraicComp M)),
      D₁.IsPure 0 ∧ Function.Surjective p := by
  let _ : Module E M := Module.compHom M (algebraMap E E')
  have : IsScalarTower E E' M := IsScalarTower.of_algebraMap_smul fun _ _ ↦ rfl
  let _ := Comodule.restrictScalars (R := E) (A := E') (C := H) (M := M)
  obtain ⟨V, hV, p, hp, -⟩ := exists_finite_subcomodule_surjective_baseChange E M (A := E') (H := H)
  have : FiniteDimensional E V := hV
  let _ := Comodule.baseChange (R := E) (H := H) (M := V) E'
  exact ⟨E' ⊗[E] V, inferInstance, inferInstance, inferInstance, _,
    (D.baseChange E').algebraicCompMap p,
    (isPure_algebraicComp_baseChange_iff V).2 (h.isPure_algebraicComp V),
    by rwa [funext ((D.baseChange E').algebraicCompMap_apply p)]⟩

/-- **Purity is invariant under scalar extension**, in particular under transport along an
isomorphism of coefficient fields: a parameter with values in `G` is pure exactly when its scalar
extension to `E'` is. The group `G` need not be linearly reductive. -/
@[simp]
theorem isPure_baseChange_iff : (D.baseChange E').IsPure ↔ D.IsPure := by
  refine ⟨fun h ↦ isPure_iff_forall_comodule.2 fun M _ _ _ _ ↦ ?_,
    fun h ↦ isPure_iff_forall_comodule.2 fun M _ _ _ _ ↦ ?_⟩
  · let _ := Comodule.baseChange (R := E) (H := H) (M := M) E'
    exact (isPure_algebraicComp_baseChange_iff M).1 (h.isPure_algebraicComp (E' ⊗[E] M))
  · -- Both `M` and its dual are quotients of pure parameters, so `M` also embeds in a pure one.
    let _ : Comodule E' (E' ⊗[E] H) (Module.Dual E' M) := Comodule.dual _ _ _
    obtain ⟨V₁, _, _, _, D₁, p, hD₁, hp⟩ :=
      h.exists_hom_surjective_algebraicComp_baseChange (E' := E') M
    have hdual := h.exists_hom_surjective_algebraicComp_baseChange (E' := E') (Module.Dual E' M)
    rw [algebraicComp_dual] at hdual
    obtain ⟨V₂, _, _, _, D₂, r, hD₂, hr⟩ := hdual
    refine hD₁.of_surjective_of_injective (D₂ := D₂.dual) (by simpa using hD₂) p hp
      (r.dual.comp ((D.baseChange E').algebraicComp M).dualDualIso.toHom) fun x y hxy ↦ ?_
    refine (Module.evalEquiv E' M).injective
      (LinearMap.dualMap_injective_of_surjective (f := r.toLinearMap) hr ?_)
    simpa [LinearMap.dualMap_apply'] using hxy

end Weights

/-! ### The adjoint composite -/

section Adjoint

attribute [local instance] Derivation.adjointComodule

variable {E H : Type u} {W : Type*} [Field E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H]
  [Module.Finite E (Bialgebra.CotangentSpace E H)] {deg : W →* Multiplicative ℤ} {q : ℕ}
  (E' : Type u) [Field E'] [Algebra E E'] (D : GroupWeilDeligneParameter E W H deg q)

/-- **The adjoint composite commutes with scalar extension**: the identification of `E' ⊗ Lie G`
with the Lie algebra of the base change of `G` is an isomorphism from the scalar extension of the
adjoint composite of `D` to the adjoint composite of the scalar extension of `D`. -/
def baseChangeAdjointCompIso :
    WeilDeligneParameter.Iso (D.adjointComp.baseChange E') (D.baseChange E').adjointComp :=
  let _ := Comodule.baseChange (R := E) (H := H)
    (M := Module.Dual E (Bialgebra.CotangentSpace E H)) E'
  let f := (D.baseChange E').algebraicCompMap
    { toLinearMap := (Derivation.cotangentDualBaseChangeEquiv E E' H).toLinearMap
      map_coact := Derivation.map_coact_cotangentDualBaseChangeEquiv }
  have hf : f.toLinearMap = (Derivation.cotangentDualBaseChangeEquiv E E' H).toLinearMap :=
    LinearMap.ext fun x ↦ algebraicCompMap_apply _ _ x
  { toLinearEquiv := Derivation.cotangentDualBaseChangeEquiv E E' H
    isIntertwining' w := by
      rw [adjointComp_def, adjointComp_def, ← algebraicComp_baseChange]
      exact hf ▸ f.comp_r w
    comp_N := by
      rw [adjointComp_def, adjointComp_def, ← algebraicComp_baseChange]
      exact hf ▸ f.comp_N }

@[simp]
theorem baseChangeAdjointCompIso_apply
    (x : E' ⊗[E] Module.Dual E (Bialgebra.CotangentSpace E H)) :
    D.baseChangeAdjointCompIso E' x = Derivation.cotangentDualBaseChangeEquiv E E' H x :=
  (rfl)

@[simp]
theorem baseChangeAdjointCompIso_symm_apply
    (x : Module.Dual E' (Bialgebra.CotangentSpace E' (E' ⊗[E] H))) :
    (D.baseChangeAdjointCompIso E').symm x =
      (Derivation.cotangentDualBaseChangeEquiv E E' H).symm x := by
  rw [LinearEquiv.eq_symm_apply, ← D.baseChangeAdjointCompIso_apply E',
    WeilDeligneParameter.Iso.apply_symm_apply]

variable {E' D}

/-- **Purity of the adjoint composite is invariant under scalar extension.** This is the
condition that is relevant for a group with a central torus, where purity of the parameter itself
also restricts its values in the centre. -/
@[simp]
theorem isPure_adjointComp_baseChange_iff [Algebra ℚ E] [Algebra ℚ E'] {n : ℤ} :
    (D.baseChange E').adjointComp.IsPure n ↔ D.adjointComp.IsPure n := by
  rw [← (D.baseChangeAdjointCompIso E').isPure_iff, WeilDeligneParameter.isPure_baseChange_iff]

end Adjoint

end TauCeti.GroupWeilDeligneParameter
