/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.LinearAlgebra.ExteriorPower.Basic
public import TauCeti.RepresentationTheory.ExteriorPower
public import TauCeti.Topology.VectorBundle.SpinStructure.Spinor
import TauCeti.Analysis.Normed.Module.FiniteDimension.ContinuousSMul
import TauCeti.RepresentationTheory.Continuous.ExteriorPower

/-!
# The bundle of two-vectors of a `Spinᶜ` structure of rank four

Let `s` be a `Spinᶜ` structure of rank four on a real vector bundle `E → X` with fibre inner
products, with principal `Spinᶜ(4)`-bundle `P`, and fix a model oriented four-space `V` with an
orthonormal basis `b`. `Spinᶜ(4)` acts on `V` by its rotation `π(g)`, read through `b`
(`TauCeti.SpinCStructure.vectorRepresentation`), and hence on the two-vectors `⋀² V` by `⋀² π(g)`,
the second exterior power of this representation. This file constructs the associated real vector
bundle

`Λ²_s = P ×_{Spinᶜ(4)} ⋀² V`

(`TauCeti.SpinCStructure.twoFormBundle`) and identifies each of its fibres with the two-vectors of
the corresponding fibre of `E`:

`⋀² (E x) ≃ Λ²_s x`,  `α ↦ [p, ⋀² κ_p α]`

(`TauCeti.SpinCStructure.twoFormEquiv`), where `κ_p : E x ≃ V` is the linear isometry of a point
`p` of `P` over `x` (`TauCeti.OrthonormalFrameLift.vectorFrame`). The class does not depend on `p`
(`TauCeti.SpinCStructure.twoFormEquiv_apply`): changing `p` to `p • g` replaces `κ_p` by
`π(g)⁻¹ κ_p`, and `[p • g, v] = [p, g • v]`.

The vector-bundle structure is that of the associated bundle `Λ²_s`, with its local
trivializations, and `twoFormEquiv` identifies each of its fibres with `⋀² (E x)`. This is the
structure in which maps on two-forms built from the frames of `s`, such as the Clifford map
`α ↦ C(iα)` on the positive half-spinors, have constant coefficients in the associated charts.
Its fibres carry the inner product of `⋀² V`, which the rotations preserve
(`TauCeti.SpinCStructure.TwoFormModel.inner_smul_smul`), and `twoFormEquiv` is an isometry for the
inner product of two-vectors of `E x` (`TauCeti.SpinCStructure.inner_twoFormEquiv_twoFormEquiv`).
An equivalence `φ : s ≃ t` of `Spinᶜ` structures on `E` keeps the frames of `E`, so the
isomorphism `[p, α] ↦ [φ p, α]` it induces on bundles of two-vectors is compatible with these
identifications (`TauCeti.OrthonormalFrameLift.Equiv.associatedContinuousLinearEquiv_twoFormEquiv`).

## Main definitions

* `TauCeti.SpinCStructure.vectorRepresentation hQ b`: the rotation representation of `Spinᶜ(4)` on
  `V`, which acts by isometries (`TauCeti.SpinCStructure.vectorRepresentationIsometryEquiv`) and is
  continuous on each vector (`TauCeti.SpinCStructure.continuous_vectorRepresentation_apply`).
* `TauCeti.SpinCStructure.TwoFormModel hQ b`: the two-vectors `⋀² V` with the action of
  `Spinᶜ(4)` through its rotation of `V`.
* `TauCeti.SpinCStructure.twoFormBundle`: the associated bundle `P ×_{Spinᶜ(4)} ⋀² V`.
* `TauCeti.SpinCStructure.twoFormEquiv`: the identification `⋀² (E x) ≃ Λ²_s x`.

## Main results

* `TauCeti.SpinCStructure.TwoFormModel.toExteriorPower_smul`: `g` acts on the model two-vectors
  by `⋀² π(g)`.
* `TauCeti.SpinCStructure.vectorRepresentation_chargeConj`,
  `TauCeti.SpinCStructure.TwoFormModel.chargeConj_smul`: `g` and its charge conjugate have the same
  rotation, so they act in the same way on the model two-vectors.
* `TauCeti.SpinCStructure.twoFormEquiv_apply`: `α ↦ [p, ⋀² κ_p α]` in every frame `p`.
* `TauCeti.OrthonormalFrameLift.Equiv.associatedContinuousLinearEquiv_twoFormEquiv`: equivalences
  of `Spinᶜ` structures preserve the identification `⋀² (E x) ≃ Λ²_s x`.

## References

* H. B. Lawson and M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989,
  Chapter II, §3 and Appendix D.
* I. Kolář, P. W. Michor, J. Slovák, *Natural Operations in Differential Geometry*, Springer,
  1993, §10.7.
-/

public section

noncomputable section

open Bundle MulOpposite Module TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

namespace TauCeti.SpinCStructure

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (hQ : ∀ v, Q v = -‖v‖ ^ 2) (b : OrthonormalBasis (Fin 4) ℝ V)

/-- The dimension `Fact` makes the model four-space finite-dimensional. -/
local instance finiteDimensional_twoFormSpace : FiniteDimensional ℝ V :=
  .of_fact_finrank_eq_succ 3

/-- The rotation of `V` by `g ∈ Spinᶜ(4)`, read through the orthonormal basis `b`: the rotation
of the corresponding element of the `Spinᶜ` group of `Q`. -/
local notation "rot" g => ((spinCGroup.toSpecialOrthogonal Q (b.ne_zero_of_neg_norm_sq hQ)
  (b.realSpinCGroupHom hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g) : V ≃ₗ[ℝ] V))

/-- The **vector representation** `g ↦ π(g)` of `Spinᶜ(4)` on the model four-space `V`: the
rotation of the corresponding element of the `Spinᶜ` group of `Q`, compared with the coordinate
group through the orthonormal basis `b`. -/
def vectorRepresentation : Representation ℝ SpinC V :=
  LinearEquiv.automorphismGroup.toLinearMapMonoidHom.comp
    ((QuadraticMap.specialOrthogonalGroup Q).subtype.comp
      ((spinCGroup.toSpecialOrthogonal Q (b.ne_zero_of_neg_norm_sq hQ)).comp
        (b.realSpinCGroupHom hQ hpos (b.ne_zero_of_neg_norm_sq hQ))))

omit [Fact (finrank ℝ V = 4)] in
/-- The vector representation acts by the rotation `π(g)`. -/
theorem vectorRepresentation_apply (g : SpinC) :
    vectorRepresentation hQ b g = (rot g).toLinearMap :=
  (rfl)

omit [Fact (finrank ℝ V = 4)] in
/-- The rotation `π(g)` of `V` by an element of `Spinᶜ(4)` preserves norms. -/
@[simp]
theorem norm_vectorRepresentation_apply (g : SpinC) (v : V) :
    ‖vectorRepresentation hQ b g v‖ = ‖v‖ := by
  -- The rotation lies in the orthogonal group of `Q`, and `Q v = -‖v‖²`.
  have h := QuadraticMap.mem_orthogonalGroup_iff.mp
    (QuadraticMap.mem_specialOrthogonalGroup_iff.mp
      (spinCGroup.toSpecialOrthogonal Q (b.ne_zero_of_neg_norm_sq hQ)
        (b.realSpinCGroupHom hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g)).property).1 v
  rw [hQ, hQ, neg_inj] at h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h

omit [Fact (finrank ℝ V = 4)] in
/-- Rotating a fixed vector of `V` by `π(g)` is continuous in `g ∈ Spinᶜ(4)`. -/
@[fun_prop]
theorem continuous_vectorRepresentation_apply (v : V) :
    Continuous fun g : SpinC ↦ vectorRepresentation hQ b g v := by
  -- Read `v` in the coordinates of `b`, where the rotation is that of the coordinate group.
  obtain ⟨u, rfl⟩ := (b.negRealCliffordFormIsometryEquiv hQ).surjective v
  refine Continuous.congr ?_ fun g ↦ (b.toSpecialOrthogonal_realSpinCGroupHom_apply hQ hpos
    (b.ne_zero_of_neg_norm_sq hQ) g u).symm
  exact (LinearMap.continuous_of_finiteDimensional
    (b.negRealCliffordFormIsometryEquiv hQ).toLinearEquiv.toLinearMap).comp
      (spinCGroup.continuous_toSpecialOrthogonal_apply u)

omit [Fact (finrank ℝ V = 4)] in
/-- **Charge conjugation covers the identity rotation** of the model four-space: `χ g` and `g` have
the same vector representation. -/
@[simp]
theorem vectorRepresentation_chargeConj (g : SpinC) :
    vectorRepresentation hQ b (spinCGroup.chargeConj (realCliffordForm 4 0) hpos g) =
      vectorRepresentation hQ b g := by
  rw [vectorRepresentation_apply, vectorRepresentation_apply,
    OrthonormalBasis.realSpinCGroupHom_chargeConj, spinCGroup.toSpecialOrthogonal_chargeConj]

/-- The rotation `π(g)` of `V` by `g ∈ Spinᶜ(4)`, as a linear isometry equivalence. -/
def vectorRepresentationIsometryEquiv (g : SpinC) : V ≃ₗᵢ[ℝ] V :=
  { (rot g) with norm_map' := norm_vectorRepresentation_apply hQ b g }

omit [Fact (finrank ℝ V = 4)] in
/-- The linear isometry equivalence `π(g)` is the vector representation of `g`. -/
@[simp]
theorem coe_vectorRepresentationIsometryEquiv (g : SpinC) :
    ⇑(vectorRepresentationIsometryEquiv hQ b g) = vectorRepresentation hQ b g :=
  (rfl)

omit [Fact (finrank ℝ V = 4)] in
/-- The linear map underlying the linear isometry equivalence `π(g)` is the vector
representation of `g`. -/
theorem vectorRepresentationIsometryEquiv_toLinearMap (g : SpinC) :
    (vectorRepresentationIsometryEquiv hQ b g).toLinearMap = vectorRepresentation hQ b g :=
  (rfl)

/-- **The rotations preserve orientations**: `π(g)` has determinant one, so it maps every
orientation of `V` to itself. -/
theorem orientation_map_vectorRepresentationIsometryEquiv (o : Orientation ℝ V (Fin 4))
    (g : SpinC) :
    o.map (Fin 4) (vectorRepresentationIsometryEquiv hQ b g).toLinearEquiv = o := by
  have hφ : ((vectorRepresentationIsometryEquiv hQ b g).toLinearEquiv : V →ₗ[ℝ] V) =
      vectorRepresentation hQ b g :=
    vectorRepresentationIsometryEquiv_toLinearMap hQ b g
  rw [Orientation.map_eq_iff_det_pos _ _ (by simp [Fact.out (p := finrank ℝ V = 4)]), hφ,
    vectorRepresentation_apply, ← LinearEquiv.coe_det,
    QuadraticMap.det_coe_specialOrthogonalGroup]
  exact one_pos

/-- **The model two-vectors** `⋀² V`, as a type on which `Spinᶜ(4)` acts through its rotation of
`V`, compared with the coordinate group through the orthonormal basis `b`: `g` acts by `⋀² π(g)`
(`TauCeti.SpinCStructure.TwoFormModel.toExteriorPower_smul`). The form `Q v = -‖v‖²` is recorded
so that the rotation is defined. -/
@[expose] def TwoFormModel (_hQ : ∀ v, Q v = -‖v‖ ^ 2) (_b : OrthonormalBasis (Fin 4) ℝ V) :
    Type _ :=
  ⋀[ℝ]^2 V

namespace TwoFormModel

instance instNormedAddCommGroup : NormedAddCommGroup (TwoFormModel hQ b) :=
  inferInstanceAs (NormedAddCommGroup (⋀[ℝ]^2 V))

instance instInnerProductSpace : InnerProductSpace ℝ (TwoFormModel hQ b) :=
  inferInstanceAs (InnerProductSpace ℝ (⋀[ℝ]^2 V))

instance instFiniteDimensional : FiniteDimensional ℝ (TwoFormModel hQ b) :=
  inferInstanceAs (FiniteDimensional ℝ (⋀[ℝ]^2 V))

/-- `Spinᶜ(4)` acts on the model two-vectors by `⋀² π(g)`: the second exterior power of its
rotation representation on `V`. -/
instance instDistribMulAction : DistribMulAction SpinC (TwoFormModel hQ b) :=
  DistribMulAction.compHom (⋀[ℝ]^2 V) ((vectorRepresentation hQ b).exteriorPower 2)

variable {hQ b}

/-- The model two-vectors as two-vectors of `V`. -/
def toExteriorPower : TwoFormModel hQ b ≃ₗᵢ[ℝ] ⋀[ℝ]^2 V :=
  LinearIsometryEquiv.refl ℝ _

/-- `g ∈ Spinᶜ(4)` acts on the model two-vectors by `⋀² π(g)`. -/
@[simp]
theorem toExteriorPower_smul (g : SpinC) (α : TwoFormModel hQ b) :
    toExteriorPower (g • α) =
      exteriorPower.map 2 (vectorRepresentation hQ b g) (toExteriorPower α) := by
  rw [← Representation.exteriorPower_apply]
  -- `g` acts on the model through `DistribMulAction.compHom` of this representation.
  rfl

/-- **Charge conjugation acts trivially on two-vectors**: `χ g` and `g` act in the same way on the
model two-vectors. -/
@[simp]
theorem chargeConj_smul (g : SpinC) (α : TwoFormModel hQ b) :
    spinCGroup.chargeConj (realCliffordForm 4 0) hpos g • α = g • α :=
  toExteriorPower.injective (by
    rw [toExteriorPower_smul, toExteriorPower_smul, vectorRepresentation_chargeConj])

instance instSMulCommClass : SMulCommClass SpinC ℝ (TwoFormModel hQ b) where
  smul_comm g c α := toExteriorPower.injective (by
    simp only [toExteriorPower_smul, map_smul])

/-- `g ∈ Spinᶜ(4)` acts on the model two-vectors by `⋀² π(g)`, and `π(g)` is a linear isometry, so
the action preserves the inner product. -/
theorem inner_smul_smul (g : SpinC) (α β : TwoFormModel hQ b) :
    ⟪g • α, g • β⟫_ℝ = ⟪α, β⟫_ℝ := by
  have h : ⟪exteriorPower.map 2 (vectorRepresentation hQ b g) (toExteriorPower α),
      exteriorPower.map 2 (vectorRepresentation hQ b g) (toExteriorPower β)⟫_ℝ =
        ⟪toExteriorPower α, toExteriorPower β⟫_ℝ :=
    exteriorPower.inner_map_map (vectorRepresentationIsometryEquiv hQ b g).toLinearIsometry _ _
  rwa [← toExteriorPower_smul, ← toExteriorPower_smul, LinearIsometryEquiv.inner_map_map,
    LinearIsometryEquiv.inner_map_map] at h

instance instIsIsometricSMul : IsIsometricSMul SpinC (TwoFormModel hQ b) where
  isometry_smul g := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ g)
    fun α ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, norm_eq_sqrt_real_inner, norm_eq_sqrt_real_inner,
        inner_smul_smul]

instance instContinuousSMul : ContinuousSMul SpinC (TwoFormModel hQ b) := by
  refine continuousSMul_of_continuous_smul_apply ℝ fun α ↦ ?_
  -- `g • α` is `⋀² π(g) α` read through the isometry `toExteriorPower`, where `⋀² V` carries
  -- the topology of its norm rather than that of a subspace of the exterior algebra.
  let : TopologicalSpace (⋀[ℝ]^2 V) := UniformSpace.toTopologicalSpace
  have : IsModuleTopology ℝ V := isModuleTopologyOfFiniteDimensional
  refine ((toExteriorPower (hQ := hQ) (b := b)).symm.continuous.comp
    ((vectorRepresentation hQ b).continuous_exteriorPower_apply
      (continuous_vectorRepresentation_apply hQ b) 2 (toExteriorPower α))).congr fun g ↦ ?_
  rw [Function.comp_apply, Representation.exteriorPower_apply, ← toExteriorPower_smul,
    LinearIsometryEquiv.symm_apply_apply]

end TwoFormModel

variable {hQ b}

omit [Fact (finrank ℝ V = 4)] in
variable (hQ) in
/-- **Changing the frame rotates the two-vector frame**: `⋀² κ_p = ⋀² π(g) ∘ ⋀² κ_{p • g}`, so the
two-vector frame of `p • g` is that of `p` followed by `⋀² π(g)⁻¹`. -/
theorem map_vectorFrame_eq_comp {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
    [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
    [∀ x, InnerProductSpace ℝ (E x)] (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (g : SpinC) :
    exteriorPower.map 2 (s.vectorFrame b p).toLinearMap =
      exteriorPower.map 2 (vectorRepresentation hQ b g) ∘ₗ
        exteriorPower.map 2 (s.vectorFrame b (op g • p)).toLinearMap := by
  rw [vectorRepresentation_apply, ← exteriorPower.map_comp]
  congr 1
  ext v
  exact vectorFrame_eq_toSpecialOrthogonal_vectorFrame_smul s p g v

/-! ### The bundle of two-vectors -/

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]

variable (hQ b) in
/-- The **bundle of two-vectors** `Λ²_s = P ×_{Spinᶜ(4)} ⋀² V` of a `Spinᶜ` structure of rank
four: the real vector bundle associated to its principal `Spinᶜ(4)`-bundle by the action of
`Spinᶜ(4)` on `⋀² V` through its rotation of `V`. Its fibre over `x` is identified with `⋀² (E x)`
by `TauCeti.SpinCStructure.twoFormEquiv`. -/
abbrev twoFormBundle (s : SpinCStructure F E 4) : X → Type _ :=
  AssociatedBundle SpinC s.P (TwoFormModel hQ b)

open TwoFormModel in
variable (hQ b) in
/-- **The two-vectors of `E` as the bundle of two-vectors**: the linear isomorphism
`⋀² (E x) ≃ Λ²_s x`, which in every frame `p` over `x` sends `α` to the class `[p, ⋀² κ_p α]`
(`TauCeti.SpinCStructure.twoFormEquiv_apply`). It is defined in a chosen frame. -/
def twoFormEquiv (s : SpinCStructure F E 4) (x : X) :
    ⋀[ℝ]^2 (E x) ≃ₗ[ℝ] s.twoFormBundle hQ b x :=
  let p : s.P x := Classical.arbitrary _
  ((s.vectorFrame b p).toLinearEquiv.exteriorPower 2).trans
    ((toExteriorPower (hQ := hQ) (b := b)).symm.toLinearEquiv.trans
      (AssociatedBundle.mkContinuousLinearEquiv ℝ SpinC p).toLinearEquiv)

open TwoFormModel in
/-- **The two-vectors in a frame**: `α ↦ [p, ⋀² κ_p α]` for every point `p` of the principal
bundle over `x`. -/
theorem twoFormEquiv_apply (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : ⋀[ℝ]^2 (E x)) :
    s.twoFormEquiv hQ b x α = AssociatedBundle.mk SpinC p
      ((toExteriorPower (hQ := hQ) (b := b)).symm
        (exteriorPower.map 2 (s.vectorFrame b p).toLinearMap α)) := by
  simp only [twoFormEquiv, LinearEquiv.trans_apply,
    LinearIsometryEquiv.coe_toLinearEquiv, ContinuousLinearEquiv.coe_toLinearEquiv,
    AssociatedBundle.mkContinuousLinearEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  obtain ⟨g, hg⟩ : ∃ g, PrincipalBundle.division SpinC p₀ p = g := ⟨_, rfl⟩
  obtain rfl : op g • p₀ = p := hg ▸ PrincipalBundle.smul_division p₀ p
  rw [AssociatedBundle.mk_smul]
  congr 1
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [toExteriorPower_smul, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply, ← LinearEquiv.coe_toLinearMap,
    LinearEquiv.exteriorPower_toLinearMap, map_vectorFrame_eq_comp hQ s p₀ g,
    LinearMap.comp_apply]

open TwoFormModel in
/-- **The inverse in a frame**: `[p, α] ↦ ⋀² κ_p⁻¹ α` for every point `p` of the principal bundle
over `x`. -/
@[simp]
theorem twoFormEquiv_symm_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (α : TwoFormModel hQ b) :
    (s.twoFormEquiv hQ b x).symm (AssociatedBundle.mk SpinC p α) =
      exteriorPower.map 2 (s.vectorFrame b p).symm.toLinearMap (toExteriorPower α) := by
  rw [LinearEquiv.symm_apply_eq, twoFormEquiv_apply s p]
  congr 1
  apply (toExteriorPower (hQ := hQ) (b := b)).injective
  rw [LinearIsometryEquiv.apply_symm_apply, LinearIsometryEquiv.toLinearEquiv_symm,
    exteriorPower.map_map_symm]

/-- **The identification of two-vectors is an isometry**: `⋀² (E x) ≃ Λ²_s x` preserves the inner
product of two-vectors, since every `κ_p` is a linear isometry. -/
@[simp]
theorem inner_twoFormEquiv_twoFormEquiv (s : SpinCStructure F E 4) {x : X}
    [FiniteDimensional ℝ (E x)] (α β : ⋀[ℝ]^2 (E x)) :
    ⟪s.twoFormEquiv hQ b x α, s.twoFormEquiv hQ b x β⟫_ℝ = ⟪α, β⟫_ℝ := by
  let p : s.P x := Classical.arbitrary _
  rw [twoFormEquiv_apply s p, twoFormEquiv_apply s p, AssociatedBundle.inner_mk,
    LinearIsometryEquiv.inner_map_map]
  exact exteriorPower.inner_map_map (s.vectorFrame b p).toLinearIsometry α β

end TauCeti.SpinCStructure

namespace TauCeti.OrthonormalFrameLift.Equiv

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {hQ : ∀ v, Q v = -‖v‖ ^ 2} {b : OrthonormalBasis (Fin 4) ℝ V}
  {s t : SpinCStructure F E 4}

/-- **Equivalences of `Spinᶜ` structures preserve the identification of two-vectors**: the
isomorphism `[p, α] ↦ [φ p, α]` of the bundles of two-vectors induced by an equivalence `φ : s ≃ t`
(`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`) sends the class of `α ∈ ⋀² (E x)`
for `s` (`TauCeti.SpinCStructure.twoFormEquiv`) to its class for `t`. -/
@[simp]
theorem associatedContinuousLinearEquiv_twoFormEquiv (φ : s.Equiv t) (x : X)
    (α : ⋀[ℝ]^2 (E x)) :
    φ.associatedContinuousLinearEquiv ℝ (SpinCStructure.TwoFormModel hQ b) x
        (s.twoFormEquiv hQ b x α) =
      t.twoFormEquiv hQ b x α := by
  obtain ⟨p⟩ := s.nonempty_P x
  rw [SpinCStructure.twoFormEquiv_apply s p,
    PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.twoFormEquiv_apply t (φ.toEquiv x p), vectorFrame_toEquiv]

end TauCeti.OrthonormalFrameLift.Equiv
