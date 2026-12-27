/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import TauCeti.Geometry.Lie.CliffordAlgebra.SpinC.HalfSpin
public import TauCeti.Geometry.Lie.FundamentalVectorField.Character
public import TauCeti.Geometry.Lie.FundamentalVectorField.Linear
public import TauCeti.LinearAlgebra.BilinearMap.Multilinear
public import TauCeti.LinearAlgebra.Determinant.Basic
public import TauCeti.Topology.Algebra.CliffordAlgebra.Spin.SpinC.Basic
public import TauCeti.Topology.VectorBundle.Associated.Bilinear
public import TauCeti.Topology.VectorBundle.Associated.Equiv
public import TauCeti.Topology.VectorBundle.Associated.Metric
public import TauCeti.Topology.VectorBundle.Associated.Pullback
public import TauCeti.Topology.VectorBundle.SpinStructure.Basic
import Mathlib.Topology.Algebra.Module.Star
import TauCeti.Algebra.Star.Basic
import TauCeti.Algebra.Lie.ExteriorPower
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Spinor bundles and the determinant line of a `Spinᶜ` structure

Let `s` be a `Spinᶜ` structure on a real vector bundle `E → X` with fibre inner products
(`TauCeti.SpinCStructure`), with principal `Spinᶜ(n)`-bundle `P`. This file constructs the
complex vector bundles associated to `P` on which Seiberg–Witten theory is set up.

**The determinant line.** For every rank `n ≥ 1`, `Spinᶜ(n)` acts on `ℂ` through its determinant
character `[s, z] ↦ z²` (`CliffordAlgebra.spinCGroup.det`). The associated bundle
`L = P ×_{z²} ℂ` is the determinant line of `s` (`TauCeti.SpinCStructure.determinantLine`), a
Hermitian line bundle on which the central circle `[1, z]` acts with weight two. Complex
conjugation of the model (`TauCeti.SpinCStructure.DeterminantModel.conj`) intertwines the action
of `χ g` with that of `g`, for charge conjugation `χ` (`CliffordAlgebra.spinCGroup.chargeConj`).

**The half-spinor bundles.** In rank four, fix a model Hermitian Clifford module: an oriented
real inner product space `V` of dimension four with `Q v = -‖v‖²`, an orthonormal basis `b` of
`V`, and a complex inner product space `W` with a Clifford action `ρ` by skew-adjoint generators.
The half-spin representation `[s, z] ↦ z ρ(s)` of `Spinᶜ(4)` on the `ε`-eigenspace `S^ε` of the
chirality operator, compared with the coordinate group through `b`
(`Orientation.realSpinCHalfSpinSmoothHom`), is continuous and unitary, so the associated bundle
`W^ε = P ×_{Spinᶜ(4)} S^ε` (`TauCeti.SpinCStructure.halfSpinorBundle`) is a Hermitian vector bundle.
When `b` is positively oriented for `o` (`b.toBasis.orientation = o`), the bundles for `ε = 1` and
`ε = -1` are the positive and negative half-spinor bundles `W⁺` and `W⁻` for the orientation of `E`
chosen by `s`; when `b` is negatively oriented for `o`, the two labels are exchanged.
The central circle acts on them with weight one. Each point `p` of `P` over `x` is a unitary frame
`S^ε ≃ W^ε_x`, and changing `p` acts by the half-spin representation.

A conjugate-linear isometric equivalence `j : W ≃ W'` of model Hermitian Clifford modules
commuting with Clifford multiplication, such as the quaternionic structure of the spinors, restricts
to the model half-spinors (`Orientation.HalfSpinModel.conjEquiv`) and intertwines the action of `g`
with that of its charge conjugate `χ g` (`Orientation.HalfSpinModel.conjEquiv_smul`). This is the
model of charge conjugation of spinors `ψ ↦ j ψ` between the half-spinor bundles of a `Spinᶜ`
structure and of its charge conjugate.

**Clifford multiplication.** A point `p` of `P` over `x` also gives an orthonormal frame of
`E x` (`TauCeti.OrthonormalFrameLift.frameAt`), hence a linear isometry `κ_p : E x ≃ V` through
`b` (`TauCeti.SpinCStructure.vectorFrame`). Clifford multiplication `c(v) : W^ε_x → W^{ε'}_x`
by `v ∈ E x`, for `ε' = -ε` (`TauCeti.SpinCStructure.cliffordMul`), is `c(κ_p v)` in the frame
`p`. It does not depend on `p`,
because the half-spin representations intertwine Clifford multiplication with the rotation action
of `Spinᶜ(4)` on vectors, and the frames of `E` are equivariant along the same rotation. It
satisfies the Clifford relation `c(v) c(v) = -‖v‖²` and `c(v)* = -c(v)`.

**The determinant of the half-spinor bundles.** When `S^ε` has complex dimension two, a nonzero
alternating form `ω` on `S^ε` transforms under `[s, z]` by the determinant `z²` of the half-spin
representation, so the model pairing `(ψ₁, ψ₂) ↦ ω(ψ₁, ψ₂)` with values in the determinant model
(`TauCeti.SpinCStructure.halfSpinorDetPairing`) is equivariant. It descends
(`TauCeti.AssociatedBundle.bilinearMap`) to an alternating map `W^ε_x × W^ε_x → L_x`, given by `ω`
in every frame `p` (`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`), which induces a linear
isomorphism `⋀² W^ε_x ≃ L_x` (`TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`). Thus, for `b`
positively oriented for `o`, `det W⁺ ≃ L ≃ det W⁻` on every fibre, the determinant line of the
half-spinors being the square of the twisting circle.

Differentiating the equivariance of the model pairing, an element `ξ` of the Lie algebra of
`Spinᶜ(4)` acts on `S^ε` with complex trace `i Im (ι_* (d det ξ))`, where `ξ ↦ Im (ι_* (d det ξ))`
is the real weight of `det` (`ContinuousMonoidHom.groupLieAlgebraWeight`,
`TauCeti.SpinCStructure.trace_fundamentalEnd_halfSpinModel`). For a `Spinᶜ` connection this
identifies the trace of the curvature of a half-spinor bundle with the curvature of the determinant
connection.

**Equivalences of `Spinᶜ` structures.** An equivalence `φ : s ≃ t` of `Spinᶜ` structures on the
same bundle `E` (`TauCeti.OrthonormalFrameLift.Equiv`) induces the isomorphisms `[p, ψ] ↦ [φ p, ψ]`
of all associated bundles (`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`),
unitary on the half-spinors and on the determinant line
(`TauCeti.PrincipalBundle.Equiv.inner_associatedContinuousLinearEquiv`). Since `φ` keeps the frames
of `E`, it keeps the vector frames, `κ_{φ p} = κ_p`
(`TauCeti.OrthonormalFrameLift.Equiv.vectorFrame_toEquiv`). Hence the isomorphism of half-spinor
bundles intertwines Clifford multiplication, `c(v) (φ ψ) = φ (c(v) ψ)`
(`TauCeti.OrthonormalFrameLift.Equiv.cliffordMul_associatedContinuousLinearEquiv`), and the
isomorphisms of half-spinors and of determinant lines carry the determinant pairing and the
isomorphism `⋀² W^ε_x ≃ L_x` of `s` to those of `t`. So equivalent `Spinᶜ` structures have
isomorphic half-spinor bundles and determinant lines, compatibly with Clifford multiplication and
with the determinant pairing.

**Pullbacks and isometries.** The pullback `f^* s` of a `Spinᶜ` structure along a continuous map
`f : Y → X` (`TauCeti.OrthonormalFrameLift.pullback`) has the pulled-back principal bundle, so its
half-spinors and determinant line at `y` are identified with those of `s` at `f y` by
`[p, ψ] ↦ [p, ψ]`, a linear isometry (`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`). A
point of the pulled-back principal bundle has the vector frame of the same point over `f y`
(`TauCeti.SpinCStructure.vectorFrame_pullback`), so these isometries intertwine Clifford
multiplication by `v ∈ (f *ᵖ E) y = E (f y)`
(`TauCeti.SpinCStructure.cliffordMul_pullbackLinearIsometryEquiv`) and carry the determinant
pairing and the isomorphism `⋀² W^ε ≃ L` of `f^* s` to those of `s`. The transport `s.map Φ hΦ`
of `s` along fibrewise isometries `Φ x : E x ≃ E' x` (`TauCeti.OrthonormalFrameLift.map`) keeps
the principal bundle and precomposes the vector frames with `(Φ x)⁻¹`
(`TauCeti.SpinCStructure.vectorFrame_map`), so on the common half-spinor bundles its Clifford
multiplication by `Φ x v` is that of `s` by `v` (`TauCeti.SpinCStructure.cliffordMul_map`).
Together with the equivalences above, this is the naturality of the spinor bundles and of Clifford
multiplication under bundle isometries covered by an equivalence of `Spinᶜ` structures, and under
pullback, as for a product `S¹ × Y` with a `Spinᶜ` structure pulled back from `Y`.

## Main definitions

* `Orientation.HalfSpinModel o hQ b ρ hρ ε`: the eigenspace `S^ε` with its action of `Spinᶜ(4)`.
* `TauCeti.SpinCStructure.DeterminantModel n`: `ℂ` with `Spinᶜ(n)` acting by `z²`.
* `TauCeti.SpinCStructure.DeterminantModel.conj`: complex conjugation of the determinant model.
* `Orientation.HalfSpinModel.conjEquiv`: the conjugate-linear isometric isomorphism `S^ε ≃ S'^ε'`
  induced by a conjugate-linear Clifford intertwiner `j : W ≃ W'`, and
  `Orientation.HalfSpinModel.conjContinuousLinearEquiv`, the same map over the reals.
* `TauCeti.SpinCStructure.determinantLine`: the determinant line `L` of a `Spinᶜ` structure.
* `TauCeti.SpinCStructure.halfSpinorBundle`: the half-spinor bundle `W^ε` of a `Spinᶜ` structure
  of rank four.
* `TauCeti.SpinCStructure.vectorFrame`: the linear isometry `κ_p : E x ≃ V` of a frame `p`.
* `TauCeti.SpinCStructure.cliffordMul`: Clifford multiplication `E x → Hom(W^ε_x, W^{ε'}_x)`.
* `TauCeti.SpinCStructure.halfSpinorDetPairing`: an alternating form on `S^ε` as a bilinear map to
  the determinant model.
* `TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`,
  `TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`: the isomorphism `⋀² W^ε_x ≃ L_x`.

## Main results

* `Orientation.HalfSpinModel.toEigenspace_fundamentalLinearMap`: the Lie algebra of `Spinᶜ(4)`
  acts on the model half-spinors by the derivative at the identity of the half-spin representation.
* `Orientation.HalfSpinModel.smul_cliffordMul`: model Clifford multiplication is equivariant.
* `TauCeti.SpinCStructure.DeterminantModel.conj_chargeConj_smul`:
  `conj (det (χ g) w) = det g (conj w)`.
* `Orientation.HalfSpinModel.conjEquiv_smul`, `Orientation.HalfSpinModel.cliffordMul_conjEquiv`:
  `j (g • ψ) = χ(g) • j ψ` and `c(v) (j ψ) = j (c(v) ψ)` on the model half-spinors.
* `Orientation.HalfSpinModel.contDiff_conjEquiv`: `ψ ↦ j ψ` is smooth on the model half-spinors.
* `Orientation.HalfSpinModel.conjEquiv_conjEquiv`: if `j' ∘ j = -1` (for instance `j² = -1`), so
  is the composite of their restrictions.
* `TauCeti.SpinCStructure.finrank_determinantLine`: `L` is a line bundle.
* `TauCeti.SpinCStructure.mk_ofCircle_smul_determinantLine`,
  `TauCeti.SpinCStructure.mk_ofCircle_smul_halfSpinorBundle`: the central circle acts with weight
  two on `L` and weight one on `W^ε`.
* `TauCeti.SpinCStructure.cliffordMul_mk`: Clifford multiplication in every frame.
* `TauCeti.SpinCStructure.cliffordMul_cliffordMul`: the Clifford relation `c(v) c(v) = -‖v‖²`.
* `TauCeti.SpinCStructure.inner_cliffordMul_left`: `c(v)` is skew-adjoint.
* `TauCeti.SpinCStructure.norm_cliffordMul`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`.
* `TauCeti.SpinCStructure.halfSpinorFrame_cliffordMul`: read in a frame `p` as vectors of the
  model Clifford module (`TauCeti.SpinCStructure.halfSpinorFrame`), `c(v)` is model Clifford
  multiplication by `κ_p v`.
* `TauCeti.SpinCStructure.fundamentalLinearMap_determinantModel_apply`: the infinitesimal action of
  `Spinᶜ(n)` on the determinant model.
* `TauCeti.SpinCStructure.trace_fundamentalEnd_halfSpinModel`: the trace of the infinitesimal
  action of `Spinᶜ(4)` on the half-spinors.
* `TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv_ιMulti`: the isomorphism `⋀² W^ε_x ≃ L_x`
  on decomposable elements.
* `TauCeti.OrthonormalFrameLift.Equiv.cliffordMul_associatedContinuousLinearEquiv`: equivalences
  of `Spinᶜ` structures intertwine Clifford multiplication.
* `OrthonormalFrameLift.Equiv.halfSpinorDetAlternatingMap_comp_associatedContinuousLinearEquiv`,
  `OrthonormalFrameLift.Equiv.exteriorPowerHalfSpinorEquiv_map_associatedContinuousLinearEquiv`, in
  `TauCeti`: equivalences of `Spinᶜ` structures preserve the determinant of the half-spinors.
* `TauCeti.SpinCStructure.cliffordMul_pullbackLinearIsometryEquiv`: Clifford multiplication is
  natural under pullback.
* `TauCeti.SpinCStructure.halfSpinorDetAlternatingMap_comp_pullbackLinearIsometryEquiv`,
  `TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv_map_pullbackLinearIsometryEquiv`: the
  determinant of the half-spinors is natural under pullback.
* `TauCeti.SpinCStructure.cliffordMul_map`: Clifford multiplication is natural under transport
  along fibrewise isometries.

## References

* J. W. Morgan, *The Seiberg–Witten equations and applications to the topology of smooth
  four-manifolds*, Mathematical Notes 44, Princeton University Press, 1996, §3.1–3.2.
* H. B. Lawson, M.-L. Michelsohn, *Spin Geometry*, Princeton University Press, 1989, Chapter II,
  §3 and Appendix D.
-/

public section

noncomputable section

open Bundle MulOpposite Module Module.End TauCeti CliffordAlgebra TauCeti.CliffordAlgebra
open scoped InnerProductSpace

universe w

/-! ### The model half-spinors -/

namespace Orientation

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (ε : ℂ)

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- The **model half-spinors** `S^ε`: the `ε`-eigenspace of the chirality operator of a Hermitian
Clifford module `W`, as a type on which `Spinᶜ(4)` acts by the half-spin representation
`[s, z] ↦ z ρ(s)`, compared with the coordinate group through the orthonormal basis `b`
(`Orientation.realSpinCHalfSpinSmoothHom`). The form `Q v = -‖v‖²` and the skew-adjointness of the
generators are recorded so that the action is defined and unitary. -/
@[expose] def HalfSpinModel (_hQ : ∀ v, Q v = -‖v‖ ^ 2) (_b : OrthonormalBasis (Fin 4) ℝ V)
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (_hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (ε : ℂ) : Type _ :=
  eigenspace (ρ (chirality Q o)) ε

namespace HalfSpinModel

instance instNormedAddCommGroup : NormedAddCommGroup (HalfSpinModel o hQ b ρ hρ ε) :=
  inferInstanceAs (NormedAddCommGroup (eigenspace (ρ (chirality Q o)) ε))

instance instInnerProductSpace : InnerProductSpace ℂ (HalfSpinModel o hQ b ρ hρ ε) :=
  inferInstanceAs (InnerProductSpace ℂ (eigenspace (ρ (chirality Q o)) ε))

instance instFiniteDimensional : FiniteDimensional ℂ (HalfSpinModel o hQ b ρ hρ ε) :=
  inferInstanceAs (FiniteDimensional ℂ (eigenspace (ρ (chirality Q o)) ε))

/-- `Spinᶜ(4)` acts on the model half-spinors through the half-spin representation. -/
instance instDistribMulAction : DistribMulAction SpinC (HalfSpinModel o hQ b ρ hρ ε) :=
  DistribMulAction.compHom (eigenspace (ρ (chirality Q o)) ε)
    (realSpinCHalfSpinSmoothHom o hQ b ρ ε).toMonoidHom

variable {o hQ b ρ hρ ε}

/-- The model half-spinors as elements of the `ε`-eigenspace of the chirality operator. -/
def toEigenspace : HalfSpinModel o hQ b ρ hρ ε ≃ₗᵢ[ℂ] eigenspace (ρ (chirality Q o)) ε :=
  LinearIsometryEquiv.refl ℂ _

/-- `[s, z]` acts on `S^ε` by the half-spin representation `z ρ(s)`. -/
@[simp]
theorem toEigenspace_smul (x : SpinC) (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    toEigenspace (x • ψ) = realSpinCHalfSpinSmoothHom o hQ b ρ ε x (toEigenspace ψ) :=
  (rfl)

/-- The central circle acts on the model half-spinors with weight one. -/
@[simp]
theorem ofCircle_smul (z : Circle) (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    spinCGroup.ofCircle _ hpos z • ψ = (z : ℂ) • ψ :=
  toEigenspace.injective (by
    rw [toEigenspace_smul, realSpinCHalfSpinSmoothHom_ofCircle, smul_apply,
      one_apply_eq_self, map_smul])

instance instSMulCommClass : SMulCommClass SpinC ℂ (HalfSpinModel o hQ b ρ hρ ε) where
  smul_comm x c ψ := (realSpinCHalfSpinSmoothHom o hQ b ρ ε x).map_smul c (toEigenspace ψ)

/-- The half-spin action commutes with real scalars, so the half-spinor bundles are real vector
bundles. -/
instance instSMulCommClassReal : SMulCommClass SpinC ℝ (HalfSpinModel o hQ b ρ hρ ε) where
  smul_comm x c ψ := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

instance instContinuousSMul : ContinuousSMul SpinC (HalfSpinModel o hQ b ρ hρ ε) :=
  ⟨(contMDiff_realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε).continuous⟩

open scoped Manifold ContDiff in
/-- `Spinᶜ(4)` acts smoothly on the model half-spinors, so a connection form on a principal
`Spinᶜ(4)`-bundle induces a covariant derivative on the half-spinor bundles. -/
instance instContMDiffSMul :
    ContMDiffSMul (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1)) 𝓘(ℝ, HalfSpinModel o hQ b ρ hρ ε) ∞
      SpinC (HalfSpinModel o hQ b ρ hρ ε) :=
  ⟨contMDiff_realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε⟩

open scoped Manifold in
/-- **The infinitesimal half-spin representation.** An element `X` of the Lie algebra of
`Spinᶜ(4)` acts on the model half-spinors (`TauCeti.fundamentalLinearMap`) by the derivative at the
identity of the half-spin representation `Orientation.realSpinCHalfSpinSmoothHom`, applied to the
underlying eigenvector: the infinitesimal form of `Orientation.HalfSpinModel.toEigenspace_smul`. -/
theorem toEigenspace_fundamentalLinearMap
    (X : GroupLieAlgebra (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1)) SpinC)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    toEigenspace (fundamentalLinearMap (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1)) SpinC
        (HalfSpinModel o hQ b ρ hρ ε) X ψ) =
      mvfderiv (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1)) (realSpinCHalfSpinSmoothHom o hQ b ρ ε) 1 X
        (toEigenspace ψ) := by
  have hR : MDifferentiableAt (𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1))
      𝓘(ℝ, eigenspace (ρ (chirality Q o)) ε →L[ℂ] eigenspace (ρ (chirality Q o)) ε)
      (realSpinCHalfSpinSmoothHom o hQ b ρ ε) 1 :=
    (realSpinCHalfSpinSmoothHom o hQ b ρ ε).contMDiff_toFun.mdifferentiableAt (by simp)
  have horbit := (ContMDiffSMul.contMDiff_smul_const (I := 𝓘(ℝ, realSpinLieModel 4).prod (𝓡 1))
    (I' := 𝓘(ℝ, HalfSpinModel o hQ b ρ hρ ε)) (n := 1) ψ).mdifferentiableAt one_ne_zero
      (x := (1 : SpinC))
  let L : HalfSpinModel o hQ b ρ hρ ε →L[ℝ] eigenspace (ρ (chirality Q o)) ε :=
    ((toEigenspace (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)
      (ε := ε)).toContinuousLinearEquiv : HalfSpinModel o hQ b ρ hρ ε →L[ℂ] _).restrictScalars ℝ
  let E : (eigenspace (ρ (chirality Q o)) ε →L[ℂ] eigenspace (ρ (chirality Q o)) ε) →L[ℝ]
      eigenspace (ρ (chirality Q o)) ε :=
    (ContinuousLinearMap.apply ℂ _ (toEigenspace ψ)).restrictScalars ℝ
  -- Through `toEigenspace`, the orbit map of `ψ` is the half-spin representation applied to `ψ`.
  have h₁ := L.mvfderiv_comp_apply horbit X
  have hcomp : L ∘ (fun g : SpinC ↦ g • ψ) = E ∘ realSpinCHalfSpinSmoothHom o hQ b ρ ε :=
    funext fun g ↦ toEigenspace_smul g ψ
  rw [hcomp, E.mvfderiv_comp_apply hR X] at h₁
  simp only [L, E, ContinuousLinearMap.coe_restrictScalars', ContinuousLinearEquiv.coe_coe,
    LinearIsometryEquiv.coe_toContinuousLinearEquiv, ContinuousLinearMap.apply_apply] at h₁
  rw [fundamentalLinearMap_apply]
  exact h₁.symm

/-- `Spinᶜ(4)` acts unitarily on the model half-spinors. -/
theorem inner_smul_smul (x : SpinC) (ψ φ : HalfSpinModel o hQ b ρ hρ ε) :
    ⟪x • ψ, x • φ⟫_ℂ = ⟪ψ, φ⟫_ℂ :=
  inner_realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε hρ x (toEigenspace ψ) (toEigenspace φ)

instance instIsIsometricSMul : IsIsometricSMul SpinC (HalfSpinModel o hQ b ρ hρ ε) where
  isometry_smul x := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ x)
    fun ψ ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, @norm_eq_sqrt_re_inner ℂ,
        @norm_eq_sqrt_re_inner ℂ, inner_smul_smul]

/-- **Clifford multiplication between the model half-spinors** `c(v) : S^ε → S^{ε'}` by `v ∈ V`, for
`ε' = -ε`: the restriction of the Clifford action, `TauCeti.CliffordAlgebra.halfSpinCliffordMul`
read in the `ε'`-eigenspace. -/
def cliffordMul {ε' : ℂ} (hε : ε' = -ε) :
    V →ₗ[ℝ] HalfSpinModel o hQ b ρ hρ ε →ₗ[ℂ] HalfSpinModel o hQ b ρ hρ ε' :=
  LinearMap.compRight ℝ (LinearEquiv.ofEq _ _ (by rw [hε])).toLinearMap ∘ₗ
    halfSpinCliffordMul o ρ ε

/-- Model Clifford multiplication is `TauCeti.CliffordAlgebra.halfSpinCliffordMul`, read in the
`ε'`-eigenspace. -/
theorem toEigenspace_cliffordMul {ε' : ℂ} (hε : ε' = -ε) (v : V)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    toEigenspace (cliffordMul hε v ψ) =
      LinearEquiv.ofEq _ _ (by rw [hε]) (halfSpinCliffordMul o ρ ε v (toEigenspace ψ)) :=
  (rfl)

/-- Model Clifford multiplication is the Clifford action on the underlying vectors of `W`. -/
@[simp]
theorem coe_toEigenspace_cliffordMul {ε' : ℂ} (hε : ε' = -ε) (v : V)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    (toEigenspace (cliffordMul hε v ψ) : W) = ρ (ι Q v) (toEigenspace ψ : W) := by
  rw [toEigenspace_cliffordMul, LinearEquiv.coe_ofEq_apply, coe_halfSpinCliffordMul_apply_apply]

/-- **Clifford equivariance of the model half-spinors**: Clifford multiplication intertwines the
actions of `Spinᶜ(4)` when it acts on vectors through its rotation, compared with `V` through `b`:
`x • c(v) ψ = c(π(x) v) (x • ψ)`. -/
theorem smul_cliffordMul {ε' : ℂ} (hε : ε' = -ε) (x : SpinC) (v : Fin (4 + 0) → ℝ)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    x • cliffordMul hε (b.negRealCliffordFormIsometryEquiv hQ v) ψ =
      cliffordMul hε (b.negRealCliffordFormIsometryEquiv hQ
        ((spinCGroup.toSpecialOrthogonal _ hpos x :
          (Fin (4 + 0) → ℝ) ≃ₗ[ℝ] (Fin (4 + 0) → ℝ)) v)) (x • ψ) := by
  subst hε
  apply toEigenspace.injective
  simpa [toEigenspace_cliffordMul] using LinearMap.congr_fun
    (realSpinCHalfSpinSmoothHom_comp_halfSpinCliffordMul o hQ b ρ ε x v) (toEigenspace ψ)

/-- **The Clifford relation** on the model half-spinors: `c(v) c(v) = -‖v‖²`. -/
theorem cliffordMul_cliffordMul {ε' : ℂ} (hε : ε' = -ε) (v : V)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    cliffordMul (neg_eq_iff_eq_neg.mp hε.symm) v (cliffordMul hε v ψ) =
      ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  apply (toEigenspace (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ) (ε := ε)).injective
  apply Subtype.ext
  rw [coe_toEigenspace_cliffordMul, coe_toEigenspace_cliffordMul, map_ι_apply_map_ι_apply, hQ,
    map_smul, Submodule.coe_smul]

/-- **Model Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫`. -/
theorem inner_cliffordMul_left {ε' : ℂ} (hε : ε' = -ε) (v : V)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) (φ : HalfSpinModel o hQ b ρ hρ ε') :
    ⟪cliffordMul hε v ψ, φ⟫_ℂ = -⟪ψ, cliffordMul (neg_eq_iff_eq_neg.mp hε.symm) v φ⟫_ℂ := by
  rw [← LinearIsometryEquiv.inner_map_map toEigenspace (cliffordMul hε v ψ),
    ← LinearIsometryEquiv.inner_map_map toEigenspace ψ, Submodule.coe_inner, Submodule.coe_inner,
    coe_toEigenspace_cliffordMul, coe_toEigenspace_cliffordMul, ← LinearMap.adjoint_inner_right,
    hρ, LinearMap.neg_apply, inner_neg_right]

/-- Model Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_cliffordMul {ε' : ℂ} (hε : ε' = -ε) (v : V) (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    ‖cliffordMul hε v ψ‖ = ‖v‖ * ‖ψ‖ := by
  rw [← LinearIsometryEquiv.norm_map toEigenspace (cliffordMul hε v ψ),
    ← LinearIsometryEquiv.norm_map toEigenspace ψ, ← Submodule.norm_coe, ← Submodule.norm_coe,
    coe_toEigenspace_cliffordMul, norm_map_ι_apply hQ hρ]

/-- **`Spinᶜ(4)` scales top-degree alternating forms by its determinant character**: in complex
dimension two, `ω(x • ψ₁, x • ψ₂) = z² ω(ψ₁, ψ₂)` for `x = [s, z]`, since the half-spin
representation has determinant `z²`. -/
theorem alternatingMap_smul {N : Type*} [AddCommGroup N] [Module ℂ N]
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (ω : HalfSpinModel o hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] N) (x : SpinC)
    (ψ : Fin 2 → HalfSpinModel o hQ b ρ hρ ε) :
    ω (fun i ↦ x • ψ i) = (spinCGroup.det _ hpos x : ℂ) • ω ψ := by
  let e := Module.finBasisOfFinrankEq ℂ (HalfSpinModel o hQ b ρ hρ ε)
    ((toEigenspace (o := o) (hQ := hQ) (b := b) (ρ := ρ) (hρ := hρ)).toLinearEquiv.finrank_eq.trans
      h₂)
  -- Through `toEigenspace`, the action of `x` is `realSpinCHalfSpinSmoothHom x`.
  have hconj : (toEigenspace.toLinearEquiv : HalfSpinModel o hQ b ρ hρ ε ≃ₗ[ℂ] _).toLinearMap ∘ₗ
      DistribSMul.toLinearMap ℂ (HalfSpinModel o hQ b ρ hρ ε) x ∘ₗ
        toEigenspace.toLinearEquiv.symm.toLinearMap =
      (realSpinCHalfSpinSmoothHom o hQ b ρ ε x).toLinearMap :=
    LinearMap.ext fun ψ ↦ by simp
  have hdet : LinearMap.det (DistribSMul.toLinearMap ℂ (HalfSpinModel o hQ b ρ hρ ε) x) =
      (spinCGroup.det _ hpos x : ℂ) := by
    rw [← det_realSpinCHalfSpinSmoothHom o hQ b ρ ε h₂ x, ← hconj, LinearMap.det_conj]
  simpa [hdet] using
    congrArg (· ψ) (AlternatingMap.compLinearMap_eq_det_smul e ω
      (DistribSMul.toLinearMap ℂ _ x))

/-! ### Charge conjugation of the model half-spinors -/

section ChargeConjugation

variable {W' : Type*} [NormedAddCommGroup W'] [InnerProductSpace ℂ W'] [FiniteDimensional ℂ W']
  {ρ' : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W'}
  (hρ' : ∀ v, LinearMap.adjoint (ρ' (ι Q v)) = -ρ' (ι Q v)) {ε' : ℂ}

variable (hρ)

/-- **Charge conjugation of the model half-spinors**: a conjugate-linear isometric equivalence
`j : W ≃ W'` of Hermitian Clifford modules commuting with Clifford multiplication,
`j (c(v) w) = c(v) (j w)`, restricts to a conjugate-linear isometric equivalence `S^ε ≃ S'^ε'` of
the model half-spinors, for `ε' = conj ε`; for the half-spinors `ε = ε' = ±1`. It is the
restriction `CliffordAlgebra.eigenspaceChiralityConjEquiv` of `j` to the eigenspaces of the
chirality element. For the quaternionic structure of the spinors this is `ψ ↦ j ψ`. It intertwines
the action of `g ∈ Spinᶜ(4)` with that of its charge conjugate
(`Orientation.HalfSpinModel.conjEquiv_smul`), and Clifford multiplication on both sides
(`Orientation.HalfSpinModel.cliffordMul_conjEquiv`). -/
def conjEquiv (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
    (hε : starRingEnd ℂ ε = ε') :
    HalfSpinModel o hQ b ρ hρ ε ≃ₗᵢ⋆[ℂ] HalfSpinModel o hQ b ρ' hρ' ε' :=
  (toEigenspace.trans (eigenspaceChiralityConjEquiv o ρ ρ' j hj hε)).trans toEigenspace.symm

/-- `conjEquiv hρ hρ' j hj hε` is `j` on the underlying vectors of the Clifford modules. -/
@[simp]
theorem coe_toEigenspace_conjEquiv (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε')
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    (toEigenspace (conjEquiv hρ hρ' j hj hε ψ) : W') = j (toEigenspace ψ) :=
  coe_eigenspaceChiralityConjEquiv_apply o ρ ρ' j hj hε (toEigenspace ψ)

/-- The inverse of `conjEquiv hρ hρ' j hj hε` is `j⁻¹` on the underlying vectors of the Clifford
modules. -/
@[simp]
theorem coe_toEigenspace_conjEquiv_symm (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε')
    (ψ : HalfSpinModel o hQ b ρ' hρ' ε') :
    (toEigenspace ((conjEquiv hρ hρ' j hj hε).symm ψ) : W) = j.symm (toEigenspace ψ) :=
  coe_eigenspaceChiralityConjEquiv_symm_apply o ρ ρ' j hj hε (toEigenspace ψ)

/-- **Charge conjugation of the model half-spinors intertwines charge conjugation of `Spinᶜ(4)`**:
`j (g • ψ) = χ(g) • j ψ`, where `χ [s, z] = [s, z⁻¹]` (`CliffordAlgebra.spinCGroup.chargeConj`);
in particular `j (z ρ(s) ψ) = z⁻¹ ρ'(s) (j ψ)`. -/
theorem conjEquiv_smul (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
    (hε : starRingEnd ℂ ε = ε') (g : SpinC) (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    conjEquiv hρ hρ' j hj hε (g • ψ) =
      spinCGroup.chargeConj _ hpos g • conjEquiv hρ hρ' j hj hε ψ := by
  apply toEigenspace.injective
  apply Subtype.ext
  rw [coe_toEigenspace_conjEquiv, toEigenspace_smul, toEigenspace_smul,
    realSpinCHalfSpinSmoothHom_apply o hQ b ρ ε (b.ne_zero_of_neg_norm_sq hQ),
    realSpinCHalfSpinSmoothHom_apply o hQ b ρ' ε' (b.ne_zero_of_neg_norm_sq hQ),
    OrthonormalBasis.realSpinCGroupHom_chargeConj]
  exact map_coe_spinCGroupHalfSpinRep_apply o ρ ε (b.ne_zero_of_neg_norm_sq hQ)
    (j := j.toLinearEquiv.toLinearMap) hj _
    (ψ' := toEigenspace (conjEquiv hρ hρ' j hj hε ψ)) (by simp)

/-- **Charge conjugation of the model half-spinors commutes with Clifford multiplication**:
`c(v) (j ψ) = j (c(v) ψ)` for `c(v) : S^ε → S^{-ε}` and `c(v) : S'^ε' → S'^{-ε'}`. -/
theorem cliffordMul_conjEquiv (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
    (hε : starRingEnd ℂ ε = ε') {δ δ' : ℂ} (hδ : δ = -ε) (hδ' : δ' = -ε') (v : V)
    (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    cliffordMul hδ' v (conjEquiv hρ hρ' j hj hε ψ) =
      conjEquiv hρ hρ' j hj (by rw [hδ, hδ', map_neg, hε]) (cliffordMul hδ v ψ) := by
  apply toEigenspace.injective
  apply Subtype.ext
  simp [hj]

/-- If `j : W ≃ W'` and `j' : W' ≃ W` compose to `-1`, `j' (j w) = -w`, then so do their
restrictions to the model half-spinors `S^ε ≃ S'^ε' ≃ S^ε`. For a quaternionic structure `j' = j`
and `j² = -1`, with `ε` real. -/
theorem conjEquiv_conjEquiv (j : W ≃ₗᵢ⋆[ℂ] W') (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w))
    (hε : starRingEnd ℂ ε = ε') (j' : W' ≃ₗᵢ⋆[ℂ] W)
    (hj' : ∀ v w, j' (ρ' (ι Q v) w) = ρ (ι Q v) (j' w)) (hε' : starRingEnd ℂ ε' = ε)
    (hjj : ∀ w, j' (j w) = -w) (ψ : HalfSpinModel o hQ b ρ hρ ε) :
    conjEquiv hρ' hρ j' hj' hε' (conjEquiv hρ hρ' j hj hε ψ) = -ψ :=
  toEigenspace.injective <| Subtype.ext <| by simp [hjj]

/-- **Charge conjugation of the model half-spinors over the reals**: the conjugate-linear isometric
equivalence `Orientation.HalfSpinModel.conjEquiv` as a real-linear continuous equivalence. -/
def conjContinuousLinearEquiv (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') :
    HalfSpinModel o hQ b ρ hρ ε ≃L[ℝ] HalfSpinModel o hQ b ρ' hρ' ε' where
  toLinearEquiv := (conjEquiv hρ hρ' j hj hε).toLinearEquiv.restrictScalarsₛₗ ℝ
  continuous_toFun := by
    simpa using (conjEquiv hρ hρ' j hj hε).continuous
  continuous_invFun := by
    -- The inverse function of a linear equivalence is the coercion of its inverse.
    change Continuous ⇑((conjEquiv hρ hρ' j hj hε).toLinearEquiv.restrictScalarsₛₗ ℝ).symm
    rw [LinearEquiv.restrictScalarsₛₗ_symm, LinearEquiv.coe_restrictScalarsₛₗ]
    exact (conjEquiv hρ hρ' j hj hε).symm.continuous

/-- The real-linear continuous equivalence underlying charge conjugation is charge conjugation. -/
@[simp]
theorem coe_conjContinuousLinearEquiv (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') :
    ⇑(conjContinuousLinearEquiv (o := o) (hQ := hQ) (b := b) hρ hρ' j hj hε) =
      conjEquiv hρ hρ' j hj hε :=
  LinearEquiv.coe_restrictScalarsₛₗ ℝ (conjEquiv hρ hρ' j hj hε).toLinearEquiv

/-- The inverse of the real-linear continuous equivalence underlying charge conjugation is the
inverse of charge conjugation. -/
@[simp]
theorem coe_conjContinuousLinearEquiv_symm (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') :
    ⇑(conjContinuousLinearEquiv (o := o) (hQ := hQ) (b := b) hρ hρ' j hj hε).symm =
      (conjEquiv hρ hρ' j hj hε).symm :=
  (congrArg DFunLike.coe (LinearEquiv.restrictScalarsₛₗ_symm ℝ
    (conjEquiv hρ hρ' j hj hε).toLinearEquiv)).trans (LinearEquiv.coe_restrictScalarsₛₗ ℝ _)

/-- Charge conjugation of the model half-spinors is `C^n` over the reals for every `n`. -/
theorem contDiff_conjEquiv (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') {n : WithTop ℕ∞} :
    ContDiff ℝ n (conjEquiv (o := o) (hQ := hQ) (b := b) hρ hρ' j hj hε) := by
  rw [← coe_conjContinuousLinearEquiv]
  exact ContinuousLinearEquiv.contDiff _

/-- The inverse of charge conjugation of the model half-spinors is `C^n` over the reals for every
`n`. -/
theorem contDiff_conjEquiv_symm (j : W ≃ₗᵢ⋆[ℂ] W')
    (hj : ∀ v w, j (ρ (ι Q v) w) = ρ' (ι Q v) (j w)) (hε : starRingEnd ℂ ε = ε') {n : WithTop ℕ∞} :
    ContDiff ℝ n (conjEquiv (o := o) (hQ := hQ) (b := b) hρ hρ' j hj hε).symm := by
  rw [← coe_conjContinuousLinearEquiv_symm]
  exact ContinuousLinearEquiv.contDiff _

end ChargeConjugation

end HalfSpinModel

end Orientation

namespace TauCeti

namespace SpinCStructure

/-! ### The determinant line -/

section DeterminantLine

variable (n : ℕ) [NeZero n]

/-- The proof that the standard form on `ℝⁿ`, `n ≥ 1`, is nonzero, on which `Spinᶜ(n)` depends. -/
local notation "hQn" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)
local notation "SpinCn" => spinCGroup (realCliffordForm n 0) hQn

/-- The **determinant model** `ℂ`, on which `Spinᶜ(n)` acts through its determinant character
`[s, z] ↦ z²` (`CliffordAlgebra.spinCGroup.det`). -/
@[expose] def DeterminantModel (_n : ℕ) : Type := ℂ

namespace DeterminantModel

instance instNormedAddCommGroup : NormedAddCommGroup (DeterminantModel n) :=
  inferInstanceAs (NormedAddCommGroup ℂ)

instance instInnerProductSpace : InnerProductSpace ℂ (DeterminantModel n) :=
  inferInstanceAs (InnerProductSpace ℂ ℂ)

instance instFiniteDimensional : FiniteDimensional ℂ (DeterminantModel n) :=
  inferInstanceAs (FiniteDimensional ℂ ℂ)

/-- `Spinᶜ(n)` acts on the determinant model by multiplication by its determinant character. -/
instance instDistribMulAction :
    DistribMulAction (spinCGroup (realCliffordForm n 0) hQn) (DeterminantModel n) :=
  DistribMulAction.compHom ℂ (Circle.coeHom.comp (spinCGroup.det _ hQn))

variable {n}

/-- The determinant model as `ℂ`. -/
def toComplex : DeterminantModel n ≃ₗᵢ[ℂ] ℂ := LinearIsometryEquiv.refl ℂ ℂ

variable (n) in
omit [NeZero n] in
/-- The determinant model has complex dimension one. -/
theorem finrank_eq_one : finrank ℂ (DeterminantModel n) = 1 :=
  (toComplex (n := n)).finrank_eq.trans (finrank_self ℂ)

/-- `x` acts on the determinant model by multiplication by `det x`. -/
@[simp]
theorem toComplex_smul (x : spinCGroup (realCliffordForm n 0) hQn) (w : DeterminantModel n) :
    toComplex (x • w) = (spinCGroup.det _ hQn x : ℂ) * toComplex w :=
  (rfl)

/-- `x` acts on `c : ℂ` by multiplication by `det x`. -/
theorem smul_toComplex_symm (x : spinCGroup (realCliffordForm n 0) hQn) (c : ℂ) :
    x • (toComplex.symm c : DeterminantModel n) =
      toComplex.symm ((spinCGroup.det _ hQn x : ℂ) * c) :=
  toComplex.injective (by rw [toComplex_smul, LinearIsometryEquiv.apply_symm_apply,
    LinearIsometryEquiv.apply_symm_apply])

/-- `x` acts on the determinant model as its determinant `det x` does through the standard action
of the circle by complex scalars: the determinant model is the standard line of `U(1)`, on which
`Spinᶜ(n)` acts through `det`. -/
theorem smul_eq_det_smul (x : spinCGroup (realCliffordForm n 0) hQn) (w : DeterminantModel n) :
    x • w = spinCGroup.det _ hQn x • w :=
  toComplex.injective (by rw [toComplex_smul, Circle.smul_def, map_smul, smul_eq_mul])

/-- The central circle acts on the determinant model with weight two. -/
@[simp]
theorem ofCircle_smul (z : Circle) (w : DeterminantModel n) :
    spinCGroup.ofCircle _ hQn z • w = ((z : ℂ) ^ 2) • w :=
  toComplex.injective (by
    rw [toComplex_smul, spinCGroup.det_ofCircle, Circle.coe_pow, map_smul, smul_eq_mul])

instance instSMulCommClass :
    SMulCommClass (spinCGroup (realCliffordForm n 0) hQn) ℂ (DeterminantModel n) where
  -- Both actions are multiplications in `ℂ`.
  smul_comm x c w := mul_left_comm (spinCGroup.det _ hQn x : ℂ) c (toComplex w)

/-- The determinant character commutes with real scalars, so the determinant line is a real
vector bundle. -/
instance instSMulCommClassReal :
    SMulCommClass (spinCGroup (realCliffordForm n 0) hQn) ℝ (DeterminantModel n) where
  smul_comm x c w := by
    rw [← Complex.coe_smul, ← Complex.coe_smul, smul_comm]

instance instContinuousSMul :
    ContinuousSMul (spinCGroup (realCliffordForm n 0) hQn) (DeterminantModel n) :=
  ⟨(continuous_subtypeVal.comp ((spinCGroup.continuous_det _ hQn).comp continuous_fst)).mul
    continuous_snd⟩

open scoped _root_.Manifold ContDiff in
/-- `Spinᶜ(n)` acts smoothly on the determinant model, so a connection form on a principal
`Spinᶜ(n)`-bundle induces a covariant derivative on the determinant line. -/
instance instContMDiffSMul :
    ContMDiffSMul (𝓘(ℝ, realSpinLieModel n).prod (𝓡 1)) 𝓘(ℝ, DeterminantModel n) ∞
      (spinCGroup (realCliffordForm n 0) hQn) (DeterminantModel n) where
  contMDiff_smul := by
    have := finrank_real_complex_fact'
    exact (contDiff_fst.mul contDiff_snd).contMDiff.comp
      (((contMDiff_coe_sphere.comp (spinCGroup.contMDiff_realDet n hQn)).comp
        contMDiff_fst).prodMk_space contMDiff_snd)

instance instIsIsometricSMul :
    IsIsometricSMul (spinCGroup (realCliffordForm n 0) hQn) (DeterminantModel n) where
  isometry_smul x := AddMonoidHomClass.isometry_of_norm (DistribSMul.toAddMonoidHom _ x)
    fun w ↦ by
      rw [DistribSMul.toAddMonoidHom_apply, ← toComplex.norm_map, toComplex_smul, norm_mul,
        Circle.norm_coe, one_mul, toComplex.norm_map]

/-- Complex conjugation of the determinant model, a conjugate-linear isometric isomorphism. -/
def conj : DeterminantModel n ≃L⋆[ℂ] DeterminantModel n :=
  (toComplex.toContinuousLinearEquiv.trans (starL ℂ)).trans toComplex.symm.toContinuousLinearEquiv

omit [NeZero n] in
@[simp]
theorem toComplex_conj (w : DeterminantModel n) :
    toComplex (conj w) = starRingEnd ℂ (toComplex w) := by
  simp [conj]

/-- **Conjugation intertwines charge conjugation**: `conj (det (χ g) w) = det g (conj w)` for
charge conjugation `χ` (`CliffordAlgebra.spinCGroup.chargeConj`), since `det (χ g) = (det g)⁻¹`
lies on the circle. -/
theorem conj_chargeConj_smul (g : SpinCn) (w : DeterminantModel n) :
    conj (spinCGroup.chargeConj _ hQn g • w) = g • conj w :=
  toComplex.injective (by
    rw [toComplex_conj, toComplex_smul, spinCGroup.det_chargeConj, Circle.coe_inv_eq_conj]
    simp)

end DeterminantModel

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n}

/-- The **determinant line** `L = P ×_{z²} ℂ` of a `Spinᶜ` structure: the Hermitian line bundle
associated to its principal `Spinᶜ(n)`-bundle by the determinant character `[s, z] ↦ z²`. -/
abbrev determinantLine (s : SpinCStructure F E n) : X → Type _ :=
  AssociatedBundle (spinCGroup (realCliffordForm n 0) hQn) s.P (DeterminantModel n)

/-- The determinant line has complex rank one. -/
theorem finrank_determinantLine (s : SpinCStructure F E n) (x : X) :
    finrank ℂ (s.determinantLine x) = 1 := by
  rw [AssociatedBundle.finrank_eq ℂ SpinCn, DeterminantModel.finrank_eq_one]

/-- Each fibre of the determinant line is finite-dimensional. -/
instance finiteDimensional_determinantLine (s : SpinCStructure F E n) (x : X) :
    FiniteDimensional ℂ (s.determinantLine x) :=
  AssociatedBundle.finiteDimensional ℂ SpinCn (Classical.choice (s.nonempty_P x))

/-- **The central circle acts with weight two on the determinant line**: `[p • [1, z], w]` is
`[p, z² w]`. -/
theorem mk_ofCircle_smul_determinantLine (s : SpinCStructure F E n) {x : X} (p : s.P x)
    (z : Circle) (w : DeterminantModel n) :
    AssociatedBundle.mk _ (op (spinCGroup.ofCircle _ hQn z) • p) w =
      ((z : ℂ) ^ 2) • (AssociatedBundle.mk _ p w : s.determinantLine x) := by
  rw [AssociatedBundle.mk_smul, DeterminantModel.ofCircle_smul, AssociatedBundle.mk_smul_scalar]

end DeterminantLine

/-! ### The half-spinor bundles -/

section HalfSpinor

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
  (b : OrthonormalBasis (Fin 4) ℝ V)
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
  (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (ε : ℂ)

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

/-- The **half-spinor bundle** `W^ε = P ×_{Spinᶜ(4)} S^ε` of a `Spinᶜ` structure of rank four: the
Hermitian vector bundle associated to its principal `Spinᶜ(4)`-bundle by the half-spin
representation on the `ε`-eigenspace `S^ε` of the chirality operator of a model Hermitian Clifford
module (`Orientation.HalfSpinModel`). For `ε = 1` and `ε = -1` these are `W⁺` and `W⁻` when `b` is
positively oriented for `o` (`b.toBasis.orientation = o`), and `W⁻` and `W⁺` otherwise. -/
abbrev halfSpinorBundle (s : SpinCStructure F E 4) : X → Type _ :=
  AssociatedBundle SpinC s.P (o.HalfSpinModel hQ b ρ hρ ε)

/-- Each fibre of the half-spinor bundle has the complex dimension of the model eigenspace. -/
theorem finrank_halfSpinorBundle (s : SpinCStructure F E 4) (x : X) :
    finrank ℂ (s.halfSpinorBundle o hQ b ρ hρ ε x) =
      finrank ℂ (eigenspace (ρ (chirality Q o)) ε) := by
  rw [AssociatedBundle.finrank_eq ℂ SpinC, Orientation.HalfSpinModel.toEigenspace.finrank_eq]

/-- Each fibre of the half-spinor bundle is finite-dimensional. -/
instance finiteDimensional_halfSpinorBundle (s : SpinCStructure F E 4) (x : X) :
    FiniteDimensional ℂ (s.halfSpinorBundle o hQ b ρ hρ ε x) :=
  AssociatedBundle.finiteDimensional ℂ SpinC (Classical.choice (s.nonempty_P x))

/-- **The central circle acts with weight one on the half-spinors**: `[p • [1, z], ψ]` is
`[p, z ψ]`. -/
theorem mk_ofCircle_smul_halfSpinorBundle (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (z : Circle) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    AssociatedBundle.mk _ (op (spinCGroup.ofCircle _ hpos z) • p) ψ =
      (z : ℂ) • (AssociatedBundle.mk _ p ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) := by
  rw [AssociatedBundle.mk_smul, Orientation.HalfSpinModel.ofCircle_smul,
    AssociatedBundle.mk_smul_scalar]

/-! ### Clifford multiplication -/

variable {o hQ b ρ hρ ε}

/-- The linear isometry `κ_p : E x ≃ V` given by a point `p` of the principal bundle over `x`:
the inverse of the frame of `E x` at `p` (`TauCeti.OrthonormalFrameLift.frameAt`), followed by the
coordinates of the orthonormal basis `b`. -/
def vectorFrame (s : SpinCStructure F E 4) (b : OrthonormalBasis (Fin 4) ℝ V) {x : X}
    (p : s.P x) : E x ≃ₗᵢ[ℝ] V :=
  (s.frameAt p).symm.trans b.repr.symm

omit [Fact (finrank ℝ V = 4)] in
/-- `κ_p⁻¹` sends `v` to the frame of `E x` at `p` applied to the coordinates of `v` in `b`. -/
@[simp]
theorem vectorFrame_symm_apply (s : SpinCStructure F E 4) (b : OrthonormalBasis (Fin 4) ℝ V)
    {x : X} (p : s.P x) (v : V) : (s.vectorFrame b p).symm v = s.frameAt p (b.repr v) :=
  (rfl)

omit [Fact (finrank ℝ V = 4)] in
/-- `κ_p` is `b.repr.symm` applied to the coordinates of `v` in the frame `p`. -/
theorem vectorFrame_apply_eq_repr_symm (s : SpinCStructure F E 4)
    (b : OrthonormalBasis (Fin 4) ℝ V) {x : X} (p : s.P x) (v : E x) :
    s.vectorFrame b p v = b.repr.symm ((s.frameAt p).symm v) := by
  rw [vectorFrame, LinearIsometryEquiv.trans_apply]

omit [Fact (finrank ℝ V = 4)] in
/-- `κ_p` is `b` applied to the coordinates of `v` in the frame `p`. -/
theorem vectorFrame_apply (s : SpinCStructure F E 4) (b : OrthonormalBasis (Fin 4) ℝ V)
    {x : X} (p : s.P x) (v : E x) :
    s.vectorFrame b p v = b.negRealCliffordFormIsometryEquiv hQ ((s.frameAt p).symm v).ofLp := by
  rw [OrthonormalBasis.negRealCliffordFormIsometryEquiv_apply, vectorFrame,
    LinearIsometryEquiv.trans_apply, ← b.sum_repr_symm]

omit [Fact (finrank ℝ V = 4)] in
/-- The vector frame `κ_p` depends only on the frame of `E x` at `p`: points of the principal
bundles of two `Spinᶜ` structures on `E` with the same frame have the same vector frame. -/
theorem vectorFrame_eq_of_frameAt_eq {s t : SpinCStructure F E 4} {x : X} {p : s.P x}
    {q : t.P x} (h : s.frameAt p = t.frameAt q) : s.vectorFrame b p = t.vectorFrame b q := by
  rw [vectorFrame, vectorFrame, h]

omit [Fact (finrank ℝ V = 4)] in
/-- **The vector frames are equivariant**: `κ_{p • g} = π(g)⁻¹ κ_p`, read through `b`. -/
theorem vectorFrame_smul (s : SpinCStructure F E 4) {x : X} (p : s.P x) (g : SpinC) (v : E x) :
    b.negRealCliffordFormIsometryEquiv hQ
        ((spinCGroup.toSpecialOrthogonal _ hpos g : (Fin (4 + 0) → ℝ) ≃ₗ[ℝ] (Fin (4 + 0) → ℝ))
          ((s.frameAt (op g • p)).symm v).ofLp) =
      s.vectorFrame b p v := by
  rw [vectorFrame_apply (hQ := hQ)]
  congr 2
  set u := ((s.frameAt (op g • p)).symm v).ofLp
  -- The frame of `p • g` is the frame of `p` precomposed with the rotation of `g`, so the
  -- coordinates of `v` in the frame `p` are the rotated coordinates `u` in the frame `p • g`.
  have h := s.frameAt_smul p g u
  rw [WithLp.toLp_ofLp, LinearIsometryEquiv.apply_symm_apply] at h
  rw [h, LinearIsometryEquiv.symm_apply_apply, WithLp.ofLp_toLp, MonoidHom.comp_apply,
    Subgroup.coe_subtype]

omit [Fact (finrank ℝ V = 4)] in
/-- **Changing the frame rotates the vector frame**: `κ_p = π(g) κ_{p • g}`, where `π(g)` is the
rotation of `V` by `g`, read through `b`. -/
theorem vectorFrame_eq_toSpecialOrthogonal_vectorFrame_smul (s : SpinCStructure F E 4) {x : X}
    (p : s.P x) (g : SpinC) (v : E x) :
    s.vectorFrame b p v =
      (spinCGroup.toSpecialOrthogonal Q (b.ne_zero_of_neg_norm_sq hQ)
        (b.realSpinCGroupHom hQ hpos (b.ne_zero_of_neg_norm_sq hQ) g) : V ≃ₗ[ℝ] V)
        (s.vectorFrame b (op g • p) v) := by
  rw [vectorFrame_apply (hQ := hQ) s b (op g • p),
    OrthonormalBasis.toSpecialOrthogonal_realSpinCGroupHom_apply, vectorFrame_smul]

/-- **Clifford multiplication** `c(v) : W^ε_x → W^{ε'}_x` on the half-spinor bundles of a `Spinᶜ`
structure of rank four, for `v ∈ E x` and `ε' = -ε`: in a frame `p` it is model Clifford
multiplication by `κ_p v` (`TauCeti.SpinCStructure.cliffordMul_mk`), which does not depend on `p`.
It is defined in a chosen frame. -/
def cliffordMul (s : SpinCStructure F E 4) (o : Orientation ℝ V (Fin 4))
    (hQ : ∀ v, Q v = -‖v‖ ^ 2) (b : OrthonormalBasis (Fin 4) ℝ V)
    (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) {ε' : ℂ} (hε : ε' = -ε) (x : X) :
    E x →ₗ[ℝ] s.halfSpinorBundle o hQ b ρ hρ ε x →ₗ[ℂ] s.halfSpinorBundle o hQ b ρ hρ ε' x :=
  let p : s.P x := Classical.arbitrary _
  ((LinearEquiv.arrowCongr (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).toLinearEquiv
      (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).toLinearEquiv).toLinearMap.restrictScalars
      ℝ) ∘ₗ Orientation.HalfSpinModel.cliffordMul hε ∘ₗ
    (s.vectorFrame b p).toLinearEquiv.toLinearMap

/-- **Clifford multiplication in a frame**: `c(v) [p, ψ] = [p, c(κ_p v) ψ]` for every point `p` of
the principal bundle over `x`. -/
@[simp]
theorem cliffordMul_mk (s : SpinCStructure F E 4) {ε' : ℂ} (hε : ε' = -ε) {x : X} (p : s.P x)
    (v : E x) (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    s.cliffordMul o hQ b ρ hρ hε x v (AssociatedBundle.mk SpinC p ψ) =
      AssociatedBundle.mk SpinC p
        (Orientation.HalfSpinModel.cliffordMul hε (s.vectorFrame b p v) ψ) := by
  simp only [cliffordMul, LinearMap.comp_apply, LinearMap.coe_restrictScalars,
    LinearEquiv.coe_toLinearMap, LinearEquiv.arrowCongr_apply,
        LinearIsometryEquiv.coe_toLinearEquiv,
    AssociatedBundle.mkLinearIsometryEquiv_apply]
  -- Compare the chosen frame `p₀` with `p = p₀ • g`.
  generalize (Classical.arbitrary (s.P x)) = p₀
  set g := PrincipalBundle.division SpinC p₀ p
  have hp : op g • p₀ = p := PrincipalBundle.smul_division p₀ p
  conv_rhs => rw [← hp, AssociatedBundle.mk_smul, vectorFrame_apply (hQ := hQ),
    Orientation.HalfSpinModel.smul_cliffordMul, vectorFrame_smul]
  exact congrArg _ (congrArg _ (AssociatedBundle.mkLinearIsometryEquiv_symm_apply_mk p₀ p ψ))

/-- **The Clifford relation** `c(v) c(v) = -‖v‖²` on the half-spinor bundles. -/
theorem cliffordMul_cliffordMul (s : SpinCStructure F E 4) {ε' : ℂ} (hε : ε' = -ε) {x : X}
    (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.cliffordMul o hQ b ρ hρ (neg_eq_iff_eq_neg.mp hε.symm) x v
      (s.cliffordMul o hQ b ρ hρ hε x v ψ) = ((-‖v‖ ^ 2 : ℝ) : ℂ) • ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, cliffordMul_mk, Orientation.HalfSpinModel.cliffordMul_cliffordMul,
    LinearIsometryEquiv.norm_map, AssociatedBundle.mk_smul_scalar]

/-- **Clifford multiplication is skew-adjoint**: `⟪c(v) ψ, φ⟫ = -⟪ψ, c(v) φ⟫` for `ψ ∈ W^ε_x` and
`φ ∈ W^{ε'}_x`. -/
theorem inner_cliffordMul_left (s : SpinCStructure F E 4) {ε' : ℂ} (hε : ε' = -ε) {x : X}
    (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) (φ : s.halfSpinorBundle o hQ b ρ hρ ε' x) :
    ⟪s.cliffordMul o hQ b ρ hρ hε x v ψ, φ⟫_ℂ =
      -⟪ψ, s.cliffordMul o hQ b ρ hρ (neg_eq_iff_eq_neg.mp hε.symm) x v φ⟫_ℂ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC)
    (F := o.HalfSpinModel hQ b ρ hρ ε') p).2 φ
  rw [cliffordMul_mk, cliffordMul_mk, AssociatedBundle.inner_mk, AssociatedBundle.inner_mk,
    Orientation.HalfSpinModel.inner_cliffordMul_left]

/-- Clifford multiplication scales norms by `‖v‖`: `‖c(v) ψ‖ = ‖v‖ ‖ψ‖`. -/
theorem norm_cliffordMul (s : SpinCStructure F E 4) {ε' : ℂ} (hε : ε' = -ε) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    ‖s.cliffordMul o hQ b ρ hρ hε x v ψ‖ = ‖v‖ * ‖ψ‖ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [cliffordMul_mk, AssociatedBundle.norm_mk, AssociatedBundle.norm_mk,
    Orientation.HalfSpinModel.norm_cliffordMul, LinearIsometryEquiv.norm_map]

/-! ### Half-spinors read in a frame -/

/-- A half-spinor at `x` read in the frame `p` of the principal bundle, as a vector of the model
Clifford module `W`: the real isometry `[p, ψ] ↦ ψ` into the `ε`-eigenspace of the chirality. -/
def halfSpinorFrame (o : Orientation ℝ V (Fin 4)) (hQ : ∀ v, Q v = -‖v‖ ^ 2)
    (b : OrthonormalBasis (Fin 4) ℝ V) (ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W)
    (hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)) (ε : ℂ) (s : SpinCStructure F E 4)
    {x : X} (p : s.P x) : s.halfSpinorBundle o hQ b ρ hρ ε x →ₗᵢ[ℝ] W where
  toLinearMap := ((eigenspace (ρ (chirality Q o)) ε).subtype ∘ₗ
    (Orientation.HalfSpinModel.toEigenspace (o := o) (hQ := hQ) (b := b) (hρ := hρ)
      (ε := ε)).toLinearEquiv.toLinearMap ∘ₗ
      (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).symm.toLinearEquiv.toLinearMap)
    |>.restrictScalars ℝ
  norm_map' ψ := by
    simp only [LinearMap.coe_restrictScalars, LinearMap.coe_comp, Function.comp_apply,
      Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, LinearIsometryEquiv.coe_toLinearEquiv,
      Submodule.norm_coe, LinearIsometryEquiv.norm_map]

/-- In its own frame, `[p, ψ]` is read as the model half-spinor `ψ`. -/
@[simp]
theorem halfSpinorFrame_mk (s : SpinCStructure F E 4) {x : X} (p : s.P x)
    (ψ : o.HalfSpinModel hQ b ρ hρ ε) :
    halfSpinorFrame o hQ b ρ hρ ε s p (AssociatedBundle.mk SpinC p ψ) =
      (Orientation.HalfSpinModel.toEigenspace ψ : W) := by
  rw [← AssociatedBundle.mkLinearIsometryEquiv_apply (𝕜 := ℂ)]
  simp [halfSpinorFrame]

/-- Reading a half-spinor in a frame is complex linear. -/
@[simp]
theorem halfSpinorFrame_smul (s : SpinCStructure F E 4) {x : X} (p : s.P x) (z : ℂ)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    halfSpinorFrame o hQ b ρ hρ ε s p (z • ψ) = z • halfSpinorFrame o hQ b ρ hρ ε s p ψ := by
  simp [halfSpinorFrame]

/-- In the frame `p`, Clifford multiplication by `v` is model Clifford multiplication by the vector
frame `κ_p v`. -/
@[simp]
theorem halfSpinorFrame_cliffordMul (s : SpinCStructure F E 4) {ε' : ℂ} (hε : ε' = -ε) {x : X}
    (p : s.P x) (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    halfSpinorFrame o hQ b ρ hρ ε' s p (s.cliffordMul o hQ b ρ hρ hε x v ψ) =
      ρ (ι Q (s.vectorFrame b p v)) (halfSpinorFrame o hQ b ρ hρ ε s p ψ) := by
  obtain ⟨φ, rfl⟩ := (AssociatedBundle.mkLinearIsometryEquiv ℂ SpinC p).surjective ψ
  rw [AssociatedBundle.mkLinearIsometryEquiv_apply, cliffordMul_mk, halfSpinorFrame_mk,
    halfSpinorFrame_mk, Orientation.HalfSpinModel.coe_toEigenspace_cliffordMul]

/-! ### The determinant of the half-spinors -/

/-- The **model determinant pairing** of an alternating form `ω` on the model half-spinors: the
continuous bilinear map `(ψ₁, ψ₂) ↦ ω(ψ₁, ψ₂)` with values in the determinant model. -/
def halfSpinorDetPairing (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) :
    o.HalfSpinModel hQ b ρ hρ ε →L[ℂ] o.HalfSpinModel hQ b ρ hρ ε →L[ℂ] DeterminantModel 4 :=
  LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ
    (DeterminantModel.toComplex.symm.toLinearEquiv.toLinearMap.compAlternatingMap
      ω).toMultilinearMap.toBilinMap)

/-- The model determinant pairing is `ω` read in the determinant model. -/
@[simp]
theorem halfSpinorDetPairing_apply (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ)
    (ψ₁ ψ₂ : o.HalfSpinModel hQ b ρ hρ ε) :
    halfSpinorDetPairing ω ψ₁ ψ₂ = DeterminantModel.toComplex.symm (ω ![ψ₁, ψ₂]) := by
  simp [halfSpinorDetPairing]

/-- **The model determinant pairing is equivariant** when `S^ε` has complex dimension two, since
`Spinᶜ(4)` scales `ω` by its determinant character. -/
theorem halfSpinorDetPairing_smul_smul
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) (g : SpinC)
    (ψ₁ ψ₂ : o.HalfSpinModel hQ b ρ hρ ε) :
    halfSpinorDetPairing ω (g • ψ₁) (g • ψ₂) = g • halfSpinorDetPairing ω ψ₁ ψ₂ := by
  have h := Orientation.HalfSpinModel.alternatingMap_smul h₂ ω g ![ψ₁, ψ₂]
  rw [halfSpinorDetPairing_apply, halfSpinorDetPairing_apply,
    DeterminantModel.smul_toComplex_symm, ← smul_eq_mul, ← h]
  congr 2
  ext i
  fin_cases i <;> simp

section InfinitesimalDeterminant

open scoped _root_.Manifold

local notation "IC" => ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel 4) (𝓡 1)

/-- The real weight `ξ ↦ Im (ι_* (d det ξ))` of the determinant character of `Spinᶜ(4)`. -/
local notation "detWeight" => ContinuousMonoidHom.groupLieAlgebraWeight IC
  (spinCGroup.detContinuousMonoidHom (realCliffordForm 4 0) hpos)

/-- **The infinitesimal action on the determinant model**: `ξ` in the Lie algebra of `Spinᶜ(n)` acts
by multiplication by `i` times the real weight `Im (ι_* (d det ξ))` of the determinant character. -/
theorem fundamentalLinearMap_determinantModel_apply {n : ℕ} [NeZero n]
    (ξ : GroupLieAlgebra (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1))
      (spinCGroup (realCliffordForm n 0)
        (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0))))
    (z : DeterminantModel n) :
    fundamentalLinearMap (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1))
        (spinCGroup (realCliffordForm n 0)
          (QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm n 0)))
        (DeterminantModel n) ξ z =
      (spinCGroup.detContinuousMonoidHom (realCliffordForm n 0)
        (QuadraticMap.Nondegenerate.ne_zero
          (nondegenerate_realCliffordForm n 0))).groupLieAlgebraWeight
        (ModelWithCorners.prod 𝓘(ℝ, realSpinLieModel n) (𝓡 1)) ξ • Complex.I • z :=
  ContinuousMonoidHom.fundamentalLinearMap_apply_eq_groupLieAlgebraWeight_smul _
    (fun g w ↦ by
      rw [DeterminantModel.smul_eq_det_smul, spinCGroup.detContinuousMonoidHom_apply]) ξ z

/-- **The trace of the infinitesimal action on the half-spinors is the differential of the
determinant.** When `S^ε` has complex dimension two, an element `ξ` of the Lie algebra of
`Spinᶜ(4)` acts on it with complex trace `i Im (ι_* (d det ξ))`. -/
theorem trace_fundamentalEnd_halfSpinModel
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (ξ : GroupLieAlgebra IC SpinC) :
    LinearMap.trace ℂ (o.HalfSpinModel hQ b ρ hρ ε)
        (fundamentalEnd IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ℂ ξ) =
      detWeight ξ * Complex.I := by
  set T := fundamentalEnd IC SpinC (o.HalfSpinModel hQ b ρ hρ ε) ℂ ξ with hT
  have h₂' : finrank ℂ (o.HalfSpinModel hQ b ρ hρ ε) = 2 :=
    Orientation.HalfSpinModel.toEigenspace.toLinearEquiv.finrank_eq.trans h₂
  let e : Basis (Fin 2) ℂ (o.HalfSpinModel hQ b ρ hρ ε) := finBasisOfFinrankEq ℂ _ h₂'
  -- The determinant pairing `(ψ, φ) ↦ ω(ψ, φ)` is equivariant, so `ξ` acts on it by the Leibniz
  -- rule, which on a top-degree form is multiplication by the trace.
  have hleib : fundamentalLinearMap IC SpinC (DeterminantModel 4) ξ
      (halfSpinorDetPairing e.det (e 0) (e 1)) =
        halfSpinorDetPairing e.det (T (e 0)) (e 1) +
          halfSpinorDetPairing e.det (e 0) (T (e 1)) := by
    rw [hT, fundamentalEnd_apply, fundamentalEnd_apply]
    exact ContinuousLinearMap.fundamentalLinearMap_apply_apply_eq_add
      (I := IC) (G := SpinC) ((halfSpinorDetPairing e.det).bilinearRestrictScalars ℝ ℝ)
      (halfSpinorDetPairing_smul_smul h₂ e.det) ξ (e 0) (e 1)
  -- `alternatingDerivation_eq_trace_smul` is stated for forms on `Fin (finrank ℂ _)`, while `e.det`
  -- is a form on `Fin 2`; generalising the dimension to `n` transports it along `h₂'`.
  have htop : ∀ (n : ℕ), finrank ℂ (o.HalfSpinModel hQ b ρ hρ ε) = n →
      ∀ f : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin n]→ₗ[ℂ] ℂ,
        T.alternatingDerivation f = LinearMap.trace ℂ _ T • f := by
    rintro _ rfl f
    exact T.alternatingDerivation_eq_trace_smul f
  have htr := congrArg (fun f ↦ f e) (htop 2 h₂' e.det)
  have hu₀ : Function.update e 0 (T (e 0)) = ![T (e 0), e 1] := by
    ext i; fin_cases i <;> rfl
  have hu₁ : Function.update e 1 (T (e 1)) = ![e 0, T (e 1)] := by
    ext i; fin_cases i <;> rfl
  have he : ![e 0, e 1] = e := by ext i; fin_cases i <;> rfl
  simp only [LinearMap.alternatingDerivation_apply, Fin.sum_univ_two, hu₀, hu₁,
    smul_apply, Basis.det_self, smul_eq_mul, mul_one] at htr
  simp only [halfSpinorDetPairing_apply, he, Basis.det_self,
    fundamentalLinearMap_determinantModel_apply, ← map_add, htr] at hleib
  have h := congrArg DeterminantModel.toComplex hleib
  rw [LinearIsometryEquiv.apply_symm_apply, ← Complex.coe_smul, _root_.map_smul,
    _root_.map_smul,
    LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, smul_eq_mul, mul_one] at h
  exact h.symm

end InfinitesimalDeterminant

/-- The fibrewise descent of the model determinant pairing (`TauCeti.AssociatedBundle.bilinearMap`)
is alternating, since `ω` is. -/
theorem isAlt_bilinearMap_halfSpinorDetPairing
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) (x : X) :
    (AssociatedBundle.bilinearMap (P := s.P) (halfSpinorDetPairing ω)
      (halfSpinorDetPairing_smul_smul h₂ ω) x).toLinearMap₁₂.IsAlt := by
  intro ψ
  obtain ⟨p, φ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, AssociatedBundle.bilinearMap_mk,
    halfSpinorDetPairing_apply, ω.map_eq_zero_of_eq ![φ, φ] (i := 0) (j := 1) rfl zero_ne_one,
    map_zero, AssociatedBundle.mk_zero]

/-- The alternating map `W^ε_x × W^ε_x → L_x` induced by an alternating form `ω` on the model
half-spinors of complex dimension two: the fibrewise descent of the model determinant pairing
(`TauCeti.AssociatedBundle.bilinearMap`), sending `([p, ψ₁], [p, ψ₂])` to `[p, ω(ψ₁, ψ₂)]` in every
frame `p` (`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap_mk`). -/
def halfSpinorDetAlternatingMap (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (s : SpinCStructure F E 4) (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) (x : X) :
    s.halfSpinorBundle o hQ b ρ hρ ε x [⋀^Fin 2]→ₗ[ℂ] s.determinantLine x :=
  (isAlt_bilinearMap_halfSpinorDetPairing h₂ s ω x).toAlternatingMap

/-- **The determinant pairing in a frame**: `([p, ψ₁], [p, ψ₂]) ↦ [p, ω(ψ₁, ψ₂)]` for every point
`p` of the principal bundle over `x`. -/
@[simp]
theorem halfSpinorDetAlternatingMap_mk (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (s : SpinCStructure F E 4) (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) {x : X}
    (p : s.P x) (ψ : Fin 2 → o.HalfSpinModel hQ b ρ hρ ε) :
    s.halfSpinorDetAlternatingMap h₂ ω x (fun i ↦ AssociatedBundle.mk SpinC p (ψ i)) =
      AssociatedBundle.mk SpinC p (DeterminantModel.toComplex.symm (ω ψ)) := by
  rw [halfSpinorDetAlternatingMap, LinearMap.IsAlt.toAlternatingMap_apply,
    ContinuousLinearMap.toLinearMap₁₂_apply_apply_apply, AssociatedBundle.bilinearMap_mk,
    halfSpinorDetPairing_apply]
  congr 3
  ext i
  fin_cases i <;> simp

/-- **The determinant pairing of two classes in a common frame**: `([p, v], [p, φ]) ↦ [p, ω(v, φ)]`
for every point `p` of the principal bundle over `x`. -/
@[simp]
theorem halfSpinorDetAlternatingMap_mk_mk
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) {x : X} (p : s.P x)
    (v φ : o.HalfSpinModel hQ b ρ hρ ε) :
    s.halfSpinorDetAlternatingMap h₂ ω x
        ![AssociatedBundle.mk SpinC p v, AssociatedBundle.mk SpinC p φ] =
      AssociatedBundle.mk SpinC p (DeterminantModel.toComplex.symm (ω ![v, φ])) := by
  rw [← halfSpinorDetAlternatingMap_mk h₂]
  congr 1
  ext i
  fin_cases i <;> simp

/-- The fibrewise descent of the model determinant pairing (`TauCeti.AssociatedBundle.bilinearMap`)
applied to `(v, ψ)` is the alternating map `TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`
evaluated on the pair `![v, ψ]`. -/
theorem bilinearMap_halfSpinorDetPairing_apply
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) {x : X}
    (v ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    AssociatedBundle.bilinearMap (P := s.P) (halfSpinorDetPairing ω)
        (halfSpinorDetPairing_smul_smul h₂ ω) x v ψ =
      s.halfSpinorDetAlternatingMap h₂ ω x ![v, ψ] := by
  simp [halfSpinorDetAlternatingMap]

/-- For a nonzero `ω` and `S^ε` of complex dimension two, the linear map `⋀² W^ε_x → L_x` induced
by the determinant pairing is bijective: it is onto the line `L_x`, and both sides are lines. -/
theorem bijective_alternatingMapLinearEquiv_halfSpinorDetAlternatingMap
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) (x : X) :
    Function.Bijective
      (exteriorPower.alternatingMapLinearEquiv (s.halfSpinorDetAlternatingMap h₂ ω x)) := by
  obtain ⟨p⟩ := s.nonempty_P x
  -- Every `[p, w]` is a multiple of the image of `[p, ψ₁] ∧ [p, ψ₂]`, for `ω(ψ₁, ψ₂) ≠ 0`.
  have hsurj : Function.Surjective
      (exteriorPower.alternatingMapLinearEquiv (s.halfSpinorDetAlternatingMap h₂ ω x)) := by
    obtain ⟨ψ, hψ⟩ : ∃ ψ, ω ψ ≠ 0 := by
      by_contra! h
      exact hω (AlternatingMap.ext h)
    intro y
    obtain ⟨w, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) (F := DeterminantModel 4) p).2 y
    refine ⟨(DeterminantModel.toComplex w / ω ψ) •
      exteriorPower.ιMulti ℂ 2 (fun i ↦ AssociatedBundle.mk SpinC p (ψ i)), ?_⟩
    rw [map_smul, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti,
      halfSpinorDetAlternatingMap_mk h₂, ← AssociatedBundle.mk_smul_scalar]
    congr 1
    apply DeterminantModel.toComplex.injective
    rw [map_smul, LinearIsometryEquiv.apply_symm_apply, smul_eq_mul, div_mul_cancel₀ _ hψ]
  refine ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank ?_).2 hsurj, hsurj⟩
  rw [exteriorPower.finrank_eq, finrank_halfSpinorBundle, h₂, finrank_determinantLine]
  rfl

/-- **The determinant of the half-spinors is the determinant line**: for a nonzero alternating form
`ω` on the model half-spinors of complex dimension two, the linear isomorphism
`⋀² W^ε_x ≃ L_x` sending `[p, ψ₁] ∧ [p, ψ₂]` to `[p, ω(ψ₁, ψ₂)]`. For `ε = ±1` and `b` positively
oriented for `o` this identifies `det W⁺ ≃ L ≃ det W⁻` on every fibre. -/
def exteriorPowerHalfSpinorEquiv (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (s : SpinCStructure F E 4) {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0)
    (x : X) : ⋀[ℂ]^2 (s.halfSpinorBundle o hQ b ρ hρ ε x) ≃ₗ[ℂ] s.determinantLine x :=
  LinearEquiv.ofBijective _
    (bijective_alternatingMapLinearEquiv_halfSpinorDetAlternatingMap h₂ s hω x)

/-- `⋀² W^ε_x ≃ L_x` sends `ψ₁ ∧ ψ₂` to the determinant pairing of `ψ₁` and `ψ₂`. -/
@[simp]
theorem exteriorPowerHalfSpinorEquiv_ιMulti
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2) (s : SpinCStructure F E 4)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) {x : X}
    (ψ : Fin 2 → s.halfSpinorBundle o hQ b ρ hρ ε x) :
    s.exteriorPowerHalfSpinorEquiv h₂ hω x (exteriorPower.ιMulti ℂ 2 ψ) =
      s.halfSpinorDetAlternatingMap h₂ ω x ψ :=
  exteriorPower.alternatingMapLinearEquiv_apply_ιMulti _ ψ

end HalfSpinor

end SpinCStructure

/-! ### Equivalences of `Spinᶜ` structures on the spinor bundles -/

namespace OrthonormalFrameLift.Equiv

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}
  {s t : SpinCStructure F E 4}

omit [Fact (finrank ℝ V = 4)] in
/-- An equivalence of `Spinᶜ` structures keeps the vector frames: `κ_{φ p} = κ_p`. -/
@[simp]
theorem vectorFrame_toEquiv (φ : s.Equiv t) {x : X} (p : s.P x) :
    t.vectorFrame b (φ.toEquiv x p) = s.vectorFrame b p :=
  SpinCStructure.vectorFrame_eq_of_frameAt_eq (φ.frameAt_toEquiv p)

/-- **Equivalences of `Spinᶜ` structures intertwine Clifford multiplication.** The isomorphism
`[p, ψ] ↦ [φ p, ψ]` of half-spinor bundles induced by an equivalence `φ : s ≃ t`
(`TauCeti.PrincipalBundle.Equiv.associatedContinuousLinearEquiv`) satisfies
`c(v) (φ ψ) = φ (c(v) ψ)` for every `v ∈ E x`. -/
@[simp]
theorem cliffordMul_associatedContinuousLinearEquiv (φ : s.Equiv t) {ε' : ℂ} (hε : ε' = -ε)
    {x : X} (v : E x) (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    t.cliffordMul o hQ b ρ hρ hε x v
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε) x ψ) =
      φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε') x
        (s.cliffordMul o hQ b ρ hρ hε x v ψ) := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  rw [PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk, SpinCStructure.cliffordMul_mk,
    SpinCStructure.cliffordMul_mk, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    vectorFrame_toEquiv]

/-- **Equivalences of `Spinᶜ` structures preserve the determinant pairing of the half-spinors**:
the isomorphisms `[p, ψ] ↦ [φ p, ψ]` of half-spinor bundles and of determinant lines induced by
`φ : s ≃ t` carry the determinant pairing `W^ε_x × W^ε_x → L_x` of `s`
(`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`) to that of `t`. -/
theorem halfSpinorDetAlternatingMap_comp_associatedContinuousLinearEquiv (φ : s.Equiv t)
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) {x : X}
    (ψ : Fin 2 → s.halfSpinorBundle o hQ b ρ hρ ε x) :
    t.halfSpinorDetAlternatingMap h₂ ω x
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε) x ∘ ψ) =
      φ.associatedContinuousLinearEquiv ℂ (SpinCStructure.DeterminantModel 4) x
        (s.halfSpinorDetAlternatingMap h₂ ω x ψ) := by
  obtain ⟨p⟩ := s.nonempty_P x
  -- Read the two half-spinors in the common frame `p`.
  choose ψ' hψ' using fun i ↦ (AssociatedBundle.mk_bijective
    (F := o.HalfSpinModel hQ b ρ hρ ε) p).2 (ψ i)
  obtain rfl : (fun i ↦ AssociatedBundle.mk _ p (ψ' i)) = ψ := funext hψ'
  simp only [Function.comp_def, PrincipalBundle.Equiv.associatedContinuousLinearEquiv_mk,
    SpinCStructure.halfSpinorDetAlternatingMap_mk]

/-- **Equivalences of `Spinᶜ` structures preserve the determinant of the half-spinors**: the
isomorphisms `⋀² W^ε_x ≃ L_x` of `s` and `t` (`TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`)
correspond under the isomorphisms induced by `φ : s ≃ t` on `⋀² W^ε_x` and on `L_x`. -/
theorem exteriorPowerHalfSpinorEquiv_map_associatedContinuousLinearEquiv (φ : s.Equiv t)
    (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) {x : X}
    (ξ : ⋀[ℂ]^2 (s.halfSpinorBundle o hQ b ρ hρ ε x)) :
    t.exteriorPowerHalfSpinorEquiv h₂ hω x (exteriorPower.map 2
        (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε) x :
          s.halfSpinorBundle o hQ b ρ hρ ε x →ₗ[ℂ] t.halfSpinorBundle o hQ b ρ hρ ε x) ξ) =
      φ.associatedContinuousLinearEquiv ℂ (SpinCStructure.DeterminantModel 4) x
        (s.exteriorPowerHalfSpinorEquiv h₂ hω x ξ) := by
  -- Both sides are linear in `ξ`, and agree on the products `ψ₁ ∧ ψ₂`.
  refine LinearMap.congr_fun (f := (t.exteriorPowerHalfSpinorEquiv h₂ hω x).toLinearMap ∘ₗ
    exteriorPower.map 2 (φ.associatedContinuousLinearEquiv ℂ (o.HalfSpinModel hQ b ρ hρ ε) x :
      s.halfSpinorBundle o hQ b ρ hρ ε x →ₗ[ℂ] t.halfSpinorBundle o hQ b ρ hρ ε x))
    (g := (φ.associatedContinuousLinearEquiv ℂ (SpinCStructure.DeterminantModel 4) x :
      s.determinantLine x →ₗ[ℂ] t.determinantLine x) ∘ₗ
        (s.exteriorPowerHalfSpinorEquiv h₂ hω x).toLinearMap)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun ψ ↦ ?_)) ξ
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, LinearEquiv.coe_toLinearMap,
    SpinCStructure.exteriorPowerHalfSpinorEquiv_ιMulti]
  exact halfSpinorDetAlternatingMap_comp_associatedContinuousLinearEquiv φ h₂ ω ψ

end OrthonormalFrameLift.Equiv

/-! ### Pullback and transport of the half-spinor bundles -/

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜] {M : Type*} [NormedAddCommGroup M] [NormedSpace 𝕜 M]
  [DistribMulAction G M] [SMulCommClass G 𝕜 M] [ContinuousSMul G M] [IsIsometricSMul G M]

/-- The isometric pullback comparison sends `[p, v]` to `[p, v]` on the classes of the principal
bundle of the pullback `f^* s` of a lift. That bundle is `f *ᵖ s.P` only after unfolding
`TauCeti.OrthonormalFrameLift.pullback`, so
`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv_mk` does not rewrite these classes. -/
@[simp]
theorem pullbackLinearIsometryEquiv_mk_pullback (s : OrthonormalFrameLift F E n G ρ) (f : K)
    {y : Y} (p : s.P (f y)) (v : M) :
    AssociatedBundle.pullbackLinearIsometryEquiv 𝕜 f y
        (AssociatedBundle.mk G (P := (s.pullback f).P) p v) =
      AssociatedBundle.mk G (P := s.P) p v :=
  AssociatedBundle.pullbackLinearIsometryEquiv_mk f y p v

end OrthonormalFrameLift

namespace SpinCStructure

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [Fact (finrank ℝ V = 4)] {Q : QuadraticForm ℝ V}
  {o : Orientation ℝ V (Fin 4)} {hQ : ∀ v, Q v = -‖v‖ ^ 2}
  {b : OrthonormalBasis (Fin 4) ℝ V}
  {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
  {ρ : CliffordAlgebra Q →ₐ[ℝ] Module.End ℂ W}
  {hρ : ∀ v, LinearMap.adjoint (ρ (ι Q v)) = -ρ (ι Q v)} {ε : ℂ}

/-- The proof that the standard form on `ℝ⁴` is nonzero, on which `Spinᶜ(4)` depends. -/
local notation "hpos" => QuadraticMap.Nondegenerate.ne_zero (nondegenerate_realCliffordForm 4 0)
local notation "SpinC" => spinCGroup (realCliffordForm 4 0) hpos

section Pullback

variable {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X] [ContinuousMapClass K Y X]

omit [Fact (finrank ℝ V = 4)] in
/-- **The vector frames of a pullback**: the vector frame of a point `p` of the pulled-back
principal bundle over `y` is the vector frame of `p` as a point over `f y`, on the fibre
`(f *ᵖ E) y = E (f y)`. -/
@[simp]
theorem vectorFrame_pullback (s : SpinCStructure F E 4) (f : K) {y : Y} (p : s.P (f y)) :
    vectorFrame (s.pullback f) b (x := y) p = s.vectorFrame b p := by
  simp only [vectorFrame, OrthonormalFrameLift.frameAt_pullback]
  -- The two sides differ only in the instances of the pullback fibre `(f *ᵖ E) y`.
  rfl

/-- **Clifford multiplication is natural under pullback.** The isometric comparison
`[p, ψ] ↦ [p, ψ]` from the half-spinors of the pullback `f^* s` at `y` to those of `s` at `f y`
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`) intertwines Clifford multiplication by
`v ∈ (f *ᵖ E) y = E (f y)`. -/
@[simp]
theorem cliffordMul_pullbackLinearIsometryEquiv (s : SpinCStructure F E 4) (f : K) {ε' : ℂ}
    (hε : ε' = -ε) {y : Y} (v : E (f y))
    (ψ : halfSpinorBundle o hQ b ρ hρ ε (s.pullback f) y) :
    s.cliffordMul o hQ b ρ hρ hε (f y) v (AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y ψ) =
      AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y
        (cliffordMul (s.pullback f) o hQ b ρ hρ hε y v ψ) := by
  obtain ⟨p⟩ := s.nonempty_P (f y)
  obtain ⟨ψ, rfl⟩ := (AssociatedBundle.mk_bijective (G := SpinC) (P := (s.pullback f).P)
    (F := o.HalfSpinModel hQ b ρ hρ ε) p).2 ψ
  rw [OrthonormalFrameLift.pullbackLinearIsometryEquiv_mk_pullback, cliffordMul_mk,
    cliffordMul_mk (s.pullback f) hε (x := y) p v ψ,
    OrthonormalFrameLift.pullbackLinearIsometryEquiv_mk_pullback, vectorFrame_pullback]
  -- The two sides differ only in the instances of the pullback fibre `(f *ᵖ E) y`.
  rfl

/-- **The determinant pairing of the half-spinors is natural under pullback**: the isometric
comparisons `[p, ψ] ↦ [p, ψ]` of half-spinors and of determinant lines from the pullback `f^* s`
at `y` to `s` at `f y` (`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`) carry the
determinant pairing `W^ε_y × W^ε_y → L_y` of `f^* s`
(`TauCeti.SpinCStructure.halfSpinorDetAlternatingMap`) to that of `s`. -/
theorem halfSpinorDetAlternatingMap_comp_pullbackLinearIsometryEquiv (s : SpinCStructure F E 4)
    (f : K) (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    (ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ) {y : Y}
    (ψ : Fin 2 → halfSpinorBundle o hQ b ρ hρ ε (s.pullback f) y) :
    s.halfSpinorDetAlternatingMap h₂ ω (f y)
        (AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y ∘ ψ) =
      AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y
        (halfSpinorDetAlternatingMap h₂ (s.pullback f) ω y ψ) := by
  obtain ⟨p⟩ := s.nonempty_P (f y)
  -- Read the two half-spinors in the common frame `p`.
  choose ψ' hψ' using fun i ↦ (AssociatedBundle.mk_bijective (G := SpinC)
    (P := (s.pullback f).P) (F := o.HalfSpinModel hQ b ρ hρ ε) p).2 (ψ i)
  obtain rfl : (fun i ↦ AssociatedBundle.mk SpinC (P := (s.pullback f).P) p (ψ' i)) = ψ :=
    funext hψ'
  -- `simp` cannot rewrite under the composite, whose classes are of `(s.pullback f).P` and only
  -- typecheck as arguments of the comparison after unfolding it to `f *ᵖ s.P`.
  have hcomp : AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y ∘
      (fun i ↦ AssociatedBundle.mk SpinC (P := (s.pullback f).P) p (ψ' i)) =
        fun i ↦ AssociatedBundle.mk SpinC (P := s.P) p (ψ' i) :=
    funext fun i ↦ OrthonormalFrameLift.pullbackLinearIsometryEquiv_mk_pullback s f p (ψ' i)
  rw [hcomp, halfSpinorDetAlternatingMap_mk,
    halfSpinorDetAlternatingMap_mk h₂ (s.pullback f) ω (x := y) p ψ',
    OrthonormalFrameLift.pullbackLinearIsometryEquiv_mk_pullback]

/-- **The determinant of the half-spinors is natural under pullback**: the isomorphisms
`⋀² W^ε ≃ L` of `f^* s` at `y` and of `s` at `f y`
(`TauCeti.SpinCStructure.exteriorPowerHalfSpinorEquiv`) correspond under the isometric
comparisons of half-spinors and of determinant lines
(`TauCeti.AssociatedBundle.pullbackLinearIsometryEquiv`). -/
theorem exteriorPowerHalfSpinorEquiv_map_pullbackLinearIsometryEquiv (s : SpinCStructure F E 4)
    (f : K) (h₂ : finrank ℂ (eigenspace (ρ (chirality Q o)) ε) = 2)
    {ω : o.HalfSpinModel hQ b ρ hρ ε [⋀^Fin 2]→ₗ[ℂ] ℂ} (hω : ω ≠ 0) {y : Y}
    (ξ : ⋀[ℂ]^2 (halfSpinorBundle o hQ b ρ hρ ε (s.pullback f) y)) :
    s.exteriorPowerHalfSpinorEquiv h₂ hω (f y) (exteriorPower.map 2
        (AssociatedBundle.pullbackLinearIsometryEquiv (P := s.P) ℂ f y).toLinearEquiv.toLinearMap
        ξ) =
      AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y
        (exteriorPowerHalfSpinorEquiv h₂ (s.pullback f) hω y ξ) := by
  -- Both sides are linear in `ξ`, and agree on the products `ψ₁ ∧ ψ₂`.
  refine LinearMap.congr_fun (f := (s.exteriorPowerHalfSpinorEquiv h₂ hω (f y)).toLinearMap ∘ₗ
    exteriorPower.map 2
      (AssociatedBundle.pullbackLinearIsometryEquiv (P := s.P) ℂ f y).toLinearEquiv.toLinearMap)
    (g := (AssociatedBundle.pullbackLinearIsometryEquiv (P := s.P)
        (F := DeterminantModel 4) ℂ f y).toLinearEquiv.toLinearMap ∘ₗ
      (exteriorPowerHalfSpinorEquiv h₂ (s.pullback f) hω y).toLinearMap)
    (exteriorPower.linearMap_ext (AlternatingMap.ext fun ψ ↦ ?_)) ξ
  simp only [LinearMap.compAlternatingMap_apply, LinearMap.comp_apply,
    exteriorPower.map_apply_ιMulti, LinearEquiv.coe_toLinearMap,
    LinearIsometryEquiv.coe_toLinearEquiv, exteriorPowerHalfSpinorEquiv_ιMulti]
  -- `simp` leaves the right side unevaluated: its composite only typechecks after unfolding
  -- `(s.pullback f).P` to `f *ᵖ s.P`, so it is matched by unification.
  exact (halfSpinorDetAlternatingMap_comp_pullbackLinearIsometryEquiv s f h₂ ω ψ).trans
    (congrArg (AssociatedBundle.pullbackLinearIsometryEquiv ℂ f y)
      (exteriorPowerHalfSpinorEquiv_ιMulti h₂ (s.pullback f) hω ψ).symm)

end Pullback

section Map

variable {F' : Type*} {E' : X → Type w} [TopologicalSpace (TotalSpace F' E')]
  [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
  {Φ : ∀ x, E x ≃ₗᵢ[ℝ] E' x}
  {hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E')}

omit [Fact (finrank ℝ V = 4)] in
/-- **The vector frames of a transport**: transporting `s` along fibrewise isometries
`Φ x : E x ≃ E' x` (`TauCeti.OrthonormalFrameLift.map`) keeps its principal bundle and precomposes
each vector frame `κ_p` with `(Φ x)⁻¹`. -/
@[simp]
theorem vectorFrame_map (s : SpinCStructure F E 4) {x : X} (p : s.P x) :
    vectorFrame (s.map Φ hΦ) b p = (Φ x).symm.trans (s.vectorFrame b p) := by
  simp only [vectorFrame, OrthonormalFrameLift.frameAt_map, LinearIsometryEquiv.symm_trans]
  exact (LinearIsometryEquiv.trans_assoc _ _ _).symm

/-- **Clifford multiplication is natural under isometries.** The transport `s.map Φ hΦ` of `s`
along fibrewise isometries `Φ x : E x ≃ E' x` has the half-spinor bundles of `s`, and on them
Clifford multiplication by `Φ x v` is Clifford multiplication of `s` by `v`. -/
@[simp]
theorem cliffordMul_map (s : SpinCStructure F E 4) {ε' : ℂ} (hε : ε' = -ε) {x : X} (v : E x)
    (ψ : s.halfSpinorBundle o hQ b ρ hρ ε x) :
    cliffordMul (s.map Φ hΦ) o hQ b ρ hρ hε x (Φ x v) ψ = s.cliffordMul o hQ b ρ hρ hε x v ψ := by
  obtain ⟨p, ψ, rfl⟩ := AssociatedBundle.exists_mk ψ
  -- The principal bundle of `s.map Φ hΦ` is `s.P` only after unfolding `map`, so its frame
  -- formula is applied by unification rather than by `rw`.
  refine (cliffordMul_mk (s.map Φ hΦ) hε (x := x) p (Φ x v) ψ).trans ?_
  rw [vectorFrame_map, LinearIsometryEquiv.trans_apply, LinearIsometryEquiv.symm_apply_apply,
    cliffordMul_mk]
  -- The two sides are the same class, read in `(s.map Φ hΦ).P` and in `s.P`.
  rfl

end Map

end SpinCStructure

end TauCeti
