/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Geometry.Manifold.Algebra.Quotient
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.Uniformization.Tangent
import TauCeti.Geometry.Lie.Exponential.CommutativeGroup.Holomorphic.Hom
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Basic
import TauCeti.Geometry.Manifold.LocalDiffeomorph.Fiber.Basic

/-!
# The complex Lie group of a uniformised group scheme

Let `A` be a group scheme smooth of relative dimension `n` over `Spec ℂ`, and let `e : V → A(ℂ)` be
a uniformisation of its complex points (`TauCeti.SchemePointTopology.IsUniformization`), with kernel
`Λ`. The points `A(ℂ)`, with the atlas of étale charts, are a complex Lie group
(`TauCeti.SchemePointTopology.instLieGroupPoints`). The derivative of `e` is an isomorphism at every
point, so `e` is a local biholomorphism, and the isomorphism of groups `V / Λ ≃ A(ℂ)` is
biholomorphic: `A(ℂ)` is the complex torus of the lattice `Λ`.

Holomorphic homomorphisms `A(ℂ) → B(ℂ)` between uniformised groups of points therefore correspond
to the `ℂ`-linear maps of the uniformising spaces that take the first lattice into the second. This
is the correspondence `ContMDiffMonoidMorphism.mfderivKerEquiv` for commutative complex Lie groups,
read through the isomorphisms of the uniformising spaces with the tangent spaces at `1`. Whether
such a homomorphism comes from a homomorphism `A ⟶ B` of group schemes is not discussed here.

## Main definitions

The names are in the namespace `TauCeti.SchemePointTopology.IsUniformization`.

* `quotientKerDiffeomorph`: the biholomorphic isomorphism `V / Λ ≃ A(ℂ)`, for the coset space.
* `orbitRelQuotientDiffeomorph`: the same for the orbit space of translation by `Λ`, the form in
  which complex tori are treated in `TauCeti.Geometry.Manifold.Algebra.Quotient`.
* `analyticHomEquiv`: holomorphic homomorphisms `A(ℂ) → B(ℂ)` are the linear maps `V → V'` that
  preserve the lattices.

## Main results

* `isLocalDiffeomorph`: a uniformisation is a local biholomorphism.

## References

* Stanford VIGRE notes, *Complex theory of abelian varieties* (2004), Theorem 1.8 and § 1.2,
  pp. 2–4, <https://math.stanford.edu/~conrad/vigregroup/vigre04/abvaran.pdf>.
-/

public section

open CategoryTheory AlgebraicGeometry Module

open scoped ContDiff Manifold TauCeti.PointTopology

namespace TauCeti.SchemePointTopology.IsUniformization

variable {A : Over (Spec (.of ℂ))} [GrpObj A] {n : ℕ} [SmoothOfRelativeDimension n A.hom]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  {e : V →+ Additive (Points (R := ℂ) A.hom)}

variable (n) in
/-- **A uniformisation of the complex points is a local biholomorphism** `V → A(ℂ)`. -/
theorem isLocalDiffeomorph (h : IsUniformization e) :
    IsLocalDiffeomorph 𝓘(ℂ, V) 𝓘(ℂ, Fin n → ℂ) ω fun v ↦ (e v).toMul := fun v ↦
  have : FiniteDimensional ℂ V := h.finiteDimensional n
  have : CompleteSpace V := FiniteDimensional.completeSpace ℂ V
  isLocalDiffeomorphAt_of_injective_mfderiv h.contMDiff.contMDiffOn isOpen_univ (Set.mem_univ v)
    BoundarylessManifold.isInteriorPoint (by simp) (h.injective_mfderiv v)
    ((h.finrank_eq_of_smoothOfRelativeDimension (n := n)).trans (finrank_fin_fun ℂ).symm)

/-- A uniformisation is surjective, as a map to the multiplicative group of points. -/
private theorem surjective_toMul (h : IsUniformization e) :
    Function.Surjective fun v ↦ (e v).toMul :=
  Additive.toMul.surjective.comp h.surjective

omit [NormedSpace ℂ V] in
/-- Two vectors have the same image under `e` exactly when they have the same class modulo
`ker e`. -/
private theorem toMul_eq_iff_quotientMk_eq (v w : V) :
    (e v).toMul = (e w).toMul ↔ (v : V ⧸ e.ker) = w :=
  Additive.toMul.injective.eq_iff.trans
    (e.sub_mem_ker_iff.symm.trans QuotientAddGroup.eq_iff_sub_mem.symm)

/-! ### The complex points as a complex torus -/

section Torus

variable [DiscreteTopology e.ker]

variable (n) in
/-- **The complex points of a uniformised group scheme are a complex torus, as a complex Lie
group**: the isomorphism `V / ker e ≃ A(ℂ)` induced by a uniformisation `e` is biholomorphic. The
quotient has the complex structure for which `V → V / ker e` is a local biholomorphism. The
kernel is discrete by `IsUniformization.discreteTopology_ker`. -/
noncomputable def quotientKerDiffeomorph (h : IsUniformization e) :
    (V ⧸ e.ker) ≃ₘ^ω⟮𝓘(ℂ, V), 𝓘(ℂ, Fin n → ℂ)⟯ Points (R := ℂ) A.hom :=
  IsLocalDiffeomorph.diffeomorphOfSameFibers QuotientAddGroup.mk_surjective
    toMul_eq_iff_quotientMk_eq h.surjective_toMul
    (e.ker.isLocalDiffeomorph_quotientMk (I := 𝓘(ℂ, V)) (n := ω)) (h.isLocalDiffeomorph n)

/-- The biholomorphism `V / ker e ≃ A(ℂ)` sends the class of `v` to `e v`. -/
@[simp]
theorem quotientKerDiffeomorph_mk (h : IsUniformization e) (v : V) :
    h.quotientKerDiffeomorph n (QuotientAddGroup.mk v) = (e v).toMul :=
  IsLocalDiffeomorph.diffeomorphOfSameFibers_apply _ _ _ _ _ v

/-- The inverse of the biholomorphism `V / ker e ≃ A(ℂ)` sends `e v` to the class of `v`. -/
@[simp]
theorem quotientKerDiffeomorph_symm_apply (h : IsUniformization e) (v : V) :
    (h.quotientKerDiffeomorph n).symm (e v).toMul = QuotientAddGroup.mk v :=
  IsLocalDiffeomorph.diffeomorphOfSameFibers_symm_apply _ _ _ _ _ v

/-- The biholomorphism `V / ker e ≃ A(ℂ)` is the isomorphism of topological groups
`IsUniformization.quotientKerEquiv`; in particular it is a homomorphism. The space `V` is
finite-dimensional by `IsUniformization.finiteDimensional`. -/
theorem quotientKerDiffeomorph_apply [FiniteDimensional ℂ V] (h : IsUniformization e)
    (x : V ⧸ e.ker) :
    h.quotientKerDiffeomorph n x = (h.quotientKerEquiv x).toMul := by
  obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [quotientKerDiffeomorph_mk, quotientKerEquiv_mk]

end Torus

section OrbitSpace

/- A locally compact complex normed space is finite-dimensional; local compactness is the form in
which the manifold structure of the orbit space uses it. -/
variable [LocallyCompactSpace V] [DiscreteTopology e.ker]

variable (n) in
/-- **The complex points of a uniformised group scheme as the orbit space** of translation on `V` by
the lattice `ker e`: the biholomorphism that sends the orbit of `v` to `e v`. -/
noncomputable def orbitRelQuotientDiffeomorph (h : IsUniformization e) :
    AddAction.orbitRel.Quotient e.ker.toIntSubmodule V ≃ₘ^ω⟮𝓘(ℂ, V), 𝓘(ℂ, Fin n → ℂ)⟯
      Points (R := ℂ) A.hom :=
  -- The subgroup `e.ker.toIntSubmodule.toAddSubgroup` is `e.ker` by definition
  -- (`AddSubgroup.toIntSubmodule_toAddSubgroup`).
  (e.ker.toIntSubmodule.orbitRelQuotientDiffeomorphQuotient (𝕜 := ℂ) ω).trans
    (h.quotientKerDiffeomorph n)

/-- The biholomorphism from the orbit space sends the orbit of `v` to `e v`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_mk (h : IsUniformization e) (v : V) :
    h.orbitRelQuotientDiffeomorph n
      (Quotient.mk (AddAction.orbitRel e.ker.toIntSubmodule V) v) = (e v).toMul :=
  (congrArg (h.quotientKerDiffeomorph n)
    (e.ker.toIntSubmodule.orbitRelQuotientDiffeomorphQuotient_mk (𝕜 := ℂ) ω v)).trans
    (h.quotientKerDiffeomorph_mk v)

/-- The inverse of the biholomorphism from the orbit space sends `e v` to the orbit of `v`. -/
@[simp]
theorem orbitRelQuotientDiffeomorph_symm_apply (h : IsUniformization e) (v : V) :
    (h.orbitRelQuotientDiffeomorph n).symm (e v).toMul =
      Quotient.mk (AddAction.orbitRel e.ker.toIntSubmodule V) v := by
  rw [← h.orbitRelQuotientDiffeomorph_mk (n := n), Diffeomorph.symm_apply_apply]

end OrbitSpace

/-! ### Holomorphic homomorphisms -/

section Hom

variable {B : Over (Spec (.of ℂ))} [GrpObj B] {m : ℕ} [SmoothOfRelativeDimension m B.hom]
  {V' : Type*} [NormedAddCommGroup V'] [NormedSpace ℂ V']
  {e' : V' →+ Additive (Points (R := ℂ) B.hom)}

variable (n m) in
/-- **Holomorphic homomorphisms are the linear maps preserving the lattices.** For uniformisations
`e : V → A(ℂ)` and `e' : V' → B(ℂ)`, the holomorphic homomorphisms `γ : A(ℂ) → B(ℂ)` correspond to
the `ℂ`-linear maps `F : V → V'` that take `ker e` into `ker e'`, by `e' (F v) = γ (e v)`. -/
noncomputable def analyticHomEquiv (h : IsUniformization e) (h' : IsUniformization e') :
    ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom) ≃ {F : V →ₗ[ℂ] V' // ∀ v ∈ e.ker, F v ∈ e'.ker} :=
  have := h.isMulCommutative_points
  have := h'.isMulCommutative_points
  have := h.connectedSpace_points
  have : LieGroup 𝓘(ℂ, Fin n → ℂ) ∞ (Points (R := ℂ) A.hom) := LieGroup.of_le (n := ω) le_top
  have : LieGroup 𝓘(ℂ, Fin m → ℂ) ∞ (Points (R := ℂ) B.hom) := LieGroup.of_le (n := ω) le_top
  have := lieGroup_real_points (A := A) n
  have := lieGroup_real_points (A := B) m
  -- The tangent spaces at `1` are by definition the model spaces `ℂⁿ` and `ℂᵐ`.
  let E : V ≃ₗ[ℂ] (Fin n → ℂ) := (h.tangentEquiv n).toLinearEquiv
  let E' : V' ≃ₗ[ℂ] (Fin m → ℂ) := (h'.tangentEquiv m).toLinearEquiv
  ContMDiffMonoidMorphism.mfderivKerEquiv.trans <|
    (E.symm.arrowCongr E'.symm).toEquiv.subtypeEquiv fun F ↦ by
      rw [E.surjective.forall]
      refine forall_congr' fun v ↦ imp_congr ?_ ?_
      · exact mem_ker_mulInvariantExpAddMonoidHom.trans
          h.mem_ker_iff_mulInvariantExp_eq_one.symm
      · obtain ⟨w, hw⟩ := E'.surjective (F (E v))
        rw [LinearEquiv.coe_toEquiv, LinearEquiv.arrowCongr_apply, LinearEquiv.symm_symm, ← hw,
          LinearEquiv.symm_apply_apply]
        exact mem_ker_mulInvariantExpAddMonoidHom.trans
          h'.mem_ker_iff_mulInvariantExp_eq_one.symm

/-- The linear map of a holomorphic homomorphism is its linear lift. -/
@[simp]
theorem coe_analyticHomEquiv_apply (h : IsUniformization e) (h' : IsUniformization e')
    (γ : ContMDiffMonoidMorphism 𝓘(ℂ, Fin n → ℂ) 𝓘(ℂ, Fin m → ℂ) ω (Points (R := ℂ) A.hom)
      (Points (R := ℂ) B.hom)) :
    (h.analyticHomEquiv n m h' γ : V →ₗ[ℂ] V') = h.analyticLift h' γ := by
  ext v
  apply (h'.tangentEquiv m).injective
  rw [tangentEquiv_analyticLift]
  simp only [analyticHomEquiv, Equiv.trans_apply, Equiv.subtypeEquiv_apply,
    LinearEquiv.coe_toEquiv, LinearEquiv.arrowCongr_apply,
    ContMDiffMonoidMorphism.mfderivKerEquiv_apply_coe_apply]
  exact (h'.tangentEquiv m).apply_symm_apply _

/-- The holomorphic homomorphism of a linear map `F` that preserves the lattices sends `e v` to
`e' (F v)`. -/
@[simp]
theorem analyticHomEquiv_symm_apply_toMul (h : IsUniformization e) (h' : IsUniformization e')
    (F : {F : V →ₗ[ℂ] V' // ∀ v ∈ e.ker, F v ∈ e'.ker}) (v : V) :
    (h.analyticHomEquiv n m h').symm F (e v).toMul = (e' (F.val v)).toMul := by
  have hF := h.apply_analyticLift h' ((h.analyticHomEquiv n m h').symm F) v
  rw [← coe_analyticHomEquiv_apply, Equiv.apply_symm_apply] at hF
  rw [hF, toMul_ofMul]

end Hom

end TauCeti.SchemePointTopology.IsUniformization
