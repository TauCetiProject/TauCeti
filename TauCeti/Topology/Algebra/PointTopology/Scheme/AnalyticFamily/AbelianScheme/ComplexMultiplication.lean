/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.NumberField.CMType.Action
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Homology
public import TauCeti.Topology.Algebra.PointTopology.Scheme.AnalyticFamily.AbelianScheme.Tangent.Endomorphism
import TauCeti.NumberTheory.NumberField.CyclicAction

/-!
# Complex abelian schemes with complex multiplication

Let `L` be a number field and `A` an abelian scheme over `Spec ℂ` of relative dimension `g`, with an
action `ρ : 𝓞 L →+* End (CommGrp.mk A.toOver)`, where `[L : ℚ] = 2g`. The embeddings `L →+* ℂ`
through which `𝓞 L` acts on a line of the tangent space `T₀A` form a CM type `Φ` of `L`, the **CM
type** of `(A, ρ)`; each of them has a one-dimensional eigenspace and the others do not occur.
There are a uniformisation `e : ℂ^Φ → A(ℂ)` and a nonzero fractional ideal `𝔟` of `L` such that `a`
acts on `A(ℂ)` as multiplication by `(φ a)_φ` on `ℂ^Φ`, and `ker e` is the image of `𝔟`; hence
`A(ℂ) ≃ ℂ^Φ / 𝔟`. The rational homology `ℚ ⊗ H₁(A(ℂ); ℤ)` is one-dimensional over `L`.

The field `L` is not assumed to be totally complex, nor `ρ` to be injective: both follow
(`isTotallyComplex_of_action`, `action_injective`).

## Main definitions

The names are in the namespace `TauCeti.AlgebraicGeometry.AbelianScheme`.

* `tangentCMType ρ hL`: the CM type of `(A, ρ)`.

## Main results

* `mem_tangentCMType`, `finrank_actionEigenspace_eq_one_of_mem_tangentCMType`: the embeddings in the
  CM type are those that occur in `T₀A`, and each occurs once.
* `tangentCMType_eq`: if `T₀A` is isomorphic to `ℂ^Φ`, compatibly with `𝓞 L`, the CM type is `Φ`.
* `exists_isUniformization_tangentCMType`: the uniformisation by `ℂ^Φ`.
* `exists_quotientEquiv_tangentCMType`: the isomorphism of topological groups `ℂ^Φ / 𝔟 ≃ A(ℂ)`.
* `exists_firstHomology_tensorRat_linearEquiv`: `ℚ ⊗ H₁(A(ℂ); ℤ) ≃ L`, compatibly with the
  actions of `𝓞 L`.

## References

* G. Kings and J. Sprang, *Eisenstein-Kronecker classes, integrality of critical values of Hecke
  L-functions and p-adic interpolation*, Ann. of Math. 202 (2025); arXiv:1912.03657v4,
  Proposition 1.11, pp. 10–11, and Remark 4.4, p. 48.
-/

public section

noncomputable section

open CategoryTheory AlgebraicGeometry Module MonObj MonoidalCategory AlgebraicTopology
  TauCeti.HurewiczOne

open scoped TauCeti.PointTopology NumberField TensorProduct nonZeroDivisors

-- For `k = ℤ`, instance search would otherwise find the `ℤ`-linear structure
-- `Linear.preadditiveIntLinear` of a preadditive category instead of that of `ModuleCat ℤ`.
attribute [local instance 1100] ModuleCat.instLinear

namespace TauCeti.AlgebraicGeometry.AbelianScheme

open TauCeti.SchemePointTopology

variable {A : AbelianScheme (Spec (.of ℂ))} [IsCommMonObj A.toOver] {L : Type*} [Field L]
  [NumberField L] (ρ : 𝓞 L →+* CategoryTheory.End (CommGrp.mk A.toOver))

omit [NumberField L] in
/-- An action of the ring of integers of a number field on a complex abelian scheme of positive
relative dimension is injective. -/
theorem action_injective (hA : A.relativeDimension (IsLocalRing.closedPoint ℂ) ≠ 0) :
    Function.Injective ρ := by
  have : Nontrivial A.toAbelianVariety.TangentSpace :=
    Module.nontrivial_of_finrank_pos (R := ℂ) <| by
      rw [finrank_tangentSpace_toAbelianVariety]
      exact Nat.pos_of_ne_zero hA
  have : IsTorsionFree ℤ A.toAbelianVariety.TangentSpace := .trans_faithfulSMul ℤ ℂ _
  exact fun a b h ↦ (tangentAction ρ).action_injective <| by
    rw [tangentAction_apply, tangentAction_apply, h]

variable (hL : finrank ℚ L = 2 * A.relativeDimension (IsLocalRing.closedPoint ℂ))

omit [IsCommMonObj A.toOver] in
include hL in
private theorem finrank_tangentPeriodLattice_eq :
    finrank ℤ A.tangentPeriodLattice = finrank ℚ L :=
  A.finrank_tangentPeriodLattice.trans hL.symm

omit [IsCommMonObj A.toOver] in
include hL in
private theorem finrank_eq_two_mul_finrank_tangentSpace :
    finrank ℚ L = 2 * finrank ℂ A.toAbelianVariety.TangentSpace := by
  rw [finrank_tangentSpace_toAbelianVariety, hL]

include hL in
private theorem exists_span_range_tangentAction_eq_top :
    ∃ v : A.toAbelianVariety.TangentSpace,
      Submodule.span ℝ (Set.range fun a : 𝓞 L ↦ tangentAction ρ a v) = ⊤ :=
  TauCeti.NumberField.exists_span_range_action_eq_top (ρ := tangentAction ρ)
    (fun a _ hv ↦ tangentAction_mem_tangentPeriodLattice ρ a hv) A.span_tangentPeriodLattice
    (finrank_tangentPeriodLattice_eq hL)

/-! ### The CM type -/

/-- **The CM type of a complex abelian scheme with complex multiplication.** For an abelian scheme
`A` over `Spec ℂ` with an action of `𝓞 L`, where `[L : ℚ]` is twice the relative dimension, the set
of embeddings `L →+* ℂ` through which `𝓞 L` acts on a line of the tangent space at zero. -/
def tangentCMType : CMType L :=
  CMType.ofAction (tangentAction ρ) (exists_span_range_tangentAction_eq_top ρ hL)
    (finrank_eq_two_mul_finrank_tangentSpace hL)

variable {ρ hL}

/-- The embeddings in the CM type are those that occur in the tangent space. -/
@[simp]
theorem mem_tangentCMType {σ : L →+* ℂ} :
    σ ∈ tangentCMType ρ hL ↔ (tangentAction ρ).actionEigenspace (σ.comp (algebraMap (𝓞 L) L)) ≠ ⊥ :=
  CMType.mem_ofAction

/-- **Every embedding in the CM type occurs exactly once** in the tangent space. -/
theorem finrank_actionEigenspace_eq_one_of_mem_tangentCMType {σ : L →+* ℂ}
    (hσ : σ ∈ tangentCMType ρ hL) :
    finrank ℂ ((tangentAction ρ).actionEigenspace (σ.comp (algebraMap (𝓞 L) L))) = 1 :=
  (tangentAction ρ).finrank_actionEigenspace_eq_one (NumberField.Embeddings.card L ℂ)
    ((exists_span_range_tangentAction_eq_top ρ hL).imp fun _ ↦
      Submodule.span_eq_top_of_span_eq_top ℝ ℂ _) (mem_tangentCMType.1 hσ)

/-- **Uniqueness of the CM type**: if the tangent space at zero is isomorphic to `ℂ^Φ`, with `a`
acting as multiplication by `(φ a)_φ`, then the CM type is `Φ`. -/
theorem tangentCMType_eq {Φ : CMType L} (F : (Φ → ℂ) ≃ₗ[ℂ] A.toAbelianVariety.TangentSpace)
    (hF : ∀ (a : 𝓞 L) (c : Φ → ℂ),
      F (Φ.evaluation (a : L) * c) = tangentAction ρ a (F c)) :
    tangentCMType ρ hL = Φ :=
  CMType.ofAction_eq F hF _ _

variable (ρ hL)

include ρ hL in
/-- **A number field of degree `2g` whose ring of integers acts on a complex abelian scheme of
relative dimension `g` is totally complex.** -/
theorem isTotallyComplex_of_action : NumberField.IsTotallyComplex L :=
  CMType.nonempty_iff_isTotallyComplex.1 ⟨tangentCMType ρ hL⟩

/-! ### The uniformisation by `ℂ^Φ` -/

/-- **The uniformisation of a complex abelian scheme with complex multiplication.** Let `𝓞 L` act on
`A`, where `[L : ℚ]` is twice the relative dimension, and let `Φ` be the CM type. There are a
uniformisation `e : ℂ^Φ → A(ℂ)`, that is a surjective homomorphism that is a holomorphic immersion
with kernel a lattice, and a nonzero fractional ideal `𝔟` of `L` such that
`e ((φ a)_φ * z) = ρ a (e z)` for `a : 𝓞 L`, and the kernel of `e` is `{(φ b)_φ | b ∈ 𝔟}`. -/
theorem exists_isUniformization_tangentCMType [Fintype (tangentCMType ρ hL)] :
    ∃ (e : (tangentCMType ρ hL → ℂ) →+ Additive (Points (R := ℂ) A.toOver.hom))
      (𝔟 : FractionalIdeal (𝓞 L)⁰ L), IsUniformization e ∧ 𝔟 ≠ 0 ∧
      (∀ (a : 𝓞 L) (z : tangentCMType ρ hL → ℂ),
        e ((tangentCMType ρ hL).evaluation (a : L) * z) =
          .ofMul (map (ρ a).asHom.hom.hom.hom.left (Over.w (ρ a).asHom.hom.hom.hom)
            (e z).toMul)) ∧
      ∀ z : tangentCMType ρ hL → ℂ,
        e z = 0 ↔ ∃ b ∈ 𝔟, (tangentCMType ρ hL).evaluation b = z := by
  obtain ⟨F, 𝔟, h𝔟, hF, hmem⟩ := CMType.exists_linearEquiv_mem_iff (ρ := tangentAction ρ)
    (fun a _ hv ↦ tangentAction_mem_tangentPeriodLattice ρ a hv) A.span_tangentPeriodLattice
    (finrank_tangentPeriodLattice_eq hL) (tangentCMType ρ hL) fun _ ↦ mem_tangentCMType
  -- The chosen uniformisation by `ℂᵍ`, precomposed with `ℂ^Φ ≃ T₀A ≃ ℂᵍ`.
  let E := toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization
  let G := (F.trans E.symm).toContinuousLinearEquiv
  let e := A.uniformization.comp G.toLinearEquiv.toAddMonoidHom
  have he (z : tangentCMType ρ hL → ℂ) : e z = A.tangentExp (F z) := by
    -- Both facts hold by definition of the composites `e` and `G`.
    have he' : e z = A.uniformization (G z) := rfl
    have hG : G z = E.symm (F z) := rfl
    rw [he', ← tangentExp_toAbelianVarietyTangentSpaceEquiv A.isUniformization_uniformization, hG,
      E.apply_symm_apply]
  refine ⟨e, 𝔟, A.isUniformization_uniformization.comp_continuousLinearEquiv G, h𝔟,
    fun a z ↦ ?_, fun z ↦ ?_⟩
  · rw [he, he, hF, tangentAction_apply, tangentExp_tangentEnd]
  · rw [he, ← mem_tangentPeriodLattice_iff]
    exact hmem z

/-- **The complex points of an abelian scheme with complex multiplication are `ℂ^Φ / 𝔟`**, for the
CM type `Φ` and a nonzero fractional ideal `𝔟` of `L`, embedded in `ℂ^Φ` by `b ↦ (φ b)_φ`: there is
an isomorphism of topological groups that takes multiplication by `(φ a)_φ` to the action of
`a : 𝓞 L`. By `exists_isUniformization_tangentCMType` it can be chosen to be induced by a
holomorphic immersion `ℂ^Φ → A(ℂ)`. -/
theorem exists_quotientEquiv_tangentCMType :
    ∃ 𝔟 : FractionalIdeal (𝓞 L)⁰ L, 𝔟 ≠ 0 ∧
      ∃ I : (tangentCMType ρ hL → ℂ) ⧸ (𝔟 : Submodule (𝓞 L) L).toAddSubgroup.map
          (tangentCMType ρ hL).evaluation.toAddMonoidHom ≃ₜ+
            Additive (Points (R := ℂ) A.toOver.hom),
        ∀ (a : 𝓞 L) (z : tangentCMType ρ hL → ℂ),
          I (QuotientAddGroup.mk ((tangentCMType ρ hL).evaluation (a : L) * z)) =
            .ofMul (map (ρ a).asHom.hom.hom.hom.left (Over.w (ρ a).asHom.hom.hom.hom)
              (I (QuotientAddGroup.mk z)).toMul) := by
  let _ := Fintype.ofFinite (tangentCMType ρ hL)
  obtain ⟨e, 𝔟, he, h𝔟, hmul, hker⟩ := exists_isUniformization_tangentCMType ρ hL
  have hK : e.ker = (𝔟 : Submodule (𝓞 L) L).toAddSubgroup.map
      (tangentCMType ρ hL).evaluation.toAddMonoidHom :=
    AddSubgroup.ext fun z ↦ by
      simp only [AddMonoidHom.mem_ker, hker, AddSubgroup.mem_map, Submodule.mem_toAddSubgroup,
        FractionalIdeal.mem_coeToSubmodule, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass]
  refine ⟨𝔟, h𝔟, ?_⟩
  rw [← hK]
  exact ⟨he.quotientKerEquiv, fun a z ↦ by
    rw [he.quotientKerEquiv_mk, he.quotientKerEquiv_mk, hmul]⟩

/-! ### The period lattice and the first homology -/

include hL in
/-- **The rational period lattice is one-dimensional over `L`**: there is an isomorphism
`ℚ ⊗ Λ ≃ L`, for the period lattice `Λ` in the tangent space, that takes the action of `a : 𝓞 L` to
multiplication by `a`. -/
theorem exists_tangentPeriodLattice_tensorRat_linearEquiv :
    ∃ J : ℚ ⊗[ℤ] A.tangentPeriodLattice ≃ₗ[ℚ] L, ∀ (a : 𝓞 L) (x : A.tangentPeriodLattice),
      J (1 ⊗ₜ ⟨tangentAction ρ a x, tangentAction_mem_tangentPeriodLattice ρ a x.property⟩) =
        a * J (1 ⊗ₜ x) :=
  TauCeti.NumberField.exists_tensorRat_linearEquiv_of_action (ρ := tangentAction ρ)
    (fun a _ hv ↦ tangentAction_mem_tangentPeriodLattice ρ a hv)
    (finrank_tangentPeriodLattice_eq hL)

omit [IsCommMonObj A.toOver] in
/-- `firstHomologyEquivPeriodLattice_singularHomologyMap` for a morphism `g` over `Spec ℂ` that is
the underlying morphism of a homomorphism `f`. -/
private theorem firstHomologyEquivPeriodLattice_singularHomologyMap_of_eq {f : A ⟶ A}
    {g : A.toOver ⟶ A.toOver} (hg : toOverHom f = g)
    (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) :
    A.firstHomologyEquivPeriodLattice (ContinuousMap.singularHomologyMap ℤ 1
      ⟨map (R := ℂ) g.left (Over.w g), continuous_map _ _⟩ c) =
        periodLatticeMap f (A.firstHomologyEquivPeriodLattice c) := by
  subst hg
  exact firstHomologyEquivPeriodLattice_singularHomologyMap f c

include hL in
/-- **The rational first homology is one-dimensional over `L`**: there is an isomorphism
`ℚ ⊗ H₁(A(ℂ); ℤ) ≃ L` that takes the map induced by the endomorphism `ρ a` of `A`, for `a : 𝓞 L`,
to multiplication by `a`. -/
theorem exists_firstHomology_tensorRat_linearEquiv :
    ∃ J : ℚ ⊗[ℤ]
        (((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1) ≃ₗ[ℚ] L,
      ∀ (a : 𝓞 L)
        (c : ((singularChains ℤ).obj (TopCat.of (Points (R := ℂ) A.toOver.hom))).homology 1),
        J (1 ⊗ₜ ContinuousMap.singularHomologyMap ℤ 1
          ⟨map (R := ℂ) (ρ a).asHom.hom.hom.hom.left (Over.w (ρ a).asHom.hom.hom.hom),
            continuous_map _ _⟩ c) = a * J (1 ⊗ₜ c) := by
  obtain ⟨J, hJ⟩ := exists_tangentPeriodLattice_tensorRat_linearEquiv ρ hL
  let P := A.firstHomologyEquivPeriodLattice.trans A.periodLatticeEquiv
  have hPc (c) : P c = A.periodLatticeEquiv (A.firstHomologyEquivPeriodLattice c) := rfl
  refine ⟨(TensorProduct.AlgebraTensorModule.congr (.refl ℚ ℚ) P).trans J, fun a c ↦ ?_⟩
  have hP : P (ContinuousMap.singularHomologyMap ℤ 1
      ⟨map (R := ℂ) (ρ a).asHom.hom.hom.hom.left (Over.w (ρ a).asHom.hom.hom.hom),
        continuous_map _ _⟩ c) =
      ⟨tangentAction ρ a (P c), tangentAction_mem_tangentPeriodLattice ρ a (P c).property⟩ := by
    refine Subtype.ext ?_
    rw [hPc, firstHomologyEquivPeriodLattice_singularHomologyMap_of_eq
        (toOverHom_homEquivCommGrp_symm_apply (ρ a).asHom),
      coe_periodLatticeEquiv_periodLatticeMap, ← tangentEnd_apply, ← hPc,
      ← tangentAction_apply]
  rw [LinearEquiv.trans_apply, LinearEquiv.trans_apply,
    TensorProduct.AlgebraTensorModule.congr_tmul, TensorProduct.AlgebraTensorModule.congr_tmul, hP]
  exact hJ a (P c)

end TauCeti.AlgebraicGeometry.AbelianScheme
