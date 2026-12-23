/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.Evens.Norm.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Cup.TrivialF2.GradedAlgebra
public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.MackeySubgroup
public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.TrivialF2
public import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Resolution
public import TauCeti.RepresentationTheory.Tensor.Induction.TrivialF2.PiResolution

/-!
# The double-coset formula for the Evens norm

Let `U` be a compact open subgroup of finite index in a topological group `G`, with Evens norm
`N_U^G : Hⁿ(U, 𝔽₂) → H^{[G : U] n}(G, 𝔽₂)`, and let `V` be a subgroup of `G`. Choose a
representative `r D` of each double coset `D ∈ V \ G / U`, and let `W_D = V ∩ (r D) U (r D)⁻¹` be
the Mackey subgroups, with `ψ_D : W_D → U`, `y ↦ (r D)⁻¹ y (r D)`. Suppose that every `W_D` is
compact, as holds for instance when `V` is closed. The double-coset formula of Evens (1963), §6,
Proposition 2, states

```
res_V (N_U^G x) = ∏_D N_{W_D}^V (ψ_D^* x)      in ⊕ m, H^m(V, 𝔽₂),
```

a cup product in the graded mod-two cohomology algebra `TauCeti.gradedCohomF2`
(`OpenSubgroup.of_trivialF2ResMap_evensNorm`). The factor of `D` has degree `[V : W_D] n`, and
these degrees add up to `[G : U] n` because `V` acts on `G ⧸ U` with the orbits `D`. With a single
double coset and `V` a subgroup, this is the restriction case of
`OpenSubgroup.trivialF2Map_evensNorm_of_surjective`.

The norm of `x` is the class of the diagonal tensor `w ⊗ ⋯ ⊗ w` of a cocycle `w` representing
`x`, carried to `𝔽₂` by multiplying the tensor factors. Restricted to `V`, the Mackey comparison
regroups the factors by the orbits of `V`, which turns the class into the class of the tensor
product over `D` of the diagonal tensors of the pullbacks `ψ_D^* w`
(`TauCeti.coeffMap_res_smoothTensorInducedDiagonalClass`). Multiplying the factors of each orbit
and then multiplying over the orbits is multiplying all of them, so the coefficient maps agree. On
the tensor product of the orbitwise classes, multiplying within the orbits and then over them is
the cup product of the orbitwise norms
(`TauCeti.of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass`).

## Main results

* `OpenSubgroup.of_trivialF2ResMap_evensNorm`: the double-coset formula for the Evens norm with
  trivial `𝔽₂` coefficients, in the graded cohomology algebra of the subgroup.

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Trans. Amer. Math. Soc. **108** (1963), §6, Proposition 2.
-/

public section

namespace OpenSubgroup

open TauCeti CategoryTheory

universe u

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- tensor induction is formed with.
attribute [local instance 1100] DiscreteRep.module

section Factor

variable {H K : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

variable [CompactSpace K]

variable (W : OpenSubgroup H) [W.toSubgroup.FiniteIndex]
  [CompactSpace W.toSubgroup] [Fintype (H ⧸ W.toSubgroup)]

/-- The norm of a pulled-back class. If `x` is the class of the cocycle `w` of `K`, the norm from
`W` of `ψ^* x` is the class of the diagonal tensor of the pullback `ψ^* w`, carried to `𝔽₂` by
the coefficient map `smoothTensorInducedResTrivialF2Hom`. -/
private theorem evensNorm_trivialF2Map_gradedCohomologyClass (ψ : W.toSubgroup →ₜ* K)
    (t : W.toSubgroup.LeftTransversal) {n : ℕ} {w : (trivialF2 K).gradedResolutionModule}
    (hw : w ∈ (trivialF2 K).gradedResolutionPiece n)
    (hinv : ∀ g, (trivialF2 K).gradedResolutionTopRep.ρ g w = w)
    (hdw : (trivialF2 K).gradedResolutionDifferential w = 0) :
    W.evensNorm (trivialF2Map ψ n ((TopRep.gradedResolutionContraction
        (isSmoothDiscrete_trivialF2 K)).gradedCohomologyClass w hw hinv
        ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw))) =
      (continuousCohomologyFunctor _ _ (Fintype.card (H ⧸ W.toSubgroup) * n)).map
        (smoothTensorInducedResTrivialF2Hom W.toSubgroup W.isOpen' t ψ).hom
        (smoothTensorInducedDiagonalClass.{0, u, u} W.toSubgroup W.isOpen' t
          ((smoothResFunctor ℤ (ψ : W.toSubgroup →* K) ψ.continuous).obj
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩)
          (trivialF2_add_self K)
          ((smoothGradedResolutionResMap (ψ : W.toSubgroup →* K) ψ.continuous
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w)
          (smoothGradedResolutionResMap_mem_piece (ψ : W.toSubgroup →* K) ψ.continuous
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩ hw)
          (smoothGradedResolutionResMap_invariant (ψ : W.toSubgroup →* K) ψ.continuous
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩ hinv)
          (smoothGradedResolutionResMap_differential_eq_zero (ψ : W.toSubgroup →* K) ψ.continuous
            ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩ hdw)) := by
  -- Split the coefficient map. The composite lives in the full subcategory of smooth
  -- representations, whose morphisms are read in `TopRep` only up to unfolding, hence `erw`.
  rw [smoothTensorInducedResTrivialF2Hom_def]
  erw [ObjectProperty.FullSubcategory.comp_hom, Functor.map_comp, ConcreteCategory.comp_apply]
  -- Push the identification of the pulled-back coefficients into the cocycle.
  have h := Subgroup.coeffMap_smoothTensorInducedDiagonalClass.{0, u, u} W.toSubgroup W.isOpen' t
    (eqToHom (smoothResFunctor_trivialF2 K (ψ : W.toSubgroup →* K) ψ.continuous))
    (trivialF2_add_self K) (trivialF2_add_self W.toSubgroup) (n := n)
    (z := (smoothGradedResolutionResMap (ψ : W.toSubgroup →* K) ψ.continuous
      ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩).hom.hom w)
    (smoothGradedResolutionResMap_mem_piece (ψ : W.toSubgroup →* K) ψ.continuous
      ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩ hw)
    (smoothGradedResolutionResMap_invariant (ψ : W.toSubgroup →* K) ψ.continuous
      ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩ hinv)
    (smoothGradedResolutionResMap_differential_eq_zero (ψ : W.toSubgroup →* K) ψ.continuous
      ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩ hdw)
  refine Eq.trans ?_ (congrArg (ConcreteCategory.hom ((continuousCohomologyFunctor _ _ _).map
    (smoothTensorInducedTrivialF2Iso H W.toSubgroup W.isOpen' t).hom.hom)) h).symm
  -- On the left, pull the class back to `W` and take its norm.
  rw [trivialF2Map_def, TopRep.map_gradedResolutionContraction_gradedCohomologyClass ψ
    (isSmoothDiscrete_trivialF2 K) (isSmoothDiscrete_trivialF2 W.toSubgroup)]
  refine (evensNorm_gradedCohomologyClass W t _ _
    (TopRep.gradedResolutionMap_differential_eq_zero ψ _ hdw)).trans ?_
  -- Both cocycles pull `w` back along `ψ` and then identify the coefficients.
  refine congrArg _ ?_
  congr 1
  rw [smoothGradedResolutionResMap_hom_hom_apply]
  refine Eq.trans ?_ (DFunLike.congr_fun (TopRep.gradedResolutionMap_comp _
    (ContinuousMonoidHom.id _) _ _) w)
  congr 1
  -- The identity of the restricted coefficients is the identity only after unfolding the
  -- restriction along `ContinuousMonoidHom.id`, hence `erw`.
  erw [CategoryTheory.Functor.map_id, Category.id_comp]
  exact congrArg (TopRep.gradedResolutionMap ψ)
    (eqToHom_map (ObjectProperty.ι (IsSmoothDiscrete ℤ (G := W.toSubgroup)))
    (smoothResFunctor_trivialF2 K (ψ : W.toSubgroup →* K) ψ.continuous)).symm

end Factor

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U : OpenSubgroup G) [U.toSubgroup.FiniteIndex] [CompactSpace U.toSubgroup]
  [Fintype (G ⧸ U.toSubgroup)] (V : Subgroup G)
  (r : DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U.toSubgroup (r D) = D)
  [∀ D, CompactSpace ((mackeySubgroup (r D) U.toSubgroup V).subgroupOf V)]
  [∀ D, Fintype (V ⧸ (mackeySubgroup (r D) U.toSubgroup V).subgroupOf V)]

include hr in
/-- The orbitwise step of the double-coset formula. Push the class of the tensor product over the
double cosets of the diagonal tensors of the pullbacks of `w` to `𝔽₂` by multiplying the factors
within each orbit and then over the orbits: the result is the cup product of the orbitwise norms. -/
private theorem of_coeffMap_smoothPiTensorProductTrivialF2Mul_eq_prod_evensNorm {k : ℕ}
    (e : DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G) ≃ Fin k)
    (t : ∀ D, ((mackeySubgroup (r D) U.toSubgroup V).subgroupOf V).LeftTransversal)
    [∀ D, LinearOrder (V ⧸ (mackeySubgroup (r D) U.toSubgroup V).subgroupOf V)] {n : ℕ}
    {w : (trivialF2 U.toSubgroup).gradedResolutionModule}
    (hw : w ∈ (trivialF2 U.toSubgroup).gradedResolutionPiece n)
    (hwinv : ∀ g, (trivialF2 U.toSubgroup).gradedResolutionTopRep.ρ g w = w)
    (hdw : (trivialF2 U.toSubgroup).gradedResolutionDifferential w = 0) :
    DirectSum.of (cohomF2 V) _ ((continuousCohomologyFunctor _ _ _).map
      (smoothPiTensorProductTrivialF2Mul fun i ↦ smoothTensorInducedResTrivialF2Hom
          ((mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V)
          (U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i)))
          (t (e.symm i)) ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩).hom
      ((smoothTensorInducedPiResolutionContraction
        (fun i ↦ (mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V)
        (fun i ↦ U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i)))
        (fun i ↦ t (e.symm i))
        (fun i ↦ (smoothResFunctor ℤ (mackeyToH (r (e.symm i)) U.toSubgroup V)
          (U.toSubgroup.continuous_mackeyToH V (r (e.symm i)))).obj
            ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩)
        (fun _ ↦ trivialF2_add_self U.toSubgroup)).gradedCohomologyClass
        (PiTensorProduct.tprod ℤ fun i ↦ PiTensorProduct.tprod ℤ
          fun _ : V ⧸ (mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V ↦
            (smoothGradedResolutionResMap (mackeyToH (r (e.symm i)) U.toSubgroup V)
              (U.toSubgroup.continuous_mackeyToH V (r (e.symm i)))
              ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩).hom.hom w)
        (tprod_smoothGradedResolutionResMap_mem_totalDegreePiece U.toSubgroup V U.isOpen' r hr t
          _ e hw)
        (piTensorProduct_ρ_tprod_tprod_const _ _ _ _ fun i ↦
          smoothGradedResolutionResMap_invariant (mackeyToH (r (e.symm i)) U.toSubgroup V)
            (U.toSubgroup.continuous_mackeyToH V (r (e.symm i)))
            ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ hwinv)
        (smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero _ _ _ _ fun i ↦
          smoothGradedResolutionResMap_differential_eq_zero
            (mackeyToH (r (e.symm i)) U.toSubgroup V)
            (U.toSubgroup.continuous_mackeyToH V (r (e.symm i)))
            ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ hdw))) =
      ∏ i, DirectSum.of (cohomF2 V) _
        ((⟨(mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V,
          U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i))⟩ :
            OpenSubgroup V).evensNorm
          (trivialF2Map ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩ n
            ((TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
              ).gradedCohomologyClass w hw hwinv
                ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw)))) := by
  -- The Mackey subgroups, the pullbacks along `ψ i` of the coefficients and of `w`.
  let W (i : Fin k) := (mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V
  have hW (i : Fin k) := U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i))
  let ψ (i : Fin k) : W i →ₜ* U.toSubgroup :=
    ⟨mackeyToH (r (e.symm i)) U.toSubgroup V, U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩
  let A (i : Fin k) := (smoothResFunctor ℤ (ψ i : W i →* U.toSubgroup) (ψ i).continuous).obj
    ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩
  let y (i : Fin k) : (A i).obj.gradedResolutionModule :=
    (smoothGradedResolutionResMap (ψ i : W i →* U.toSubgroup) (ψ i).continuous
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩).hom.hom w
  -- They are invariant cocycles of degree `n`, and the degrees add up to `[G : U] n`.
  have hy (i : Fin k) : y i ∈ (A i).obj.gradedResolutionPiece n :=
    smoothGradedResolutionResMap_mem_piece (ψ i : W i →* U.toSubgroup) (ψ i).continuous
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ hw
  have hyinv (i : Fin k) (v : W i) : (A i).obj.gradedResolutionTopRep.ρ v (y i) = y i :=
    smoothGradedResolutionResMap_invariant (ψ i : W i →* U.toSubgroup) (ψ i).continuous
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ hwinv v
  have hdy (i : Fin k) : (A i).obj.gradedResolutionDifferential (y i) = 0 :=
    smoothGradedResolutionResMap_differential_eq_zero (ψ i : W i →* U.toSubgroup) (ψ i).continuous
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ hdw
  -- The orbits of `V` on `G ⧸ U` are the double cosets, so the indices `[V : W_D]` add up to
  -- `[G : U]`; enumerate the double cosets along `e`.
  have hdeg : ∑ i, Fintype.card (V ⧸ W i) * n = Fintype.card (G ⧸ U.toSubgroup) * n := by
    have h := index_eq_sum_relIndex_mackeySubgroup U.toSubgroup V r hr
    rw [Subgroup.index_eq_card, Nat.card_eq_fintype_card] at h
    rw [← Finset.sum_mul, h]
    congr 1
    -- The sum over the double cosets is taken with `Fintype.ofFinite`, hence `Finset.sum_equiv`.
    exact Finset.sum_equiv e.symm (fun _ ↦ by simp only [Finset.mem_univ]) fun i _ ↦ by
      rw [Subgroup.relIndex, Subgroup.index_eq_card, Nat.card_eq_fintype_card]
  -- Read the class in the degree `∑_D [V : W_D] n` of its tensor factors; the degree transport is
  -- invisible in the direct sum. The coefficient map is stated for the smooth coefficients, whose
  -- underlying morphism is read in `TopRep` only after unfolding, hence `erw`.
  erw [(smoothTensorInducedPiResolutionContraction W hW (fun i ↦ t (e.symm i)) A
      (fun _ ↦ trivialF2_add_self U.toSubgroup)).coeffMap_gradedCohomologyClass_degreeCast
      (smoothPiTensorProductTrivialF2Mul fun i ↦
        smoothTensorInducedResTrivialF2Hom (W i) (hW i) (t (e.symm i)) (ψ i)).hom
      hdeg rfl (tprod_tprod_const_mem_totalDegreePiece _ _ _ _ hy)
      (hinv := piTensorProduct_ρ_tprod_tprod_const _ _ _ _ hyinv)
      (hdz := smoothPiTensorProductDifferential_tprod_tprod_const_eq_zero _ _ _ _ hdy),
    cohomF2.of_degreeCast]
  -- The class is the cup product of the orbitwise classes, each of which is a norm.
  refine (of_coeffMap_smoothPiTensorProductTrivialF2Mul_gradedCohomologyClass W hW
    (fun i ↦ t (e.symm i)) A (fun _ ↦ trivialF2_add_self U.toSubgroup)
    (fun i ↦ smoothTensorInducedResTrivialF2Hom (W i) (hW i) (t (e.symm i)) (ψ i))
    (n := fun _ ↦ n) hy hyinv hdy).trans (Finset.prod_congr rfl fun i _ ↦ congrArg _
      (evensNorm_trivialF2Map_gradedCohomologyClass ⟨W i, hW i⟩ (ψ i) (t (e.symm i)) hw hwinv
        hdw).symm)

include hr in
/-- The double-coset formula for the class of a cocycle `w` of the total resolution, with the
double cosets enumerated by `e`. -/
private theorem of_trivialF2ResMap_evensNorm_gradedCohomologyClass {k : ℕ}
    (e : DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G) ≃ Fin k) {n : ℕ}
    {w : (trivialF2 U.toSubgroup).gradedResolutionModule}
    (hw : w ∈ (trivialF2 U.toSubgroup).gradedResolutionPiece n)
    (hwinv : ∀ g, (trivialF2 U.toSubgroup).gradedResolutionTopRep.ρ g w = w)
    (hdw : (trivialF2 U.toSubgroup).gradedResolutionDifferential w = 0) :
    DirectSum.of (cohomF2 V) _ (trivialF2ResMap G V _ (U.evensNorm
      ((TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
        ).gradedCohomologyClass w hw hwinv
          ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw)))) =
      ∏ i, DirectSum.of (cohomF2 V) _
        ((⟨(mackeySubgroup (r (e.symm i)) U.toSubgroup V).subgroupOf V,
          U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r (e.symm i))⟩ :
            OpenSubgroup V).evensNorm
          (trivialF2Map ⟨mackeyToH (r (e.symm i)) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r (e.symm i))⟩ n
            ((TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
              ).gradedCohomologyClass w hw hwinv
                ((TopRep.gradedResolutionTopRepDifferential_apply _ w).trans hdw)))) := by
  classical
  -- Choose transversals and orders on the coset spaces.
  let s : U.toSubgroup.LeftTransversal := default
  let t : ∀ D, ((mackeySubgroup (r D) U.toSubgroup V).subgroupOf V).LeftTransversal :=
    fun _ ↦ default
  let : ∀ D, LinearOrder (V ⧸ (mackeySubgroup (r D) U.toSubgroup V).subgroupOf V) :=
    fun _ ↦ LinearOrder.lift' _ (Fintype.equivFin _).injective
  -- Restrict the norm through the Mackey comparison: it becomes the class of the tensor product
  -- over the double cosets of the diagonal tensors of the pullbacks of `w`. The coefficient map
  -- is a composite of smooth morphisms read in `TopRep` only after unfolding, hence `erw`.
  rw [evensNorm_gradedCohomologyClass U s hw hwinv hdw,
    trivialF2ResMap_coeffMap_smoothTensorInducedTrivialF2Iso G U.toSubgroup V U.isOpen' r hr t s e]
  rw [smoothTensorInducedMackeyTrivialF2Hom_def]
  erw [← Category.assoc, Functor.map_comp, ConcreteCategory.comp_apply,
    coeffMap_res_smoothTensorInducedDiagonalClass U.toSubgroup V U.isOpen' r hr t s
      ⟨trivialF2 U.toSubgroup, isSmoothDiscrete_trivialF2 U.toSubgroup⟩ e
      (trivialF2_add_self U.toSubgroup) hdw hwinv hw]
  exact of_coeffMap_smoothPiTensorProductTrivialF2Mul_eq_prod_evensNorm U V r hr e t hw hwinv hdw

include hr in
/-- **The double-coset formula for the Evens norm.** Let `U` be a compact open subgroup of finite
index in `G`, `V` a subgroup of `G`, and `r D` a representative of each double coset
`D ∈ V \ G / U`, and suppose that every Mackey subgroup `W_D = V ∩ (r D) U (r D)⁻¹` is compact
(for instance when `V` is closed). Then the restriction to `V` of the norm `N_U^G x` is the cup
product over the double cosets of the norms from the Mackey subgroups `W_D` of the pullbacks of `x`
along `ψ_D : W_D → U`, `y ↦ (r D)⁻¹ y (r D)`:
`res_V (N_U^G x) = ∏_D N_{W_D}^V (ψ_D^* x)` in the graded mod-two cohomology algebra of `V`. -/
theorem of_trivialF2ResMap_evensNorm
    [Fintype (DoubleCoset.Quotient (V : Set G) (U.toSubgroup : Set G))] {n : ℕ}
    (x : continuousCohomology n (trivialF2 U.toSubgroup)) :
    DirectSum.of (cohomF2 V) _ (trivialF2ResMap G V _ (U.evensNorm x)) =
      ∏ D, DirectSum.of (cohomF2 V) _
        ((⟨(mackeySubgroup (r D) U.toSubgroup V).subgroupOf V,
          U.toSubgroup.isOpen_mackeySubgroup_subgroupOf V U.isOpen' (r D)⟩ :
            OpenSubgroup V).evensNorm
          (trivialF2Map ⟨mackeyToH (r D) U.toSubgroup V,
            U.toSubgroup.continuous_mackeyToH V (r D)⟩ n x)) := by
  -- Represent `x` by a cocycle `w` of the total resolution.
  obtain ⟨z, hz, rfl⟩ := TopRep.exists_cochainClass_eq x
  have hw := (trivialF2 U.toSubgroup).cochainToGradedResolution_mem n z
  have hwinv := (trivialF2 U.toSubgroup).cochainToGradedResolution_invariant n z
  have hdw : (trivialF2 U.toSubgroup).gradedResolutionDifferential
      ((trivialF2 U.toSubgroup).cochainToGradedResolution n z) = 0 := by
    rw [TopRep.gradedResolutionDifferential_cochainToGradedResolution, hz, map_zero]
  have hx : (trivialF2 U.toSubgroup).cochainClass n z hz =
      (TopRep.gradedResolutionContraction (isSmoothDiscrete_trivialF2 U.toSubgroup)
        ).gradedCohomologyClass _ hw hwinv
          ((TopRep.gradedResolutionTopRepDifferential_apply _ _).trans hdw) := by
    rw [TopRep.gradedCohomologyClass_eq_degreeCast_cochainClass _ rfl z hz _ rfl,
      ContinuousCohomology.degreeCast_rfl, Iso.refl_hom, ConcreteCategory.id_apply]
  -- Enumerate the double cosets.
  rw [hx, of_trivialF2ResMap_evensNorm_gradedCohomologyClass U V r hr (Fintype.equivFin _) hw
    hwinv hdw]
  exact Fintype.prod_equiv (Fintype.equivFin _).symm _ _ fun _ ↦ rfl

end OpenSubgroup
