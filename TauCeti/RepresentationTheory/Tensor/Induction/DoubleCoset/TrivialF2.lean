/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Tensor.Induction.DoubleCoset.Discrete
public import TauCeti.RepresentationTheory.Tensor.Induction.Naturality.Group
public import TauCeti.RepresentationTheory.Tensor.Induction.TrivialF2.Basic
public import TauCeti.RepresentationTheory.Tensor.Pi.TrivialF2
public import TauCeti.RingTheory.PiTensorProduct.Surjective

/-!
# Trivial F₂ coefficients in the tensor-induction Mackey formula

The coefficient identification for tensor induction multiplies the tensor factors. The Mackey
comparison regroups those factors by double cosets, so normalization after that comparison is
normalization in each orbit followed by multiplication over the orbits. The theorem
`smoothTensorInducedTrivialF2Iso_mackey` establishes this as an equality of linear maps, not just
on pure tensors. It is the coefficient compatibility needed to read the double-coset formula for
the Evens norm in canonical trivial coefficients.

The subgroup receiving the restriction need not be open or have finite index. Only the subgroup
from which tensor induction is taken must be open and have finite index. We state the square on
the underlying modules of the smooth Mackey comparison, retaining the original coefficient
carrier in every factor; restriction and conjugation change its action, not its carrier.

The same compatibility is also stated for morphisms of coefficient objects. Tensor induction of
trivial coefficients pulled back along a continuous homomorphism maps to `𝔽₂` by
`TauCeti.smoothTensorInducedResTrivialF2Hom`, which multiplies the tensor factors
(`TauCeti.trivialF2Equiv_smoothTensorInducedResTrivialF2Hom_tprod`). The inverse Mackey comparison
followed by the product of these orbitwise maps is `TauCeti.smoothTensorInducedMackeyTrivialF2Hom`.
It is the restriction to `V` of the coefficient identification of the tensor induction from `U`
(`TauCeti.resFunctor_map_smoothTensorInducedTrivialF2Iso_hom`), so restriction to `V` on
cohomology commutes with the two coefficient maps
(`TauCeti.trivialF2ResMap_coeffMap_smoothTensorInducedTrivialF2Iso`).

## References

* L. Evens, *A generalization of the transfer map in the cohomology of groups*,
  Transactions of the American Mathematical Society 108 (1963), §6, Proposition 2.
-/

public section

open scoped TensorProduct

universe u

namespace TauCeti

section Factor

open CategoryTheory

variable {H K : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- tensor induction is formed with.
attribute [local instance 1100] DiscreteRep.module

/-- The coefficient map of tensor induction of pulled-back trivial `𝔽₂` coefficients: tensor
induction from `W` of the identification of the restriction of `trivialF2 K` along `ψ` with
`trivialF2 W`, followed by multiplication of the tensor factors
(`TauCeti.smoothTensorInducedTrivialF2Iso`). Its defining composite is
`TauCeti.smoothTensorInducedResTrivialF2Hom_def`. -/
noncomputable def smoothTensorInducedResTrivialF2Hom (W : Subgroup H)
    (hW : IsOpen (W : Set H)) [W.FiniteIndex] (t : W.LeftTransversal) (ψ : W →ₜ* K) :
    (toSmoothDiscrete ℤ H).obj (DiscreteRep.tensorInduced W hW t ((ofSmoothDiscrete ℤ W).obj
      ((smoothResFunctor ℤ (ψ : W →* K) ψ.continuous).obj
        ⟨trivialF2 K, isSmoothDiscrete_trivialF2 K⟩))) ⟶
      ⟨trivialF2 H, isSmoothDiscrete_trivialF2 H⟩ :=
  (smoothTensorInductionFunctor ℤ H W hW t).map
      (eqToHom (smoothResFunctor_trivialF2 K (ψ : W →* K) ψ.continuous)) ≫
    (smoothTensorInducedTrivialF2Iso H W hW t).hom

/-- The coefficient map `TauCeti.smoothTensorInducedResTrivialF2Hom` is tensor induction of the
identification of the pulled-back coefficients, followed by multiplication of the tensor
factors. -/
theorem smoothTensorInducedResTrivialF2Hom_def (W : Subgroup H)
    (hW : IsOpen (W : Set H)) [W.FiniteIndex] (t : W.LeftTransversal) (ψ : W →ₜ* K) :
    smoothTensorInducedResTrivialF2Hom W hW t ψ =
      (smoothTensorInductionFunctor ℤ H W hW t).map
          (eqToHom (smoothResFunctor_trivialF2 K (ψ : W →* K) ψ.continuous)) ≫
        (smoothTensorInducedTrivialF2Iso H W hW t).hom :=
  (rfl)

/-- The coefficient map `TauCeti.smoothTensorInducedResTrivialF2Hom` multiplies the values of the
tensor factors. -/
@[simp]
theorem trivialF2Equiv_smoothTensorInducedResTrivialF2Hom_tprod (W : Subgroup H)
    (hW : IsOpen (W : Set H)) [W.FiniteIndex] [Fintype (H ⧸ W)] (t : W.LeftTransversal)
    (ψ : W →ₜ* K) (y : H ⧸ W → (trivialF2 K).V) :
    trivialF2Equiv H ((smoothTensorInducedResTrivialF2Hom W hW t ψ).hom.hom
      (PiTensorProduct.tprod ℤ y)) = ∏ q, trivialF2Equiv K (y q) := by
  -- Retain the module instances of the coefficient morphisms.
  let := (trivialF2 K).hV2
  let := (trivialF2 W).hV2
  let φ z := trivialF2Equiv H ((smoothTensorInducedTrivialF2Iso H W hW t).hom.hom.hom z)
  rw [smoothTensorInducedResTrivialF2Hom_def]
  refine (congrArg (trivialF2Equiv H) (TopRep.comp_apply _ _ _)).trans ?_
  refine (congrArg φ (smoothTensorInductionFunctor_map_hom_hom_apply _ _ _ _ _ _ _)).trans ?_
  refine (congrArg φ (PiTensorProduct.map_tprod _ y)).trans ?_
  refine (smoothTensorInducedTrivialF2Iso_hom_apply_piTensorProduct_tprod H W hW t _).trans ?_
  -- The identification multiplies over its own enumeration of the cosets, by a `Fintype`
  -- instance that may differ from the given one; `Finset.prod_equiv` compares the two universes.
  exact Finset.prod_equiv (Equiv.refl _) (fun q ↦ by simp only [Finset.mem_univ]) fun q _ ↦
    eqToHom_smoothResFunctor_trivialF2_apply K (ψ : W →* K) ψ.continuous (y q)

end Factor

variable (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (U V : Subgroup G) (hU : IsOpen (U : Set G)) [U.FiniteIndex]
  (r : DoubleCoset.Quotient (V : Set G) (U : Set G) → G)
  (hr : ∀ D, DoubleCoset.mk V U (r D) = D)
  (t : ∀ D, ((mackeySubgroup (r D) U V).subgroupOf V).LeftTransversal)
  (s : U.LeftTransversal)

/-- The finite coset set indexing the original tensor induction. -/
noncomputable local instance mackeyTrivialF2QuotientFintype : Fintype (G ⧸ U) :=
  U.fintypeQuotientOfFiniteIndex
/-- The finite set of orbits of `V` on the original coset set. -/
noncomputable local instance mackeyTrivialF2DoubleCosetFintype :
    Fintype (DoubleCoset.Quotient (V : Set G) (U : Set G)) := Fintype.ofFinite _
/-- The finite coset set indexing one orbitwise tensor induction. -/
noncomputable local instance mackeyTrivialF2OrbitFintype
    (D : DoubleCoset.Quotient (V : Set G) (U : Set G)) :
    Fintype (V ⧸ (mackeySubgroup (r D) U V).subgroupOf V) :=
  ((mackeySubgroup (r D) U V).subgroupOf V).fintypeQuotientOfFiniteIndex

/-- On orbitwise pure tensors, the Mackey comparison followed by coefficient normalization is
multiplication of all the orbitwise coefficient values. The transversal correction disappears
because the coefficients have trivial action. -/
theorem smoothTensorInducedTrivialF2Iso_mackey_tprod :
    letI : Module ℤ (DiscreteRep.trivialF2 U).V := (DiscreteRep.trivialF2 U).module
    ∀ m : ∀ D : DoubleCoset.Quotient (V : Set G) (U : Set G),
      V ⧸ (mackeySubgroup (r D) U V).subgroupOf V → (DiscreteRep.trivialF2 U).V,
    trivialF2Equiv G ((smoothTensorInducedTrivialF2Iso G U hU s).hom.hom.hom
      (Subgroup.tensorInducedMackey U V r hr t (DiscreteRep.trivialF2 U).ρ s
        (PiTensorProduct.tprod ℤ fun D ↦ PiTensorProduct.tprod ℤ (m D)))) =
      ∏ D, ∏ q, trivialF2Equiv U (m D q) := by
  let : Module ℤ (DiscreteRep.trivialF2 U).V := (DiscreteRep.trivialF2 U).module
  intro m
  have hρ : ∀ (g : U) x, (DiscreteRep.trivialF2 U).ρ g x = x :=
    trivialF2_ρ_apply_apply U
  rw [Subgroup.tensorInducedMackey_tprod]
  simp only [hρ]
  exact (smoothTensorInducedTrivialF2Iso_hom_apply_piTensorProduct_tprod G U hU s _).trans
    (((mackeyQuotientEquiv U V r hr).symm.prod_comp
      (fun p ↦ trivialF2Equiv U (m p.1 p.2))).trans (Fintype.prod_sigma _))

/-- Coefficient normalization commutes with the Mackey comparison on the underlying modules of
smooth tensor induction. On the right, first multiply within each double-coset orbit, then
multiply over the orbits. Both sides are linear maps on arbitrary tensors. -/
theorem smoothTensorInducedTrivialF2Iso_mackey :
    letI : Module ℤ (DiscreteRep.trivialF2 U).V := (DiscreteRep.trivialF2 U).module
    letI : Module ℤ (trivialF2 G).V := (trivialF2 G).hV2
    ((trivialF2Equiv G).toIntLinearEquiv
      (modM := (trivialF2 G).hV2)).toLinearMap ∘ₗ
        (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom.hom.toLinearMap ∘ₗ
          (Subgroup.tensorInducedMackey U V r hr t
            (DiscreteRep.trivialF2 U).ρ s).toLinearEquiv.toLinearMap =
      (PiTensorProduct.constantAlgEquivOfSurjective
          (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2)))).toLinearMap ∘ₗ
        PiTensorProduct.map (fun D ↦
          (PiTensorProduct.constantAlgEquivOfSurjective
              (ZMod.ringHom_surjective (algebraMap ℤ (ZMod 2)))).toLinearMap ∘ₗ
            PiTensorProduct.map (fun _ : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V ↦
              ((trivialF2Equiv U).toIntLinearEquiv
                (modM := (DiscreteRep.trivialF2 U).module)).toLinearMap)) := by
  let : Module ℤ (DiscreteRep.trivialF2 U).V := (DiscreteRep.trivialF2 U).module
  let : Module ℤ (trivialF2 G).V := (trivialF2 G).hV2
  apply PiTensorProduct.ext_sigma_tprod
  intro m
  simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, PiTensorProduct.map_tprod,
    AlgEquiv.toLinearMap_apply, PiTensorProduct.constantAlgEquivOfSurjective_tprod]
  exact smoothTensorInducedTrivialF2Iso_mackey_tprod G U V hU r hr t s m

section Coefficient

open CategoryTheory

-- Instance search would pick `AddCommGroup.toIntModule`, which is not the module structure that
-- tensor induction is formed with.
attribute [local instance 1100] DiscreteRep.module

variable {I : Type} [Fintype I] (e : DoubleCoset.Quotient (V : Set G) (U : Set G) ≃ I)

/-- The coefficient map through the Mackey comparison: regroup the tensor factors by double
cosets, reindex the double cosets along `e`, and multiply the orbitwise coefficient values
(`TauCeti.smoothTensorInducedResTrivialF2Hom`). Its defining composite is
`TauCeti.smoothTensorInducedMackeyTrivialF2Hom_def`. -/
noncomputable def smoothTensorInducedMackeyTrivialF2Hom :
    ((toSmoothDiscrete ℤ V).obj (DiscreteRep.res V.subtype continuous_subtypeVal
      ((ofSmoothDiscrete ℤ G).obj ((toSmoothDiscrete ℤ G).obj (DiscreteRep.tensorInduced U hU s
        ((ofSmoothDiscrete ℤ U).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩)))))).obj ⟶
      trivialF2 V :=
  (smoothTensorInducedMackeyIso U V hU r hr t s
      ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩).inv.hom ≫
    ((toSmoothDiscrete ℤ V).map (DiscreteRep.piTensorProductReindex
        (fun D ↦ DiscreteRep.tensorInduced _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete ℤ _).obj
        ((smoothResFunctor ℤ (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj
          ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))) e :
      DiscreteRep.piTensorProduct (fun D ↦ DiscreteRep.tensorInduced _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete ℤ _).obj
        ((smoothResFunctor ℤ (mackeyToH (r D) U V) (U.continuous_mackeyToH V
            (r D))).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))) ⟶
        DiscreteRep.piTensorProduct (fun i ↦ DiscreteRep.tensorInduced _
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
        ((ofSmoothDiscrete ℤ _).obj ((smoothResFunctor ℤ (mackeyToH (r (e.symm i)) U V)
          (U.continuous_mackeyToH V (r (e.symm i)))).obj
            ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))))).hom ≫
    (smoothPiTensorProductTrivialF2Mul fun i ↦ smoothTensorInducedResTrivialF2Hom
      ((mackeySubgroup (r (e.symm i)) U V).subgroupOf V)
      (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
      ⟨mackeyToH (r (e.symm i)) U V, U.continuous_mackeyToH V (r (e.symm i))⟩).hom

/-- The coefficient map `TauCeti.smoothTensorInducedMackeyTrivialF2Hom` is the inverse Mackey
comparison, followed by the reindexing of the double cosets along `e` and the product of the
orbitwise coefficient maps. -/
theorem smoothTensorInducedMackeyTrivialF2Hom_def :
    smoothTensorInducedMackeyTrivialF2Hom G U V hU r hr t s e =
      (smoothTensorInducedMackeyIso U V hU r hr t s
          ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩).inv.hom ≫
        ((toSmoothDiscrete ℤ V).map (DiscreteRep.piTensorProductReindex
            (fun D ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete ℤ _).obj
            ((smoothResFunctor ℤ (mackeyToH (r D) U V) (U.continuous_mackeyToH V (r D))).obj
              ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))) e :
          DiscreteRep.piTensorProduct (fun D ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D) ((ofSmoothDiscrete ℤ _).obj
            ((smoothResFunctor ℤ (mackeyToH (r D) U V) (U.continuous_mackeyToH V
                (r D))).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))) ⟶
            DiscreteRep.piTensorProduct (fun i ↦ DiscreteRep.tensorInduced _
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
            ((ofSmoothDiscrete ℤ _).obj ((smoothResFunctor ℤ (mackeyToH (r (e.symm i)) U V)
              (U.continuous_mackeyToH V (r (e.symm i)))).obj
                ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))))).hom ≫
        (smoothPiTensorProductTrivialF2Mul fun i ↦ smoothTensorInducedResTrivialF2Hom
          ((mackeySubgroup (r (e.symm i)) U V).subgroupOf V)
          (U.isOpen_mackeySubgroup_subgroupOf V hU (r (e.symm i))) (t (e.symm i))
          ⟨mackeyToH (r (e.symm i)) U V, U.continuous_mackeyToH V (r (e.symm i))⟩).hom :=
  (rfl)

/-- **The coefficient square of the Mackey comparison.** Restricted to `V`, the identification of
the tensor induction from `U` with `𝔽₂` multiplies all the tensor factors. The same product is
obtained by the inverse Mackey comparison, which regroups the factors by double cosets, followed by
the reindexing along `e` and the product of the orbitwise coefficient maps. -/
theorem resFunctor_map_smoothTensorInducedTrivialF2Iso_hom :
    (TopRep.resFunctor V.subtype).map (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom ≫
        eqToHom (res_trivialF2_hom V.subtype) =
      smoothTensorInducedMackeyTrivialF2Hom G U V hU r hr t s e := by
  refine res_tensorInduced_hom_ext hU (ContinuousMonoidHom.subgroupSubtype V) fun m ↦ ?_
  apply (trivialF2Equiv V).injective
  -- The pure tensor `⊗ m` has the tensor-power type, which is the carrier of the tensor-induced
  -- object only after unfolding, so the goal is not type-correct at instance transparency and the
  -- composites are evaluated by their application rules.
  refine ((congrArg (trivialF2Equiv V) ((TopRep.comp_apply _ _ _).trans
    (TopRep.eqToHom_hom_apply _ _))).trans (trivialF2Equiv_cast G _ _)).trans ?_
  symm
  refine (congrArg (trivialF2Equiv V) ((TopRep.comp_apply _ _ _).trans
    (TopRep.comp_apply _ _ _))).trans ?_
  -- Regroup the factors by double cosets; `erw` for the same carrier mismatch.
  erw [Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod]
  refine (trivialF2Equiv_smoothPiTensorProductTrivialF2Mul_hom_hom_apply _ _).trans ?_
  -- The tensor-induced coefficients of the orbits, indexed by the double cosets.
  let A D := DiscreteRep.tensorInduced _ (U.isOpen_mackeySubgroup_subgroupOf V hU (r D)) (t D)
    ((ofSmoothDiscrete ℤ _).obj ((smoothResFunctor ℤ (mackeyToH (r D) U V)
      (U.continuous_mackeyToH V (r D))).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))
  refine (congrArg (piTensorProductTrivialF2Mul _)
    (((toSmoothDiscrete_map_hom_hom_apply ℤ V (DiscreteRep.piTensorProductReindex A e) _).trans
      (LinearMap.congr_fun (DiscreteRep.piTensorProductReindex_toLinearMap A e) _)).trans
        (PiTensorProduct.reindex_tprod _ _))).trans ?_
  refine (piTensorProductTrivialF2Mul_tprod _ _).trans ?_
  refine (Finset.prod_congr rfl fun i _ ↦
    trivialF2Equiv_smoothTensorInducedResTrivialF2Hom_tprod _ _ _ _ _).trans ?_
  -- Write `⊗ m` as the Mackey comparison of its inverse image, then multiply orbitwise.
  have hm := (Subgroup.smoothTensorInducedMackeyIso_inv_apply_tprod U V hU r hr t s
    ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩ m).symm.trans
      (smoothTensorInducedMackeyIso_inv_apply U V hU r hr t s _ _)
  refine Eq.trans ?_ (congrArg (fun y ↦ trivialF2Equiv G
    ((smoothTensorInducedTrivialF2Iso G U hU s).hom.hom.hom y))
    ((Subgroup.tensorInducedMackey U V r hr t (DiscreteRep.trivialF2 U).ρ s).apply_symm_apply
      (PiTensorProduct.tprod ℤ m)))
  rw [← hm]
  refine Eq.trans ?_ (smoothTensorInducedTrivialF2Iso_mackey_tprod G U V hU r hr t s _).symm
  -- Reindex the double cosets along `e`; the coset spaces are enumerated by different but equal
  -- `Fintype` instances, which `convert` identifies.
  convert e.symm.prod_comp (fun D ↦ ∏ q : V ⧸ (mackeySubgroup (r D) U V).subgroupOf V,
    trivialF2Equiv U ((trivialF2 U).ρ
      ((U.monomialChangeTransversal s (U.mackeyLeftTransversal V r hr t)).left
        (mackeyQuotientEquiv U V r hr ⟨D, q⟩))⁻¹ (m (mackeyQuotientEquiv U V r hr ⟨D, q⟩)))) using 4

/-- **Restriction through the Mackey comparison.** Restricting to `V` a class pushed to `𝔽₂` by the
coefficient identification of the tensor induction from `U` is pushing its restriction forward
along `TauCeti.smoothTensorInducedMackeyTrivialF2Hom`. -/
theorem trivialF2ResMap_coeffMap_smoothTensorInducedTrivialF2Iso {N : ℕ}
    (c : continuousCohomology N ((toSmoothDiscrete ℤ G).obj (DiscreteRep.tensorInduced U hU s
      ((ofSmoothDiscrete ℤ U).obj ⟨trivialF2 U, isSmoothDiscrete_trivialF2 U⟩))).obj) :
    trivialF2ResMap G V N ((continuousCohomologyFunctor _ _ N).map
        (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom c) =
      (continuousCohomologyFunctor _ _ N).map
        (smoothTensorInducedMackeyTrivialF2Hom G U V hU r hr t s e)
        (ContinuousCohomology.res V _ N c) := by
  -- The restricted coefficients are `TopRep.res` only after unfolding, hence `erw`.
  erw [← resFunctor_map_smoothTensorInducedTrivialF2Iso_hom G U V hU r hr t s e, Functor.map_comp,
    ConcreteCategory.comp_apply]
  -- Restriction commutes with the coefficient identification. The composites of
  -- `coeffMap_comp_res` pass through `(continuousCohomologyFunctor ℤ G N).obj X`, which is
  -- `continuousCohomology N X` only after unfolding Mathlib's abbreviation, so
  -- `ConcreteCategory.comp_apply` matches them only up to that unfolding, hence `erw`.
  have hcomm := ConcreteCategory.congr_hom (ContinuousCohomology.coeffMap_comp_res V
    (smoothTensorInducedTrivialF2Iso G U hU s).hom.hom N) c
  erw [ConcreteCategory.comp_apply, ConcreteCategory.comp_apply] at hcomm
  -- Restriction with trivial coefficients is generic restriction followed by the identification
  -- `res_trivialF2_hom V.subtype` of the restricted coefficients (`trivialF2ResMap_def`). That
  -- identification is lifted to cohomology by `congrArg (continuousCohomology N)` on the left and
  -- by the functor on the right (`eqToHom_map`); the two `eqToHom`s agree because `TopRep.res` is
  -- `(TopRep.resFunctor _).obj` by definition. What is left is evaluating the composite.
  erw [← hcomm, trivialF2ResMap_def, eqToHom_map]
  exact ConcreteCategory.comp_apply _ _ _

end Coefficient

end TauCeti
