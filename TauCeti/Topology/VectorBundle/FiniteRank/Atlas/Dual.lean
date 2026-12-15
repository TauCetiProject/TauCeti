/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.CoordinateHom
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Monoidal
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Pullback
public import TauCeti.Topology.VectorBundle.FiniteRank.Dual
public import TauCeti.Topology.Constructions.SumProd

/-!
# Duality for variable-rank bundle atlases

Duality on `FiniteRankAtlas` is assembled from `FiniteRankBundleCore.dual` on the clopen
rank strata. A morphism is transposed on the joint source and target rank strata, giving
an additive contravariant functor. The double dual is naturally isomorphic to the original
atlas, and duality commutes with pullback. The chart coordinates of the dual atlas are the
transposed inverse chart coordinates (`chartCLM_dual`), so duality commutes with tensor products:
`dualTensorIso : (A ⊗ D).dual ≅ A.dual ⊗ D.dual` is the identity on every fibre, and the trivial
line bundle is self-dual (`dual_tensorUnit`). Ranks need not be bounded, and the base requires
no separation or compactness assumptions. The scalar field is complete, as in the
constant-rank continuous-dual construction.

The transposed chart transitions present Mathlib's continuous dual bundle on each stratum:
`dualTotalSpaceHomeomorph` identifies the total space with the disjoint union of these Hom
bundles, and `dualFiberEquiv_fiberMap_dualMap` shows transposition is precomposition.
-/

public section

open Bundle CategoryTheory MonoidalCategory Opposite Filter

-- Dual cores preserve rank; implicit matching must see this in finite coordinate fibres.
attribute [local implicit_reducible] TauCeti.FiniteRankBundleCore.dual

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {X : Type u} [TopologicalSpace X]

/-- The dual atlas, with the same rank and the continuous dual core on each rank stratum. -/
-- Reduce the preserved rank during implicit matching of stratum inclusions and fibre maps.
@[expose, implicit_reducible]
noncomputable def dual (A : FiniteRankAtlas 𝕜 X) : FiniteRankAtlas 𝕜 X where
  rank := A.rank
  charts n := (A.stratumCore n).dual.core
  indexAt_eq n := (A.stratumCore n).dual.indexAt_eq

@[simp] theorem rank_dual (A : FiniteRankAtlas 𝕜 X) : A.dual.rank = A.rank := (rfl)

/-- The core of a dual atlas on a rank stratum is the dual of the original stratum core. -/
@[simp] theorem stratumCore_dual (A : FiniteRankAtlas 𝕜 X) (n : ℕ) :
    A.dual.stratumCore n = (A.stratumCore n).dual := (rfl)

@[simp] theorem chartBaseSet_dual (A : FiniteRankAtlas 𝕜 X) (x : X) :
    A.dual.chartBaseSet x = A.chartBaseSet x := by
  simp only [chartBaseSet_def]
  -- The charts of a dual core have the base sets of the original charts.
  rfl

variable {A D C : FiniteRankAtlas 𝕜 X}

private noncomputable def dualStratumMap (f : A ⟶ D) (m n : ℕ) :
    StratumCoordinateHom D.dual A.dual m n := by
  have hfst : stratumPairFst D A m n = stratumPairFst D.dual A.dual m n := by
    ext x
    simp only [stratumPairFst_apply]
  have hsnd : stratumPairSnd D A m n = stratumPairSnd D.dual A.dual m n := by
    ext x
    simp only [stratumPairSnd_apply]
  have hsrc : ((D.stratumCore m).pullback (stratumPairFst D A m n)).dual =
      (D.dual.stratumCore m).pullback (stratumPairFst D.dual A.dual m n) := by
    rw [hfst, stratumCore_dual, FiniteRankBundleCore.pullback_dual]
  have htgt : ((A.stratumCore n).pullback (stratumPairSnd D A m n)).dual =
      (A.dual.stratumCore n).pullback (stratumPairSnd D.dual A.dual m n) := by
    rw [hsnd, stratumCore_dual, FiniteRankBundleCore.pullback_dual]
  exact eqToHom hsrc.symm ≫ FiniteRankBundleCore.dualMap (swapStratumCoordinateHom f m n) ≫
    eqToHom htgt

private theorem fiberMap_dualStratumMap (f : A ⟶ D) (m n : ℕ)
    (x : StratumPair D.dual A.dual m n) (w : Fin m → 𝕜) (i : Fin n) :
    (dualStratumMap f m n).fiberMap x w i =
      (stratumFiberCLM f ⟨x.val, x.property.2, x.property.1⟩).piTranspose w i := by
  simp only [dualStratumMap, FiniteRankBundleCore.fiberMap_comp,
    ContinuousLinearMap.comp_apply, FiniteRankBundleCore.fiberMap_eqToHom_apply,
    Fin.cast_eq_self, FiniteRankBundleCore.fiberMap_dualMap]
  congr! 2
  · exact fiberMap_swapStratumCoordinateHom f m n x
  · funext j
    simp only [FiniteRankBundleCore.fiberMap_eqToHom_apply, Fin.cast_eq_self]

/-- Transpose a bundle morphism on each joint rank stratum. Its fibre maps are transposes
of the original fibre maps. -/
noncomputable def dualMap (f : A ⟶ D) : D.dual ⟶ A.dual :=
  ofStratumCoordinateHom (dualStratumMap f)

/-- On each fibre, duality is the ordinary transpose of the coordinate linear map. -/
@[simp] theorem fiberMap_dualMap (f : A ⟶ D) (x : X) :
    (dualMap f).fiberMap x = (f.fiberCLM x).piTranspose.toLinearMap := by
  apply LinearMap.ext
  intro w
  funext i
  simp only [dualMap, fiberMap_ofStratumCoordinateHom, ContinuousLinearMap.coe_coe]
  exact (fiberMap_dualStratumMap f (D.rank x) (A.rank x) ⟨x, rfl, rfl⟩ w i).trans
    (congrArg (fun T => T.piTranspose w i) (stratumFiberCLM_self f x))

/-- Duality acts by transposition on continuous fibre maps. -/
@[simp] theorem fiberCLM_dualMap (f : A ⟶ D) (x : X) :
    (dualMap f).fiberCLM x = (f.fiberCLM x).piTranspose := by
  apply ContinuousLinearMap.coe_inj.mp
  exact ((dualMap f).coe_fiberCLM x).trans (fiberMap_dualMap f x)

@[simp] theorem dualMap_id (A : FiniteRankAtlas 𝕜 X) : dualMap (𝟙 A) = 𝟙 A.dual := by
  apply hom_ext
  intro x
  simp [fiberMap_dualMap]

@[simp] theorem dualMap_comp (f : A ⟶ D) (g : D ⟶ C) :
    dualMap (f ≫ g) = dualMap g ≫ dualMap f := by
  apply hom_ext
  intro x
  simp [fiberMap_dualMap, ContinuousLinearMap.piTranspose_comp]

@[simp] theorem dualMap_add (f g : A ⟶ D) : dualMap (f + g) = dualMap f + dualMap g := by
  apply hom_ext
  intro x
  simp [fiberMap_dualMap]

@[simp] theorem dualMap_zero : dualMap (0 : A ⟶ D) = 0 := by
  apply hom_ext
  intro x
  simp [fiberMap_dualMap]

@[simp] theorem dualMap_neg (f : A ⟶ D) : dualMap (-f) = -dualMap f := by
  apply hom_ext
  intro x
  simp [fiberMap_dualMap]

variable (𝕜 X) in
/-- Duality as a contravariant functor on variable-rank bundle atlases. -/
-- Expose the object assignment so the functor's values can be used as dual atlases.
@[expose, simps]
noncomputable def dualFunctor : (FiniteRankAtlas 𝕜 X)ᵒᵖ ⥤ FiniteRankAtlas 𝕜 X where
  obj A := A.unop.dual
  map f := dualMap f.unop
  map_id A := dualMap_id A.unop
  map_comp f g := dualMap_comp g.unop f.unop

/-- Duality is additive, hence preserves finite biproducts. -/
instance : (dualFunctor 𝕜 X).Additive where
  map_add {_ _ f g} := dualMap_add f.unop g.unop

/-- The double dual is identified with the original atlas by the identity coordinate maps. -/
noncomputable def dualDualIso (A : FiniteRankAtlas 𝕜 X) : A.dual.dual ≅ A :=
  isoMk (fun x => LinearEquiv.refl 𝕜 (A.Fiber x))
    (by
      refine (A.continuous_mk_iff_rankStrata A.dual.dual.continuous_proj _).2 fun n => ?_
      have h := (A.dual.dual.continuous_mk_iff_rankStrata A.dual.dual.continuous_proj
        (fun p => p.snd)).1 continuous_id n
      exact ((FiniteRankBundleCore.dualDualHom (A.stratumCore n)).continuous_totalSpaceMap.comp h)
        |>.congr fun p => by
          simp only [Function.comp_apply, VectorBundleCore.CoordinateHom.totalSpaceMap_def,
            FiniteRankBundleCore.fiberMap_dualDualHom]
          -- The stratum fibres of `A.dual.dual` are those of `A`, as the dual preserves rank.
          rfl)
    (by
      refine (A.dual.dual.continuous_mk_iff_rankStrata A.continuous_proj _).2 fun n => ?_
      have h := (A.continuous_mk_iff_rankStrata A.continuous_proj
        (fun p => p.snd)).1 continuous_id n
      exact ((FiniteRankBundleCore.dualDualInv (A.stratumCore n)).continuous_totalSpaceMap.comp h)
        |>.congr fun p => by
          simp only [Function.comp_apply, VectorBundleCore.CoordinateHom.totalSpaceMap_def,
            FiniteRankBundleCore.fiberMap_dualDualInv, ContinuousLinearMap.id_apply]
          -- The stratum fibres of `A.dual.dual` are those of `A`, as the dual preserves rank.
          rfl)

@[simp] theorem fiberMap_dualDualIso_hom (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (dualDualIso A).hom.fiberMap x = LinearMap.id := by
  simp [dualDualIso]

@[simp] theorem fiberMap_dualDualIso_inv (A : FiniteRankAtlas 𝕜 X) (x : X) :
    (dualDualIso A).inv.fiberMap x = LinearMap.id := by
  simp only [dualDualIso, fiberMap_isoMk_inv, LinearEquiv.refl_symm (R := 𝕜) (M := A.Fiber x),
    LinearEquiv.refl_toLinearMap]

/-- The double-dual identification is natural in bundle maps. -/
@[reassoc (attr := simp)] theorem dualDualIso_hom_naturality (f : A ⟶ D) :
    dualMap (dualMap f) ≫ (dualDualIso D).hom = (dualDualIso A).hom ≫ f := by
  apply hom_ext
  intro x
  simp [fiberMap_dualMap]

variable (𝕜 X) in
/-- The double-dual functor is naturally isomorphic to the identity functor. -/
noncomputable def dualDualNatIso :
    (dualFunctor 𝕜 X).rightOp ⋙ dualFunctor 𝕜 X ≅ 𝟭 (FiniteRankAtlas 𝕜 X) :=
  NatIso.ofComponents dualDualIso fun f => dualDualIso_hom_naturality f

@[simp] theorem dualDualNatIso_hom_app (A : FiniteRankAtlas 𝕜 X) :
    (dualDualNatIso 𝕜 X).hom.app A = (dualDualIso A).hom := (rfl)

@[simp] theorem dualDualNatIso_inv_app (A : FiniteRankAtlas 𝕜 X) :
    (dualDualNatIso 𝕜 X).inv.app A = (dualDualIso A).inv := (rfl)

variable (𝕜 X) in
/-- The unit of the duality anti-equivalence, on the opposite category. -/
noncomputable def dualDualOpNatIso :
    𝟭 (FiniteRankAtlas 𝕜 X)ᵒᵖ ≅ dualFunctor 𝕜 X ⋙ (dualFunctor 𝕜 X).rightOp :=
  NatIso.ofComponents (fun A => (dualDualIso A.unop).op) fun f =>
    Quiver.Hom.unop_inj (dualDualIso_hom_naturality f.unop).symm

/-- Duality is an anti-equivalence of variable-rank bundle atlases. -/
instance : (dualFunctor 𝕜 X).IsEquivalence :=
  (CategoryTheory.Equivalence.mk (dualFunctor 𝕜 X) (dualFunctor 𝕜 X).rightOp
    (dualDualOpNatIso 𝕜 X) (dualDualNatIso 𝕜 X)).isEquivalence_functor

/-- The dual of a trivial atlas is the trivial atlas with the same locally constant rank. -/
@[simp] theorem dual_trivial (r : LocallyConstant X ℕ) :
    (trivial 𝕜 X r).dual = trivial 𝕜 X r := by
  -- Both atlases have rank `r`; their stratum cores agree by the constant-rank `dual_trivial`.
  have h (n : ℕ) : ((trivial 𝕜 X r).stratumCore n).dual = (trivial 𝕜 X r).stratumCore n :=
    FiniteRankBundleCore.dual_trivial n
  unfold dual
  congr 1
  exact funext fun n => eq_of_heq (congr_arg_heq FiniteRankBundleCore.core (h n))

/-! ### Charts and tensor products -/

/-- The coordinates of the dual atlas in the chart centred at `z` are the transposes of the
inverse chart coordinates of the original atlas. -/
@[simp] theorem chartCLM_dual (A : FiniteRankAtlas 𝕜 X) (z x : X) :
    A.dual.chartCLM z x = (A.chartSymmCLM z x).piTranspose := by
  by_cases h : A.rank x = A.rank z
  · rw [chartCLM_of_rank_eq (A := A.dual) h, chartSymmCLM_of_rank_eq h,
      ContinuousLinearMap.piTranspose_comp]
    -- The transitions agree by definition of the dual; it remains to transpose the reindexing.
    congr 1
    refine ContinuousLinearMap.ext fun w ↦ funext fun i ↦ ?_
    rw [ContinuousLinearMap.piTranspose_apply,
      Finset.sum_eq_single (Fin.cast h.symm i) (fun j _ hj ↦ ?_) (by simp)]
    · simp
    · simp [Pi.single_apply, Fin.ext_iff] at hj ⊢
      omega
  · rw [chartCLM_of_rank_ne (A := A.dual) h, chartSymmCLM_of_rank_ne h,
      ContinuousLinearMap.piTranspose_zero]

/-- The dual of the tensor unit, the trivial line bundle, is the tensor unit. -/
@[simp] theorem dual_tensorUnit :
    (𝟙_ (FiniteRankAtlas 𝕜 X)).dual = 𝟙_ (FiniteRankAtlas 𝕜 X) :=
  dual_trivial 1

/-- Duality commutes with tensor products: `(A ⊗ D)ᵛ ≅ Aᵛ ⊗ Dᵛ`, by the identity of the common
fibre `Fin (A.rank x * D.rank x) → 𝕜` over every `x`. Both atlases have the transposed inverse
Kronecker coordinates in the charts at each point. -/
noncomputable def dualTensorIso (A D : FiniteRankAtlas 𝕜 X) : (A ⊗ D).dual ≅ A.dual ⊗ D.dual :=
  isoOfChart (fun x ↦ ContinuousLinearEquiv.refl 𝕜 ((A ⊗ D).dual.Fiber x)) fun z ↦ by
    filter_upwards [A.rank.isLocallyConstant.eventually_eq z,
      D.rank.isLocallyConstant.eventually_eq z] with x hA hD
    have hdual : (A.dual ⊗ D.dual).chartCLM z x =
        (A.dual.chartCLM z x).kronecker (D.dual.chartCLM z x) :=
      chartCLM_tensor A.dual D.dual hA hD
    have hsymm : (A ⊗ D).chartSymmCLM z x =
        (A.chartSymmCLM z x).kronecker (D.chartSymmCLM z x) :=
      chartSymmCLM_tensor A D hA hD
    simp only [ContinuousLinearEquiv.coe_refl, ContinuousLinearMap.comp_id,
      ContinuousLinearMap.id_comp]
    rw [hdual, chartCLM_dual, chartCLM_dual, chartCLM_dual, hsymm,
      ContinuousLinearMap.piTranspose_kronecker]

/-- The isomorphism `(A ⊗ D)ᵛ ≅ Aᵛ ⊗ Dᵛ` is the identity on every fibre. -/
@[simp] theorem fiberCLM_dualTensorIso_hom (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (dualTensorIso A D).hom.fiberCLM x = ContinuousLinearMap.id 𝕜 ((A ⊗ D).dual.Fiber x) :=
  fiberCLM_isoOfChart_hom _ _ x

/-- The inverse of the isomorphism `(A ⊗ D)ᵛ ≅ Aᵛ ⊗ Dᵛ` is the identity on every fibre. -/
@[simp] theorem fiberCLM_dualTensorIso_inv (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (dualTensorIso A D).inv.fiberCLM x = ContinuousLinearMap.id 𝕜 ((A ⊗ D).dual.Fiber x) :=
  fiberCLM_isoOfChart_inv _ _ x

/-- The isomorphism `(A ⊗ D)ᵛ ≅ Aᵛ ⊗ Dᵛ` is natural: it intertwines the transpose of a tensor
product of bundle maps with the tensor product of their transposes. -/
@[reassoc] theorem dualTensorIso_hom_naturality {A' D' : FiniteRankAtlas 𝕜 X} (f : A ⟶ A')
    (g : D ⟶ D') :
    dualMap (f ⊗ₘ g) ≫ (dualTensorIso A D).hom =
      (dualTensorIso A' D').hom ≫ (dualMap f ⊗ₘ dualMap g) := by
  refine hom_ext_fiberCLM fun x ↦ ContinuousLinearMap.ext fun v ↦ ?_
  simp only [fiberCLM_comp, fiberCLM_dualMap, fiberCLM_tensorHom_monoidal,
    fiberCLM_dualTensorIso_hom, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
  rw [ContinuousLinearMap.piTranspose_kronecker]

section Pullback

variable {Y : Type*} [TopologicalSpace Y]

/-- Duality commutes strictly with pullback, also when the rank has unbounded image. -/
@[simp] theorem pullback_dual (A : FiniteRankAtlas 𝕜 X) (f : C(Y, X)) :
    A.dual.pullback f = (A.pullback f).dual := (rfl)

/-- Pullback commutes with the transposition of bundle morphisms. -/
@[simp] theorem pullbackMap_dualMap (g : A ⟶ D) (f : C(Y, X)) :
    pullbackMap f (dualMap g) = dualMap (pullbackMap f g) := by
  apply hom_ext
  intro x
  simp only [fiberMap_pullbackMap, fiberMap_dualMap, fiberCLM_pullbackMap]
  -- The sides differ only in writing the rank of a pullback as the rank at the image point.
  rfl

/-- Duality and pullback commute as contravariant functors. -/
theorem dualFunctor_comp_pullbackFunctor (f : C(Y, X)) :
    dualFunctor 𝕜 X ⋙ pullbackFunctor 𝕜 f =
      (pullbackFunctor 𝕜 f).op ⋙ dualFunctor 𝕜 Y :=
  Functor.hext (fun _ => rfl) fun _ _ g => heq_of_eq (pullbackMap_dualMap g.unop f)

/-- Pullback preserves the canonical double-dual identification. -/
@[simp] theorem pullbackMap_dualDualIso_hom (A : FiniteRankAtlas 𝕜 X) (f : C(Y, X)) :
    pullbackMap f (dualDualIso A).hom = (dualDualIso (A.pullback f)).hom := by
  apply hom_ext
  intro x
  simp only [fiberMap_pullbackMap, fiberMap_dualDualIso_hom]
  -- Both identities act on the same coordinate space, with the rank written in two ways.
  rfl

end Pullback

/-- The total space of the dual atlas is the disjoint union of the native continuous dual
bundles of its rank strata. The target uses Mathlib's Hom-bundle topologies. -/
noncomputable def dualTotalSpaceHomeomorph (A : FiniteRankAtlas 𝕜 X) :
    TotalSpace Unit A.dual.Fiber ≃ₜ
      Σ n : ℕ, TotalSpace ((Fin n → 𝕜) →L[𝕜] 𝕜)
        (fun x : {x : X // A.rank x = n} =>
          (A.stratumCore n).core.Fiber x →L[𝕜] Trivial {x : X // A.rank x = n} 𝕜 x) :=
  A.dual.totalSpaceHomeomorph.symm.trans
    (Homeomorph.sigmaCongrRight fun n =>
      FiniteRankBundleCore.dualTotalSpaceHomeomorph (A.stratumCore n))

/-- The dual total-space comparison takes a coordinate vector to its represented functional
in the native dual bundle of the stratum containing the base point. -/
@[simp] theorem dualTotalSpaceHomeomorph_apply (A : FiniteRankAtlas 𝕜 X)
    (p : TotalSpace Unit A.dual.Fiber) :
    dualTotalSpaceHomeomorph A p =
      ⟨A.rank p.proj, ⟨⟨p.proj, rfl⟩,
        FiniteRankBundleCore.dualFiberEquiv (A.stratumCore (A.rank p.proj))
          ⟨p.proj, rfl⟩ p.snd⟩⟩ := by
  simp only [dualTotalSpaceHomeomorph, Homeomorph.trans_apply,
    totalSpaceHomeomorph_symm_apply, Homeomorph.sigmaCongrRight_apply]
  exact congrArg (Sigma.mk (A.rank p.proj))
    (FiniteRankBundleCore.dualTotalSpaceHomeomorph_apply
      (A.stratumCore (A.rank p.proj)) ⟨⟨p.proj, rfl⟩, p.snd⟩)

/-- The inverse dual comparison reads a functional in its finite coordinate basis, then
includes the resulting vector from its rank stratum into the reconstructed total space. -/
@[simp] theorem dualTotalSpaceHomeomorph_symm_apply (A : FiniteRankAtlas 𝕜 X)
    (p : Σ n : ℕ, TotalSpace ((Fin n → 𝕜) →L[𝕜] 𝕜)
      (fun x : {x : X // A.rank x = n} =>
        (A.stratumCore n).core.Fiber x →L[𝕜] Trivial {x : X // A.rank x = n} 𝕜 x)) :
    (dualTotalSpaceHomeomorph A).symm p =
      A.dual.totalSpaceHomeomorph
        ⟨p.1, ⟨p.2.proj, (FiniteRankBundleCore.dualFiberEquiv
          (A.stratumCore p.1) p.2.proj).symm p.2.snd⟩⟩ := by
  simp only [dualTotalSpaceHomeomorph, Homeomorph.symm_trans_apply,
    Homeomorph.sigmaCongrRight_symm, Homeomorph.sigmaCongrRight_apply,
    Homeomorph.symm_symm]
  exact congrArg A.dual.totalSpaceHomeomorph <| congrArg (Sigma.mk p.1)
    (FiniteRankBundleCore.dualTotalSpaceHomeomorph_symm_apply (A.stratumCore p.1) p.2)

/-- Under the native dual-bundle comparison on rank strata, transposition acts on functionals
by precomposition with the original fibre map. Source and target ranks may differ. -/
theorem dualFiberEquiv_fiberMap_dualMap (f : A ⟶ D) (x : X) (w : D.dual.Fiber x) :
    FiniteRankBundleCore.dualFiberEquiv (A.stratumCore (A.rank x)) ⟨x, rfl⟩
        ((dualMap f).fiberMap x w) =
      (FiniteRankBundleCore.dualFiberEquiv (D.stratumCore (D.rank x)) ⟨x, rfl⟩ w).comp
        (f.fiberCLM x) := by
  apply ContinuousLinearMap.ext
  intro v
  calc
    _ = ∑ i, v i * (dualMap f).fiberMap x w i :=
      FiniteRankBundleCore.dualFiberEquiv_apply_apply (A.stratumCore (A.rank x)) _ _ _
    _ = ∑ j, (f.fiberCLM x) v j * w j := by
      rw [fiberMap_dualMap]
      exact ContinuousLinearMap.sum_mul_piTranspose (f.fiberCLM x) v w
    _ = _ := (FiniteRankBundleCore.dualFiberEquiv_apply_apply
      (D.stratumCore (D.rank x)) _ _ _).symm

end TauCeti.FiniteRankAtlas
