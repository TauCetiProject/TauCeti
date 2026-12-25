/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Complement
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.HomotopyInvariance

import Mathlib.Analysis.Complex.Tietze
import Mathlib.Topology.UrysohnsLemma
import TauCeti.Topology.Compactness.Compact

/-!
# Extending bundle morphisms and isomorphisms from a closed subspace

Let `X` be a compact Hausdorff space and `Y` a closed subspace. A morphism between the restrictions
to `Y` of two real or complex bundles over `X` extends to `X`: the restriction functor is full
(`TauCeti.FiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`). For trivial bundles this is
the Tietze extension theorem for the matrix entries, and every bundle over a compact normal space is
a retract of a trivial one.

An isomorphism over `Y` need not extend to an isomorphism over `X`, but whether it does depends only
on its homotopy class through isomorphisms. If `σ₀, σ₁ : A|_Y ≅ D|_Y` are homotopic, then
`σ₁ = σ₀ ∘ γ|_Y` for an automorphism `γ` of `A`
(`TauCeti.FiniteRankAtlas.exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic`). Extend the homotopy
from `σ₀⁻¹ ∘ σ₀ = id` to `σ₀⁻¹ ∘ σ₁` to an endomorphism over `X × [0, 1]` that is the identity over
`X × {0}`. It is invertible over `V × [0, 1]` for a neighbourhood `V` of `Y`, by compactness of the
interval. Then `γ` is its value at a parameter `u(x)` depending on `x`, for a function `u` that is
`1` on `Y` and `0` outside `V`.

## Main results

* `TauCeti.FiniteRankAtlas.full_pullbackFunctor_of_isClosedEmbedding`: pullback along a closed
  embedding into a compact normal space is full.
* `TauCeti.FiniteRankAtlas.exists_iso_fiberMap_eq_of_bijective`: a morphism over `X × [0, 1]`
  between pullbacks of bundles over `X` that is invertible over `X × {0}` and over `Y × [0, 1]`
  gives an isomorphism over `X` with the same values over `Y` as at the parameter `1`.
* `TauCeti.FiniteRankAtlas.exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic`: homotopic
  isomorphisms over `Y` differ by an automorphism over `X`.

## References

* M. F. Atiyah, *K-Theory*, W. A. Benjamin (1967), Chapter I, §1.4, for the extension of sections
  and of isomorphisms from a closed subspace.
* M. Karoubi, *K-Theory: An Introduction*, Grundlehren **226**, Springer (1978), Chapter II, §2.
-/

public section

open CategoryTheory Topology

namespace TauCeti.FiniteRankAtlas

universe u v

section Field

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜] {X : Type u} [TopologicalSpace X]

/-- Let `ψ` be a morphism over `X × [0, 1]` between the pullbacks of two bundles `A` and `D` over a
normal space `X`. If `ψ` is bijective on the fibres over `X × {0}` and over `Y × [0, 1]` for a
closed subspace `Y`, then some isomorphism `A ≅ D` agrees over `Y` with `ψ` at the parameter
`1`. -/
theorem exists_iso_fiberMap_eq_of_bijective [NormalSpace X] {Y : Set X} (hY : IsClosed Y)
    {A D : FiniteRankAtlas 𝕜 X}
    (ψ : A.pullback (ContinuousMap.fst : C(X × unitInterval, X)) ⟶ D.pullback ContinuousMap.fst)
    (h₀ : ∀ x, Function.Bijective (ψ.fiberMap (x, 0)))
    (hψY : ∀ y ∈ Y, ∀ t, Function.Bijective (ψ.fiberMap (y, t))) :
    ∃ γ : A ≅ D, ∀ y ∈ Y, γ.hom.fiberMap y = ψ.fiberMap (y, 1) := by
  -- By compactness of the interval, `ψ` is bijective over `V × [0, 1]` for a neighbourhood `V`.
  let V : Set X := {x | ∀ t, Function.Bijective (ψ.fiberMap (x, t))}
  have hV : IsOpen V := isOpen_forall_prodMk_mem continuous_id (isOpen_setOf_bijective_fiberMap ψ)
  -- Evaluate `ψ` at a parameter that is `1` on `Y` and `0` outside `V`.
  obtain ⟨u, hu₀, hu₁, hu⟩ := exists_continuous_zero_one_of_isClosed hV.isClosed_compl hY
    (Set.disjoint_compl_left_iff_subset.2 hψY)
  let s : C(X, X × unitInterval) := (ContinuousMap.id X).prodMk ⟨fun x ↦ ⟨u x, hu x⟩, by fun_prop⟩
  have hs (x : X) : Function.Bijective (ψ.fiberMap (s x)) := by
    by_cases hx : x ∈ V
    · exact hx _
    · have : s x = (x, 0) := Prod.ext rfl (Subtype.ext (hu₀ hx))
      exact this ▸ h₀ x
  -- The pullbacks along `s` are literally the pullbacks of `A` and `D` along the identity.
  let κ : A.pullback (.id X) ≅ D.pullback (.id X) := pullbackIsoOfBijective s ψ hs
  refine ⟨(pullbackIdIso A).symm ≪≫ κ ≪≫ pullbackIdIso D, fun y hy ↦ ?_⟩
  have h₁ : (⟨u y, hu y⟩ : unitInterval) = 1 := Subtype.ext (hu₁ hy)
  refine (fiberMap_comp (pullbackIdIso A).inv (κ.hom ≫ (pullbackIdIso D).hom) y).trans ?_
  rw [fiberMap_comp, fiberMap_pullbackIdIso_inv, fiberMap_pullbackIdIso_hom]
  -- The fibres of the pullbacks over `(y, t)` are literally the fibres of `A` and `D` over `y`.
  let ρ (t : unitInterval) : A.Fiber y →ₗ[𝕜] D.Fiber y := ψ.fiberMap (y, t)
  -- As the fibres agree only up to unfolding `pullback`, the identity laws are applied by
  -- unification.
  exact (LinearMap.id_comp _).trans <| (LinearMap.comp_id _).trans <|
    (fiberMap_pullbackIsoOfBijective_hom s ψ hs y).trans (congrArg ρ h₁)

end Field

variable {𝕜 : Type v} [RCLike 𝕜] {X : Type u} [TopologicalSpace X] [CompactSpace X]

/-- **Bundle morphisms extend from closed subspaces.** Pullback of real or complex bundles along a
closed embedding `i : Y → X` into a compact normal space is full: every morphism `i* A ⟶ i* D` is
the pullback of a morphism `A ⟶ D`. -/
theorem full_pullbackFunctor_of_isClosedEmbedding [NormalSpace X] {Y : Type*} [TopologicalSpace Y]
    {i : C(Y, X)} (hi : IsClosedEmbedding i) : (pullbackFunctor 𝕜 i).Full where
  map_surjective {A D} g := by
    obtain ⟨m, ⟨a⟩⟩ := A.exists_retract_trivial
    obtain ⟨n, ⟨d⟩⟩ := D.exists_retract_trivial
    let F := pullbackFunctor 𝕜 i
    -- The restriction of a trivial atlas is literally trivial (`pullback_trivial`).
    let h : F.obj (trivial 𝕜 X (.const X m)) ⟶ F.obj (trivial 𝕜 X (.const X n)) :=
      F.map a.r ≫ g ≫ F.map d.i
    obtain ⟨H, hH⟩ := ContinuousMap.exists_extension' hi (trivialConstHomAddEquiv (X := Y) m n h)
    have hH' : F.map ((trivialConstHomAddEquiv m n).symm H) = h :=
      (trivialConstHomAddEquiv (X := Y) m n).injective <|
        (trivialConstHomAddEquiv_pullbackMap i _).trans <| ContinuousMap.ext fun y ↦
          (congrArg (fun k : C(X, _) ↦ k (i y))
            ((trivialConstHomAddEquiv m n).apply_symm_apply H)).trans (congrFun hH y)
    refine ⟨a.i ≫ (trivialConstHomAddEquiv m n).symm H ≫ d.r, ?_⟩
    rw [F.map_comp, F.map_comp, hH']
    have ha : F.map a.i ≫ F.map a.r = 𝟙 (F.obj A) := (a.map F).retract
    have hd : F.map d.i ≫ F.map d.r = 𝟙 (F.obj D) := (d.map F).retract
    simp only [h, Category.assoc, hd, reassoc_of% ha]
    rw [Category.comp_id]

/-- **Homotopic isomorphisms over a closed subspace differ by an automorphism.** Let `Y` be a closed
subspace of a compact Hausdorff space `X`, and let `σ₀, σ₁ : A|_Y ≅ D|_Y` be isomorphisms that are
homotopic through isomorphisms. Then `σ₁` is `σ₀` after the restriction of an automorphism of `A`
over `X`. In particular `σ₁` extends to an isomorphism over `X` if `σ₀` does. -/
theorem exists_mapIso_trans_eq_of_finiteRankAtlasHomotopic [T2Space X] {Y : Set X}
    (hY : IsClosed Y) {A D : FiniteRankAtlas 𝕜 X}
    {σ₀ σ₁ : (restrictFunctor 𝕜 X Y).obj A ≅ (restrictFunctor 𝕜 X Y).obj D}
    (h : σ₀.FiniteRankAtlasHomotopic σ₁) :
    ∃ γ : A ≅ A, (restrictFunctor 𝕜 X Y).mapIso γ ≪≫ σ₀ = σ₁ := by
  obtain ⟨σ, hσ⟩ := h
  let P : FiniteRankAtlas 𝕜 (X × unitInterval) := A.pullback .fst
  let j : C(Y × unitInterval, X × unitInterval) := (ContinuousMap.subtypeVal Y).prodMap (.id _)
  have := full_pullbackFunctor_of_isClosedEmbedding (𝕜 := 𝕜) (i := j)
    (hY.isClosedEmbedding_subtypeVal.prodMap .id)
  -- Extend `σ₀⁻¹ ∘ σ` to `E`, and correct the extension to be the identity over `X × {0}`.
  obtain ⟨E, hE⟩ := (pullbackFunctor 𝕜 j).map_surjective (X := P) (Y := P)
    (σ.hom ≫ pullbackMap .fst σ₀.inv)
  let c : C(X × unitInterval, X × unitInterval) := ContinuousMap.fst.prodMk (.const _ 0)
  let E₀ : P ⟶ P := pullbackMap c E
  let ψ : P ⟶ P := 𝟙 P + E - E₀
  -- The fibre of `P` over `(x, t)` is literally the fibre of `A` over `x`.
  let ε (x : X) (t : unitInterval) : A.Fiber x →ₗ[𝕜] A.Fiber x := E.fiberMap (x, t)
  let τ (y : Y) (t : unitInterval) : A.Fiber y →ₗ[𝕜] A.Fiber y :=
    σ₀.inv.fiberMap y ∘ₗ σ.hom.fiberMap (y, t)
  have hψ (x : X) (t : unitInterval) : ψ.fiberMap (x, t) = LinearMap.id + ε x t - ε x 0 :=
    (fiberMap_sub (𝟙 P + E) E₀ (x, t)).trans <| congrArg₂ (· - ·)
      ((fiberMap_add (𝟙 P) E (x, t)).trans (congrArg (· + _) (fiberMap_id P (x, t))))
      (fiberMap_pullbackMap c E (x, t))
  have hε (y : Y) (t : unitInterval) : ε y t = τ y t :=
    (fiberMap_pullbackMap j E (y, t)).symm.trans <|
      (congrArg (fun k ↦ Hom.fiberMap k (y, t)) hE).trans <|
        (fiberMap_comp _ _ (y, t)).trans <|
          congrArg (· ∘ₗ _) (fiberMap_pullbackMap .fst σ₀.inv (y, t))
  have hτ₀ (y : Y) : τ y 0 = LinearMap.id :=
    (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ y).1).trans
      (σ₀.finiteRankAtlas_fiberMap_hom_inv_id y)
  have hψY (y : Y) (t : unitInterval) : ψ.fiberMap (y.val, t) = τ y t := by
    rw [hψ, hε, hε, hτ₀]
    exact add_sub_cancel_left _ _
  obtain ⟨γ, hγ⟩ := exists_iso_fiberMap_eq_of_bijective hY ψ
    (fun x ↦ ((hψ x 0).trans (add_sub_cancel_right _ (ε x 0))) ▸ Function.bijective_id)
    fun y hy t ↦ hψY ⟨y, hy⟩ t ▸ ((isIso_iff_bijective σ₀.inv).1 inferInstance _).comp
      ((isIso_iff_bijective σ.hom).1 inferInstance _)
  refine ⟨γ, Iso.ext (hom_ext fun y ↦ ?_)⟩
  -- Over `y ∈ Y` both sides are `σ₀ ∘ (σ₀⁻¹ ∘ σ₁)`. The fibres of the restrictions of `A` and `D`
  -- are those of `A` and `D` only up to unfolding `pullback`, so the lemmas are applied by
  -- unification.
  refine (fiberMap_comp _ σ₀.hom y).trans <| (congrArg (σ₀.hom.fiberMap y ∘ₗ ·)
    ((fiberMap_pullbackMap _ γ.hom y).trans <| (hγ y y.property).trans <| (hψY y 1).trans
      (congrArg (σ₀.inv.fiberMap y ∘ₗ ·) (hσ y).2))).trans ?_
  refine (LinearMap.comp_assoc _ _ _).symm.trans <| Eq.trans ?_ (LinearMap.id_comp _)
  exact congrArg (· ∘ₗ σ₁.hom.fiberMap y) (σ₀.finiteRankAtlas_fiberMap_inv_hom_id y)

end TauCeti.FiniteRankAtlas
