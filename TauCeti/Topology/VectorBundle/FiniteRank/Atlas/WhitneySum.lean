/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct
public import TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Chart
public import Mathlib.Topology.FiberBundle.Constructions

/-!
# Whitney sums of variable-rank bundle atlases as fibrewise products

`TauCeti.FiniteRankAtlas.whitneySum A D` (in
`TauCeti.Topology.VectorBundle.FiniteRank.Atlas.Biproduct`) is the Whitney sum of two
variable-rank atlases, with rank `A.rank + D.rank : LocallyConstant X ℕ`.

`whitneySumTotalSpaceHomeomorph` identifies `TotalSpace Unit (whitneySum A D).Fiber` with the
fibrewise-product `Bundle.TotalSpace` `TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber)` equipped with
`FiberBundle.Prod.topologicalSpace`, over the identity of `X` and by `whitneySumFiberEquiv`
(`TauCeti.splitCoords`) on every fibre. This yields the two-component continuity characterization
`continuous_whitneySum_iff`. No compactness, separation, nonemptiness, bounded-rank, or
scalar-completeness hypothesis is required.

The fibrewise-product (`×ᵇ`) comparison parallels the constant-rank development for
`TauCeti.FiniteRankBundleCore` in `TauCeti.Topology.VectorBundle.FiniteRank.Biproduct`, lifting
coordinate splitting along `TauCeti.splitCoords` and Mathlib's `FiberBundle.Prod.topologicalSpace`
to variable-rank atlases.

Consequently an atlas `E` is the Whitney sum of `A` and `D` as soon as its fibres are identified
with the products of the fibres of `A` and `D` by continuous linear isomorphisms that are given,
near each point, by a single matrix in the charts at that point
(`TauCeti.FiniteRankAtlas.isoWhitneySumOfChart`). This recognizes Whitney sums among bundles whose
transition matrices are simultaneously conjugate to block-diagonal ones, such as the realification
of a complexification.

More generally, bundle maps `F j ⟶ E` from a finite family exhibit `E` as the biproduct of the `F j`
as soon as they do so on every fibre (`TauCeti.FiniteRankAtlas.isIso_biproductDesc_of_bijective`).

## References

* M. F. Atiyah, *K-Theory*, §1.1–1.2.
* J. W. Milnor, J. D. Stasheff, *Characteristic Classes*, §3.
-/

public section

open Bundle CategoryTheory Filter Topology

namespace TauCeti.FiniteRankAtlas

universe u v

variable {𝕜 : Type v} [NontriviallyNormedField 𝕜]
  {X : Type u} [TopologicalSpace X]

/-- The continuous linear equivalence splitting each coordinate fibre of `whitneySum A D` into the
product of the fibres of `A` and `D`. -/
def whitneySumFiberEquiv (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    (whitneySum A D).Fiber x ≃L[𝕜] (A.Fiber ×ᵇ D.Fiber) x :=
  splitCoords (𝕜 := 𝕜) (A.rank x) (D.rank x)

theorem whitneySumFiberEquiv_apply (A D : FiniteRankAtlas 𝕜 X) (x : X)
    (v : (whitneySum A D).Fiber x) :
    whitneySumFiberEquiv A D x v = splitCoords (𝕜 := 𝕜) (A.rank x) (D.rank x) v := (rfl)

theorem whitneySumFiberEquiv_symm_apply (A D : FiniteRankAtlas 𝕜 X) (x : X)
    (w : (A.Fiber ×ᵇ D.Fiber) x) :
    (whitneySumFiberEquiv A D x).symm w =
      (splitCoords (𝕜 := 𝕜) (A.rank x) (D.rank x)).symm w := (rfl)

/-- The reconstructed total space `TotalSpace Unit (whitneySum A D).Fiber` is homeomorphic to the
fibrewise-product total space `TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber)` equipped with
`FiberBundle.Prod.topologicalSpace`, over the identity of `X` and by `whitneySumFiberEquiv` on each
fibre. -/
def whitneySumTotalSpaceHomeomorph (A D : FiniteRankAtlas 𝕜 X) :
    TotalSpace Unit (whitneySum A D).Fiber ≃ₜ
      TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber) where
  toFun p := ⟨p.proj, whitneySumFiberEquiv A D p.proj p.snd⟩
  invFun p := ⟨p.proj, (whitneySumFiberEquiv A D p.proj).symm p.snd⟩
  left_inv p := by
    rcases p with ⟨x, v⟩
    exact congrArg (TotalSpace.mk' Unit x) ((whitneySumFiberEquiv A D x).symm_apply_apply v)
  right_inv p := by
    rcases p with ⟨x, w⟩
    exact congrArg (TotalSpace.mk' (Unit × Unit) x)
      ((whitneySumFiberEquiv A D x).apply_symm_apply w)
  continuous_toFun := by
    rw [(FiberBundle.Prod.isInducing_diag Unit A.Fiber Unit D.Fiber).continuous_iff]
    have h := (continuous_mk_whitneySum_iff (A := A) (D := D) (b := TotalSpace.proj)
      (s := fun p : TotalSpace Unit (whitneySum A D).Fiber => p.snd)).1 continuous_id
    exact h.1.prodMk h.2
  continuous_invFun := by
    have hdiag := (FiberBundle.Prod.isInducing_diag Unit A.Fiber Unit D.Fiber).continuous
    refine (continuous_mk_whitneySum_iff (A := A) (D := D) (b := TotalSpace.proj)
      (s := fun p : TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber) =>
        (whitneySumFiberEquiv A D p.proj).symm p.snd)).2 ⟨?_, ?_⟩
    · refine hdiag.fst.congr fun p => ?_
      exact congrArg (TotalSpace.mk' Unit p.proj)
        (congrArg Prod.fst ((whitneySumFiberEquiv A D p.proj).apply_symm_apply p.snd)).symm
    · refine hdiag.snd.congr fun p => ?_
      exact congrArg (TotalSpace.mk' Unit p.proj)
        (congrArg Prod.snd ((whitneySumFiberEquiv A D p.proj).apply_symm_apply p.snd)).symm

@[simp] theorem whitneySumTotalSpaceHomeomorph_apply (A D : FiniteRankAtlas 𝕜 X)
    (p : TotalSpace Unit (whitneySum A D).Fiber) :
    whitneySumTotalSpaceHomeomorph A D p = ⟨p.proj, whitneySumFiberEquiv A D p.proj p.snd⟩ := (rfl)

@[simp] theorem whitneySumTotalSpaceHomeomorph_symm_apply (A D : FiniteRankAtlas 𝕜 X)
    (p : TotalSpace (Unit × Unit) (A.Fiber ×ᵇ D.Fiber)) :
    (whitneySumTotalSpaceHomeomorph A D).symm p =
      ⟨p.proj, (whitneySumFiberEquiv A D p.proj).symm p.snd⟩ := (rfl)

/-- A map into `TotalSpace Unit (whitneySum A D).Fiber` is continuous if and only if its two
coordinate-block projections into `TotalSpace Unit A.Fiber` and `TotalSpace Unit D.Fiber` are
continuous. -/
theorem continuous_whitneySum_iff {Y : Type*} [TopologicalSpace Y] {A D : FiniteRankAtlas 𝕜 X}
    {f : Y → TotalSpace Unit (whitneySum A D).Fiber} :
    Continuous f ↔
      Continuous (fun y => (⟨(f y).proj, (whitneySumFiberEquiv A D (f y).proj (f y).snd).1⟩ :
        TotalSpace Unit A.Fiber)) ∧
      Continuous (fun y => (⟨(f y).proj, (whitneySumFiberEquiv A D (f y).proj (f y).snd).2⟩ :
        TotalSpace Unit D.Fiber)) := by
  rw [← (whitneySumTotalSpaceHomeomorph A D).comp_continuous_iff,
    (FiberBundle.Prod.isInducing_diag Unit A.Fiber Unit D.Fiber).continuous_iff]
  exact continuous_prodMk

/-- In the two blocks of the fibres, the fibre map of `whitneyMap f g` is that of `f` on the first
and that of `g` on the second block. -/
theorem whitneySumFiberEquiv_fiberCLM_whitneyMap {A A' D D' : FiniteRankAtlas 𝕜 X} (f : A ⟶ A')
    (g : D ⟶ D') (x : X) (v : (whitneySum A D).Fiber x) :
    whitneySumFiberEquiv A' D' x ((whitneyMap f g).fiberCLM x v) =
      (f.fiberCLM x (whitneySumFiberEquiv A D x v).1,
        g.fiberCLM x (whitneySumFiberEquiv A D x v).2) := by
  rw [Hom.fiberCLM_apply, Hom.fiberCLM_apply, Hom.fiberCLM_apply, whitneySumFiberEquiv_apply,
    whitneySumFiberEquiv_apply]
  exact splitCoords_fiberMap_whitneyMap f g x v

/-- The two inclusions into a Whitney sum jointly invert the splitting `whitneySumFiberEquiv` of
its fibres. -/
theorem fiberCLM_whitneyInl_coprod_fiberCLM_whitneyInr (A D : FiniteRankAtlas 𝕜 X) (x : X) :
    ((whitneyInl A D).fiberCLM x).coprod ((whitneyInr A D).fiberCLM x) =
      ((whitneySumFiberEquiv A D x).symm : A.Fiber x × D.Fiber x →L[𝕜] _) := by
  refine ContinuousLinearMap.ext fun v ↦ ?_
  rw [ContinuousLinearMap.coprod_apply, Hom.fiberCLM_apply, Hom.fiberCLM_apply,
    fiberMap_whitneyInl, fiberMap_whitneyInr]
  refine (map_add (splitCoords (𝕜 := 𝕜) (M := 𝕜) (A.rank x) (D.rank x)).symm (v.1, 0)
    (0, v.2)).symm.trans ?_
  rw [Prod.fst_add_snd]
  exact (whitneySumFiberEquiv_symm_apply A D x v).symm

/-! ### Recognizing Whitney sums in charts -/

section Recognition

variable {A A' D D' E E' : FiniteRankAtlas 𝕜 X}

/-- The isomorphism `E ≅ whitneySum A D` given on the fibre over `x` by
`e x : E.Fiber x ≃L[𝕜] A.Fiber x × D.Fiber x`, when near each point `z` these isomorphisms are
given in the charts at `z` by the single matrix `e z`. This is the form of
`TauCeti.FiniteRankAtlas.isoOfChart` for a Whitney sum. -/
noncomputable def isoWhitneySumOfChart (e : ∀ x, E.Fiber x ≃L[𝕜] A.Fiber x × D.Fiber x)
    (h : ∀ z, ∀ᶠ x in 𝓝 z, ((A.chartCLM z x).prodMap (D.chartCLM z x)).comp
        (e x : E.Fiber x →L[𝕜] A.Fiber x × D.Fiber x) =
      (e z : (Fin (E.rank z) → 𝕜) →L[𝕜] (Fin (A.rank z) → 𝕜) × (Fin (D.rank z) → 𝕜)).comp
        (E.chartCLM z x)) :
    E ≅ whitneySum A D :=
  isoOfContinuousEquiv (fun x ↦ (e x).trans (whitneySumFiberEquiv A D x).symm) <| by
    -- The two blocks are bundle maps, each given near `z` by a block of the matrix `e z`.
    have h₁ : Continuous fun p : TotalSpace Unit E.Fiber ↦
        (⟨p.proj, (e p.proj p.snd).1⟩ : TotalSpace Unit A.Fiber) :=
      continuous_totalSpaceMap_of_chart (φ := fun x ↦
        (ContinuousLinearMap.fst 𝕜 (A.Fiber x) (D.Fiber x)).comp
          (e x : E.Fiber x →L[𝕜] A.Fiber x × D.Fiber x)) fun z ↦
        (h z).mono fun x hx ↦ ContinuousLinearMap.ext fun v ↦
          congrArg Prod.fst (DFunLike.congr_fun hx v)
    have h₂ : Continuous fun p : TotalSpace Unit E.Fiber ↦
        (⟨p.proj, (e p.proj p.snd).2⟩ : TotalSpace Unit D.Fiber) :=
      continuous_totalSpaceMap_of_chart (φ := fun x ↦
        (ContinuousLinearMap.snd 𝕜 (A.Fiber x) (D.Fiber x)).comp
          (e x : E.Fiber x →L[𝕜] A.Fiber x × D.Fiber x)) fun z ↦
        (h z).mono fun x hx ↦ ContinuousLinearMap.ext fun v ↦
          congrArg Prod.snd (DFunLike.congr_fun hx v)
    have hs (p : TotalSpace Unit E.Fiber) := ((whitneySumFiberEquiv A D p.proj).apply_symm_apply
      (e p.proj p.snd)).symm
    refine continuous_whitneySum_iff.2 ⟨h₁.congr fun p ↦ ?_, h₂.congr fun p ↦ ?_⟩
    · exact congrArg (fun w : A.Fiber p.proj × D.Fiber p.proj ↦
        (⟨p.proj, w.1⟩ : TotalSpace Unit A.Fiber)) (hs p)
    · exact congrArg (fun w : A.Fiber p.proj × D.Fiber p.proj ↦
        (⟨p.proj, w.2⟩ : TotalSpace Unit D.Fiber)) (hs p)

variable (e : ∀ x, E.Fiber x ≃L[𝕜] A.Fiber x × D.Fiber x)

/-- On the fibre over `x`, `isoWhitneySumOfChart e h` is `e x` followed by the identification of
the product of the fibres with the fibre of the Whitney sum. -/
@[simp] theorem fiberCLM_isoWhitneySumOfChart_hom (h) (x : X) :
    (isoWhitneySumOfChart e h).hom.fiberCLM x =
      ((e x).trans (whitneySumFiberEquiv A D x).symm).toContinuousLinearMap :=
  fiberCLM_isoOfContinuousEquiv_hom _ _ x

/-- On the fibre over `x`, the inverse of `isoWhitneySumOfChart e h` splits the fibre of the
Whitney sum into its two blocks and applies the inverse of `e x`. -/
@[simp] theorem fiberCLM_isoWhitneySumOfChart_inv (h) (x : X) :
    (isoWhitneySumOfChart e h).inv.fiberCLM x =
      ((whitneySumFiberEquiv A D x).trans (e x).symm).toContinuousLinearMap :=
  fiberCLM_isoOfContinuousEquiv_inv _ _ x

/-- **Naturality of `isoWhitneySumOfChart`.** A bundle map `k` that is `f` on the first and `g` on
the second component of the fibre identifications corresponds to `whitneyMap f g`. -/
theorem comp_isoWhitneySumOfChart_hom (e' : ∀ x, E'.Fiber x ≃L[𝕜] A'.Fiber x × D'.Fiber x) (h h')
    (k : E ⟶ E') (f : A ⟶ A') (g : D ⟶ D')
    (hk : ∀ x v, e' x (k.fiberCLM x v) = (f.fiberCLM x (e x v).1, g.fiberCLM x (e x v).2)) :
    k ≫ (isoWhitneySumOfChart e' h').hom = (isoWhitneySumOfChart e h).hom ≫ whitneyMap f g := by
  refine hom_ext_fiberCLM fun x ↦ ContinuousLinearMap.ext fun v ↦
    (whitneySumFiberEquiv A' D' x).injective ?_
  rw [fiberCLM_comp, fiberCLM_comp, fiberCLM_isoWhitneySumOfChart_hom,
    fiberCLM_isoWhitneySumOfChart_hom, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, whitneySumFiberEquiv_fiberCLM_whitneyMap]
  simp only [ContinuousLinearEquiv.coe_coe, ContinuousLinearEquiv.trans_apply,
    ContinuousLinearEquiv.apply_symm_apply, hk]

open Limits in
/-- **Recognizing finite Whitney sums.** Bundle maps `f j : F j ⟶ E` exhibit `E` as the direct sum
of the `F j` when, on every fibre, each vector of `E` is a sum `∑ j, f j (w j)` for exactly one
family `w`. -/
theorem isIso_biproductDesc_of_bijective {J : Type*} [Fintype J] {F : J → FiniteRankAtlas 𝕜 X}
    (f : ∀ j, F j ⟶ E)
    (hf : ∀ x, Function.Bijective fun w : ∀ j, (F j).Fiber x ↦ ∑ j, (f j).fiberMap x (w j)) :
    IsIso (biproduct.desc f) := by
  classical
  refine (isIso_iff_bijective _).2 fun x ↦ ?_
  -- A vector of the biproduct is the family of its components.
  have hπ : Function.Bijective fun (v : (⨁ F).Fiber x) j ↦ (biproduct.π F j).fiberMap x v := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun w ↦ ∑ j, (biproduct.ι F j).fiberMap x (w j), fun v ↦ ?_, fun w ↦ funext fun k ↦ ?_⟩
    · have h := LinearMap.congr_fun
        (congrArg (fun g : ⨁ F ⟶ ⨁ F ↦ g.fiberMap x) (biproduct.total (f := F))) v
      simpa only [fiberMap_sum, LinearMap.sum_apply, fiberMap_comp, LinearMap.comp_apply,
        fiberMap_id, LinearMap.id_apply] using h
    · have h (j) : (biproduct.π F k).fiberMap x ((biproduct.ι F j).fiberMap x (w j)) =
          (biproduct.ι F j ≫ biproduct.π F k).fiberMap x (w j) := by
        rw [fiberMap_comp, LinearMap.comp_apply]
      dsimp only
      rw [map_sum, Finset.sum_eq_single k, h, biproduct.ι_π_self, fiberMap_id, LinearMap.id_apply]
      · intro j _ hj
        rw [h, biproduct.ι_π_ne F hj, fiberMap_zero, LinearMap.zero_apply]
      · exact fun hk ↦ (hk (Finset.mem_univ k)).elim
  convert (hf x).comp hπ using 1
  funext v
  rw [biproduct.desc_eq]
  simp [fiberMap_comp, LinearMap.sum_apply]

end Recognition

end TauCeti.FiniteRankAtlas
