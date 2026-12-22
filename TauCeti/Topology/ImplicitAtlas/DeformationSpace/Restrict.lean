/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic
public import TauCeti.Topology.ImplicitAtlas.Shrinking

/-!
# The deformation spaces of a restricted implicit atlas

Let `𝒜` be the core of an implicit atlas on `X` (`TauCeti.ImplicitAtlas.Core`), let `C_I ⊆ X_I` be
a subthickening over a subset `Y ⊆ X` (`TauCeti.ImplicitAtlas.Core.IsSubthickening`), and let
`R_I ⊆ C_I` be a shrinking of the regular loci of the restriction
(`TauCeti.ImplicitAtlas.Core.IsRegLocusShrinking`). The restricted atlas
`𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` on `Y` has the thickenings `C_I`, the
Kuranishi and footprint maps of `𝒜`, and the regular loci `R_I`. It is the data of a transverse
cut (`TauCeti.ImplicitAtlas.Core.transverseCut`), and in particular of the fiber product
`Z = X₁ ×_M X₂` of two implicit atlases, whose data are those of the restriction of the product
atlas `𝒜₁.prod 𝒜₂` on `X₁ × X₂` to the matching fiber products of its thickenings
(`TauCeti.ImplicitAtlas.toCore_fiberProd`).

This file compares the deformation spaces of `𝒞` with those of `𝒜` (Pardon's deformation spaces,
`TauCeti.ImplicitAtlas.Core.deformationSpace`). A point `(e, t, x)` of `D^𝒞_(I,J,B)` has
`x ∈ C_J ⊆ X_J`, satisfies the same equations `s_α(x) = t_α e_α`, and its footprint
`ψ_SJ(x) ∈ R_S` lies in `X_S^reg`, for `S = {α | t_α > 0}`. So `(e, t, x)` is a point of
`D^𝒜_(I,J,B)`, and this is the **inclusion of deformation spaces**
`ι : D^𝒞_(I,J,B) → D^𝒜_(I,J,B)` (`TauCeti.ImplicitAtlas.Core.deformationInclusion`). For the fiber
product it is the inclusion `D^Z_(I,J,B) → D^(X₁ × X₂)_(I,J,B)` induced by the joint models, the
deformation-pair inclusion through which the virtual class of a fiber product is compared with that
of the product.

* **It is an embedding** (`TauCeti.ImplicitAtlas.Core.isEmbedding_deformationInclusion`): both
  deformation spaces carry the subspace topologies of `E_B × ℝ^B × X_J`, and `C_J` that of `X_J`.
* **It keeps the obstruction and parameter coordinates** `(e, t)`
  (`TauCeti.ImplicitAtlas.Core.val_deformationInclusion_apply`), so it commutes with the projection
  `pr_e` to the obstruction space `E_B`.
* **It is equivariant** for the actions of `Γ_B`
  (`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationAction`): the groups and
  representations of `𝒞` are those of `𝒜`, and `Γ_J` acts on `C_J` by restriction.
* **It is a map of pairs.** A point of `D^𝒞` lies over a subset `K ⊆ X` exactly when its image
  does: the image of `p` lies in the support `Z_K ⊆ D^𝒜` exactly when `p` lies in the support of
  the trace `K ∩ Y` (`TauCeti.ImplicitAtlas.Core.deformationInclusion_mem_deformationSupport_iff`).
  So `ι` maps `D^𝒞 ∖ Z_K'` into `D^𝒜 ∖ Z_K` whenever `K ∩ Y ⊆ K'`, and `D^𝒞 ∖ e⁻¹(0)` into
  `D^𝒜 ∖ e⁻¹(0)`.
* **It commutes with the comparison maps** (`TauCeti.ImplicitAtlas.Core.deformationMap`), the
  interval arrows of the virtual complexes and the comparisons of a finite subatlas with a larger
  one (`TauCeti.ImplicitAtlas.Core.deformationInclusion_deformationMap`), since the footprint maps
  of `𝒞` are those of `𝒜`.

The induced maps of deformation pairs and of partial virtual complexes are in
`TauCeti.Topology.ImplicitAtlas.PartialComplex.Restrict`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 4.2.1 (deformation
  spaces) and the introduction to Section 5, which names the fiber-product property of virtual
  classes.
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlas

variable {A : Type*} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X]

namespace Core

variable {𝒜 : ImplicitAtlas.Core Γ E ρ T act X} {C : ∀ I : Finset A, Set (T I)}
  {hC : 𝒜.IsSubthickening C} {Y : Set X} {hY : C ∅ = 𝒜.baseHomeomorph ⁻¹' Y}
  {R : ∀ I : Finset A, Set (C I)} (hR : (𝒜.restrictThickening hC Y hY).IsRegLocusShrinking R)

/-- A point `(e, t, x)` of a deformation space of the restricted atlas
`(𝒜.restrictThickening hC Y hY).restrictRegLocus hR` is, with `x ∈ C_J` read in `X_J`, a point of
the same deformation space of `𝒜`: the equations are those of `𝒜`, and the footprint
`ψ_SJ(x) ∈ R_S` lies in `X_S^reg`. -/
theorem mem_deformationSpace_of_mem_restrictRegLocus {I J B : Finset A} {hJB : J ⊆ B}
    {p : ((α : B) → E α) × (B → ℝ) × C J}
    (hp : p ∈ ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB) :
    (p.1, p.2.1, (p.2.2 : T J)) ∈ 𝒜.deformationSpace I hJB := by
  obtain ⟨ht, htI, hs, h, hx, hreg⟩ := mem_deformationSpace.1 hp
  have hx' := (mem_kuranishiZeroSet_restrictThickening hC hY).1
    ((mem_kuranishiZeroSet_restrictRegLocus hR).1 hx)
  refine mem_deformationSpace.2 ⟨ht, htI, fun α ↦ ?_, h, hx', ?_⟩
  · simpa only [kuranishi_restrictRegLocus, kuranishi_restrictThickening] using hs α
  · rw [regLocus_restrictRegLocus] at hreg
    have h' := hR.subset_regLocus _ hreg
    rw [regLocus_restrictThickening, mem_preimage, footprintMap_restrictRegLocus,
      coe_footprintMap_restrictThickening] at h'
    exact h'

/-- **The inclusion of deformation spaces** `D^𝒞_(I,J,B) → D^𝒜_(I,J,B)` of the restriction
`𝒞 = (𝒜.restrictThickening hC Y hY).restrictRegLocus hR` of an implicit atlas `𝒜` to a
subthickening `C_I ⊆ X_I` with regular loci `R_I`, such as a transverse cut or a fiber product:
`(e, t, x) ↦ (e, t, x)`, reading `x ∈ C_J` in `X_J`. -/
def deformationInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    C(((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB,
      𝒜.deformationSpace I hJB) where
  toFun p := ⟨_, mem_deformationSpace_of_mem_restrictRegLocus hR p.property⟩
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_subtypeVal.fst.prodMk (continuous_subtypeVal.snd.fst.prodMk
      (continuous_subtypeVal.comp continuous_subtypeVal.snd.snd))

/-- The inclusion of deformation spaces keeps the obstruction and parameter coordinates `(e, t)`
and reads the thickening coordinate `x ∈ C_J` in `X_J`. -/
@[simp]
theorem val_deformationInclusion_apply {I J B : Finset A} {hJB : J ⊆ B}
    (p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB) :
    (deformationInclusion hR I hJB p).val = (p.val.1, p.val.2.1, (p.val.2.2 : T J)) :=
  (rfl)

/-- The inclusion of deformation spaces is an embedding. -/
theorem isEmbedding_deformationInclusion (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    IsEmbedding (deformationInclusion hR I hJB) := by
  refine (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).1 ?_
  have h : Subtype.val ∘ deformationInclusion hR I hJB =
      Prod.map id (Prod.map id Subtype.val) ∘ Subtype.val := (rfl)
  rw [h]
  exact (IsEmbedding.id.prodMap (IsEmbedding.id.prodMap IsEmbedding.subtypeVal)).comp
    IsEmbedding.subtypeVal

/-- The inclusion of deformation spaces is injective. -/
theorem deformationInclusion_injective (I : Finset A) {J B : Finset A} (hJB : J ⊆ B) :
    Function.Injective (deformationInclusion hR I hJB) :=
  (isEmbedding_deformationInclusion hR I hJB).injective

/-- **The inclusion of deformation spaces is equivariant** for the actions of `Γ_B`
(`TauCeti.ImplicitAtlas.Core.deformationAction`): `Γ_J` acts on `C_J` by the restriction of its
action on `X_J`. -/
theorem deformationInclusion_deformationAction {I J B : Finset A} {hJB : J ⊆ B}
    (g : (α : B) → Γ α)
    (p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB) :
    deformationInclusion hR I hJB
        (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationAction I hJB g p) =
      𝒜.deformationAction I hJB g (deformationInclusion hR I hJB p) := by
  refine Subtype.ext ?_
  simp only [val_deformationInclusion_apply, val_deformationAction_apply, coe_restrictAct_apply]

/-- **The inclusion of deformation spaces is a map of pairs.** The image of a point `p` lies in the
support `Z_K ⊆ D^𝒜_(I,J,B)` of a subset `K ⊆ X` exactly when `p` lies in the support of the trace
`K ∩ Y`, read as a subset of `Y`: both ask for `e = 0` and for the base point `ψ_∅J(x)`, which is
the same point of `Y ⊆ X`, to lie in `K`. -/
@[simp]
theorem deformationInclusion_mem_deformationSupport_iff {I J B : Finset A} {hJB : J ⊆ B}
    {K : Set X} (p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB) :
    deformationInclusion hR I hJB p ∈ 𝒜.deformationSupport I hJB K ↔
      p ∈ ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSupport I hJB
        (Subtype.val ⁻¹' K) := by
  simp only [mem_deformationSupport, val_deformationInclusion_apply, mem_preimage,
    baseHomeomorph_restrictRegLocus, footprintMap_restrictRegLocus,
    coe_baseHomeomorph_restrictThickening, coe_footprintMap_restrictThickening]
  refine and_congr_right fun _ ↦ ⟨fun ⟨hx, hK⟩ ↦ ⟨?_, hK⟩, fun ⟨hx, hK⟩ ↦ ⟨?_, hK⟩⟩
  · exact (mem_kuranishiZeroSet_restrictRegLocus hR).2
      ((mem_kuranishiZeroSet_restrictThickening hC hY).2 hx)
  · exact (mem_kuranishiZeroSet_restrictThickening hC hY).1
      ((mem_kuranishiZeroSet_restrictRegLocus hR).1 hx)

/-- **The inclusion of deformation spaces commutes with the comparison maps**
`D_(I,J,B) × E_(B' \ B) → D_(I',J',B')` (`TauCeti.ImplicitAtlas.Core.deformationMap`): the
footprint maps of the restriction are those of `𝒜`. For `B = B'` these are the interval arrows of
the virtual complexes, and for `B ⊆ B'` the comparisons of a finite subatlas with a larger one. -/
theorem deformationInclusion_deformationMap {I I' J J' B B' : Finset A} (hII' : I ⊆ I')
    (hIJ' : I ⊆ J') (hJ'J : J' ⊆ J) (hJB : J ⊆ B) (hBB' : B ⊆ B')
    (p : ((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationSpace I hJB)
    (e' : (α : ↥(B' \ B)) → E α) :
    deformationInclusion hR I' (hJ'J.trans (hJB.trans hBB'))
        (((𝒜.restrictThickening hC Y hY).restrictRegLocus hR).deformationMap hII' hIJ' hJ'J hJB
          hBB' p e') =
      𝒜.deformationMap hII' hIJ' hJ'J hJB hBB' (deformationInclusion hR I hJB p) e' := by
  refine Subtype.ext (Prod.ext (funext fun α ↦ ?_) (Prod.ext (funext fun α ↦ ?_) ?_))
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · by_cases hα : α.val ∈ B <;> simp [hα]
  · simp only [val_deformationInclusion_apply, val_deformationMap_snd_snd,
      footprintMap_restrictRegLocus, coe_footprintMap_restrictThickening]

end Core

end TauCeti.ImplicitAtlas
