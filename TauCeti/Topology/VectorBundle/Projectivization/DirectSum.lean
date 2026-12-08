/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.Projectivization.LineClass
public import TauCeti.Topology.VectorBundle.Projectivization.NonzeroVector
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum
public import TauCeti.Topology.VectorBundle.Thom.FiberwiseEquiv

/-!
# The projectivizations of the summands of a direct sum

Let `E₁` and `E₂` be vector bundles over `B` over `𝕜 = ℝ` or `ℂ`, with fibre inner products, and
let `E₁ ⊕ E₂` be their orthogonal direct sum `TauCeti.HermitianSum 𝕜 E₁ E₂`. A line `L` of a fibre
`E₁ b` is a line `L ⊕ 0` of `E₁ b ⊕ E₂ b`, so the projectivization `P(E₁)` sits inside
`P(E₁ ⊕ E₂)` over `B` (`TauCeti.ProjectiveBundle.inl`), and so does `P(E₂)`
(`TauCeti.ProjectiveBundle.inr`). These inclusions are continuous
(`TauCeti.ProjectiveBundle.continuous_inl`): `[v] ↦ [(v, 0)]` is continuous in the vector `v`, and
maps out of a projectivization are continuous when they are continuous in a spanning vector
(`TauCeti.ProjectiveBundle.continuous_of_continuous_comp_lineOf`).

The tautological line of `inl y` is the image of the tautological line of `y`
(`TauCeti.ProjectiveBundle.tautologicalLine_inl`), so the inclusion `v ↦ (v, 0)` is an isomorphism
from the tautological line bundle of `P(E₁)` to the restriction of that of `P(E₁ ⊕ E₂)`
(`TauCeti.ProjectiveBundle.inlTautologicalEquiv`). For real bundles, Euler classes are natural for
such isomorphisms and mod `2` Thom classes are unique, so the inclusions pull the line class of
`P(E₁ ⊕ E₂)` back to the line classes of `P(E₁)` and `P(E₂)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_inl_modTwoLineClass`,
`TauCeti.ProjectiveBundle.singularCohomologyMap_inr_modTwoLineClass`).

The lines of `E₁ b ⊕ E₂ b` not contained in `0 ⊕ E₂ b` form an open set `U₁`
(`TauCeti.ProjectiveBundle.lineFstNeZero`, `TauCeti.ProjectiveBundle.isOpen_lineFstNeZero`), and
those not contained in `E₁ b ⊕ 0` an open set `U₂`; together they cover `P(E₁ ⊕ E₂)`
(`TauCeti.ProjectiveBundle.lineFstNeZero_union_lineSndNeZero`). Sending the line of `(v, w)` to the
line of `v` retracts `U₁` onto `P(E₁)` (`TauCeti.ProjectiveBundle.lineFst`), and the lines of
`(v, t w)`, `t ∈ [0, 1]`, deform `U₁` into `P(E₁)` along it
(`TauCeti.ProjectiveBundle.lineFstHomotopy`). So a cohomology class of `P(E₁ ⊕ E₂)` that pulls back
to `0` on `P(E₁)` restricts to `0` on `U₁`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_lineFstNeZero_eq_zero`), and symmetrically for
`P(E₂)` and `U₂`.

These are the steps of Hatcher's proof of the Whitney sum formula for Stiefel–Whitney classes. With
`a` the line class of `P(E₁ ⊕ E₂)` and `π` its projection, the class
`ω₁ = ∑ π^* wᵢ(E₁) aⁿ¹⁻ⁱ` pulls back to the relation of `E₁` on `P(E₁)`, which is `0`, so it
vanishes on `U₁`; likewise `ω₂` vanishes on `U₂`, and the relative cup product shows
`ω₁ ⌣ ω₂ = 0`.

## Main definitions

* `TauCeti.ProjectiveBundle.inl`, `TauCeti.ProjectiveBundle.inr`: the inclusions of `P(E₁)` and
  `P(E₂)` into `P(E₁ ⊕ E₂)`.
* `TauCeti.ProjectiveBundle.inlTautologicalEquiv`, `TauCeti.ProjectiveBundle.inrTautologicalEquiv`:
  the isomorphisms of tautological lines over them.
* `TauCeti.ProjectiveBundle.lineFstNeZero`, `TauCeti.ProjectiveBundle.lineSndNeZero`: the lines
  with a nonzero first, respectively second, component.
* `TauCeti.ProjectiveBundle.lineFst`, `TauCeti.ProjectiveBundle.lineSnd`: the retractions onto
  `P(E₁)` and `P(E₂)`.
* `TauCeti.ProjectiveBundle.lineFstHomotopy`, `TauCeti.ProjectiveBundle.lineSndHomotopy`: the
  deformations of these open sets onto `P(E₁)` and `P(E₂)`.

## Main results

* `TauCeti.ProjectiveBundle.inl_lineOf`, `TauCeti.ProjectiveBundle.inr_lineOf`: `[v] ↦ [(v, 0)]`
  and `[v] ↦ [(0, v)]`.
* `TauCeti.ProjectiveBundle.tautologicalLine_inl`, `TauCeti.ProjectiveBundle.tautologicalLine_inr`:
  the tautological lines of the images.
* `TauCeti.ProjectiveBundle.continuous_inl`, `TauCeti.ProjectiveBundle.continuous_inr`: the
  inclusions are continuous.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_inl_modTwoLineClass`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_inr_modTwoLineClass`: they pull the line class
  back to the line class.
* `TauCeti.ProjectiveBundle.isOpen_lineFstNeZero`,
  `TauCeti.ProjectiveBundle.lineFstNeZero_union_lineSndNeZero`: the two sets are open and cover
  `P(E₁ ⊕ E₂)`.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_lineFstNeZero_eq_zero`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_lineSndNeZero_eq_zero`: a class vanishing on
  `P(E₁)` vanishes on the lines with a nonzero first component, and symmetrically.

## References

* A. Hatcher, [*Vector Bundles and K-Theory*](https://pi.math.cornell.edu/~hatcher/VBKT/VB.pdf),
  Section 3.1, the proof of the Whitney sum formula for Stiefel–Whitney classes (the
  projectivizations of the summands inside that of the direct sum, and the open sets deforming
  onto them).
-/

public section

noncomputable section

open Bundle Set Topology Module CategoryTheory Limits
open scoped LinearAlgebra.Projectivization

universe u v

namespace TauCeti.ProjectiveBundle

section Inclusion

variable {𝕜 : Type*} [RCLike 𝕜] {B : Type*} [TopologicalSpace B]
  {F₁ : Type*} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type*} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type*} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : B → Type*} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type*} [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [FiniteDimensional 𝕜 V₁] [Fact (finrank 𝕜 V₁ = finrank 𝕜 F₁)]
  {V₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]
  [FiniteDimensional 𝕜 V₂] [Fact (finrank 𝕜 V₂ = finrank 𝕜 F₂)]
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 (F₁ × F₂))]

variable (F₂ E₂ V) in
/-- **The inclusion `P(E₁) → P(E₁ ⊕ E₂)`**, sending a line `L` of `E₁ b` to the line `L ⊕ 0` of
`E₁ b ⊕ E₂ b`. Its body is exposed so that its base point is definitionally that of `y`. -/
@[expose, reducible] def inl (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) :=
  ⟨y.proj, (fiberHomeomorph y.proj).symm ((fiberHomeomorph y.proj y.snd).map
    (HermitianSum.inl 𝕜 E₂ y.proj).toLinearMap (HermitianSum.inl 𝕜 E₂ y.proj).injective)⟩

variable (F₁ E₁ V) in
/-- **The inclusion `P(E₂) → P(E₁ ⊕ E₂)`**, sending a line `L` of `E₂ b` to the line `0 ⊕ L` of
`E₁ b ⊕ E₂ b`. Its body is exposed so that its base point is definitionally that of `y`. -/
@[expose, reducible] def inr (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) :=
  ⟨y.proj, (fiberHomeomorph y.proj).symm ((fiberHomeomorph y.proj y.snd).map
    (HermitianSum.inr 𝕜 E₁ y.proj).toLinearMap (HermitianSum.inr 𝕜 E₁ y.proj).injective)⟩

@[simp]
theorem proj_inl (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    (inl F₂ E₂ V y).proj = y.proj :=
  (rfl)

@[simp]
theorem proj_inr (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    (inr F₁ E₁ V y).proj = y.proj :=
  (rfl)

/-- The tautological line of `inl y` is the image `L ⊕ 0` of the tautological line `L` of `y`. -/
theorem tautologicalLine_inl (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    tautologicalLine (inl F₂ E₂ V y) =
      (tautologicalLine y).map (HermitianSum.inl 𝕜 E₂ y.proj).toLinearMap := by
  rw [tautologicalLine_def, tautologicalLine_def]
  exact (congrArg Projectivization.submodule (Homeomorph.apply_symm_apply _ _)).trans
    (Projectivization.submodule_map _ _ _)

/-- The tautological line of `inr y` is the image `0 ⊕ L` of the tautological line `L` of `y`. -/
theorem tautologicalLine_inr (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    tautologicalLine (inr F₁ E₁ V y) =
      (tautologicalLine y).map (HermitianSum.inr 𝕜 E₁ y.proj).toLinearMap := by
  rw [tautologicalLine_def, tautologicalLine_def]
  exact (congrArg Projectivization.submodule (Homeomorph.apply_symm_apply _ _)).trans
    (Projectivization.submodule_map _ _ _)

/-- `inl` sends the line spanned by `v` to the line spanned by `(v, 0)`. -/
@[simp]
theorem inl_lineOf (v : TotalSpace F₁ E₁) (hv : v.snd ≠ 0) :
    inl F₂ E₂ V (lineOf V₁ v hv) =
      lineOf V (⟨v.proj, HermitianSum.inl 𝕜 E₂ v.proj v.snd⟩ :
        TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))
        ((map_ne_zero_iff _ (HermitianSum.inl 𝕜 E₂ v.proj).injective).2 hv) := by
  refine (lineOf_eq_of_mem_tautologicalLine ?_ _).symm
  rw [tautologicalLine_inl, tautologicalLine_lineOf]
  exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)

/-- `inr` sends the line spanned by `v` to the line spanned by `(0, v)`. -/
@[simp]
theorem inr_lineOf (v : TotalSpace F₂ E₂) (hv : v.snd ≠ 0) :
    inr F₁ E₁ V (lineOf V₂ v hv) =
      lineOf V (⟨v.proj, HermitianSum.inr 𝕜 E₁ v.proj v.snd⟩ :
        TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))
        ((map_ne_zero_iff _ (HermitianSum.inr 𝕜 E₁ v.proj).injective).2 hv) := by
  refine (lineOf_eq_of_mem_tautologicalLine ?_ _).symm
  rw [tautologicalLine_inr, tautologicalLine_lineOf]
  exact Submodule.mem_map_of_mem (Submodule.mem_span_singleton_self _)

/-- The inclusion `P(E₁) → P(E₁ ⊕ E₂)` is continuous: `[v] ↦ [(v, 0)]` is continuous in `v`. -/
@[fun_prop]
theorem continuous_inl : Continuous (inl (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V) :=
  continuous_of_continuous_comp_lineOf <| ((continuous_lineOf (𝕜 := 𝕜)
    (F := F₁ × F₂) (E := HermitianSum 𝕜 E₁ E₂) (V := V)).comp
      (((HermitianSum.continuous_totalSpaceMk_inl (V₁ := F₁) F₂).comp
        continuous_subtypeVal).subtype_mk
        fun v ↦ (map_ne_zero_iff _ (HermitianSum.inl 𝕜 E₂ _).injective).2 v.property)).congr
    fun v ↦ (inl_lineOf v.val v.property).symm

/-- The inclusion `P(E₂) → P(E₁ ⊕ E₂)` is continuous: `[v] ↦ [(0, v)]` is continuous in `v`. -/
@[fun_prop]
theorem continuous_inr : Continuous (inr (𝕜 := 𝕜) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V) :=
  continuous_of_continuous_comp_lineOf <| ((continuous_lineOf (𝕜 := 𝕜)
    (F := F₁ × F₂) (E := HermitianSum 𝕜 E₁ E₂) (V := V)).comp
      (((HermitianSum.continuous_totalSpaceMk_inr (V₂ := F₂) F₁).comp
        continuous_subtypeVal).subtype_mk
        fun v ↦ (map_ne_zero_iff _ (HermitianSum.inr 𝕜 E₁ _).injective).2 v.property)).congr
    fun v ↦ (inr_lineOf v.val v.property).symm

/-- A vector of `E₁ ⊕ E₂` lies on the tautological line of `inl y` exactly when it is `(v, 0)` for a
vector `v` of the tautological line of `y`. -/
theorem mem_tautologicalLine_inl_iff {y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)}
    {w : HermitianSum 𝕜 E₁ E₂ y.proj} :
    w ∈ tautologicalLine (inl F₂ E₂ V y) ↔
      ∃ v ∈ tautologicalLine y, HermitianSum.inl 𝕜 E₂ y.proj v = w := by
  rw [tautologicalLine_inl, Submodule.mem_map]
  rfl

/-- A vector of `E₁ ⊕ E₂` lies on the tautological line of `inr y` exactly when it is `(0, v)` for a
vector `v` of the tautological line of `y`. -/
theorem mem_tautologicalLine_inr_iff {y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)}
    {w : HermitianSum 𝕜 E₁ E₂ y.proj} :
    w ∈ tautologicalLine (inr F₁ E₁ V y) ↔
      ∃ v ∈ tautologicalLine y, HermitianSum.inr 𝕜 E₁ y.proj v = w := by
  rw [tautologicalLine_inr, Submodule.mem_map]
  rfl

variable (F₂ E₂ V) in
/-- **The tautological lines of `y` and `inl y`.** The inclusion `v ↦ (v, 0)` restricts to an
isomorphism from the tautological line of `y` onto the tautological line of `inl y`
(`TauCeti.ProjectiveBundle.tautologicalLine_inl`), with inverse `(v, w) ↦ v`. -/
def inlTautologicalEquiv (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    TautologicalBundle 𝕜 F₁ E₁ V₁ y ≃L[𝕜]
      TautologicalBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V (inl F₂ E₂ V y) where
  toFun v := ⟨HermitianSum.inl 𝕜 E₂ y.proj v.val, mem_pullbackTautologicalLine_iff.2
    (mem_tautologicalLine_inl_iff.2 ⟨v.val, mem_pullbackTautologicalLine_iff.1 v.property, rfl⟩)⟩
  invFun w := ⟨(HermitianSum.toProd y.proj w.val).1, mem_pullbackTautologicalLine_iff.2 <| by
    obtain ⟨v, hv, hw⟩ := mem_tautologicalLine_inl_iff.1
      (mem_pullbackTautologicalLine_iff.1 w.property)
    rwa [← hw, HermitianSum.toProd_inl]⟩
  map_add' v w := Subtype.ext (map_add (HermitianSum.inl 𝕜 E₂ y.proj) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (HermitianSum.inl 𝕜 E₂ y.proj) c v.val)
  left_inv v := Subtype.ext (congrArg Prod.fst (HermitianSum.toProd_inl y.proj v.val))
  right_inv w := Subtype.ext <| by
    obtain ⟨v, -, hw⟩ := mem_tautologicalLine_inl_iff.1
      (mem_pullbackTautologicalLine_iff.1 w.property)
    -- The fibre of the pullback of `E₁ ⊕ E₂` over `inl y` is the fibre of `E₁ ⊕ E₂` over `π y`;
    -- `change` states the goal in the latter, where `HermitianSum.toProd_inl` applies.
    change HermitianSum.inl 𝕜 E₂ y.proj (HermitianSum.toProd y.proj w.val).1 = w.val
    rw [← hw, HermitianSum.toProd_inl]
  continuous_toFun := by
    have h : Continuous fun v : TautologicalBundle 𝕜 F₁ E₁ V₁ y ↦
        HermitianSum.inl 𝕜 E₂ y.proj v.val :=
      (HermitianSum.inl 𝕜 E₂ y.proj).continuous.comp continuous_subtypeVal
    exact h.subtype_mk _
  -- The fibres of `E₁ ⊕ E₂` carry the product topology, in which `(v, w) ↦ v` is continuous.
  continuous_invFun := by
    have h : Continuous fun w : TautologicalBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V
        (inl F₂ E₂ V y) ↦ (HermitianSum.toProd y.proj w.val).1 :=
      continuous_fst.comp continuous_subtypeVal
    exact h.subtype_mk _

variable (F₁ E₁ V) in
/-- **The tautological lines of `y` and `inr y`.** The inclusion `v ↦ (0, v)` restricts to an
isomorphism from the tautological line of `y` onto the tautological line of `inr y`
(`TauCeti.ProjectiveBundle.tautologicalLine_inr`), with inverse `(v, w) ↦ w`. -/
def inrTautologicalEquiv (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    TautologicalBundle 𝕜 F₂ E₂ V₂ y ≃L[𝕜]
      TautologicalBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V (inr F₁ E₁ V y) where
  toFun v := ⟨HermitianSum.inr 𝕜 E₁ y.proj v.val, mem_pullbackTautologicalLine_iff.2
    (mem_tautologicalLine_inr_iff.2 ⟨v.val, mem_pullbackTautologicalLine_iff.1 v.property, rfl⟩)⟩
  invFun w := ⟨(HermitianSum.toProd y.proj w.val).2, mem_pullbackTautologicalLine_iff.2 <| by
    obtain ⟨v, hv, hw⟩ := mem_tautologicalLine_inr_iff.1
      (mem_pullbackTautologicalLine_iff.1 w.property)
    rwa [← hw, HermitianSum.toProd_inr]⟩
  map_add' v w := Subtype.ext (map_add (HermitianSum.inr 𝕜 E₁ y.proj) v.val w.val)
  map_smul' c v := Subtype.ext (map_smul (HermitianSum.inr 𝕜 E₁ y.proj) c v.val)
  left_inv v := Subtype.ext (congrArg Prod.snd (HermitianSum.toProd_inr y.proj v.val))
  right_inv w := Subtype.ext <| by
    obtain ⟨v, -, hw⟩ := mem_tautologicalLine_inr_iff.1
      (mem_pullbackTautologicalLine_iff.1 w.property)
    -- The fibre of the pullback of `E₁ ⊕ E₂` over `inr y` is the fibre of `E₁ ⊕ E₂` over `π y`;
    -- `change` states the goal in the latter, where `HermitianSum.toProd_inr` applies.
    change HermitianSum.inr 𝕜 E₁ y.proj (HermitianSum.toProd y.proj w.val).2 = w.val
    rw [← hw, HermitianSum.toProd_inr]
  continuous_toFun := by
    have h : Continuous fun v : TautologicalBundle 𝕜 F₂ E₂ V₂ y ↦
        HermitianSum.inr 𝕜 E₁ y.proj v.val :=
      (HermitianSum.inr 𝕜 E₁ y.proj).continuous.comp continuous_subtypeVal
    exact h.subtype_mk _
  -- The fibres of `E₁ ⊕ E₂` carry the product topology, in which `(v, w) ↦ w` is continuous.
  continuous_invFun := by
    have h : Continuous fun w : TautologicalBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V
        (inr F₁ E₁ V y) ↦ (HermitianSum.toProd y.proj w.val).2 :=
      continuous_snd.comp continuous_subtypeVal
    exact h.subtype_mk _

@[simp]
theorem coe_inlTautologicalEquiv_apply (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁))
    (v : TautologicalBundle 𝕜 F₁ E₁ V₁ y) :
    (inlTautologicalEquiv F₂ E₂ V y v).val = HermitianSum.inl 𝕜 E₂ y.proj v.val :=
  (rfl)

@[simp]
theorem coe_inrTautologicalEquiv_apply (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂))
    (v : TautologicalBundle 𝕜 F₂ E₂ V₂ y) :
    (inrTautologicalEquiv F₁ E₁ V y v).val = HermitianSum.inr 𝕜 E₁ y.proj v.val :=
  (rfl)

/-- The isomorphism of tautological line bundles over `inl` is continuous on total spaces: the
total spaces of tautological line bundles are subspaces of `P(E) × E`. -/
theorem continuous_inlTautologicalEquiv :
    Continuous fun v : TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F₁ E₁ V₁) ↦
      TotalSpace.mk' (Fin 1 → 𝕜) (inl F₂ E₂ V v.proj)
        (inlTautologicalEquiv F₂ E₂ V v.proj v.snd) := by
  refine (isEmbedding_totalSpace_subbundle (F₁ × F₂) (Fin 1 → 𝕜)
    (pullbackTautologicalLine 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) _).continuous_iff.2
    ((continuous_inl.comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact (HermitianSum.continuous_totalSpaceMk_inl F₂).comp
    (continuous_tautologicalBundle_inclusion (𝕜 := 𝕜) (F := F₁) (E := E₁) (V := V₁))

/-- The isomorphism of tautological line bundles over `inr` is continuous on total spaces: the
total spaces of tautological line bundles are subspaces of `P(E) × E`. -/
theorem continuous_inrTautologicalEquiv :
    Continuous fun v : TotalSpace (Fin 1 → 𝕜) (TautologicalBundle 𝕜 F₂ E₂ V₂) ↦
      TotalSpace.mk' (Fin 1 → 𝕜) (inr F₁ E₁ V v.proj)
        (inrTautologicalEquiv F₁ E₁ V v.proj v.snd) := by
  refine (isEmbedding_totalSpace_subbundle (F₁ × F₂) (Fin 1 → 𝕜)
    (pullbackTautologicalLine 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)).continuous_iff.2 ?_
  refine (inducing_pullbackTotalSpaceEmbedding (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) _).continuous_iff.2
    ((continuous_inr.comp (FiberBundle.continuous_proj _ _)).prodMk ?_)
  exact (HermitianSum.continuous_totalSpaceMk_inr F₁).comp
    (continuous_tautologicalBundle_inclusion (𝕜 := 𝕜) (F := F₂) (E := E₂) (V := V₂))

/-! ### Lines off a summand and their deformation -/

variable (𝕜 F₁ E₁ F₂ E₂ V) in
/-- The points of `P(E₁ ⊕ E₂)` whose line is not contained in `0 ⊕ E₂`: the lines on which the
first component `(v, w) ↦ v` does not vanish (`TauCeti.ProjectiveBundle.mem_lineFstNeZero_iff`). -/
def lineFstNeZero :
    Set (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)) :=
  {y | (HermitianSum.toProd y.proj (fiberHomeomorph y.proj y.snd).rep).1 ≠ 0}

variable (𝕜 F₁ E₁ F₂ E₂ V) in
/-- The points of `P(E₁ ⊕ E₂)` whose line is not contained in `E₁ ⊕ 0`: the lines on which the
second component `(v, w) ↦ w` does not vanish (`TauCeti.ProjectiveBundle.mem_lineSndNeZero_iff`). -/
def lineSndNeZero :
    Set (TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)) :=
  {y | (HermitianSum.toProd y.proj (fiberHomeomorph y.proj y.snd).rep).2 ≠ 0}

/-- A point of `P(E₁ ⊕ E₂)` lies in `TauCeti.ProjectiveBundle.lineFstNeZero` exactly when some, or
equivalently every, nonzero vector of its tautological line has a nonzero first component. -/
theorem mem_lineFstNeZero_iff
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)}
    {w : HermitianSum 𝕜 E₁ E₂ y.proj} (hw : w ∈ tautologicalLine y) (hw₀ : w ≠ 0) :
    y ∈ lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↔ (HermitianSum.toProd y.proj w).1 ≠ 0 := by
  rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [lineFstNeZero, mem_ofPred_eq, map_smul, Prod.smul_fst, smul_ne_zero_iff,
    and_iff_right (left_ne_zero_of_smul hw₀)]

/-- A point of `P(E₁ ⊕ E₂)` lies in `TauCeti.ProjectiveBundle.lineSndNeZero` exactly when some, or
equivalently every, nonzero vector of its tautological line has a nonzero second component. -/
theorem mem_lineSndNeZero_iff
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)}
    {w : HermitianSum 𝕜 E₁ E₂ y.proj} (hw : w ∈ tautologicalLine y) (hw₀ : w ≠ 0) :
    y ∈ lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↔ (HermitianSum.toProd y.proj w).2 ≠ 0 := by
  rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [lineSndNeZero, mem_ofPred_eq, map_smul, Prod.smul_snd, smul_ne_zero_iff,
    and_iff_right (left_ne_zero_of_smul hw₀)]

/-- Every line of `E₁ b ⊕ E₂ b` has a nonzero first or a nonzero second component. -/
theorem lineFstNeZero_union_lineSndNeZero :
    lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ∪ lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  by_contra h
  simp only [lineFstNeZero, lineSndNeZero, mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact Projectivization.rep_ne_zero _
    ((LinearEquiv.map_eq_zero_iff (HermitianSum.toProd y.proj)).1 (Prod.ext h.1 h.2))

/-- The lines with a nonzero first component form an open subset of `P(E₁ ⊕ E₂)`: near a point, it
is read off the first component of the local frame of the tautological line. -/
theorem isOpen_lineFstNeZero : IsOpen (lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) := by
  refine isOpen_iff_forall_mem_open.2 fun y₀ hy₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)
    y₀.proj y₀).2.rep
  set D := tautologicalFrameDomain 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V y₀.proj v₀
  set g := fun y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) ↦
    ‖(HermitianSum.toProd y.proj
    (tautologicalFrame (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) y₀.proj v₀ y)).1‖
  have hg : ContinuousOn g D :=
    ((ContinuousFiberNorm.continuous_norm (F := F₁) (E := E₁)).comp
      (HermitianSum.continuous_totalSpaceMk_fst F₂)).comp_continuousOn
        (continuousOn_tautologicalFrame _ _)
  refine ⟨D ∩ g ⁻¹' {0}ᶜ, fun y hy ↦ ?_,
    hg.isOpen_inter_preimage (isOpen_tautologicalFrameDomain _ _) isOpen_compl_singleton,
    mem_tautologicalFrameDomain_self y₀, ?_⟩
  · exact (mem_lineFstNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 hy.1).1) (tautologicalFrame_ne_zero hy.1)).2
        (norm_ne_zero_iff.1 hy.2)
  · exact norm_ne_zero_iff.2 ((mem_lineFstNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 (mem_tautologicalFrameDomain_self y₀)).1)
        (tautologicalFrame_ne_zero (mem_tautologicalFrameDomain_self y₀))).1 hy₀)

/-- The lines with a nonzero second component form an open subset of `P(E₁ ⊕ E₂)`: near a point,
it is read off the second component of the local frame of the tautological line. -/
theorem isOpen_lineSndNeZero : IsOpen (lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) := by
  refine isOpen_iff_forall_mem_open.2 fun y₀ hy₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)
    y₀.proj y₀).2.rep
  set D := tautologicalFrameDomain 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V y₀.proj v₀
  set g := fun y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) ↦
    ‖(HermitianSum.toProd y.proj
    (tautologicalFrame (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) y₀.proj v₀ y)).2‖
  have hg : ContinuousOn g D :=
    ((ContinuousFiberNorm.continuous_norm (F := F₂) (E := E₂)).comp
      (HermitianSum.continuous_totalSpaceMk_snd F₁)).comp_continuousOn
        (continuousOn_tautologicalFrame _ _)
  refine ⟨D ∩ g ⁻¹' {0}ᶜ, fun y hy ↦ ?_,
    hg.isOpen_inter_preimage (isOpen_tautologicalFrameDomain _ _) isOpen_compl_singleton,
    mem_tautologicalFrameDomain_self y₀, ?_⟩
  · exact (mem_lineSndNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 hy.1).1) (tautologicalFrame_ne_zero hy.1)).2
        (norm_ne_zero_iff.1 hy.2)
  · exact norm_ne_zero_iff.2 ((mem_lineSndNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 (mem_tautologicalFrameDomain_self y₀)).1)
        (tautologicalFrame_ne_zero (mem_tautologicalFrameDomain_self y₀))).1 hy₀)

variable (V₁) in
/-- **The retraction onto `P(E₁)`.** A line of `E₁ b ⊕ E₂ b` with a nonzero first component goes to
the line of `E₁ b` of its first components. -/
def lineFst (y : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) :
    TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁) :=
  lineOf V₁ (⟨y.val.proj, (HermitianSum.toProd y.val.proj
    (fiberHomeomorph y.val.proj y.val.snd).rep).1⟩ : TotalSpace F₁ E₁) y.property

variable (V₂) in
/-- **The retraction onto `P(E₂)`.** A line of `E₁ b ⊕ E₂ b` with a nonzero second component goes
to the line of `E₂ b` of its second components. -/
def lineSnd (y : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) :
    TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂) :=
  lineOf V₂ (⟨y.val.proj, (HermitianSum.toProd y.val.proj
    (fiberHomeomorph y.val.proj y.val.snd).rep).2⟩ : TotalSpace F₂ E₂) y.property

/-- `lineFst y` is the line of the first component of any nonzero vector of the line `y`. -/
theorem lineFst_eq (y : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) {w : HermitianSum 𝕜 E₁ E₂ y.val.proj}
    (hw : w ∈ tautologicalLine y.val) (hw₀ : (HermitianSum.toProd y.val.proj w).1 ≠ 0) :
    lineFst V₁ y = lineOf V₁ (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).1⟩ :
      TotalSpace F₁ E₁) hw₀ := by
  rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [lineFst, eq_comm]
  refine (lineOf_congr (by rw [map_smul, Prod.smul_fst]) hw₀).trans (lineOf_smul _ ?_)
  rintro rfl
  simp at hw₀

/-- `lineSnd y` is the line of the second component of any nonzero vector of the line `y`. -/
theorem lineSnd_eq (y : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) {w : HermitianSum 𝕜 E₁ E₂ y.val.proj}
    (hw : w ∈ tautologicalLine y.val) (hw₀ : (HermitianSum.toProd y.val.proj w).2 ≠ 0) :
    lineSnd V₂ y = lineOf V₂ (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).2⟩ :
      TotalSpace F₂ E₂) hw₀ := by
  rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
  obtain ⟨c, rfl⟩ := hw
  rw [lineSnd, eq_comm]
  refine (lineOf_congr (by rw [map_smul, Prod.smul_snd]) hw₀).trans (lineOf_smul _ ?_)
  rintro rfl
  simp at hw₀

/-- The retraction onto `P(E₁)` is continuous: near a point it is the line of the first component of
the local frame of the tautological line. -/
theorem continuous_lineFst : Continuous (lineFst (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (F₂ := F₂)
    (E₂ := E₂) (V := V) V₁) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)
    y₀.val.proj y₀.val).2.rep
  set D := tautologicalFrameDomain 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V y₀.val.proj v₀
  have hD : IsOpen ((↑) ⁻¹' D : Set (lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V)) :=
    (isOpen_tautologicalFrameDomain _ _).preimage continuous_subtypeVal
  have hne (y : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) (hy : y ∈ (↑) ⁻¹' D) :
      (HermitianSum.toProd y.val.proj
        (tautologicalFrame (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) y₀.val.proj v₀ y.val)).1 ≠ 0 :=
    (mem_lineFstNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 hy).1) (tautologicalFrame_ne_zero hy)).1 y.property
  refine ContinuousOn.continuousAt ?_ (hD.mem_nhds (mem_tautologicalFrameDomain_self y₀.val))
  refine continuousOn_of_eq_lineOf (s := fun y ↦ (⟨y.val.proj, (HermitianSum.toProd y.val.proj
    (tautologicalFrame (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) y₀.val.proj v₀ y.val)).1⟩ :
      TotalSpace F₁ E₁)) ?_ hne fun y hy ↦ lineFst_eq y (tautologicalFrame_mem_tautologicalLine
        (mem_tautologicalFrameDomain_iff.1 hy).1) (hne y hy)
  exact (HermitianSum.continuous_totalSpaceMk_fst F₂).comp_continuousOn
    ((continuousOn_tautologicalFrame _ _).comp continuous_subtypeVal.continuousOn fun _ hy ↦ hy)

/-- The retraction onto `P(E₂)` is continuous: near a point it is the line of the second component
of the local frame of the tautological line. -/
theorem continuous_lineSnd : Continuous (lineSnd (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (F₂ := F₂)
    (E₂ := E₂) (V := V) V₂) := by
  refine continuous_iff_continuousAt.2 fun y₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)
    y₀.val.proj y₀.val).2.rep
  set D := tautologicalFrameDomain 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V y₀.val.proj v₀
  have hD : IsOpen ((↑) ⁻¹' D : Set (lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V)) :=
    (isOpen_tautologicalFrameDomain _ _).preimage continuous_subtypeVal
  have hne (y : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) (hy : y ∈ (↑) ⁻¹' D) :
      (HermitianSum.toProd y.val.proj
        (tautologicalFrame (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) y₀.val.proj v₀ y.val)).2 ≠ 0 :=
    (mem_lineSndNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 hy).1) (tautologicalFrame_ne_zero hy)).1 y.property
  refine ContinuousOn.continuousAt ?_ (hD.mem_nhds (mem_tautologicalFrameDomain_self y₀.val))
  refine continuousOn_of_eq_lineOf (s := fun y ↦ (⟨y.val.proj, (HermitianSum.toProd y.val.proj
    (tautologicalFrame (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) y₀.val.proj v₀ y.val)).2⟩ :
      TotalSpace F₂ E₂)) ?_ hne fun y hy ↦ lineSnd_eq y (tautologicalFrame_mem_tautologicalLine
        (mem_tautologicalFrameDomain_iff.1 hy).1) (hne y hy)
  exact (HermitianSum.continuous_totalSpaceMk_snd F₁).comp_continuousOn
    ((continuousOn_tautologicalFrame _ _).comp continuous_subtypeVal.continuousOn fun _ hy ↦ hy)

/-- The fibrewise linear map `(v, w) ↦ (v, t w)` of `E₁ ⊕ E₂`, which deforms the lines off
`0 ⊕ E₂`. -/
private def deformFst {b : B} (t : 𝕜) : HermitianSum 𝕜 E₁ E₂ b →ₗ[𝕜] HermitianSum 𝕜 E₁ E₂ b :=
  (HermitianSum.toProd b).symm.toLinearMap ∘ₗ (LinearMap.prodMap LinearMap.id (t • LinearMap.id)) ∘ₗ
    (HermitianSum.toProd b).toLinearMap

omit [TopologicalSpace B] in
private theorem toProd_deformFst {b : B} (t : 𝕜) (w : HermitianSum 𝕜 E₁ E₂ b) :
    HermitianSum.toProd b (deformFst t w) =
      ((HermitianSum.toProd b w).1, t • (HermitianSum.toProd b w).2) := by
  simp [deformFst]

omit [TopologicalSpace B] in
private theorem deformFst_ne_zero {b : B} (t : 𝕜) {w : HermitianSum 𝕜 E₁ E₂ b}
    (hw : (HermitianSum.toProd b w).1 ≠ 0) : deformFst t w ≠ 0 := by
  intro h
  have := congrArg (fun z ↦ (HermitianSum.toProd b z).1) h
  simp only [toProd_deformFst, map_zero] at this
  exact hw this

/-- The deformation `(v, w) ↦ (v, t w)` of the lines off `0 ⊕ E₂`, at time `t`. -/
private def lineFstDeform (p : unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) :=
  lineOf V (⟨p.2.val.proj, deformFst ((p.1 : ℝ) : 𝕜)
    (fiberHomeomorph p.2.val.proj p.2.val.snd).rep⟩ : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))
    (deformFst_ne_zero _ p.2.property)

/-- The deformation of the lines off `0 ⊕ E₂` is continuous: near a point it is the line of the
deformed local frame of the tautological line. -/
private theorem continuous_lineFstDeform :
    Continuous (lineFstDeform (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (F₂ := F₂) (E₂ := E₂) (V := V)) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)
    p₀.2.val.proj p₀.2.val).2.rep
  set D := tautologicalFrameDomain 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V p₀.2.val.proj v₀
  set fr := tautologicalFrame (𝕜 := 𝕜) (V := V) (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) p₀.2.val.proj v₀
  set S : Set (unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) := (fun p ↦ p.2.val) ⁻¹' D
  have hS : IsOpen S :=
    (isOpen_tautologicalFrameDomain _ _).preimage (continuous_subtypeVal.comp continuous_snd)
  have hne (p) (hp : p ∈ S) : (HermitianSum.toProd p.2.val.proj (fr p.2.val)).1 ≠ 0 :=
    (mem_lineFstNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 hp).1) (tautologicalFrame_ne_zero hp)).1 p.2.property
  refine ContinuousOn.continuousAt ?_ (hS.mem_nhds (mem_tautologicalFrameDomain_self p₀.2.val))
  have hframe : ContinuousOn (fun p : unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      (⟨p.2.val.proj, fr p.2.val⟩ : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))) S :=
    (continuousOn_tautologicalFrame _ _).comp
      (continuous_subtypeVal.comp continuous_snd).continuousOn fun _ hp ↦ hp
  have ht : ContinuousOn (fun p : unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      ((p.1 : ℝ) : 𝕜)) S :=
    (RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
  have hfst : ContinuousOn (fun p : unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      TotalSpace.mk' F₁ p.2.val.proj (HermitianSum.toProd p.2.val.proj (fr p.2.val)).1) S :=
    (HermitianSum.continuous_totalSpaceMk_fst F₂).comp_continuousOn hframe
  have hsnd : ContinuousOn (fun p : unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      TotalSpace.mk' F₂ p.2.val.proj (HermitianSum.toProd p.2.val.proj (fr p.2.val)).2) S :=
    (HermitianSum.continuous_totalSpaceMk_snd F₁).comp_continuousOn hframe
  refine continuousOn_of_eq_lineOf (s := fun p ↦ (⟨p.2.val.proj,
    deformFst ((p.1 : ℝ) : 𝕜) (fr p.2.val)⟩ : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂)))
    ?_ (fun p hp ↦ deformFst_ne_zero _ (hne p hp)) fun p hp ↦ ?_
  · -- The total space of `E₁ ⊕ E₂` carries the topology induced by the two projections.
    exact (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuousOn_iff.2
      (hfst.prodMk ((TauCeti.VectorBundle.continuous_smul 𝕜 F₂ E₂).comp_continuousOn
        (ht.prodMk hsnd)))
  · -- The frame is a nonzero multiple of the representative, and so is its deformation.
    have hw := tautologicalFrame_mem_tautologicalLine (v₀ := v₀)
      (mem_tautologicalFrameDomain_iff.1 hp).1
    rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
    obtain ⟨c, hc⟩ := hw
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact tautologicalFrame_ne_zero hp (by rw [← hc, zero_smul])
    refine (lineOf_smul _ hc₀).symm.trans (lineOf_congr ?_ _)
    rw [← map_smul, hc]

variable (V₁) in
/-- **The deformation of the lines off `0 ⊕ E₂` onto `P(E₁)`.** At time `t` the line spanned by
`(v, w)` goes to the line spanned by `(v, t w)`: at time `0` this is the line `[v] ⊕ 0` of
`inl (lineFst y)`, and at time `1` it is the line itself. -/
def lineFstHomotopy : ContinuousMap.Homotopy
    ((⟨inl F₂ E₂ V, continuous_inl⟩ : C(TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁), _)).comp
      ⟨lineFst V₁, continuous_lineFst⟩)
    ⟨((↑) : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V → _), continuous_subtypeVal⟩ where
  toFun := lineFstDeform
  continuous_toFun := continuous_lineFstDeform
  map_zero_left y := by
    set w := (fiberHomeomorph y.val.proj y.val.snd).rep
    have h : deformFst (((0 : unitInterval) : ℝ) : 𝕜) w =
        HermitianSum.inl 𝕜 E₂ y.val.proj (HermitianSum.toProd y.val.proj w).1 :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_deformFst])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) (E := HermitianSum 𝕜 E₁ E₂) y.val.proj)
      h) _).trans (inl_lineOf (V := V) (F₂ := F₂) (E₂ := E₂)
        (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).1⟩ : TotalSpace F₁ E₁)
        y.property).symm
  map_one_left y := by
    set w := (fiberHomeomorph y.val.proj y.val.snd).rep
    have h : deformFst (((1 : unitInterval) : ℝ) : 𝕜) w = w :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_deformFst])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) (E := HermitianSum 𝕜 E₁ E₂) y.val.proj)
      h) _).trans (lineOf_rep y.val)

/-- The fibrewise linear map `(v, w) ↦ (t v, w)` of `E₁ ⊕ E₂`, which deforms the lines off
`E₁ ⊕ 0`. -/
private def deformSnd {b : B} (t : 𝕜) : HermitianSum 𝕜 E₁ E₂ b →ₗ[𝕜] HermitianSum 𝕜 E₁ E₂ b :=
  (HermitianSum.toProd b).symm.toLinearMap ∘ₗ (LinearMap.prodMap (t • LinearMap.id) LinearMap.id) ∘ₗ
    (HermitianSum.toProd b).toLinearMap

omit [TopologicalSpace B] in
private theorem toProd_deformSnd {b : B} (t : 𝕜) (w : HermitianSum 𝕜 E₁ E₂ b) :
    HermitianSum.toProd b (deformSnd t w) =
      (t • (HermitianSum.toProd b w).1, (HermitianSum.toProd b w).2) := by
  simp [deformSnd]

omit [TopologicalSpace B] in
private theorem deformSnd_ne_zero {b : B} (t : 𝕜) {w : HermitianSum 𝕜 E₁ E₂ b}
    (hw : (HermitianSum.toProd b w).2 ≠ 0) : deformSnd t w ≠ 0 := by
  intro h
  have := congrArg (fun z ↦ (HermitianSum.toProd b z).2) h
  simp only [toProd_deformSnd, map_zero] at this
  exact hw this

/-- The deformation `(v, w) ↦ (t v, w)` of the lines off `E₁ ⊕ 0`, at time `t`. -/
private def lineSndDeform (p : unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) :=
  lineOf V (⟨p.2.val.proj, deformSnd ((p.1 : ℝ) : 𝕜)
    (fiberHomeomorph p.2.val.proj p.2.val.snd).rep⟩ : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))
    (deformSnd_ne_zero _ p.2.property)

/-- The deformation of the lines off `E₁ ⊕ 0` is continuous: near a point it is the line of the
deformed local frame of the tautological line. -/
private theorem continuous_lineSndDeform :
    Continuous (lineSndDeform (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (F₂ := F₂) (E₂ := E₂) (V := V)) := by
  refine continuous_iff_continuousAt.2 fun p₀ ↦ ?_
  set v₀ := (trivializationAt (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)
    p₀.2.val.proj p₀.2.val).2.rep
  set D := tautologicalFrameDomain 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V p₀.2.val.proj v₀
  set fr := tautologicalFrame (𝕜 := 𝕜) (V := V) (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) p₀.2.val.proj v₀
  set S : Set (unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) := (fun p ↦ p.2.val) ⁻¹' D
  have hS : IsOpen S :=
    (isOpen_tautologicalFrameDomain _ _).preimage (continuous_subtypeVal.comp continuous_snd)
  have hne (p) (hp : p ∈ S) : (HermitianSum.toProd p.2.val.proj (fr p.2.val)).2 ≠ 0 :=
    (mem_lineSndNeZero_iff (tautologicalFrame_mem_tautologicalLine
      (mem_tautologicalFrameDomain_iff.1 hp).1) (tautologicalFrame_ne_zero hp)).1 p.2.property
  refine ContinuousOn.continuousAt ?_ (hS.mem_nhds (mem_tautologicalFrameDomain_self p₀.2.val))
  have hframe : ContinuousOn (fun p : unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      (⟨p.2.val.proj, fr p.2.val⟩ : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))) S :=
    (continuousOn_tautologicalFrame _ _).comp
      (continuous_subtypeVal.comp continuous_snd).continuousOn fun _ hp ↦ hp
  have ht : ContinuousOn (fun p : unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      ((p.1 : ℝ) : 𝕜)) S :=
    (RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).continuousOn
  have hfst : ContinuousOn (fun p : unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      TotalSpace.mk' F₁ p.2.val.proj (HermitianSum.toProd p.2.val.proj (fr p.2.val)).1) S :=
    (HermitianSum.continuous_totalSpaceMk_fst F₂).comp_continuousOn hframe
  have hsnd : ContinuousOn (fun p : unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦
      TotalSpace.mk' F₂ p.2.val.proj (HermitianSum.toProd p.2.val.proj (fr p.2.val)).2) S :=
    (HermitianSum.continuous_totalSpaceMk_snd F₁).comp_continuousOn hframe
  refine continuousOn_of_eq_lineOf (s := fun p ↦ (⟨p.2.val.proj,
    deformSnd ((p.1 : ℝ) : 𝕜) (fr p.2.val)⟩ : TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂)))
    ?_ (fun p hp ↦ deformSnd_ne_zero _ (hne p hp)) fun p hp ↦ ?_
  · -- The total space of `E₁ ⊕ E₂` carries the topology induced by the two projections.
    exact (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuousOn_iff.2
      (((TauCeti.VectorBundle.continuous_smul 𝕜 F₁ E₁).comp_continuousOn
        (ht.prodMk hfst)).prodMk hsnd)
  · -- The frame is a nonzero multiple of the representative, and so is its deformation.
    have hw := tautologicalFrame_mem_tautologicalLine (v₀ := v₀)
      (mem_tautologicalFrameDomain_iff.1 hp).1
    rw [tautologicalLine_eq_span_rep, Submodule.mem_span_singleton] at hw
    obtain ⟨c, hc⟩ := hw
    have hc₀ : c ≠ 0 := by
      rintro rfl
      exact tautologicalFrame_ne_zero hp (by rw [← hc, zero_smul])
    refine (lineOf_smul _ hc₀).symm.trans (lineOf_congr ?_ _)
    rw [← map_smul, hc]

variable (V₂) in
/-- **The deformation of the lines off `E₁ ⊕ 0` onto `P(E₂)`.** At time `t` the line spanned by
`(v, w)` goes to the line spanned by `(t v, w)`: at time `0` this is the line `0 ⊕ [w]` of
`inr (lineSnd y)`, and at time `1` it is the line itself. -/
def lineSndHomotopy : ContinuousMap.Homotopy
    ((⟨inr F₁ E₁ V, continuous_inr⟩ : C(TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂), _)).comp
      ⟨lineSnd V₂, continuous_lineSnd⟩)
    ⟨((↑) : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V → _), continuous_subtypeVal⟩ where
  toFun := lineSndDeform
  continuous_toFun := continuous_lineSndDeform
  map_zero_left y := by
    set w := (fiberHomeomorph y.val.proj y.val.snd).rep
    have h : deformSnd (((0 : unitInterval) : ℝ) : 𝕜) w =
        HermitianSum.inr 𝕜 E₁ y.val.proj (HermitianSum.toProd y.val.proj w).2 :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_deformSnd])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) (E := HermitianSum 𝕜 E₁ E₂) y.val.proj)
      h) _).trans (inr_lineOf (V := V) (F₁ := F₁) (E₁ := E₁)
        (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).2⟩ : TotalSpace F₂ E₂)
        y.property).symm
  map_one_left y := by
    set w := (fiberHomeomorph y.val.proj y.val.snd).rep
    have h : deformSnd (((1 : unitInterval) : ℝ) : 𝕜) w = w :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_deformSnd])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) (E := HermitianSum 𝕜 E₁ E₂) y.val.proj)
      h) _).trans (lineOf_rep y.val)

end Inclusion

/-! ### The line classes -/

section LineClass

variable {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace ℝ (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle ℝ F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] [FiniteDimensional ℝ F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace ℝ (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle ℝ F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace ℝ V₁] [CompleteSpace V₁]
  [FiniteDimensional ℝ V₁] [Fact (finrank ℝ V₁ = finrank ℝ F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [CompleteSpace V₂]
  [FiniteDimensional ℝ V₂] [Fact (finrank ℝ V₂ = finrank ℝ F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]
  [FiniteDimensional ℝ V] [Fact (finrank ℝ V = finrank ℝ (F₁ × F₂))]

/-- **The line class restricted to `P(E₁)`.** The inclusion `P(E₁) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₁)`: it is covered by an isomorphism of the
tautological line bundles, which preserves mod `2` Thom classes and their Euler classes. -/
theorem singularCohomologyMap_inl_modTwoLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inl (𝕜 := ℝ) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V, continuous_inl⟩) 1
      (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) =
        modTwoLineClass F₁ E₁ V₁ := by
  obtain ⟨u, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) (ZMod 2)).exists
  have hψ := continuous_inlTautologicalEquiv (𝕜 := ℝ) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁)
    (F₂ := F₂) (E₂ := E₂) (V := V)
  -- Pulling the Thom class back along the isomorphism of tautological line bundles over `inl`
  -- gives a Thom class of the tautological line bundle of `P(E₁)`, whose Euler class is the
  -- pull-back of the Euler class.
  have key := (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise
      (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (g := ⟨_, continuous_inl⟩) hψ (finrank ℝ (Fin 1 → ℝ))) u).trans
      (ConcreteCategory.comp_apply _ _ _))
  rw [singularCohomologyMap_modTwoLineClass _ hu,
    modTwoLineClass_eq (hu.thomPairMapOfFiberwise (g := ⟨_, continuous_inl⟩) hψ), key]
  -- Both sides are the same `finrank_fin_fun ▸` cast of the same class, with implicit arguments
  -- of the cast elaborated separately in the two rewriting lemmas; they agree by unfolding.
  rfl

/-- **The line class restricted to `P(E₂)`.** The inclusion `P(E₂) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₂)`: it is covered by an isomorphism of the
tautological line bundles, which preserves mod `2` Thom classes and their Euler classes. -/
theorem singularCohomologyMap_inr_modTwoLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inr (𝕜 := ℝ) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V, continuous_inr⟩) 1
      (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) =
        modTwoLineClass F₂ E₂ V₂ := by
  obtain ⟨u, hu⟩ := (existsUnique_isThomClass_of_subsingleton_units (F := Fin 1 → ℝ)
    (E := TautologicalBundle ℝ (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) (ZMod 2)).exists
  have hψ := continuous_inrTautologicalEquiv (𝕜 := ℝ) (F₁ := F₁) (E₁ := E₁) (V₂ := V₂)
    (F₂ := F₂) (E₂ := E₂) (V := V)
  -- Pulling the Thom class back along the isomorphism of tautological line bundles over `inr`
  -- gives a Thom class of the tautological line bundle of `P(E₂)`, whose Euler class is the
  -- pull-back of the Euler class.
  have key := (ConcreteCategory.comp_apply _ _ _).symm.trans
    ((ConcreteCategory.congr_hom (eulerClass_thomPairMapOfFiberwise
      (R := ModuleCat.of (ZMod 2) (ZMod 2)) (k := ZMod 2) (M := ModuleCat.of (ZMod 2) (ZMod 2))
      (g := ⟨_, continuous_inr⟩) hψ (finrank ℝ (Fin 1 → ℝ))) u).trans
      (ConcreteCategory.comp_apply _ _ _))
  rw [singularCohomologyMap_modTwoLineClass _ hu,
    modTwoLineClass_eq (hu.thomPairMapOfFiberwise (g := ⟨_, continuous_inr⟩) hψ), key]
  -- Both sides are the same `finrank_fin_fun ▸` cast of the same class, with implicit arguments
  -- of the cast elaborated separately in the two rewriting lemmas; they agree by unfolding.
  rfl

end LineClass

/-! ### Classes vanishing on a summand -/

section Cohomology

variable {𝕜 : Type} [RCLike 𝕜] {B : Type} [TopologicalSpace B]
  {F₁ : Type} [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] [FiniteDimensional 𝕜 F₁]
  {E₁ : B → Type} [∀ x, NormedAddCommGroup (E₁ x)] [∀ x, InnerProductSpace 𝕜 (E₁ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [ContinuousFiberNorm F₁ E₁]
  {F₂ : Type} [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] [FiniteDimensional 𝕜 F₂]
  {E₂ : B → Type} [∀ x, NormedAddCommGroup (E₂ x)] [∀ x, InnerProductSpace 𝕜 (E₂ x)]
  [TopologicalSpace (TotalSpace F₂ E₂)] [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [ContinuousFiberNorm F₂ E₂]
  {V₁ : Type} [NormedAddCommGroup V₁] [InnerProductSpace 𝕜 V₁] [CompleteSpace V₁]
  [FiniteDimensional 𝕜 V₁] [Fact (finrank 𝕜 V₁ = finrank 𝕜 F₁)]
  {V₂ : Type} [NormedAddCommGroup V₂] [InnerProductSpace 𝕜 V₂] [CompleteSpace V₂]
  [FiniteDimensional 𝕜 V₂] [Fact (finrank 𝕜 V₂ = finrank 𝕜 F₂)]
  {V : Type} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V] [CompleteSpace V]
  [FiniteDimensional 𝕜 V] [Fact (finrank 𝕜 V = finrank 𝕜 (F₁ × F₂))]

/-- **A class vanishing on `P(E₁)` vanishes off `0 ⊕ E₂`.** If a cohomology class of `P(E₁ ⊕ E₂)`
pulls back to `0` on `P(E₁)`, it restricts to `0` on the open set of lines with a nonzero first
component, which deforms onto `P(E₁)` (`TauCeti.ProjectiveBundle.lineFstHomotopy`). -/
theorem singularCohomologyMap_lineFstNeZero_eq_zero {C : Type u} [Category.{v} C]
    [HasCoproducts.{0} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {n : ℕ}
    {x : (TopCat.of (TotalSpace (ℙ 𝕜 V)
      (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V))).singularCohomology R k M n}
    (hx : TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inl (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V, continuous_inl⟩) n x =
        0) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨((↑) : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V → _),
      continuous_subtypeVal⟩) n x = 0 := by
  have h := TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom ⟨lineFst V₁, continuous_lineFst⟩ ≫ TopCat.ofHom ⟨_, continuous_inl⟩)
    (g := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V, _)))
    (lineFstHomotopy V₁) R k M n
  rw [← h, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hx, map_zero]

/-- **A class vanishing on `P(E₂)` vanishes off `E₁ ⊕ 0`.** If a cohomology class of `P(E₁ ⊕ E₂)`
pulls back to `0` on `P(E₂)`, it restricts to `0` on the open set of lines with a nonzero second
component, which deforms onto `P(E₂)` (`TauCeti.ProjectiveBundle.lineSndHomotopy`). -/
theorem singularCohomologyMap_lineSndNeZero_eq_zero {C : Type u} [Category.{v} C]
    [HasCoproducts.{0} C] [Abelian C] {R : C} {k : Type*} [Ring k] [Linear k C] {M : C} {n : ℕ}
    {x : (TopCat.of (TotalSpace (ℙ 𝕜 V)
      (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V))).singularCohomology R k M n}
    (hx : TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inr (𝕜 := 𝕜) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V, continuous_inr⟩) n x =
        0) :
    TopCat.singularCohomologyMap (TopCat.ofHom ⟨((↑) : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V → _),
      continuous_subtypeVal⟩) n x = 0 := by
  have h := TopCat.Homotopy.congr_singularCohomologyMap
    (f := TopCat.ofHom ⟨lineSnd V₂, continuous_lineSnd⟩ ≫ TopCat.ofHom ⟨_, continuous_inr⟩)
    (g := TopCat.ofHom (⟨Subtype.val, continuous_subtypeVal⟩ :
      C(lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V, _)))
    (lineSndHomotopy V₂) R k M n
  rw [← h, TopCat.singularCohomologyMap_comp, ConcreteCategory.comp_apply, hx, map_zero]

end Cohomology

end TauCeti.ProjectiveBundle
