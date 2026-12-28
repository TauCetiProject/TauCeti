/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.FiberBundle.Prod
public import TauCeti.Topology.VectorBundle.Projectivization.Map
public import TauCeti.Topology.VectorBundle.Riemannian.DirectSum

/-!
# The projectivizations of the summands of a direct sum

Let `E₁` and `E₂` be vector bundles over `B` over `𝕜 = ℝ` or `ℂ`, with fibre inner products, and
let `E₁ ⊕ E₂` be their orthogonal direct sum `TauCeti.HermitianSum 𝕜 E₁ E₂`. A line `L` of a fibre
`E₁ b` is a line `L ⊕ 0` of `E₁ b ⊕ E₂ b`, so the projectivization `P(E₁)` sits inside
`P(E₁ ⊕ E₂)` over `B` (`TauCeti.ProjectiveBundle.inl`), and so does `P(E₂)`
(`TauCeti.ProjectiveBundle.inr`). These inclusions are the maps of projectivizations induced by the
fibrewise injective maps `v ↦ (v, 0)` and `v ↦ (0, v)`
(`TauCeti.ProjectiveBundle.mapOfInjective`), so they are continuous
(`TauCeti.ProjectiveBundle.continuous_inl`). For real bundles they pull the line class of
`P(E₁ ⊕ E₂)` back to the line classes of `P(E₁)` and `P(E₂)`
(`TauCeti.ProjectiveBundle.singularCohomologyMap_inl_modTwoLineClass`,
`TauCeti.ProjectiveBundle.singularCohomologyMap_inr_modTwoLineClass`).

The lines of `E₁ b ⊕ E₂ b` not contained in `0 ⊕ E₂ b` form an open set `U₁`
(`TauCeti.ProjectiveBundle.lineFstNeZero`, `TauCeti.ProjectiveBundle.isOpen_lineFstNeZero`), and
those not contained in `E₁ b ⊕ 0` an open set `U₂`; together they cover `P(E₁ ⊕ E₂)`
(`TauCeti.ProjectiveBundle.lineFstNeZero_union_lineSndNeZero`). Sending the line of `(v, w)` to the
line of `v` retracts `U₁` onto `P(E₁)` (`TauCeti.ProjectiveBundle.lineFst`,
`TauCeti.ProjectiveBundle.lineFst_inl`), and the lines of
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
* `TauCeti.ProjectiveBundle.lineFstNeZero`, `TauCeti.ProjectiveBundle.lineSndNeZero`: the lines
  with a nonzero first, respectively second, component.
* `TauCeti.ProjectiveBundle.lineFst`, `TauCeti.ProjectiveBundle.lineSnd`: the retractions onto
  `P(E₁)` and `P(E₂)`.
* `TauCeti.ProjectiveBundle.lineFstHomotopy`, `TauCeti.ProjectiveBundle.lineSndHomotopy`: the
  deformations of these open sets onto `P(E₁)` and `P(E₂)`.

## Main results

* `TauCeti.ProjectiveBundle.inl_lineOf`, `TauCeti.ProjectiveBundle.inr_lineOf`: `[v] ↦ [(v, 0)]`
  and `[v] ↦ [(0, v)]`.
* `TauCeti.ProjectiveBundle.continuous_inl`, `TauCeti.ProjectiveBundle.continuous_inr`: the
  inclusions are continuous.
* `TauCeti.ProjectiveBundle.singularCohomologyMap_inl_modTwoLineClass`,
  `TauCeti.ProjectiveBundle.singularCohomologyMap_inr_modTwoLineClass`: they pull the line class
  back to the line class.
* `TauCeti.ProjectiveBundle.isOpen_lineFstNeZero`,
  `TauCeti.ProjectiveBundle.lineFstNeZero_union_lineSndNeZero`: the two sets are open and cover
  `P(E₁ ⊕ E₂)`.
* `TauCeti.ProjectiveBundle.lineFst_inl`, `TauCeti.ProjectiveBundle.lineSnd_inr`: the retractions
  restrict to the identity on `P(E₁)` and `P(E₂)`.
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
`E₁ b ⊕ E₂ b`: the map of projectivizations induced by the inclusions `v ↦ (v, 0)`
(`TauCeti.ProjectiveBundle.mapOfInjective`). -/
@[expose, reducible] def inl (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) :=
  mapOfInjective (F₁ × F₂) V (fun b ↦ (HermitianSum.inl 𝕜 E₂ b).toLinearMap)
    (fun b ↦ (HermitianSum.inl 𝕜 E₂ b).injective) y

variable (F₁ E₁ V) in
/-- **The inclusion `P(E₂) → P(E₁ ⊕ E₂)`**, sending a line `L` of `E₂ b` to the line `0 ⊕ L` of
`E₁ b ⊕ E₂ b`: the map of projectivizations induced by the inclusions `v ↦ (0, v)`
(`TauCeti.ProjectiveBundle.mapOfInjective`). -/
@[expose, reducible] def inr (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V) :=
  mapOfInjective (F₁ × F₂) V (fun b ↦ (HermitianSum.inr 𝕜 E₁ b).toLinearMap)
    (fun b ↦ (HermitianSum.inr 𝕜 E₁ b).injective) y

/-- `inl` sends the line spanned by `v` to the line spanned by `(v, 0)`. -/
theorem inl_lineOf (v : TotalSpace F₁ E₁) (hv : v.snd ≠ 0) :
    inl F₂ E₂ V (lineOf V₁ v hv) =
      lineOf V (⟨v.proj, HermitianSum.inl 𝕜 E₂ v.proj v.snd⟩ :
        TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))
        ((map_ne_zero_iff _ (HermitianSum.inl 𝕜 E₂ v.proj).injective).2 hv) :=
  mapOfInjective_lineOf _ _ v hv

/-- `inr` sends the line spanned by `v` to the line spanned by `(0, v)`. -/
theorem inr_lineOf (v : TotalSpace F₂ E₂) (hv : v.snd ≠ 0) :
    inr F₁ E₁ V (lineOf V₂ v hv) =
      lineOf V (⟨v.proj, HermitianSum.inr 𝕜 E₁ v.proj v.snd⟩ :
        TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂))
        ((map_ne_zero_iff _ (HermitianSum.inr 𝕜 E₁ v.proj).injective).2 hv) :=
  mapOfInjective_lineOf _ _ v hv

/-- The inclusion `P(E₁) → P(E₁ ⊕ E₂)` is continuous: `[v] ↦ [(v, 0)]` is continuous in `v`. -/
@[fun_prop]
theorem continuous_inl : Continuous (inl (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V) :=
  continuous_mapOfInjective (fun b ↦ (HermitianSum.inl 𝕜 E₂ b).toLinearMap)
    (fun b ↦ (HermitianSum.inl 𝕜 E₂ b).injective) (HermitianSum.continuous_totalSpaceMk_inl F₂)

/-- The inclusion `P(E₂) → P(E₁ ⊕ E₂)` is continuous: `[v] ↦ [(0, v)]` is continuous in `v`. -/
@[fun_prop]
theorem continuous_inr : Continuous (inr (𝕜 := 𝕜) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V) :=
  continuous_mapOfInjective (fun b ↦ (HermitianSum.inr 𝕜 E₁ b).toLinearMap)
    (fun b ↦ (HermitianSum.inr 𝕜 E₁ b).injective) (HermitianSum.continuous_totalSpaceMk_inr F₁)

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
  have h := apply_rep_ne_zero_iff (HermitianSum.fstL 𝕜 E₁ E₂ y.proj).toLinearMap hw hw₀
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply] at h
  exact h

/-- A point of `P(E₁ ⊕ E₂)` lies in `TauCeti.ProjectiveBundle.lineSndNeZero` exactly when some, or
equivalently every, nonzero vector of its tautological line has a nonzero second component. -/
theorem mem_lineSndNeZero_iff
    {y : TotalSpace (ℙ 𝕜 V) (ProjectiveBundle 𝕜 (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) V)}
    {w : HermitianSum 𝕜 E₁ E₂ y.proj} (hw : w ∈ tautologicalLine y) (hw₀ : w ≠ 0) :
    y ∈ lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↔ (HermitianSum.toProd y.proj w).2 ≠ 0 := by
  have h := apply_rep_ne_zero_iff (HermitianSum.sndL 𝕜 E₁ E₂ y.proj).toLinearMap hw hw₀
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply] at h
  exact h

/-- Every line of `E₁ b ⊕ E₂ b` has a nonzero first or a nonzero second component. -/
theorem lineFstNeZero_union_lineSndNeZero :
    lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ∪ lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V = univ := by
  refine eq_univ_of_forall fun y ↦ ?_
  by_contra h
  simp only [lineFstNeZero, lineSndNeZero, mem_union, mem_ofPred_eq, not_or, not_not] at h
  exact Projectivization.rep_ne_zero _
    ((LinearEquiv.map_eq_zero_iff (HermitianSum.toProd y.proj)).1 (Prod.ext h.1 h.2))

/-- The lines with a nonzero first component form an open subset of `P(E₁ ⊕ E₂)`: the first
component is continuous on total spaces. -/
theorem isOpen_lineFstNeZero : IsOpen (lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V) := by
  -- After `HermitianSum.fstL_apply`, `lineFstNeZero` is by definition the set of
  -- `isOpen_setOf_apply_rep_ne_zero`. The total space of `HermitianSum 𝕜 E₁ E₂` has the topology of
  -- `E₁ ×ᵇ E₂` and `toProd` is the identity, so the first component on total spaces is the first
  -- projection of `E₁ ×ᵇ E₂`.
  have h := isOpen_setOf_apply_rep_ne_zero (V := V) (F := F₁ × F₂) (F' := F₁)
    (φ := fun b ↦ (HermitianSum.fstL 𝕜 E₁ E₂ b).toLinearMap) (by
      simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply]
      exact FiberBundle.Prod.continuous_totalSpaceFst)
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply] at h
  exact h

/-- The lines with a nonzero second component form an open subset of `P(E₁ ⊕ E₂)`: the second
component is continuous on total spaces. -/
theorem isOpen_lineSndNeZero : IsOpen (lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) := by
  -- As in `isOpen_lineFstNeZero`, with the second components.
  have h := isOpen_setOf_apply_rep_ne_zero (V := V) (F := F₁ × F₂) (F' := F₂)
    (φ := fun b ↦ (HermitianSum.sndL 𝕜 E₁ E₂ b).toLinearMap) (by
      simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply]
      exact FiberBundle.Prod.continuous_totalSpaceSnd)
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply] at h
  exact h

/-- The image under `v ↦ (v, 0)` of the representative of `y` lies on the line `inl y`. -/
private theorem inl_rep_mem_tautologicalLine
    (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    HermitianSum.inl 𝕜 E₂ y.proj (fiberHomeomorph y.proj y.snd).rep ∈
      tautologicalLine (inl F₂ E₂ V y) :=
  (apply_mem_tautologicalLine_mapOfInjective_iff _ _ y).2 (rep_mem_tautologicalLine y)

/-- The image under `v ↦ (0, v)` of the representative of `y` lies on the line `inr y`. -/
private theorem inr_rep_mem_tautologicalLine
    (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    HermitianSum.inr 𝕜 E₁ y.proj (fiberHomeomorph y.proj y.snd).rep ∈
      tautologicalLine (inr F₁ E₁ V y) :=
  (apply_mem_tautologicalLine_mapOfInjective_iff _ _ y).2 (rep_mem_tautologicalLine y)

/-- The image of a line of `E₁ b` under the inclusion has a nonzero first component. -/
theorem inl_mem_lineFstNeZero (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    inl F₂ E₂ V y ∈ lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V := by
  have hrep := (fiberHomeomorph y.proj y.snd).rep_ne_zero
  rw [mem_lineFstNeZero_iff (inl_rep_mem_tautologicalLine y)
    ((map_ne_zero_iff _ (HermitianSum.inl 𝕜 E₂ y.proj).injective).2 hrep)]
  simpa using hrep

/-- The image of a line of `E₂ b` under the inclusion has a nonzero second component. -/
theorem inr_mem_lineSndNeZero (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    inr F₁ E₁ V y ∈ lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V := by
  have hrep := (fiberHomeomorph y.proj y.snd).rep_ne_zero
  rw [mem_lineSndNeZero_iff (inr_rep_mem_tautologicalLine y)
    ((map_ne_zero_iff _ (HermitianSum.inr 𝕜 E₁ y.proj).injective).2 hrep)]
  simpa using hrep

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
  have h := lineOf_apply_eq_lineOf_apply_rep (V' := V₁) (F' := F₁)
    (HermitianSum.fstL 𝕜 E₁ E₂ y.val.proj).toLinearMap hw
    (by simpa only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply] using hw₀)
    (by simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply]; exact y.property)
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply] at h
  exact h.symm

/-- `lineSnd y` is the line of the second component of any nonzero vector of the line `y`. -/
theorem lineSnd_eq (y : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V) {w : HermitianSum 𝕜 E₁ E₂ y.val.proj}
    (hw : w ∈ tautologicalLine y.val) (hw₀ : (HermitianSum.toProd y.val.proj w).2 ≠ 0) :
    lineSnd V₂ y = lineOf V₂ (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).2⟩ :
      TotalSpace F₂ E₂) hw₀ := by
  have h := lineOf_apply_eq_lineOf_apply_rep (V' := V₂) (F' := F₂)
    (HermitianSum.sndL 𝕜 E₁ E₂ y.val.proj).toLinearMap hw
    (by simpa only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply] using hw₀)
    (by simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply]; exact y.property)
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply] at h
  exact h.symm

/-- The retraction onto `P(E₁)` is a retraction: it sends the image of a line of `E₁ b` back to
that line. -/
@[simp]
theorem lineFst_inl (y : TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁)) :
    lineFst V₁ ⟨inl F₂ E₂ V y, inl_mem_lineFstNeZero y⟩ = y := by
  rw [lineFst_eq _ (inl_rep_mem_tautologicalLine y)
    (by simpa using (fiberHomeomorph y.proj y.snd).rep_ne_zero)]
  exact (lineOf_congr (congrArg (TotalSpace.mk' F₁ y.proj) (by simp)) _).trans (lineOf_rep y)

/-- The retraction onto `P(E₂)` is a retraction: it sends the image of a line of `E₂ b` back to
that line. -/
@[simp]
theorem lineSnd_inr (y : TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂)) :
    lineSnd V₂ ⟨inr F₁ E₁ V y, inr_mem_lineSndNeZero y⟩ = y := by
  rw [lineSnd_eq _ (inr_rep_mem_tautologicalLine y)
    (by simpa using (fiberHomeomorph y.proj y.snd).rep_ne_zero)]
  exact (lineOf_congr (congrArg (TotalSpace.mk' F₂ y.proj) (by simp)) _).trans (lineOf_rep y)

/-- The retraction onto `P(E₁)` is continuous: the first component is continuous on total
spaces. -/
theorem continuous_lineFst : Continuous (lineFst (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (F₂ := F₂)
    (E₂ := E₂) (V := V) V₁) := by
  -- After `HermitianSum.fstL_apply`, `lineFst y` is by definition the `lineOf` of
  -- `continuous_lineOf_apply_rep` (with a trivial parameter). The first component on total spaces
  -- is the first projection of `E₁ ×ᵇ E₂`, as in `isOpen_lineFstNeZero`.
  have h := continuous_lineOf_apply_rep (V' := V₁) (T := Unit) (t := fun _ ↦ ())
    (φ := fun _ b ↦ (HermitianSum.fstL 𝕜 E₁ E₂ b).toLinearMap) (by
      simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply]
      exact FiberBundle.Prod.continuous_totalSpaceFst.comp continuous_snd) continuous_const
    continuous_subtypeVal fun y : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦ by
      simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply]; exact y.property
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.fstL_apply] at h
  exact h

/-- The retraction onto `P(E₂)` is continuous: the second component is continuous on total
spaces. -/
theorem continuous_lineSnd : Continuous (lineSnd (𝕜 := 𝕜) (F₁ := F₁) (E₁ := E₁) (F₂ := F₂)
    (E₂ := E₂) (V := V) V₂) := by
  -- As in `continuous_lineFst`, with the second components.
  have h := continuous_lineOf_apply_rep (V' := V₂) (T := Unit) (t := fun _ ↦ ())
    (φ := fun _ b ↦ (HermitianSum.sndL 𝕜 E₁ E₂ b).toLinearMap) (by
      simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply]
      exact FiberBundle.Prod.continuous_totalSpaceSnd.comp continuous_snd) continuous_const
    continuous_subtypeVal fun y : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦ by
      simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply]; exact y.property
  simp only [ContinuousLinearMap.coe_coe, HermitianSum.sndL_apply] at h
  exact h

/-- The fibrewise linear map `(v, w) ↦ (a v, c w)` of `E₁ ⊕ E₂`. For `a = 1` it deforms the lines
off `0 ⊕ E₂`, and for `c = 1` those off `E₁ ⊕ 0`. -/
private def scale {b : B} (a c : 𝕜) : HermitianSum 𝕜 E₁ E₂ b →ₗ[𝕜] HermitianSum 𝕜 E₁ E₂ b :=
  (HermitianSum.toProd b).symm.toLinearMap ∘ₗ
    (LinearMap.prodMap (a • LinearMap.id) (c • LinearMap.id)) ∘ₗ (HermitianSum.toProd b).toLinearMap

omit [TopologicalSpace B] in
private theorem toProd_scale {b : B} (a c : 𝕜) (w : HermitianSum 𝕜 E₁ E₂ b) :
    HermitianSum.toProd b (scale a c w) =
      (a • (HermitianSum.toProd b w).1, c • (HermitianSum.toProd b w).2) := by
  simp [scale]

omit [FiniteDimensional 𝕜 F₁] [ContinuousFiberNorm F₁ E₁] [FiniteDimensional 𝕜 F₂]
  [ContinuousFiberNorm F₂ E₂] in
/-- The map `(v, w) ↦ (a v, c w)` is jointly continuous in `(a, c)` and on total spaces: the total
space of `E₁ ⊕ E₂` carries the topology induced by the two projections. -/
private theorem continuous_scale :
    Continuous fun q : (𝕜 × 𝕜) × TotalSpace (F₁ × F₂) (HermitianSum 𝕜 E₁ E₂) ↦
      TotalSpace.mk' (F₁ × F₂) q.2.proj (scale q.1.1 q.1.2 q.2.snd) :=
  -- The total space of `HermitianSum 𝕜 E₁ E₂` has by definition the topology of `E₁ ×ᵇ E₂`, and its
  -- fibres are `E₁ b × E₂ b` with `toProd` the identity, so the lemmas about `E₁ ×ᵇ E₂` apply to it
  -- as stated.
  (FiberBundle.Prod.isInducing_diag F₁ E₁ F₂ E₂).continuous_iff.2
    (((TauCeti.VectorBundle.continuous_smul 𝕜 F₁ E₁).comp
      ((continuous_fst.comp continuous_fst).prodMk
        (FiberBundle.Prod.continuous_totalSpaceFst.comp continuous_snd))).prodMk
    ((TauCeti.VectorBundle.continuous_smul 𝕜 F₂ E₂).comp
      ((continuous_snd.comp continuous_fst).prodMk
        (FiberBundle.Prod.continuous_totalSpaceSnd.comp continuous_snd))))

omit [TopologicalSpace B] in
private theorem scale_one_left_ne_zero {b : B} (c : 𝕜) {w : HermitianSum 𝕜 E₁ E₂ b}
    (hw : (HermitianSum.toProd b w).1 ≠ 0) : scale 1 c w ≠ 0 := fun h ↦
  hw (by simpa [toProd_scale] using congrArg (fun z ↦ (HermitianSum.toProd b z).1) h)

omit [TopologicalSpace B] in
private theorem scale_one_right_ne_zero {b : B} (a : 𝕜) {w : HermitianSum 𝕜 E₁ E₂ b}
    (hw : (HermitianSum.toProd b w).2 ≠ 0) : scale a 1 w ≠ 0 := fun h ↦
  hw (by simpa [toProd_scale] using congrArg (fun z ↦ (HermitianSum.toProd b z).2) h)

variable (V₁) in
/-- **The deformation of the lines off `0 ⊕ E₂` onto `P(E₁)`.** At time `t` the line spanned by
`(v, w)` goes to the line spanned by `(v, t w)`: at time `0` this is the line `[v] ⊕ 0` of
`inl (lineFst y)`, and at time `1` it is the line itself. -/
def lineFstHomotopy : ContinuousMap.Homotopy
    ((⟨inl F₂ E₂ V, continuous_inl⟩ : C(TotalSpace (ℙ 𝕜 V₁) (ProjectiveBundle 𝕜 F₁ E₁ V₁), _)).comp
      ⟨lineFst V₁, continuous_lineFst⟩)
    ⟨((↑) : lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V → _), continuous_subtypeVal⟩ where
  toFun p := lineOf V (TotalSpace.mk' (F₁ × F₂) p.2.val.proj (scale 1 ((p.1 : ℝ) : 𝕜)
    (fiberHomeomorph p.2.val.proj p.2.val.snd).rep)) (scale_one_left_ne_zero _ p.2.property)
  -- With `φ (a, c) = scale a c` and the parameter `(1, t)`, `continuous_lineOf_apply_rep` states
  -- the continuity of `toFun` up to beta and pair-projection reduction, which the ascription does.
  continuous_toFun := (continuous_lineOf_apply_rep (V' := V)
    (φ := fun (q : 𝕜 × 𝕜) (_ : B) ↦ scale (E₁ := E₁) (E₂ := E₂) q.1 q.2) continuous_scale
    (t := fun p : unitInterval × lineFstNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦ ((1 : 𝕜), ((p.1 : ℝ) : 𝕜)))
    (continuous_const.prodMk (RCLike.continuous_ofReal.comp
      (continuous_subtypeVal.comp continuous_fst)))
    (continuous_subtypeVal.comp continuous_snd) fun p ↦ scale_one_left_ne_zero _ p.2.property :)
  map_zero_left y := by
    set w := (fiberHomeomorph y.val.proj y.val.snd).rep
    have h : scale (1 : 𝕜) (((0 : unitInterval) : ℝ) : 𝕜) w =
        HermitianSum.inl 𝕜 E₂ y.val.proj (HermitianSum.toProd y.val.proj w).1 :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_scale])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) y.val.proj) h) _).trans
      (inl_lineOf (V := V) (F₂ := F₂) (E₂ := E₂)
        (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).1⟩ : TotalSpace F₁ E₁) y.property).symm
  map_one_left y := by
    have h : scale (1 : 𝕜) (((1 : unitInterval) : ℝ) : 𝕜)
        (fiberHomeomorph y.val.proj y.val.snd).rep = (fiberHomeomorph y.val.proj y.val.snd).rep :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_scale])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) y.val.proj) h) _).trans
      (lineOf_rep y.val)

variable (V₂) in
/-- **The deformation of the lines off `E₁ ⊕ 0` onto `P(E₂)`.** At time `t` the line spanned by
`(v, w)` goes to the line spanned by `(t v, w)`: at time `0` this is the line `0 ⊕ [w]` of
`inr (lineSnd y)`, and at time `1` it is the line itself. -/
def lineSndHomotopy : ContinuousMap.Homotopy
    ((⟨inr F₁ E₁ V, continuous_inr⟩ : C(TotalSpace (ℙ 𝕜 V₂) (ProjectiveBundle 𝕜 F₂ E₂ V₂), _)).comp
      ⟨lineSnd V₂, continuous_lineSnd⟩)
    ⟨((↑) : lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V → _), continuous_subtypeVal⟩ where
  toFun p := lineOf V (TotalSpace.mk' (F₁ × F₂) p.2.val.proj (scale ((p.1 : ℝ) : 𝕜) 1
    (fiberHomeomorph p.2.val.proj p.2.val.snd).rep)) (scale_one_right_ne_zero _ p.2.property)
  -- As in `lineFstHomotopy`, with the parameter `(t, 1)`.
  continuous_toFun := (continuous_lineOf_apply_rep (V' := V)
    (φ := fun (q : 𝕜 × 𝕜) (_ : B) ↦ scale (E₁ := E₁) (E₂ := E₂) q.1 q.2) continuous_scale
    (t := fun p : unitInterval × lineSndNeZero 𝕜 F₁ E₁ F₂ E₂ V ↦ (((p.1 : ℝ) : 𝕜), (1 : 𝕜)))
    ((RCLike.continuous_ofReal.comp (continuous_subtypeVal.comp continuous_fst)).prodMk
      continuous_const)
    (continuous_subtypeVal.comp continuous_snd) fun p ↦ scale_one_right_ne_zero _ p.2.property :)
  map_zero_left y := by
    set w := (fiberHomeomorph y.val.proj y.val.snd).rep
    have h : scale (((0 : unitInterval) : ℝ) : 𝕜) (1 : 𝕜) w =
        HermitianSum.inr 𝕜 E₁ y.val.proj (HermitianSum.toProd y.val.proj w).2 :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_scale])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) y.val.proj) h) _).trans
      (inr_lineOf (V := V) (F₁ := F₁) (E₁ := E₁)
        (⟨y.val.proj, (HermitianSum.toProd y.val.proj w).2⟩ : TotalSpace F₂ E₂) y.property).symm
  map_one_left y := by
    have h : scale (((1 : unitInterval) : ℝ) : 𝕜) (1 : 𝕜)
        (fiberHomeomorph y.val.proj y.val.snd).rep = (fiberHomeomorph y.val.proj y.val.snd).rep :=
      (HermitianSum.toProd y.val.proj).injective (by simp [toProd_scale])
    exact (lineOf_congr (congrArg (TotalSpace.mk' (F₁ × F₂) y.val.proj) h) _).trans
      (lineOf_rep y.val)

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
tautological line bundles (`TauCeti.ProjectiveBundle.mapOfInjectiveTautologicalEquiv`). -/
theorem singularCohomologyMap_inl_modTwoLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inl (𝕜 := ℝ) (F₁ := F₁) (E₁ := E₁) (V₁ := V₁) F₂ E₂ V, continuous_inl⟩) 1
      (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) =
        modTwoLineClass F₁ E₁ V₁ :=
  singularCohomologyMap_mapOfInjective_modTwoLineClass (HermitianSum.continuous_totalSpaceMk_inl F₂)

/-- **The line class restricted to `P(E₂)`.** The inclusion `P(E₂) → P(E₁ ⊕ E₂)` pulls the line
class of `P(E₁ ⊕ E₂)` back to the line class of `P(E₂)`: it is covered by an isomorphism of the
tautological line bundles (`TauCeti.ProjectiveBundle.mapOfInjectiveTautologicalEquiv`). -/
theorem singularCohomologyMap_inr_modTwoLineClass :
    TopCat.singularCohomologyMap
      (TopCat.ofHom ⟨inr (𝕜 := ℝ) (F₂ := F₂) (E₂ := E₂) (V₂ := V₂) F₁ E₁ V, continuous_inr⟩) 1
      (modTwoLineClass (F₁ × F₂) (HermitianSum ℝ E₁ E₂) V) =
        modTwoLineClass F₂ E₂ V₂ :=
  singularCohomologyMap_mapOfInjective_modTwoLineClass (HermitianSum.continuous_totalSpaceMk_inr F₁)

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
