/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Implicit
public import TauCeti.Topology.ImplicitAtlas.Basic
public import TauCeti.Topology.Algebra.Module.ExtendByZero
public import TauCeti.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import TauCeti.Analysis.Normed.Operator.Surjective

/-!
# The zero-set atlas of a smooth map

Let `s : V → F` be a `C¹` map on an open subset `U` of a finite-dimensional real vector space
`V`, with values in a finite-dimensional space `F`: a section of the trivial bundle `U × F`. Its
zero set `X = {b ∈ U | s b = 0}` carries Pardon's *zero-set implicit atlas* (Pardon,
Definition 5.3.1), of virtual dimension `dim V - dim F`, built from a family of *thickening data*
(`TauCeti.ImplicitAtlas.ThickeningData`): for every index `α` an open set `V_α ⊆ V`, a
finite-dimensional space `E_α` and a `C¹` family `λ_α : V → (E_α →L F)` of linear maps on `V_α`.

* The thickening at a finite set `I` of indices is the zero set
  (`TauCeti.ImplicitAtlas.ThickeningData.thickening`)
  `X_I = {(b, e) ∈ (U ∩ ⋂_(α ∈ I) V_α) × E_I | s b + ∑_(α ∈ I) λ_α(b)(e_α) = 0}`
  of the *thickened section* `s_I` (`TauCeti.ImplicitAtlas.ThickeningData.thickenedSection`) on
  `V × E_I`, `E_I = ∏_(α ∈ I) E_α`, with trivial isotropy groups.
* The Kuranishi map `s_α : X_I → E_α` is the coordinate `e_α`.
* The footprint map `ψ_IJ : Z_IJ → X_I` forgets the coordinates `e_(J \ I)`, which vanish on
  `Z_IJ`. It is a homeomorphism onto the open set of points of `X_I` lying over
  `⋂_(α ∈ J) V_α` (`TauCeti.ImplicitAtlas.ThickeningData.range_footprintMap`), with inverse the
  extension of `e` by zero. On `V × E_J` these coordinate maps are the continuous linear maps
  `TauCeti.ImplicitAtlas.ThickeningData.forgetL`, `TauCeti.ImplicitAtlas.ThickeningData.extendL`
  and the extra obstruction `TauCeti.ImplicitAtlas.ThickeningData.sdiffL`, `(b, e) ↦ e_(J \ I)`.
* The regular locus `X_I^reg` (`TauCeti.ImplicitAtlas.ThickeningData.regLocus`) is the set of
  points at which the derivative `V × E_I → F` of the thickened section is surjective, the trace
  on `X_I` of the open domain of regularity
  (`TauCeti.ImplicitAtlas.ThickeningData.regularDomain`) of the thickened section. By the
  implicit function theorem, near a point of `Z_IJ` lying over `X_I^reg` the thickening `X_J` is
  a manifold of dimension `dim V - dim F + dim E_I` times `E_(J \ I)`, the second factor being the
  extra obstruction `s_(J \ I)`
  (`TauCeti.ImplicitAtlas.ThickeningData.exists_openPartialHomeomorph_zeroSet`).

If the regular footprints cover `X`, these data form an implicit atlas
(`TauCeti.ImplicitAtlas.ThickeningData.zeroSetAtlas`). At a point `(b, 0)` the derivative of the
thickened section is `(v, ε) ↦ ds_b(v) + ∑_(α ∈ I) λ_α(b)(ε_α)`
(`TauCeti.ImplicitAtlas.ThickeningData.fderiv_thickenedSection_zero_apply`), so the covering
condition asks that at every zero `b` the derivative of `s` and the maps `λ_α(b)` of some finite
set of data defined at `b` together span `F`
(`TauCeti.ImplicitAtlas.ThickeningData.surjective_fderiv_thickenedSection_zero_iff`). This is the
case for the *standard thickening* `E = F`, `λ = id` over `V_α = V`
(`TauCeti.ImplicitAtlas.ThickeningData.standard`), so every `C¹` map has a zero-set atlas
(`TauCeti.ImplicitAtlas.ThickeningData.zeroSetAtlasStandard`). At a zero where the derivative of
`s` is surjective, the empty index set is regular
(`TauCeti.ImplicitAtlas.ThickeningData.mem_regLocus_empty_iff`), so where `s` is transverse to
zero the atlas is regular without thickening.

Only a trivial bundle over an open subset of a vector space is treated here, without boundary.
For smooth `s` and `λ_α` the regular loci carry a smooth enhancement of the atlas, constructed in
`TauCeti.Topology.ImplicitAtlas.ZeroSet.Smooth`. The zero-set atlas of a section of a vector bundle
over a manifold, with or without boundary, and the comparison of its virtual class with the Euler
class are not constructed here.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 5.3.1.
-/

public section

open Set Function Module Topology

namespace TauCeti.ImplicitAtlas

variable {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup F]
  [NormedSpace ℝ F] {A : Type*} {E : A → Type*} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)]

variable (V F E) in
/-- A family of **thickening data** for the zero-set atlas of a map `s : V → F` (Pardon,
Definition 5.3.1): for every index `α`, an open set `V_α ⊆ V` (`domain α`) and a family
`λ_α : V → (E_α →L F)` of linear maps (`map α`) which is `C¹` on `V_α`. Only the values of
`λ_α` on `V_α` enter the thickenings, so `λ_α` is normalised to vanish off `V_α`, and a datum is
determined by its sets `V_α` and its maps on them. -/
@[ext]
structure ThickeningData where
  /-- The open set `V_α` over which the datum `α` thickens. -/
  domain : A → Set V
  isOpen_domain : ∀ α, IsOpen (domain α)
  /-- The linear maps `λ_α(b) : E_α → F`, for `b ∈ V_α`. -/
  map : ∀ α, V → E α →L[ℝ] F
  contDiffOn_map : ∀ α, ContDiffOn ℝ 1 (map α) (domain α)
  map_eq_zero_of_notMem : ∀ α, ∀ b ∉ domain α, map α b = 0

namespace ThickeningData

variable (D : ThickeningData V F E) (U : Set V) (s : V → F)

/-- The **thickened section** `s_I(b, e) = s b + ∑_(α ∈ I) λ_α(b)(e_α)` on `V × E_I`. -/
def thickenedSection (I : Finset A) (p : V × ((α : I) → E α)) : F :=
  s p.1 + ∑ α : I, D.map α p.1 (p.2 α)

/-- The thickened section at `(b, e)` is `s b + ∑_(α ∈ I) λ_α(b)(e_α)`. -/
theorem thickenedSection_apply (I : Finset A) (p : V × ((α : I) → E α)) :
    D.thickenedSection s I p = s p.1 + ∑ α : I, D.map α p.1 (p.2 α) :=
  (rfl)

/-- The open domain `(U ∩ ⋂_(α ∈ I) V_α) × E_I` of the thickening at `I`. -/
def thickeningDomain (I : Finset A) : Set (V × ((α : I) → E α)) :=
  {p | p.1 ∈ U ∧ ∀ α : I, p.1 ∈ D.domain α}

/-- The **thickening** `X_I`: the zero set of the thickened section on its domain. -/
def thickening (I : Finset A) : Set (V × ((α : I) → E α)) :=
  {p | p ∈ D.thickeningDomain U I ∧ D.thickenedSection s I p = 0}

variable {D U} in
/-- A point lies in the domain of the thickening when its base point lies in `U` and in every
`V_α`, `α ∈ I`. -/
@[simp]
theorem mem_thickeningDomain {I : Finset A} {p : V × ((α : I) → E α)} :
    p ∈ D.thickeningDomain U I ↔ p.1 ∈ U ∧ ∀ α : I, p.1 ∈ D.domain α :=
  Iff.rfl

variable {D U s} in
/-- A point lies in the thickening when it lies in its domain and the thickened section vanishes
there. -/
@[simp]
theorem mem_thickening {I : Finset A} {p : V × ((α : I) → E α)} :
    p ∈ D.thickening U s I ↔ p ∈ D.thickeningDomain U I ∧ D.thickenedSection s I p = 0 :=
  Iff.rfl

/-- The Kuranishi map `s_α : X_I → E_α` of the zero-set atlas, the coordinate `e_α`. -/
def kuranishi (J : Finset A) (α : J) (x : D.thickening U s J) : E α :=
  x.val.2 α

/-- The Kuranishi map `s_α` is the coordinate `e_α`. -/
@[simp]
theorem kuranishi_apply (J : Finset A) (α : J) (x : D.thickening U s J) :
    D.kuranishi U s J α x = x.val.2 α :=
  (rfl)

/-- The **regular locus** of the zero-set atlas: the points of the thickening at which the
derivative `V × E_I → F` of the thickened section is surjective. -/
def regLocus (I : Finset A) : Set (D.thickening U s I) :=
  {x | Surjective (fderiv ℝ (D.thickenedSection s I) x.val)}

variable {D U s} in
/-- A point is regular when the derivative of the thickened section there is surjective. -/
theorem mem_regLocus {I : Finset A} {x : D.thickening U s I} :
    x ∈ D.regLocus U s I ↔ Surjective (fderiv ℝ (D.thickenedSection s I) x.val) :=
  Iff.rfl

variable {D U s}

/-- The domain of the thickening is open: the sets `U` and `V_α` are, and `I` is finite. -/
theorem isOpen_thickeningDomain (hU : IsOpen U) (I : Finset A) :
    IsOpen (D.thickeningDomain U I) := by
  have : D.thickeningDomain U I = Prod.fst ⁻¹' (U ∩ ⋂ α : I, D.domain α) := by
    ext p
    simp [thickeningDomain]
  rw [this]
  exact (hU.inter (isOpen_iInter_of_finite fun α : I ↦ D.isOpen_domain α)).preimage
    continuous_fst

/-- The thickened section is `C^n` near every point of the domain of the thickening when `s` and
the maps `λ_α` are `C^n`; for `n = 1` the maps are `C¹` by `ThickeningData.contDiffOn_map`. -/
theorem contDiffAt_thickenedSection {n : WithTop ℕ∞} (hU : IsOpen U) (hs : ContDiffOn ℝ n s U)
    (hmap : ∀ α, ContDiffOn ℝ n (D.map α) (D.domain α)) {I : Finset A}
    {p : V × ((α : I) → E α)} (hp : p ∈ D.thickeningDomain U I) :
    ContDiffAt ℝ n (D.thickenedSection s I) p := by
  refine ((hs.contDiffAt (hU.mem_nhds hp.1)).comp p contDiffAt_fst).add
    (ContDiffAt.sum fun α _ ↦ ?_)
  exact (((hmap α).contDiffAt ((D.isOpen_domain α).mem_nhds (hp.2 α))).comp p
    contDiffAt_fst).clm_apply
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun β : I ↦ E β) α).contDiff.comp
        contDiff_snd).contDiffAt

variable (D U s) in
/-- The **domain of regularity** of the thickened section: the set of `V × E_I` where `s_I` is
defined and has surjective derivative. The regular locus `X_I^reg` is the zero set of `s_I` in it.
-/
def regularDomain (I : Finset A) : Set (V × ((α : I) → E α)) :=
  {p | p ∈ D.thickeningDomain U I ∧ Surjective (fderiv ℝ (D.thickenedSection s I) p)}

/-- A point lies in the domain of regularity when it lies in the domain of the thickening and the
derivative of the thickened section there is surjective. -/
@[simp]
theorem mem_regularDomain {I : Finset A} {p : V × ((α : I) → E α)} :
    p ∈ D.regularDomain U s I ↔
      p ∈ D.thickeningDomain U I ∧ Surjective (fderiv ℝ (D.thickenedSection s I) p) :=
  Iff.rfl

/-- The domain of regularity is open: the derivative of the thickened section is continuous, and
surjectivity onto the finite-dimensional space `F` is an open condition. -/
theorem isOpen_regularDomain [FiniteDimensional ℝ F] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (I : Finset A) : IsOpen (D.regularDomain U s I) := by
  have hcd : ContDiffOn ℝ 1 (D.thickenedSection s I) (D.thickeningDomain U I) :=
    fun p hp ↦ (contDiffAt_thickenedSection hU hs D.contDiffOn_map hp).contDiffWithinAt
  exact (hcd.continuousOn_fderiv_of_isOpen (isOpen_thickeningDomain hU I)
    le_rfl).isOpen_inter_preimage (isOpen_thickeningDomain hU I) isOpen_setOf_surjective

/-- The regular locus `X_I^reg` is the trace of the domain of regularity on the thickening. -/
theorem regLocus_eq_preimage_regularDomain (I : Finset A) :
    D.regLocus U s I = Subtype.val ⁻¹' D.regularDomain U s I :=
  Set.ext fun x ↦ by simp [mem_regLocus, (mem_thickening.1 x.property).1]

/-- The regular locus is open: it is the trace of the open domain of regularity on the thickening.
-/
theorem isOpen_regLocus [FiniteDimensional ℝ F] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (I : Finset A) : IsOpen (D.regLocus U s I) := by
  rw [regLocus_eq_preimage_regularDomain]
  exact (isOpen_regularDomain hU hs I).preimage continuous_subtypeVal

/-- **The derivative of the thickened section along the zero obstruction.** At a point `(b, 0)`
of the domain of the thickening, the derivative of `s_I` is
`(v, ε) ↦ ds_b(v) + ∑_(α ∈ I) λ_α(b)(ε_α)`: the variation of the maps `λ_α` does not contribute,
since they are applied to `0`. -/
theorem fderiv_thickenedSection_zero_apply (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    {I : Finset A} {b : V} (hb : (b, 0) ∈ D.thickeningDomain U I) (v : V)
    (ε : (α : I) → E α) :
    fderiv ℝ (D.thickenedSection s I) (b, 0) (v, ε) =
      fderiv ℝ s b v + ∑ α : I, D.map α b (ε α) := by
  set p : V × ((α : I) → E α) := (b, 0)
  have h₀ := ((hs.contDiffAt (hU.mem_nhds hb.1)).differentiableAt one_ne_zero).hasFDerivAt.comp
    p hasFDerivAt_fst
  have hmap := fun α : I ↦ ((((D.contDiffOn_map α).contDiffAt
    ((D.isOpen_domain α).mem_nhds (hb.2 α))).differentiableAt one_ne_zero).hasFDerivAt.comp p
      hasFDerivAt_fst).clm_apply ((ContinuousLinearMap.proj (R := ℝ) (φ := fun β : I ↦ E β)
        α).comp (ContinuousLinearMap.snd ℝ V _)).hasFDerivAt
  have hd := h₀.add (HasFDerivAt.sum (u := Finset.univ) fun α _ ↦ hmap α)
  rw [(hd.congr_of_eventuallyEq (Filter.Eventually.of_forall fun p ↦ by
    simp [thickenedSection, Finset.sum_apply])).fderiv]
  simp [p]

/-- At a point `(b, 0)`, the derivative of the thickened section is surjective exactly when the
derivative of `s` at `b` and the maps `λ_α(b)`, `α ∈ I`, together span `F`. -/
theorem surjective_fderiv_thickenedSection_zero_iff (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    {I : Finset A} {b : V} (hb : (b, 0) ∈ D.thickeningDomain U I) :
    Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0)) ↔
      ∀ f : F, ∃ (v : V) (ε : (α : I) → E α), fderiv ℝ s b v + ∑ α : I, D.map α b (ε α) = f := by
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · obtain ⟨⟨v, ε⟩, hvε⟩ := h f
    exact ⟨v, ε, (fderiv_thickenedSection_zero_apply hU hs hb v ε).symm.trans hvε⟩
  · obtain ⟨v, ε, hvε⟩ := h f
    exact ⟨(v, ε), (fderiv_thickenedSection_zero_apply hU hs hb v ε).trans hvε⟩

/-- **The empty index set is regular where `s` is transverse to zero.** A point `b` of the zero
set lies in the regular locus of the thickening at `∅` exactly when the derivative of `s` at `b`
is surjective. -/
theorem mem_regLocus_empty_iff (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (x : D.thickening U s ∅) :
    x ∈ D.regLocus U s ∅ ↔ Surjective (fderiv ℝ s x.val.1) := by
  have hx : x.val = (x.val.1, 0) :=
    Prod.ext rfl (funext fun α ↦ (Finset.notMem_empty _ α.property).elim)
  have hb : (x.val.1, 0) ∈ D.thickeningDomain U ∅ := hx ▸ x.property.1
  rw [mem_regLocus, hx, surjective_fderiv_thickenedSection_zero_iff hU hs hb]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero, exists_const, Surjective]

/-! ### Extension by zero -/

variable (D s) in
/-- Extending the obstruction coordinates by zero does not change the thickened section. -/
@[simp]
theorem thickenedSection_extendByZero₂ [DecidableEq A] {I J : Finset A} (h : I ⊆ J)
    (b : V) (e : (α : I) → E α) :
    D.thickenedSection s J (b, Finset.extendByZero₂ J e) = D.thickenedSection s I (b, e) := by
  simp only [thickenedSection]
  congr 1
  refine (Fintype.sum_of_injective (fun α : I ↦ (⟨α.val, h α.property⟩ : J))
    (fun α β hαβ ↦ Subtype.ext (congrArg Subtype.val hαβ :)) _ _ (fun α hα ↦ ?_)
    (fun α ↦ ?_)).symm
  · have hαI : α.val ∉ I := fun hαI ↦ hα ⟨⟨α.val, hαI⟩, rfl⟩
    simp [Finset.extendByZero₂_of_notMem e α hαI]
  · simp

/-- Forgetting the coordinates `e_(J \ I)` of a point of `X_J` at which they vanish gives a
point of `X_I`. -/
theorem restrict₂_mem_thickening {I J : Finset A} (h : I ⊆ J) {p : V × ((α : J) → E α)}
    (hp : p ∈ D.thickening U s J) (hz : ∀ α : J, α.val ∉ I → p.2 α = 0) :
    (p.1, Finset.restrict₂ (π := E) h p.2) ∈ D.thickening U s I := by
  classical
  refine ⟨⟨hp.1.1, fun α ↦ hp.1.2 ⟨α.val, h α.property⟩⟩, ?_⟩
  rw [← thickenedSection_extendByZero₂ D s h, Finset.extendByZero₂_restrict₂ h hz]
  exact hp.2

private theorem extendByZero₂_mem_thickening [DecidableEq A] {I J : Finset A} (h : I ⊆ J)
    {q : V × ((α : I) → E α)} (hq : q ∈ D.thickening U s I) (hJ : ∀ α : J, q.1 ∈ D.domain α) :
    (q.1, Finset.extendByZero₂ J q.2) ∈ D.thickening U s J :=
  ⟨⟨hq.1.1, hJ⟩, (thickenedSection_extendByZero₂ D s h q.1 q.2).trans hq.2⟩

/-! ### Coordinates on `V × E_J` -/

section Coordinates

variable {I J : Finset A}

/-- Forgetting the coordinates `e_(J \ I)` of a point of `V × E_J`. -/
def forgetL (h : I ⊆ J) : (V × ((α : J) → E α)) →L[ℝ] V × ((α : I) → E α) :=
  (ContinuousLinearMap.id ℝ V).prodMap (Finset.restrict₂L ℝ h)

/-- Forgetting the coordinates `e_(J \ I)` keeps the base point and the coordinates `e_I`. -/
@[simp]
theorem forgetL_apply (h : I ⊆ J) (p : V × ((α : J) → E α)) :
    forgetL h p = (p.1, Finset.restrict₂ (π := E) h p.2) :=
  Prod.ext rfl (Finset.restrict₂L_apply ℝ h _)

/-- Forgetting the coordinates `e_(J \ I)` maps the domain of the thickening at `J` into the one
at `I`. -/
theorem forgetL_mem_thickeningDomain (h : I ⊆ J) {w : V × ((α : J) → E α)}
    (hw : w ∈ D.thickeningDomain U J) : forgetL h w ∈ D.thickeningDomain U I := by
  rw [forgetL_apply]
  exact mem_thickeningDomain.2 ⟨(mem_thickeningDomain.1 hw).1,
    fun α ↦ (mem_thickeningDomain.1 hw).2 ⟨α.val, h α.property⟩⟩

variable [DecidableEq A]

variable (I J) in
/-- The extra obstruction `(b, e) ↦ e_(J \ I)` on `V × E_J`, the coordinates indexed by `J \ I`. -/
def sdiffL : (V × ((α : J) → E α)) →L[ℝ] (α : ↥(J \ I)) → E α :=
  (Finset.restrict₂L ℝ Finset.sdiff_subset).comp (ContinuousLinearMap.snd ℝ V ((α : J) → E α))

/-- The extra obstruction of `(b, e)` is the restriction of `e` to `J \ I`. -/
@[simp]
theorem sdiffL_apply (p : V × ((α : J) → E α)) :
    sdiffL I J p = Finset.restrict₂ (π := E) Finset.sdiff_subset p.2 :=
  Finset.restrict₂L_apply ℝ _ _

/-- The extra obstruction vanishes exactly when the coordinates `e_(J \ I)` do. -/
theorem sdiffL_eq_zero_iff {p : V × ((α : J) → E α)} :
    sdiffL I J p = 0 ↔ ∀ α : J, α.val ∉ I → p.2 α = 0 := by
  refine ⟨fun hp α hα ↦ ?_, fun hp ↦ funext fun α ↦ ?_⟩
  · simpa using congrFun hp ⟨α.val, Finset.mem_sdiff.2 ⟨α.property, hα⟩⟩
  · simpa using hp _ (Finset.mem_sdiff.1 α.property).2

variable (J) in
/-- Extending the obstruction coordinates of a point of `V × E_I` by zero to `V × E_J`. -/
def extendL : (V × ((α : I) → E α)) →L[ℝ] V × ((α : J) → E α) :=
  (ContinuousLinearMap.id ℝ V).prodMap (Finset.extendByZero₂L ℝ J)

/-- Extending by zero keeps the base point and extends the coordinates `e_I` by zero. -/
@[simp]
theorem extendL_apply (p : V × ((α : I) → E α)) :
    extendL J p = (p.1, Finset.extendByZero₂ J p.2) :=
  Prod.ext rfl (Finset.extendByZero₂L_apply ℝ J _)

/-- Extending by zero after forgetting the coordinates `e_(J \ I)` recovers a point at which they
vanish. -/
theorem extendL_forgetL (h : I ⊆ J) {w : V × ((α : J) → E α)} (hw : sdiffL I J w = 0) :
    extendL J (forgetL h w) = w := by
  rw [extendL_apply, forgetL_apply, Finset.extendByZero₂_restrict₂ h (sdiffL_eq_zero_iff.1 hw)]

/-- Forgetting the coordinates `e_(J \ I)` after extending by zero is the identity. -/
theorem forgetL_extendL (h : I ⊆ J) (p : V × ((α : I) → E α)) :
    forgetL h (extendL J p) = p := by
  rw [extendL_apply, forgetL_apply, Finset.restrict₂_extendByZero₂ h p.2]

/-- The extra obstruction vanishes on points extended by zero. -/
theorem sdiffL_extendL (p : V × ((α : I) → E α)) : sdiffL I J (extendL J p) = 0 :=
  sdiffL_eq_zero_iff.2 fun α hα ↦ by
    rw [extendL_apply]
    exact Finset.extendByZero₂_of_notMem _ α hα

end Coordinates

/-! ### The footprint maps -/

variable (D U s) in
/-- The footprint map `ψ_IJ : Z_IJ → X_I` of the zero-set atlas, forgetting the coordinates
`e_(J \ I)`, which vanish on `Z_IJ`. -/
def footprintMap {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet (D.kuranishi U s) I J) : D.thickening U s I :=
  ⟨(x.val.val.1, Finset.restrict₂ (π := E) h x.val.val.2),
    restrict₂_mem_thickening h x.val.property fun α hα ↦ mem_kuranishiZeroSet.1 x.property α hα⟩

/-- The footprint map keeps the base point and the coordinates `e_I`. -/
@[simp]
theorem coe_footprintMap {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet (D.kuranishi U s) I J) :
    (D.footprintMap U s h x : V × ((α : I) → E α)) =
      (x.val.val.1, Finset.restrict₂ (π := E) h x.val.val.2) :=
  (rfl)

/-- The footprint maps of the zero-set atlas are continuous. -/
theorem continuous_footprintMap {I J : Finset A} (h : I ⊆ J) :
    Continuous (D.footprintMap U s h) := by
  have hc : Continuous fun x : kuranishiZeroSet (D.kuranishi U s) I J ↦ x.val.val :=
    continuous_subtypeVal.comp continuous_subtypeVal
  unfold footprintMap
  exact (hc.fst.prodMk (continuous_pi fun α ↦
    (continuous_apply (⟨α.val, h α.property⟩ : J)).comp hc.snd)).subtype_mk _

/-- The image `U_IJ` of the footprint map `ψ_IJ` is the set of points of `X_I` lying over
`⋂_(α ∈ J) V_α`. -/
theorem range_footprintMap {I J : Finset A} (h : I ⊆ J) :
    range (D.footprintMap U s h) = {y | ∀ α : J, y.val.1 ∈ D.domain α} := by
  classical
  ext y
  refine ⟨?_, fun hy ↦ ?_⟩
  · rintro ⟨x, rfl⟩ α
    exact x.val.property.1.2 α
  · refine ⟨⟨⟨_, extendByZero₂_mem_thickening h y.property hy⟩,
      mem_kuranishiZeroSet.2 fun α hα ↦ Finset.extendByZero₂_of_notMem _ α hα⟩, ?_⟩
    exact Subtype.ext (Prod.ext rfl (Finset.restrict₂_extendByZero₂ h _))

/-- The image `U_IJ` of the footprint map is open. -/
theorem isOpen_range_footprintMap {I J : Finset A} (h : I ⊆ J) :
    IsOpen (range (D.footprintMap U s h)) := by
  rw [range_footprintMap h]
  have : {y : D.thickening U s I | ∀ α : J, y.val.1 ∈ D.domain α} =
      (fun y : D.thickening U s I ↦ y.val.1) ⁻¹' ⋂ α : J, D.domain α := by
    ext
    simp
  rw [this]
  exact (isOpen_iInter_of_finite fun α : J ↦ D.isOpen_domain α).preimage
    continuous_subtypeVal.fst

/-- `U_IJ₁ ∩ U_IJ₂ = U_I(J₁ ∪ J₂)` for the zero-set atlas. -/
theorem range_footprintMap_inter [DecidableEq A] {I J₁ J₂ : Finset A} (h₁ : I ⊆ J₁) (h₂ : I ⊆ J₂) :
    range (D.footprintMap U s h₁) ∩ range (D.footprintMap U s h₂) =
      range (D.footprintMap U s (h₁.trans (Finset.subset_union_left (s₂ := J₂)))) := by
  simp only [range_footprintMap]
  ext
  simp only [mem_inter_iff, mem_ofPred_eq, Subtype.forall, Finset.mem_union]
  exact ⟨fun h α hα ↦ hα.elim (h.1 α) (h.2 α), fun h ↦
    ⟨fun α hα ↦ h α (Or.inl hα), fun α hα ↦ h α (Or.inr hα)⟩⟩

/-- `ψ_IJ⁻¹(U_IK) = U_JK ∩ Z_IJ` for the zero-set atlas. -/
theorem footprintMap_mem_range_iff {I J K : Finset A} (hIJ : I ⊆ J) (hJK : J ⊆ K)
    (x : kuranishiZeroSet (D.kuranishi U s) I J) :
    D.footprintMap U s hIJ x ∈ range (D.footprintMap U s (hIJ.trans hJK)) ↔
      x.val ∈ range (D.footprintMap U s hJK) := by
  simp only [range_footprintMap, mem_ofPred_eq, coe_footprintMap]

/-- The footprint map `ψ_IJ` is injective: the coordinates it forgets vanish on `Z_IJ`. -/
theorem footprintMap_injective {I J : Finset A} (h : I ⊆ J) :
    Injective (D.footprintMap U s h) := by
  classical
  intro x y hxy
  have h₁ := congrArg (fun z : D.thickening U s I ↦ z.val.1) hxy
  have h₂ := congrArg (fun z : D.thickening U s I ↦ Finset.extendByZero₂ J z.val.2) hxy
  simp only [coe_footprintMap] at h₁ h₂
  rw [Finset.extendByZero₂_restrict₂ (f := x.val.val.2) h fun α hα ↦
      mem_kuranishiZeroSet.1 x.property α hα,
    Finset.extendByZero₂_restrict₂ (f := y.val.val.2) h fun α hα ↦
      mem_kuranishiZeroSet.1 y.property α hα] at h₂
  exact Subtype.ext (Subtype.ext (Prod.ext h₁ h₂))

/-- The inverse of the footprint map on its image, extending by zero. -/
private def footprintMapInv [DecidableEq A] {I J : Finset A} (h : I ⊆ J)
    (y : range (D.footprintMap U s h)) : kuranishiZeroSet (D.kuranishi U s) I J :=
  ⟨⟨(y.val.val.1, Finset.extendByZero₂ J y.val.val.2), extendByZero₂_mem_thickening h
      y.val.property ((range_footprintMap h).subset y.property)⟩,
    mem_kuranishiZeroSet.2 fun α hα ↦ Finset.extendByZero₂_of_notMem _ α hα⟩

/-- The footprint map is a quotient map onto its image: extension by zero is a continuous
inverse. -/
theorem isQuotientMap_footprintMap {I J : Finset A} (h : I ⊆ J) :
    IsQuotientMap (rangeFactorization (D.footprintMap U s h)) := by
  classical
  exact IsQuotientMap.of_inverse (f := footprintMapInv h)
    ((((continuous_subtypeVal.comp continuous_subtypeVal).fst.prodMk
      ((Finset.continuous_extendByZero₂ J).comp
        (continuous_subtypeVal.comp continuous_subtypeVal).snd)).subtype_mk _).subtype_mk _)
    (continuous_footprintMap h).rangeFactorization
    fun _ ↦ Subtype.ext (Subtype.ext (Prod.ext rfl (Finset.restrict₂_extendByZero₂ h _)))

/-- At a point of `Z_IJ`, the derivative of `s_I` at its footprint is the derivative of `s_J`
restricted to `V × E_I` along the extension by zero. -/
private theorem fderiv_footprintMap_eq_comp [DecidableEq A] (hU : IsOpen U)
    (hs : ContDiffOn ℝ 1 s U) {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet (D.kuranishi U s) I J) :
    fderiv ℝ (D.thickenedSection s I) (D.footprintMap U s h x).val =
      (fderiv ℝ (D.thickenedSection s J) x.val.val).comp (extendL J) := by
  have hcomp : D.thickenedSection s J ∘ extendL J = D.thickenedSection s I :=
    funext fun p ↦ by simp [h]
  have hpx : extendL J (D.footprintMap U s h x).val = x.val.val := by
    rw [coe_footprintMap, ← forgetL_apply]
    exact extendL_forgetL h (sdiffL_eq_zero_iff.2 fun α hα ↦
      mem_kuranishiZeroSet.1 x.property α hα)
  have hd := (contDiffAt_thickenedSection hU hs D.contDiffOn_map
    x.val.property.1).differentiableAt one_ne_zero
  rw [← hpx] at hd
  rw [← hcomp, fderiv_comp _ hd (extendL (V := V) (E := E) J).differentiableAt,
    (extendL (V := V) (E := E) J).fderiv, hpx]

/-- A point of `Z_IJ` over the regular locus of `X_I` is in the regular locus of `X_J`: the
derivative of `s_J` at it restricts to that of `s_I` on `V × E_I`. -/
theorem mem_regLocus_of_footprintMap_mem (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    {I J : Finset A} (h : I ⊆ J) (x : kuranishiZeroSet (D.kuranishi U s) I J)
    (hx : D.footprintMap U s h x ∈ D.regLocus U s I) : x.val ∈ D.regLocus U s J := by
  classical
  intro f
  obtain ⟨u, hu⟩ := hx f
  rw [fderiv_footprintMap_eq_comp hU hs h x] at hu
  exact ⟨_, hu⟩

/-! ### The local product model -/

variable [DecidableEq A]

/-- At a point of `Z_IJ` over the regular locus of `X_I`, the derivative of the thickened section
`s_J` together with the extra obstruction `E_J → E_(J \ I)` is surjective. -/
theorem surjective_fderiv_prod_sdiffL (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    {I J : Finset A} (h : I ⊆ J) (x : kuranishiZeroSet (D.kuranishi U s) I J)
    (hx : D.footprintMap U s h x ∈ D.regLocus U s I) :
    Surjective ((fderiv ℝ (D.thickenedSection s J) x.val.val).prod (sdiffL I J)) := by
  set L := fderiv ℝ (D.thickenedSection s J) x.val.val
  have hLι := fderiv_footprintMap_eq_comp hU hs h x
  rintro ⟨f, ε⟩
  -- The extension of `ε` by zero is a preimage under the extra obstruction.
  have hw : sdiffL I J ((0 : V), Finset.extendByZero₂ J ε) = ε := funext fun α ↦ by
    rw [sdiffL_apply]
    exact Finset.extendByZero₂_of_mem (t := J) ε ⟨α, Finset.sdiff_subset α.property⟩ α.property
  obtain ⟨u, hu⟩ := hx (f - L (0, Finset.extendByZero₂ J ε))
  rw [hLι] at hu
  refine ⟨(0, Finset.extendByZero₂ J ε) + extendL J u, Prod.ext ?_ ?_⟩
  · rw [ContinuousLinearMap.prod_apply, map_add, ← ContinuousLinearMap.comp_apply L (extendL J) u,
      hu, add_sub_cancel]
  · -- The extension by zero of `E_I` is killed by the extra obstruction.
    rw [ContinuousLinearMap.prod_apply, map_add (sdiffL I J), sdiffL_extendL, add_zero, hw]

/-- The dimension count of the local product model: the kernel of the derivative of `s_J`
together with the extra obstruction has dimension `dim V - dim F + dim E_I`. -/
private theorem finrank_ker_eq [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] {I J : Finset A} (h : I ⊆ J)
    (G : (V × ((α : J) → E α)) →L[ℝ] F × ((α : ↥(J \ I)) → E α)) (hG : Surjective G) :
    (finrank ℝ G.ker : ℤ) =
      ((finrank ℝ V : ℤ) - finrank ℝ F) + ∑ α ∈ I, (finrank ℝ (E α) : ℤ) := by
  have hrn := LinearMap.finrank_range_add_finrank_ker G.toLinearMap
  rw [LinearMap.range_eq_top.2 hG, finrank_top] at hrn
  simp only [finrank_prod, finrank_pi_fintype, Finset.sum_coe_sort J (fun α ↦ finrank ℝ (E α)),
    Finset.sum_coe_sort (J \ I) (fun α ↦ finrank ℝ (E α))] at hrn
  have hsdiff := Finset.sum_sdiff h (f := fun α ↦ finrank ℝ (E α))
  have hcast : ((∑ α ∈ I, finrank ℝ (E α) : ℕ) : ℤ) = ∑ α ∈ I, (finrank ℝ (E α) : ℤ) :=
    Nat.cast_sum I _
  omega

/-- **The local product model of the zero-set atlas.** Near a point of `Z_IJ` lying over the
regular locus of `X_I`, the thickening `X_J` is homeomorphic to an open subset of
`ℝ^n × E_(J \ I)`, `n = dim V - dim F + dim E_I`, by a homeomorphism whose second component is
the extra obstruction `s_(J \ I)`. This is the implicit function theorem for the thickened section
`s_J` together with `s_(J \ I)`. -/
theorem exists_openPartialHomeomorph_zeroSet [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    {I J : Finset A} (h : I ⊆ J) (x : kuranishiZeroSet (D.kuranishi U s) I J)
    (hx : D.footprintMap U s h x ∈ D.regLocus U s I) :
    ∃ n : ℕ, (n : ℤ) = ((finrank ℝ V : ℤ) - finrank ℝ F) + ∑ α ∈ I, (finrank ℝ (E α) : ℤ) ∧
      ∃ e : OpenPartialHomeomorph (D.thickening U s J)
          (EuclideanSpace ℝ (Fin n) × ((α : ↥(J \ I)) → E α)),
        x.val ∈ e.source ∧ ∀ y ∈ e.source, (e y).2 = kuranishiSdiff (D.kuranishi U s) I J y := by
  set P := sdiffL (V := V) (E := E) I J
  set G' := (fderiv ℝ (D.thickenedSection s J) x.val.val).prod P
  have hsurj : Surjective G' := surjective_fderiv_prod_sdiffL hU hs h x hx
  have hG : HasStrictFDerivAt (fun q ↦ (D.thickenedSection s J q, P q)) G' x.val.val :=
    ((contDiffAt_thickenedSection hU hs D.contDiffOn_map x.val.property.1).hasStrictFDerivAt_fderiv
      one_ne_zero).prodMk P.hasStrictFDerivAt
  set n := finrank ℝ (G'.ker)
  let κ : G'.ker ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ContinuousLinearEquiv.ofFinrankEq (by simp [n])
  set φ := hG.implicitToOpenPartialHomeomorph _ G' (LinearMap.range_eq_top.2 hsurj)
  set ψ := φ.restrOpen (D.thickeningDomain U J) (isOpen_thickeningDomain hU J)
  have hleft : LeftInvOn (fun q : (F × ((α : ↥(J \ I)) → E α)) × G'.ker ↦ (κ q.2, q.1.2))
      (fun z ↦ ((0, z.2), κ.symm z.1)) ((fun z ↦ ((0, z.2), κ.symm z.1)) ⁻¹' ψ.target) :=
    fun z _ ↦ by simp
  have hψ : ∀ q, (ψ q).1 = (D.thickenedSection s J q, P q) := fun q ↦
    hG.implicitToOpenPartialHomeomorph_fst (LinearMap.range_eq_top.2 hsurj) q
  refine ⟨n, finrank_ker_eq h G' hsurj,
    ψ.subtypeCoord (D.thickening U s J) ⟨x.val⟩ (fun z ↦ ((0, z.2), κ.symm z.1))
      (fun q ↦ (κ q.2, q.1.2)) (fun {z} hz ↦ ?_) (fun {q} _ hqs ↦ ?_)
      hleft
      (by fun_prop) (Continuous.continuousOn (by fun_prop)), ?_, fun y _ ↦ ?_⟩
  · have hm := ψ.map_target hz
    rw [OpenPartialHomeomorph.restrOpen_source, mem_inter_iff] at hm
    refine mem_thickening.2 ⟨hm.2, ?_⟩
    have := hψ (ψ.symm ((0, z.2), κ.symm z.1))
    rw [ψ.right_inv hz] at this
    exact (congrArg Prod.fst this).symm
  · refine Prod.ext (Prod.ext ?_ rfl) (by simp)
    rw [hψ]
    exact (mem_thickening.1 hqs).2.symm
  · rw [OpenPartialHomeomorph.subtypeCoord_source, mem_preimage,
      OpenPartialHomeomorph.restrOpen_source]
    exact ⟨hG.mem_implicitToOpenPartialHomeomorph_source _, x.val.property.1⟩
  · rw [OpenPartialHomeomorph.subtypeCoord_apply, hψ]
    funext α
    simp [P]

/-! ### The atlas -/

omit [DecidableEq A] in
/-- The thickening at the empty index set is the zero set of `s` in `U`. -/
noncomputable def baseHomeomorph :
    D.thickening U s ∅ ≃ₜ {b | b ∈ U ∧ s b = 0} where
  toFun p := ⟨p.val.1, p.property.1.1, by simpa [thickenedSection] using p.property.2⟩
  invFun b := ⟨(b.val, 0), ⟨b.property.1, fun α ↦ (Finset.notMem_empty _ α.property).elim⟩,
    by simpa [thickenedSection] using b.property.2⟩
  left_inv p := Subtype.ext (Prod.ext rfl (funext fun α ↦ (Finset.notMem_empty _ α.property).elim))
  right_inv _ := rfl
  continuous_toFun := (continuous_subtypeVal.fst).subtype_mk _
  continuous_invFun := (continuous_subtypeVal.prodMk continuous_const).subtype_mk _

omit [DecidableEq A] in
/-- The identification of `X_∅` with the zero set keeps the base point. -/
@[simp]
theorem coe_baseHomeomorph_apply (p : D.thickening U s ∅) :
    (baseHomeomorph p : V) = p.val.1 :=
  (rfl)

omit [DecidableEq A] in
/-- The inverse identification of the zero set with `X_∅` puts the zero obstruction over `b`. -/
@[simp]
theorem coe_baseHomeomorph_symm_apply (b : {b | b ∈ U ∧ s b = 0}) :
    ((baseHomeomorph (D := D)).symm b : V × ((α : (∅ : Finset A)) → E α)) = (b.val, 0) :=
  (rfl)

/-- The data and axioms of the zero-set atlas other than its local product model, with trivial
isotropy groups, given that the regular footprints cover the zero set. -/
noncomputable def toCore [FiniteDimensional ℝ F] [∀ α, FiniteDimensional ℝ (E α)]
    (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) :
    ImplicitAtlas.Core (fun _ ↦ Unit) E (fun _ ↦ 1) (fun I ↦ D.thickening U s I) (fun _ ↦ 1)
      {b | b ∈ U ∧ s b = 0} where
  baseHomeomorph := baseHomeomorph
  kuranishi := D.kuranishi U s
  continuous_kuranishi J α :=
    (continuous_apply α).comp (continuous_subtypeVal.snd)
  kuranishi_act _ _ _ _ := rfl
  regLocus := D.regLocus U s
  isOpen_regLocus := isOpen_regLocus hU hs
  act_mem_regLocus _ _ _ hx := hx
  footprintMap _ _ h := D.footprintMap U s h
  continuous_footprintMap _ _ := continuous_footprintMap
  footprintMap_act _ _ _ _ _ _ := rfl
  footprintMap_self _ _ := rfl
  footprintMap_footprintMap _ _ _ _ _ _ _ _ := rfl
  kuranishi_footprintMap _ _ _ _ _ := rfl
  isOpen_range_footprintMap _ _ := isOpen_range_footprintMap
  range_footprintMap_inter _ _ _ := range_footprintMap_inter
  footprintMap_mem_range_iff _ _ _ := footprintMap_mem_range_iff
  isQuotientMap_footprintMap _ _ := isQuotientMap_footprintMap
  footprintMap_eq_footprintMap_iff _ _ h x y :=
    ⟨fun hxy ↦ ⟨1, rfl, by simpa using congrArg Subtype.val (footprintMap_injective h hxy)⟩,
      fun ⟨_, _, hxy⟩ ↦ congrArg _ (Subtype.ext (by simpa using hxy))⟩
  mem_regLocus_of_footprintMap_mem _ _ := mem_regLocus_of_footprintMap_mem hU hs
  eq_one_of_act_eq _ _ _ _ _ _ _ _ := Subsingleton.elim _ _
  exists_footprintMap_eq y := by
    obtain ⟨I, hI, hreg⟩ := hcover y.val y.property.1 y.property.2
    refine ⟨I, ⟨⟨(y.val, 0), ⟨y.property.1, fun α ↦ hI α α.property⟩, ?_⟩,
      mem_kuranishiZeroSet.2 fun _ _ ↦ rfl⟩,
      hreg, rfl⟩
    simpa [thickenedSection] using y.property.2

/-- **The zero-set atlas** of a `C¹` map `s : V → F` on an open set `U` (Pardon, Definition
5.3.1): an implicit atlas of virtual dimension `dim V - dim F` on the zero set `{b ∈ U | s b = 0}`
with trivial isotropy groups, whose thickening at `I` is the zero set of the thickened section
`s_I(b, e) = s b + ∑_(α ∈ I) λ_α(b)(e_α)`, given that the regular footprints cover the zero set. -/
noncomputable def zeroSetAtlas [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) :
    ImplicitAtlas (fun _ ↦ Unit) E (fun _ ↦ 1) (fun I ↦ D.thickening U s I) (fun _ ↦ 1)
      {b | b ∈ U ∧ s b = 0} ((finrank ℝ V : ℤ) - finrank ℝ F) where
  toCore := D.toCore hU hs hcover
  exists_openPartialHomeomorph _ _ h x hx := D.exists_openPartialHomeomorph_zeroSet hU hs h x hx

/-- The regular locus of the zero-set atlas is the surjectivity locus of the derivative of the
thickened section. -/
@[simp]
theorem regLocus_zeroSetAtlas [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) (I : Finset A) :
    (D.zeroSetAtlas hU hs hcover).regLocus I = D.regLocus U s I :=
  (rfl)

/-- The Kuranishi map `s_α` of the zero-set atlas is the coordinate `e_α`. -/
@[simp]
theorem kuranishi_zeroSetAtlas [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) (J : Finset A) (α : J)
    (x : D.thickening U s J) :
    (D.zeroSetAtlas hU hs hcover).kuranishi J α x = x.val.2 α :=
  (rfl)

/-- The footprint map of the zero-set atlas keeps the base point and the coordinates `e_I`. -/
@[simp]
theorem coe_footprintMap_zeroSetAtlas [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    [∀ α, FiniteDimensional ℝ (E α)] (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U)
    (hcover : ∀ b ∈ U, s b = 0 → ∃ I : Finset A, (∀ α ∈ I, b ∈ D.domain α) ∧
      Surjective (fderiv ℝ (D.thickenedSection s I) (b, 0))) {I J : Finset A} (h : I ⊆ J)
    (x : kuranishiZeroSet (D.zeroSetAtlas hU hs hcover).kuranishi I J) :
    ((D.zeroSetAtlas hU hs hcover).footprintMap h x : V × ((α : I) → E α)) =
      (x.val.val.1, Finset.restrict₂ (π := E) h x.val.val.2) :=
  (rfl)

variable (V F) in
/-- The **standard thickening** of maps `V → F`: a single index, with obstruction space `F`
itself, `V_α = V` and `λ_α(b) = id`. -/
def standard : ThickeningData V F (fun _ : Unit ↦ F) where
  domain _ := univ
  isOpen_domain _ := isOpen_univ
  map _ _ := ContinuousLinearMap.id ℝ F
  contDiffOn_map _ := contDiffOn_const
  map_eq_zero_of_notMem _ _ hb := absurd (mem_univ _) hb

/-- Every datum of the standard thickening is defined over all of `V`. -/
@[simp]
theorem standard_domain (α : Unit) : (standard V F).domain α = univ :=
  (rfl)

/-- Every map of the standard thickening is the identity of `F`. -/
@[simp]
theorem standard_map (α : Unit) (b : V) :
    (standard V F).map α b = ContinuousLinearMap.id ℝ F :=
  (rfl)

/-- The regular footprints of the standard thickening cover the zero set: at every zero `b`,
the obstruction `e ∈ F` alone already spans `F`. -/
theorem standard_cover (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U) :
    ∀ b ∈ U, s b = 0 → ∃ I : Finset Unit, (∀ α ∈ I, b ∈ (standard V F).domain α) ∧
      Surjective (fderiv ℝ ((standard V F).thickenedSection s I) (b, 0)) := by
  intro b hb _
  refine ⟨Finset.univ, fun _ _ ↦ by simp, ?_⟩
  rw [surjective_fderiv_thickenedSection_zero_iff hU hs ⟨hb, fun _ ↦ mem_univ b⟩]
  exact fun f ↦ ⟨0, fun _ ↦ f, by simp⟩

/-- **Every `C¹` map has a zero-set atlas**: the zero-set atlas of the standard thickening, of
virtual dimension `dim V - dim F`, on the zero set of a `C¹` map `s : V → F` on an open set `U`. -/
noncomputable def zeroSetAtlasStandard [FiniteDimensional ℝ V] [FiniteDimensional ℝ F]
    (hU : IsOpen U) (hs : ContDiffOn ℝ 1 s U) :
    ImplicitAtlas (fun _ : Unit ↦ Unit) (fun _ ↦ F) (fun _ ↦ 1)
      (fun I ↦ (standard V F).thickening U s I) (fun _ ↦ 1) {b | b ∈ U ∧ s b = 0}
      ((finrank ℝ V : ℤ) - finrank ℝ F) :=
  (standard V F).zeroSetAtlas hU hs (standard_cover hU hs)

end ThickeningData

end TauCeti.ImplicitAtlas
