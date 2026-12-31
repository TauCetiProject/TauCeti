/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.FiberBundle.Constructions
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.Topology.VectorBundle.Basic
public import Mathlib.Topology.VectorBundle.Constructions
public import Mathlib.LinearAlgebra.Span.Defs
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Invertible
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.VectorBundle.FiniteDimensional

import TauCeti.Analysis.Normed.Operator.Banach
import TauCeti.Topology.FiberBundle.Trivialization
import TauCeti.Topology.VectorBundle.Smul

/-!
# Trivializations over the whole base

A trivialization `e` of a fibre bundle `E` whose base set is the whole base is a homeomorphism
`E ≃ₜ B × F` (`Bundle.Trivialization.toHomeomorphOfBaseSetEqUniv`), which is `e` with inverse
the partial inverse of `e` (`Bundle.Trivialization.coe_toHomeomorphOfBaseSetEqUniv`,
`Bundle.Trivialization.coe_toHomeomorphOfBaseSetEqUniv_symm`).
Read through `Bundle.Trivial.homeomorphProd`, it is a homeomorphism of total spaces
`E ≃ₜ TotalSpace F (Bundle.Trivial B F)` onto the trivial bundle
(`Bundle.Trivialization.homeomorphTrivial`). It covers the identity of the base, sends `v` to the
fibre coordinate of `e v`, and its inverse is the partial inverse of `e`
(`Bundle.Trivialization.homeomorphTrivial_apply`,
`Bundle.Trivialization.homeomorphTrivial_symm_apply`). For a linear trivialization of a
vector bundle over a nontrivially normed field `𝕜`, on the fibre over `b` it is the continuous
linear equivalence `e.continuousLinearEquivAt 𝕜 b`, with inverse its symmetric
(`Bundle.Trivialization.homeomorphTrivial_apply_eq_continuousLinearEquivAt`,
`Bundle.Trivialization.homeomorphTrivial_symm_apply_eq_continuousLinearEquivAt`).

For scalar coordinates `q : F ≃L[𝕜] 𝕜` of a rank-one model,
`Bundle.Trivialization.scalarCoordChange` computes the actual scalar transition. Its
application, nonvanishing, identity and cocycle laws follow from the native linear changes.
For a bundle with model fibre a nontrivially normed field `𝕜`, the coordinate change between two
trivializations that are linear over `𝕜` and over a semiring `R` acting on `𝕜` is multiplication by
its value at `1` (`Bundle.Trivialization.coordChangeL_apply_eq_mul`), and the values at `1` of the
coordinate changes in the two directions are inverse to each other
(`Bundle.Trivialization.coordChangeL_one_mul_coordChangeL_one`).
For a bundle modelled on a division semiring `𝕜` equipped with a topology,
`Bundle.Trivialization.coordRatio` reads the ratio of two vectors in a fibre through a linear
trivialization. For `v ≠ 0` over the base set, it gives the unique scalar `c` with `w = c • v`
(`Bundle.Trivialization.eq_coordRatio_smul`, `Bundle.Trivialization.coordRatio_eq_of_eq_smul`).
So over the base sets of two trivializations the ratio is the same in both
(`Bundle.Trivialization.coordRatio_eq_coordRatio`).

The fibre coordinate of a continuous section in any trivialization is continuous on its base set
(`Bundle.Trivialization.continuousOn_snd_apply_mk`). A vector in the source of a trivialization is
recovered from its image (`Bundle.Trivialization.mk_symm_apply_self`), it depends continuously on
its coordinates over the base set (`Bundle.Trivialization.continuousAt_mk_symm`), and there a
linear trivialization sends the zero coordinate to the zero vector
(`Bundle.Trivialization.mk_symm_zero`).

Any linear trivialization sends a vector over its base set to a nonzero vector
exactly when the vector is nonzero (`Bundle.Trivialization.snd_apply_ne_zero_iff`,
`Bundle.Trivialization.snd_apply_eq_zero_iff`), and likewise
for its inverse over the base set (`Bundle.Trivialization.symm_apply_ne_zero_iff`); both commute
with scalar multiplication over the base set (`Bundle.Trivialization.snd_apply_mk_smul`,
`Bundle.Trivialization.symm_apply_smul`). Near a point whose image under a map continuous there
lies in the base set, a linear pretrivialization, in particular a linear trivialization, carries a
fibrewise operation on sections along that map to an operation on their coordinates, provided every
linear equivalence from a fibre to the model fibre carries the first operation to the second; the
sum and the difference are examples
(`Bundle.Pretrivialization.snd_apply_mk_op_eventuallyEq_and_eq`). Over the base set, the
fibrewise linear inverse `e.symmₗ R b` of a linear trivialization is the inverse of the fibrewise
linear equivalence (`Bundle.Trivialization.coe_linearEquivAt_symm`), hence injective
(`Bundle.Trivialization.symmₗ_injective`); its continuous version `e.symmL R b` is bijective there
(`Bundle.Trivialization.symmL_bijective`). For two linear
trivializations whose base sets contain `b`, the fibre equivalence `E_b ≃ F` of the second is that
of the first followed by the coordinate change from the first to the second
(`Bundle.Trivialization.continuousLinearEquivAt_trans_coordChangeL`). Over the base set, the
continuous fibre equivalence forgets to the linear one
(`Bundle.Trivialization.continuousLinearEquivAt_toLinearEquiv`). Linear coordinate changes
satisfy the identity and cocycle laws over the relevant base sets
(`Bundle.Trivialization.coordChangeL_same_apply`,
`Bundle.Trivialization.coordChangeL_coordChangeL_apply`), equal the identity outside the overlap
(`Bundle.Trivialization.coordChangeL_of_notMem`), and send the coordinate of a point in
the first trivialization to its coordinate in the second
(`Bundle.Trivialization.coordChangeL_apply_snd`); in finite dimension over a complete nontrivially
normed field, the coordinate change between any two linear trivializations is continuous on the
overlap as a map into `F →L[𝕜] F` (`Bundle.Trivialization.continuousOn_coordChangeL`); the
fibrewise inverse of the second, after the
coordinate change from the first, is the fibrewise inverse of the first
(`Bundle.Trivialization.symmL_coordChangeL`). Convergence in the total space of a vector bundle
is convergence of base points and of fibre coordinates in any linear trivialization over the limit
point (`Bundle.Trivialization.tendsto_mk_nhds_mk_iff`). Over the base set, pulling continuous
linear maps on the model fibre back to a fibre through a linear trivialization is injective
(`Bundle.Trivialization.injective_comp_continuousLinearMapAt`), composing with a linear
trivialization preserves and reflects invertibility of linear maps into the fibre
(`Bundle.Trivialization.isInvertible_continuousLinearMapAt_comp_iff`) and commutes with taking
inverses (`Bundle.Trivialization.inverse_continuousLinearMapAt_comp_apply`), and a linear map
between the fibres of two vector bundles is determined by its readings in linear trivializations
of both (`Bundle.Trivialization.linearMap_ext`); endomorphisms of a fibre that commute still commute
when read in such a trivialization
(`Bundle.Trivialization.continuousLinearMapAt_symm_comm_of_commute`). Between Banach model fibres,
a continuous linear map reading a bijective linear map of fibres in such frames is invertible, and
its inverse reads the inverse of the fibre map
(`Bundle.Trivialization.isInvertible_of_bijective_conj`,
`Bundle.Trivialization.inverse_apply_of_bijective_conj`); conversely, a fibre map read by an
invertible map is bijective (`Bundle.Trivialization.bijective_of_isInvertible_conj`).

Transport through a preferred fibre equivalence also shows that a family spanning a fibre with
nontrivial model has a nonzero member (`VectorBundle.exists_ne_zero_of_span_range_eq_top`).
The family and fibre may be infinite, with no continuity or manifold assumption on the family.

Membership in both chart base sets gives membership in their product base set
(`Bundle.Trivialization.mem_prod_baseSet`), also for pulled-back charts
(`Bundle.Trivialization.mem_prod_pullback_baseSet`). For linear product charts the fibre
linear equivalence is the product of the two chart equivalences
(`Bundle.Trivialization.linearEquivAt_prod`).

We also record the product trivialization's fibrewise inverse
(`Bundle.Trivialization.prod_symm_apply'`), the preferred trivialization of a direct-sum fibre
bundle (`FiberBundle.trivializationAt_prod`), and scalar restriction of linear trivializations
and coordinate changes (`Bundle.Trivialization.isLinear_restrictScalars`,
`Bundle.Trivialization.restrictScalars_coordChangeL`). A trivialization that is linear over two
fields has the same continuous linear map at every point over either field
(`Bundle.Trivialization.coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt`); when the two
scalar actions are compatible, the one over `𝕜'` is the scalar restriction of the one over `𝕜`,
including its zero extension off the base set
(`Bundle.Trivialization.restrictScalars_continuousLinearMapAt`); over the base set its
continuous `𝕜`-linear inverse commutes with the scalars of `𝕜'`
(`Bundle.Trivialization.symmL_apply_smul`). Subspaces of the fibres of a
vector bundle with finite-dimensional model fibre are closed (`VectorBundle.isClosed_submodule`).
The fibres of a vector bundle with normed model fibre are normable spaces
(`VectorBundle.isNormableSpace`).

Reconstruction at equal base points agrees with the equality cast between fibres
(`Bundle.Trivialization.symmL_continuousLinearMapAt_eq_cast`), and over the base set a fibre
vector is the combination of the frame vectors `e⁻¹ bⱼ` with the coordinates of its reading in a
basis `(bⱼ)` of the model fibre (`Bundle.Trivialization.sum_repr_smul_symmL`). Likewise a linear
map between the fibres of two vector bundles is reassembled from its matrix entries in two
trivializations (`Bundle.Trivialization.sum_sum_coord_smul_symm`). In finite dimension, the reading
`e'_b ∘ L ∘ e_b⁻¹` of such a linear map `L` in two linear trivializations is a continuous linear
map of model fibres, linear in `L` (`Bundle.Trivialization.frameReading`), and changing the
trivializations conjugates it by the coordinate changes
(`Bundle.Trivialization.frameReading_apply_eq_coordChangeL`).

A vector bundle whose model fibre `F` has dimension one (`hF : finrank 𝕜 F = 1`) is a line bundle.
In a fibre `E b` a nonzero vector `v` is a basis, and `TauCeti.VectorBundle.lineCoord hF hv :
E b ≃L[𝕜] 𝕜` is the coordinate along it, so that `w = lineCoord hF hv w • v`. Along a continuous
section `s` that vanishes nowhere these coordinates form a continuous function on the total space
(`TauCeti.VectorBundle.continuous_lineCoord`). Likewise any section is a multiple of a second one
wherever the latter does not vanish (`TauCeti.VectorBundle.exists_forall_eq_smul`), and near a point
where the second one is a local frame the factor is continuous wherever the first one is
(`TauCeti.VectorBundle.exists_eventually_eq_smul_and_continuousAt`). For the model fibre `𝕜` the
coordinates along `s` give a linear trivialization over the whole base
(`TauCeti.VectorBundle.sectionTrivialization`), with inverse `(b, c) ↦ c • s b`. Conversely, a
linear trivialization `e` over the whole base of a bundle with nontrivial model fibre gives the
nowhere-vanishing continuous section `b ↦ e.symm b v₀` for any nonzero `v₀`
(`Bundle.Trivialization.exists_continuous_forall_ne_zero_of_baseSet_eq_univ`).
Over its base set, any linear trivialization gives in the same way a section which is continuous
and nonzero at each point
(`Bundle.Trivialization.exists_forall_mem_baseSet_continuousAt_and_ne_zero`), so a vector bundle
with nontrivial model fibre has a section which is continuous and nonzero near any given point
(`VectorBundle.exists_eventually_continuousAt_and_ne_zero`).
So a vector bundle with model fibre `𝕜` has a linear trivialization over the whole base exactly
when it has a continuous section that vanishes nowhere
(`TauCeti.VectorBundle.exists_trivialization_baseSet_eq_univ_iff_exists_continuous_forall_ne_zero`).

Over a locally compact base, the vectors whose norm in the coordinates of a trivialization lies
between two positive constants, over a compact neighbourhood of a point, form a compact set of
nonzero vectors when the model fibre is proper. So near the point every nonzero vector of a vector
bundle with proper model fibre over a nontrivially normed field has a nonzero multiple in a fixed
compact set of nonzero vectors (`TauCeti.VectorBundle.exists_isCompact_forall_smul_mem`). Functions
on nonzero vectors that are homogeneous under scaling are thereby controlled by their values on a
compact set.
-/

public section

noncomputable section

open Bundle
open scoped Topology

namespace Bundle.Pretrivialization

variable {B : Type*} [TopologicalSpace B] (R : Type*) [Semiring R] {F : Type*} [TopologicalSpace F]
  [AddCommMonoid F] [Module R F] {E : B → Type*} [∀ b, AddCommMonoid (E b)] [∀ b, Module R (E b)]
  (e : Pretrivialization F (π F E)) [e.IsLinear R]

/-- Let `e` be a pretrivialization that is linear on the fibres, such as a linear trivialization
read through `Bundle.Trivialization.toPretrivialization`, and `b` a map continuous at `x₀` within
`u`, with `b x₀` in the base set of `e`. For a fibrewise operation `op` that every linear
equivalence `E y ≃ₗ[R] F` carries to `opF`, the `e`-coordinate of `op (s x) (t x)` is `opF` of the
`e`-coordinates of `s x` and `t x`, both for `x` near `x₀` within `u` and at `x₀` itself. Only
linear equivalences are needed because over the base set `e` is the linear equivalence
`e.linearEquivAt R`. No topology on the total space is needed. This is the coordinate step in the
regularity of fibrewise sums and differences of sections along a map. -/
theorem snd_apply_mk_op_eventuallyEq_and_eq {X : Type*} [TopologicalSpace X] {b : X → B}
    {s t : ∀ x, E (b x)} {u : Set X} {x₀ : X} {op : ∀ y, E y → E y → E y} {opF : F → F → F}
    (hop : ∀ y (g : E y ≃ₗ[R] F) v w, g (op y v w) = opF (g v) (g w))
    (hb : ContinuousWithinAt b u x₀) (hx₀ : b x₀ ∈ e.baseSet) :
    (fun x ↦ (e ⟨b x, op (b x) (s x) (t x)⟩).2) =ᶠ[𝓝[u] x₀]
        (fun x ↦ opF (e ⟨b x, s x⟩).2 (e ⟨b x, t x⟩).2) ∧
      (e ⟨b x₀, op (b x₀) (s x₀) (t x₀)⟩).2 = opF (e ⟨b x₀, s x₀⟩).2 (e ⟨b x₀, t x₀⟩).2 := by
  have key {y : B} (hy : y ∈ e.baseSet) (v w : E y) :
      (e ⟨y, op y v w⟩).2 = opF (e ⟨y, v⟩).2 (e ⟨y, w⟩).2 := by
    simpa only [linearEquivAt_apply] using hop y (e.linearEquivAt R y hy) v w
  refine ⟨?_, key hx₀ _ _⟩
  filter_upwards [hb.preimage_mem_nhdsWithin (e.open_baseSet.mem_nhds hx₀)] with x hx
  exact key hx _ _

end Bundle.Pretrivialization

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B] {F : Type*} [TopologicalSpace F] {E : B → Type*}
  [TopologicalSpace (TotalSpace F E)] (e : Trivialization F (π F E))

/-- A trivialization over the whole base is a homeomorphism `E ≃ₜ B × F` of the total space onto
the product. -/
def toHomeomorphOfBaseSetEqUniv (he : e.baseSet = Set.univ) : TotalSpace F E ≃ₜ B × F :=
  e.toHomeomorphOfSourceEqUnivTargetEqUniv (by simp [e.source_eq, he])
    (by simp [e.target_eq, he])

/-- The homeomorphism of a trivialization over the whole base is the trivialization. -/
@[simp]
theorem coe_toHomeomorphOfBaseSetEqUniv (he : e.baseSet = Set.univ) :
    ⇑(e.toHomeomorphOfBaseSetEqUniv he) = e := by
  rw [toHomeomorphOfBaseSetEqUniv,
    OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_apply, coe_coe]

/-- The inverse of the homeomorphism of a trivialization over the whole base is the partial
inverse of the trivialization. -/
@[simp]
theorem coe_toHomeomorphOfBaseSetEqUniv_symm (he : e.baseSet = Set.univ) :
    ⇑(e.toHomeomorphOfBaseSetEqUniv he).symm = e.toOpenPartialHomeomorph.symm := by
  rw [toHomeomorphOfBaseSetEqUniv,
    OpenPartialHomeomorph.toHomeomorphOfSourceEqUnivTargetEqUniv_symm_apply]

/-- The homeomorphism `E ≃ₜ B × F` of a trivialization over the whole base, read as a
homeomorphism onto the total space of the trivial bundle. -/
def homeomorphTrivial (he : e.baseSet = Set.univ) :
    TotalSpace F E ≃ₜ TotalSpace F (Bundle.Trivial B F) :=
  (e.toHomeomorphOfBaseSetEqUniv he).trans (Bundle.Trivial.homeomorphProd B F).symm

@[simp]
theorem homeomorphTrivial_apply (he : e.baseSet = Set.univ) (v : TotalSpace F E) :
    e.homeomorphTrivial he v = TotalSpace.mk' F v.proj (e v).2 := by
  rw [homeomorphTrivial, Homeomorph.trans_apply, Homeomorph.symm_apply_eq]
  exact Prod.ext (e.coe_fst' (he ▸ Set.mem_univ v.proj)) rfl

@[simp]
theorem homeomorphTrivial_symm_apply (he : e.baseSet = Set.univ)
    (w : TotalSpace F (Bundle.Trivial B F)) :
    (e.homeomorphTrivial he).symm w = e.toPartialHomeomorph.symm (w.proj, w.snd) := by
  rfl

/-- The fibre coordinate of a continuous section in a trivialization is continuous on the base
set of the trivialization. -/
theorem continuousOn_snd_apply_mk {s : ∀ b, E b}
    (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b)) :
    ContinuousOn (fun b ↦ (e (TotalSpace.mk' F b (s b))).2) e.baseSet :=
  continuous_snd.comp_continuousOn
    (e.continuousOn.comp hs.continuousOn fun _ hb ↦ e.mem_source.2 hb)

/-- A vector in the source of a trivialization is the vector over the base point of its image
whose fibre coordinate is the fibre coordinate of its image. -/
theorem mk_symm_apply_self [∀ b, Zero (E b)] {v : TotalSpace F E} (hv : v ∈ e.source) :
    (⟨(e v).1, e.symm (e v).1 (e v).2⟩ : TotalSpace F E) = v := by
  rw [e.coe_fst hv, e.symm_apply_apply_mk (e.mem_source.1 hv)]

/-- The vector of coordinates `(x, w)` in a trivialization depends continuously on `(x, w)` near
every point over the base set. -/
theorem continuousAt_mk_symm [∀ b, Zero (E b)] {b : B} (hb : b ∈ e.baseSet) (w : F) :
    ContinuousAt (fun z : B × F ↦ (⟨z.1, e.symm z.1 z.2⟩ : TotalSpace F E)) (b, w) :=
  e.continuousOn_symm.continuousAt ((e.open_baseSet.prod isOpen_univ).mem_nhds ⟨hb, trivial⟩)

section Linear

variable (R : Type*) [Semiring R] {F : Type*} [TopologicalSpace F] [AddCommMonoid F] [Module R F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)] [∀ b, AddCommMonoid (E b)]
  [∀ b, Module R (E b)] (e : Trivialization F (π F E)) [e.IsLinear R]

include R in
/-- A linear trivialization sends a vector over its base set to a nonzero vector exactly when the
vector is nonzero. -/
theorem snd_apply_ne_zero_iff {v : TotalSpace F E} (hv : v.proj ∈ e.baseSet) :
    (e v).2 ≠ 0 ↔ v.snd ≠ 0 := by
  simpa only [linearEquivAt_apply] using (e.linearEquivAt R v.proj hv).map_ne_zero_iff

include R in
/-- A linear trivialization sends a vector over its base set to zero exactly when the vector is
zero. -/
theorem snd_apply_eq_zero_iff {v : TotalSpace F E} (hv : v.proj ∈ e.baseSet) :
    (e v).2 = 0 ↔ v.snd = 0 :=
  not_iff_not.1 (e.snd_apply_ne_zero_iff R hv)

include R in
/-- Over its base set, the inverse of a linear trivialization sends a vector of the model fibre to
a nonzero vector exactly when the vector is nonzero. -/
theorem symm_apply_ne_zero_iff {b : B} (hb : b ∈ e.baseSet) {w : F} :
    e.symm b w ≠ 0 ↔ w ≠ 0 := by
  simpa only [linearEquivAt_symm_apply] using (e.linearEquivAt R b hb).symm.map_ne_zero_iff

include R in
/-- A linear trivialization over the whole base gives a continuous section that vanishes nowhere,
as soon as the model fibre is nontrivial: `b ↦ e.symm b v₀` for a fixed nonzero `v₀`. -/
theorem exists_continuous_forall_ne_zero_of_baseSet_eq_univ [Nontrivial F]
    (he : e.baseSet = Set.univ) :
    ∃ s : ∀ b, E b, (Continuous fun b ↦ TotalSpace.mk' F b (s b)) ∧ ∀ b, s b ≠ 0 := by
  have hb (b : B) : b ∈ e.baseSet := he ▸ Set.mem_univ b
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  exact ⟨fun b ↦ e.symm b v₀, e.continuousOn_symm.comp_continuous
    (continuous_id.prodMk continuous_const) fun b ↦ ⟨hb b, Set.mem_univ _⟩,
    fun b ↦ (e.symm_apply_ne_zero_iff R (hb b)).2 hv₀⟩

include R in
/-- A linear trivialization gives a section which is continuous and nonzero at every point of its
base set, as soon as the model fibre is nontrivial: `b ↦ e.symm b v₀` for a fixed nonzero `v₀`. -/
theorem exists_forall_mem_baseSet_continuousAt_and_ne_zero [Nontrivial F] :
    ∃ s : ∀ b, E b, ∀ b ∈ e.baseSet,
      ContinuousAt (fun b ↦ TotalSpace.mk' F b (s b)) b ∧ s b ≠ 0 := by
  obtain ⟨v₀, hv₀⟩ := exists_ne (0 : F)
  exact ⟨fun b ↦ e.symm b v₀, fun b hb ↦
    ⟨(e.continuousAt_mk_symm hb v₀).comp (f := fun b ↦ (b, v₀)) (by fun_prop),
      (e.symm_apply_ne_zero_iff R hb).2 hv₀⟩⟩

variable {R} in
/-- Over its base set, a linear trivialization commutes with scalar multiplication in the fibre. -/
theorem snd_apply_mk_smul {b : B} (hb : b ∈ e.baseSet) (c : R) (v : E b) :
    (e ⟨b, c • v⟩).2 = c • (e ⟨b, v⟩).2 := by
  simpa only [linearEquivAt_apply] using (e.linearEquivAt R b hb).map_smul c v

variable {R} in
/-- Over its base set, the inverse of a linear trivialization commutes with scalar
multiplication. -/
theorem symm_apply_smul {b : B} (hb : b ∈ e.baseSet) (c : R) (w : F) :
    e.symm b (c • w) = c • e.symm b w := by
  simpa only [linearEquivAt_symm_apply] using (e.linearEquivAt R b hb).symm.map_smul c w

include R in
/-- Over its base set, the inverse of a linear trivialization sends the zero coordinate to the zero
vector. -/
theorem mk_symm_zero {b : B} (hb : b ∈ e.baseSet) :
    (⟨b, e.symm b 0⟩ : TotalSpace F E) = zeroSection F E b := by
  rw [← e.symmₗ_apply (R := R) hb, map_zero]
  simp [zeroSection]

/-- Over the base set, the fibrewise linear inverse of a linear trivialization is the inverse of
its fibrewise linear equivalence. -/
theorem coe_linearEquivAt_symm {b : B} (hb : b ∈ e.baseSet) :
    ((e.linearEquivAt R b hb).symm : F →ₗ[R] E b) = e.symmₗ R b :=
  LinearMap.ext fun u ↦ by rw [LinearEquiv.coe_toLinearMap, linearEquivAt_symm_apply,
      symmₗ_apply e hb]

/-- Over the base set, the fibrewise linear inverse of a linear trivialization is injective. -/
theorem symmₗ_injective {b : B} (hb : b ∈ e.baseSet) : Function.Injective (e.symmₗ R b) := by
  rw [← e.coe_linearEquivAt_symm R hb, LinearEquiv.coe_toLinearMap]
  exact (e.linearEquivAt R b hb).symm.injective

/-- Outside the overlap of two linear trivializations, their linear coordinate change is the
identity equivalence. -/
@[simp]
theorem coordChangeL_of_notMem (e' : Trivialization F (π F E)) [e'.IsLinear R] {b : B}
    (hb : b ∉ e.baseSet ∩ e'.baseSet) :
    e.coordChangeL R e' b = ContinuousLinearEquiv.refl R F := by
  apply ContinuousLinearEquiv.toLinearEquiv_injective
  -- Mathlib defines `Bundle.Trivialization.coordChangeL` via a `dite` on
  -- `b ∈ e.baseSet ∩ e'.baseSet` whose off-overlap branch is `LinearEquiv.refl R F`.
  dsimp only [coordChangeL]
  exact dite_eq_right hb

end Linear

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {F : Type*} [NormedAddCommGroup F]
  [NormedSpace 𝕜 F] {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)]

/-- In finite dimension over a complete nontrivially normed field, the coordinate change between
any two linear trivializations is continuous on the overlap of their base sets as a map into
`F →L[𝕜] F`. -/
theorem continuousOn_coordChangeL [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F]
    (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] :
    ContinuousOn (fun x ↦ (e.coordChangeL 𝕜 e' x : F →L[𝕜] F)) (e.baseSet ∩ e'.baseSet) :=
  continuousOn_clm_apply.2 fun v ↦
    ((e.continuousOn_coordChange e').comp (continuous_id.prodMk continuous_const).continuousOn
      fun _ hx ↦ ⟨hx, Set.mem_univ _⟩).congr fun _ hx ↦ e.coordChangeL_apply' e' hx v

section FiberBundle

variable [∀ b, TopologicalSpace (E b)] [FiberBundle F E] (e : Trivialization F (π F E))
  [e.IsLinear 𝕜]

/-- Reconstruction in a common chart agrees with the equality cast between equal fibres. -/
theorem symmL_continuousLinearMapAt_eq_cast {x₀ x₁ : B} (h : x₀ = x₁)
    (he : x₀ ∈ e.baseSet) (v : E x₀) :
    e.symmL 𝕜 x₁ (e.continuousLinearMapAt 𝕜 x₀ v) = cast (congrArg E h) v := by
  subst x₁
  exact e.symmL_continuousLinearMapAt he v

/-- Over the base set, the continuous linear equivalence of a linear trivialization at a fibre,
forgetting continuity, is its linear equivalence at that fibre. -/
theorem continuousLinearEquivAt_toLinearEquiv {b : B} (hb : b ∈ e.baseSet) :
    (e.continuousLinearEquivAt 𝕜 b hb).toLinearEquiv = e.linearEquivAt 𝕜 b hb :=
  LinearEquiv.ext fun v ↦ (e.continuousLinearEquivAt_apply' ⟨b, v⟩ (e.mem_source.2 hb)).trans
    (e.linearEquivAt_apply b hb v).symm

/-- Over the base set, the fibrewise continuous linear inverse of a linear trivialization is
bijective. -/
theorem symmL_bijective {b : B} (hb : b ∈ e.baseSet) : Function.Bijective (e.symmL 𝕜 b) := by
  rw [← e.symm_continuousLinearEquivAt_eq hb]
  exact (e.continuousLinearEquivAt 𝕜 b hb).symm.bijective

variable {𝕜} in
/-- **A vector in a frame.** Over the base set of a linear trivialization `e`, a vector `v` of the
fibre is the combination of the frame vectors `e⁻¹ bⱼ`, for a basis `(bⱼ)` of the model fibre, with
the coordinates of `e v` in that basis. -/
theorem sum_repr_smul_symmL {ι : Type*} [Fintype ι] (b : Module.Basis ι 𝕜 F) {x : B}
    (hx : x ∈ e.baseSet) (v : E x) :
    ∑ j, b.repr (e.continuousLinearMapAt 𝕜 x v) j • e.symmL 𝕜 x (b j) = v := by
  calc _ = e.symmL 𝕜 x (∑ j, b.repr (e.continuousLinearMapAt 𝕜 x v) j • b j) := by
        simp only [map_sum, map_smul]
    _ = v := by rw [b.sum_repr, e.symmL_continuousLinearMapAt hx]

theorem homeomorphTrivial_apply_eq_continuousLinearEquivAt (he : e.baseSet = Set.univ)
    (v : TotalSpace F E) :
    e.homeomorphTrivial he v = TotalSpace.mk' F v.proj (e.continuousLinearEquivAt 𝕜 v.proj
      (he ▸ Set.mem_univ _) v.snd) :=
  congrArg (Bundle.Trivial.homeomorphProd B F).symm
    (e.apply_eq_prod_continuousLinearEquivAt 𝕜 v.proj (he ▸ Set.mem_univ _) v.snd)

theorem homeomorphTrivial_symm_apply_eq_continuousLinearEquivAt (he : e.baseSet = Set.univ)
    (w : TotalSpace F (Bundle.Trivial B F)) :
    (e.homeomorphTrivial he).symm w = TotalSpace.mk' F w.proj
      ((e.continuousLinearEquivAt 𝕜 w.proj (he ▸ Set.mem_univ _)).symm w.snd) := by
  rw [Homeomorph.symm_apply_eq, homeomorphTrivial_apply_eq_continuousLinearEquivAt 𝕜]
  exact congrArg (TotalSpace.mk' F w.proj) (ContinuousLinearEquiv.apply_symm_apply _ _).symm

/-- **Convergence in a vector bundle, read in a linear trivialization.** Vectors `ξ i` over points
`x i` converge in the total space to a vector `ξ₀` over a point `x₀` of the base set of `e`
exactly when `x i → x₀` and the fibre coordinates `e (x i) (ξ i)` converge to those of `ξ₀`. -/
theorem tendsto_mk_nhds_mk_iff {ι : Type*} {l : Filter ι} {x : ι → B} {x₀ : B}
    {ξ : ∀ i, E (x i)} {ξ₀ : E x₀} (hx₀ : x₀ ∈ e.baseSet) :
    Filter.Tendsto (fun i ↦ TotalSpace.mk' F (x i) (ξ i)) l (𝓝 (TotalSpace.mk' F x₀ ξ₀)) ↔
      Filter.Tendsto x l (𝓝 x₀) ∧ Filter.Tendsto (fun i ↦ e.continuousLinearMapAt 𝕜 (x i) (ξ i))
        l (𝓝 (e.continuousLinearMapAt 𝕜 x₀ ξ₀)) := by
  rw [e.tendsto_nhds_iff (e.mem_source.2 hx₀)]
  refine and_congr_right fun hx ↦ ?_
  -- Eventually `x i` lies in the base set, where the fibre coordinate is `continuousLinearMapAt`.
  have hb : ∀ᶠ i in l, x i ∈ e.baseSet := hx (e.open_baseSet.mem_nhds hx₀)
  rw [e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hx₀]
  exact Filter.tendsto_congr' (hb.mono fun i hi ↦
    (e.continuousLinearMapAt_apply_of_mem (R := 𝕜) hi _).symm)

/-- Over the base set of a linear trivialization `e`, pulling continuous linear maps on the model
fibre back to the fibre over `b` through `e` is injective. -/
theorem injective_comp_continuousLinearMapAt {G : Type*} [NormedAddCommGroup G] [NormedSpace 𝕜 G]
    {b : B} (hb : b ∈ e.baseSet) :
    Function.Injective fun c : F →L[𝕜] G ↦ c ∘L e.continuousLinearMapAt 𝕜 b := by
  intro c c' h
  ext v
  simpa [e.continuousLinearMapAt_symmL hb] using DFunLike.congr_fun h (e.symmL 𝕜 b v)

variable {𝕜} in
/-- Over the base set of a linear trivialization `e`, composing a continuous linear map into the
fibre over `b` with the fibre coordinate of `e` preserves and reflects invertibility. -/
theorem isInvertible_continuousLinearMapAt_comp_iff {G : Type*} [TopologicalSpace G]
    [AddCommMonoid G] [Module 𝕜 G] {b : B} (hb : b ∈ e.baseSet) {A : G →L[𝕜] E b} :
    ((e.continuousLinearMapAt 𝕜 b).comp A).IsInvertible ↔ A.IsInvertible := by
  rw [← e.coe_continuousLinearEquivAt_eq' hb, ContinuousLinearMap.isInvertible_equiv_comp]

variable {𝕜} in
/-- Over the base set of a linear trivialization `e`, the inverse of a continuous linear map `A`
into the fibre over `b` can be computed after reading both `A` and the vector in `e`. -/
theorem inverse_continuousLinearMapAt_comp_apply {G : Type*} [TopologicalSpace G]
    [AddCommMonoid G] [Module 𝕜 G] {b : B} (hb : b ∈ e.baseSet) (A : G →L[𝕜] E b) (v : E b) :
    ((e.continuousLinearMapAt 𝕜 b).comp A).inverse (e.continuousLinearMapAt 𝕜 b v) =
      A.inverse v := by
  rw [← e.coe_continuousLinearEquivAt_eq' hb, ContinuousLinearMap.inverse_equiv_comp]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
    ContinuousLinearEquiv.symm_apply_apply]

/-- **Linear maps between fibres are determined in frames.** For linear trivializations `e` of `E`
and `e'` of `E'` whose base sets contain `b`, two linear maps `E_b → E'_b` are equal when they
agree on every vector `e⁻¹ v` after reading in `e'`. -/
theorem linearMap_ext {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F'] {E' : B → Type*}
    [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)] [∀ b, Module 𝕜 (E' b)]
    [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E'] (e' : Trivialization F' (π F' E'))
    [e'.IsLinear 𝕜] {b : B} (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) {A A' : E b →ₗ[𝕜] E' b}
    (h : ∀ v, e'.continuousLinearMapAt 𝕜 b (A (e.symm b v)) =
      e'.continuousLinearMapAt 𝕜 b (A' (e.symm b v))) :
    A = A' := by
  ext w
  rw [← e.symmL_continuousLinearMapAt (R := 𝕜) hb w, e.symmL_apply hb,
    ← e'.symmL_continuousLinearMapAt (R := 𝕜) hb' (A _),
    ← e'.symmL_continuousLinearMapAt (R := 𝕜) hb' (A' _), h]

variable {𝕜} in
/-- **Commuting fibre endomorphisms, read in a frame.** If two endomorphisms `f` and `g` of the
fibre `E x` commute, then so do their readings `e ∘ f ∘ e⁻¹` and `e ∘ g ∘ e⁻¹` in a linear
trivialization `e` of `E` over `x`. -/
theorem continuousLinearMapAt_symm_comm_of_commute {x : B} {f g : E x →ₗ[𝕜] E x}
    (hfg : Commute f g) (hx : x ∈ e.baseSet) (v : F) :
    e.continuousLinearMapAt 𝕜 x (f (e.symm x (e.continuousLinearMapAt 𝕜 x (g (e.symm x v))))) =
      e.continuousLinearMapAt 𝕜 x
        (g (e.symm x (e.continuousLinearMapAt 𝕜 x (f (e.symm x v))))) := by
  have hst (w : E x) : e.symm x (e.continuousLinearMapAt 𝕜 x w) = w := by
    rw [← e.symmL_apply (R := 𝕜) hx, e.symmL_continuousLinearMapAt hx]
  rw [hst, hst, ← mul_apply_eq_comp, hfg.eq, mul_apply_eq_comp]

variable {𝕜} in
/-- **A linear map in frames.** Over the common base set of linear trivializations `e` of `E` and
`e'` of `E'`, a linear map `L : E_x → E'_x` is reassembled from its matrix entries
`b'ⱼ*(e'ₓ (L (e⁻¹ₓ bₖ)))` in bases `(bₖ)` of `F` and `(b'ⱼ)` of `F'`. -/
theorem sum_sum_coord_smul_symm {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
    {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')] [∀ b, AddCommMonoid (E' b)]
    [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)] [FiberBundle F' E']
    (e' : Trivialization F' (π F' E')) [e'.IsLinear 𝕜] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (b : Module.Basis ι 𝕜 F) (b' : Module.Basis κ 𝕜 F') {x : B} (hx : x ∈ e.baseSet)
    (hx' : x ∈ e'.baseSet) (L : E x →ₗ[𝕜] E' x) (u : E x) :
    ∑ j, ∑ k, (b'.coord j (e'.continuousLinearMapAt 𝕜 x (L (e.symm x (b k)))) *
        b.coord k (e.continuousLinearMapAt 𝕜 x u)) • e'.symm x (b' j) = L u := by
  conv_rhs => rw [← e.sum_repr_smul_symmL b hx u, map_sum]
  simp only [map_smul]
  conv_rhs => arg 2; ext k; rw [← e'.sum_repr_smul_symmL b' hx' (L (e.symmL 𝕜 x (b k))),
    Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  rw [smul_smul, e.symmL_apply hx, e'.symmL_apply hx', Module.Basis.coord_apply,
    Module.Basis.coord_apply, mul_comm]

section Conj

variable {𝕜} [CompleteSpace F] {F' : Type*} [NormedAddCommGroup F'] [NormedSpace 𝕜 F']
  [CompleteSpace F'] {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] {e' : Trivialization F' (π F' E')} [e'.IsLinear 𝕜] {b : B}
  {S : E b →ₗ[𝕜] E' b} {A : F →L[𝕜] F'}

omit [CompleteSpace F] [CompleteSpace F'] in
/-- In frames over `b`, a map `A` reading a fibre map `S` is `S` conjugated by the fibre
equivalences at `b`. -/
private theorem coe_eq_comp_comp_of_conj (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (hA : ∀ v, A v = e'.continuousLinearMapAt 𝕜 b (S (e.symm b v))) :
    ⇑A = ⇑(e'.continuousLinearEquivAt 𝕜 b hb') ∘ S ∘
      ⇑(e.continuousLinearEquivAt 𝕜 b hb).symm := by
  ext v
  rw [hA, Function.comp_apply, Function.comp_apply, continuousLinearEquivAt_symm_apply,
    e'.coe_continuousLinearEquivAt_eq (R := 𝕜) hb']

/-- **A map reading a bijection in frames is invertible.** For linear trivializations `e` of `E`
and `e'` of `E'` whose base sets contain `b`, with Banach model fibres, a continuous linear map
`A : F → F'` reading a bijective linear map `S : E_b → E'_b` in these frames,
`A v = e'_b (S (e_b⁻¹ v))`, is invertible. -/
theorem isInvertible_of_bijective_conj (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (hS : Function.Bijective S) (hA : ∀ v, A v = e'.continuousLinearMapAt 𝕜 b (S (e.symm b v))) :
    A.IsInvertible := by
  refine ContinuousLinearMap.isInvertible_iff_bijective.2 ?_
  rw [e.coe_eq_comp_comp_of_conj hb hb' hA]
  exact (e'.continuousLinearEquivAt 𝕜 b hb').bijective.comp
    (hS.comp (e.continuousLinearEquivAt 𝕜 b hb).symm.bijective)

omit [CompleteSpace F] [CompleteSpace F'] in
/-- **A fibre map read by an invertible map in frames is bijective.** For linear trivializations
`e` of `E` and `e'` of `E'` whose base sets contain `b`, a linear map `S : E_b → E'_b` read in
these frames by an invertible continuous linear map `A : F → F'`, `A v = e'_b (S (e_b⁻¹ v))`, is
bijective: the converse of `Bundle.Trivialization.isInvertible_of_bijective_conj`. -/
theorem bijective_of_isInvertible_conj (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (hA' : A.IsInvertible) (hA : ∀ v, A v = e'.continuousLinearMapAt 𝕜 b (S (e.symm b v))) :
    Function.Bijective S := by
  have h := hA'.bijective
  rwa [e.coe_eq_comp_comp_of_conj hb hb' hA,
    (e'.continuousLinearEquivAt 𝕜 b hb').bijective.of_comp_iff',
    Function.Bijective.of_comp_iff _ (e.continuousLinearEquivAt 𝕜 b hb).symm.bijective] at h

/-- **The inverse of a map reading a bijection in frames.** For linear trivializations `e` of `E`
and `e'` of `E'` whose base sets contain `b`, with Banach model fibres, let a continuous linear map
`A : F → F'` read a bijective linear map `S : E_b → E'_b` in these frames,
`A v = e'_b (S (e_b⁻¹ v))`. Then the inverse of `A` reads a right inverse `S'` of `S`. -/
theorem inverse_apply_of_bijective_conj (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet)
    (hS : Function.Bijective S) {S' : E' b →ₗ[𝕜] E b} (hSS' : ∀ y, S (S' y) = y)
    (hA : ∀ v, A v = e'.continuousLinearMapAt 𝕜 b (S (e.symm b v))) (w : F') :
    A.inverse w = e.continuousLinearMapAt 𝕜 b (S' (e'.symm b w)) := by
  have hw : A (e.continuousLinearMapAt 𝕜 b (S' (e'.symm b w))) = w := by
    rw [hA, ← e.symmL_apply (R := 𝕜) hb, e.symmL_continuousLinearMapAt hb, hSS',
      ← e'.symmL_apply (R := 𝕜) hb', e'.continuousLinearMapAt_symmL hb']
  conv_lhs => rw [← hw]
  exact (e.isInvertible_of_bijective_conj hb hb' hS hA).inverse_apply_self _

end Conj

variable (e' : Trivialization F (π F E)) [e'.IsLinear 𝕜] {b : B}

/-- **The fibre equivalences of two trivializations differ by the coordinate change**: for linear
trivializations `e` and `e'` whose base sets contain `b`, the equivalence `E_b ≃ F` given by `e`,
followed by the coordinate change from `e` to `e'`, is the one given by `e'`. -/
theorem continuousLinearEquivAt_trans_coordChangeL (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) :
    (e.continuousLinearEquivAt 𝕜 b hb).trans (e.coordChangeL 𝕜 e' b) =
      e'.continuousLinearEquivAt 𝕜 b hb' := by
  rw [← comp_continuousLinearEquivAt_eq_coord_change e e' ⟨hb, hb'⟩]
  ext x
  simp only [ContinuousLinearEquiv.trans_apply, ContinuousLinearEquiv.symm_apply_apply]

/-- Over the intersection of the base sets of two linear trivializations `e'` and `e`, the
fibrewise inverse `e.symmL` after the coordinate change from `e'` to `e` is `e'.symmL`. -/
theorem symmL_coordChangeL (hb : b ∈ e'.baseSet ∩ e.baseSet) (v : F) :
    e.symmL 𝕜 b (e'.coordChangeL 𝕜 e b v) = e'.symmL 𝕜 b v := by
  rw [e'.coordChangeL_apply e hb, e.symmL_apply hb.2, e.symm_apply_apply_mk hb.2,
    e'.symmL_apply hb.1]

end FiberBundle

section CoordChangeL

variable (e : Trivialization F (π F E)) [e.IsLinear 𝕜]

/-- The coordinate change from a linear trivialization to itself is the identity over its base
set. -/
@[simp]
theorem coordChangeL_same_apply {b : B} (hb : b ∈ e.baseSet) (v : F) :
    e.coordChangeL 𝕜 e b v = v := by
  rw [e.coordChangeL_apply' e ⟨hb, hb⟩]
  exact e.coordChange_same_apply hb v

variable (e' : Trivialization F (π F E)) [e'.IsLinear 𝕜] {b : B}

/-- **Cocycle law for linear coordinate changes**: over the intersection of three base sets, the
coordinate change from `e` to `e'` followed by the one from `e'` to `e''` is the coordinate change
from `e` to `e''`. -/
@[simp]
theorem coordChangeL_coordChangeL_apply (e'' : Trivialization F (π F E)) [e''.IsLinear 𝕜]
    (hb : b ∈ e.baseSet) (hb' : b ∈ e'.baseSet) (hb'' : b ∈ e''.baseSet) (v : F) :
    e'.coordChangeL 𝕜 e'' b (e.coordChangeL 𝕜 e' b v) = e.coordChangeL 𝕜 e'' b v := by
  rw [e'.coordChangeL_apply' e'' ⟨hb', hb''⟩, e.coordChangeL_apply' e' ⟨hb, hb'⟩,
    e.coordChangeL_apply' e'' ⟨hb, hb''⟩]
  exact e.coordChange_coordChange e' e'' hb hb' v

/-- The linear coordinate change from `e` to `e'` sends the coordinate of a point in `e` to its
coordinate in `e'`. -/
theorem coordChangeL_apply_snd {p : TotalSpace F E} (hb : p.proj ∈ e.baseSet)
    (hb' : p.proj ∈ e'.baseSet) : e.coordChangeL 𝕜 e' p.proj (e p).2 = (e' p).2 := by
  rw [e.coordChangeL_apply' e' ⟨hb, hb'⟩]
  exact e.coordChange_apply_snd e' hb

end CoordChangeL

section FrameReading

variable [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [∀ b, TopologicalSpace (E b)] [FiberBundle F E]
  (e : Trivialization F (π F E)) [e.IsLinear 𝕜] {F' : Type*} [NormedAddCommGroup F']
  [NormedSpace 𝕜 F'] {E' : B → Type*} [TopologicalSpace (TotalSpace F' E')]
  [∀ b, AddCommMonoid (E' b)] [∀ b, Module 𝕜 (E' b)] [∀ b, TopologicalSpace (E' b)]
  [FiberBundle F' E'] (e' : Trivialization F' (π F' E')) [e'.IsLinear 𝕜]

/-- The reading `e'_b ∘ L ∘ e_b⁻¹ : F → F'` of a linear map `L : E_b → E'_b` in the frames of
linear trivializations `e` of `E` and `e'` of `E'`, as a linear function of `L`. -/
def frameReading (b : B) : (E b →ₗ[𝕜] E' b) →ₗ[𝕜] F →L[𝕜] F' where
  toFun L := LinearMap.toContinuousLinearMap
    ((e'.continuousLinearMapAt 𝕜 b).toLinearMap ∘ₗ L ∘ₗ (e.symmL 𝕜 b).toLinearMap)
  map_add' L L' := by ext; simp
  map_smul' a L := by ext; simp

/-- The reading of `L` in frames sends `v` to `e'_b (L (e_b⁻¹ v))`. -/
@[simp]
theorem frameReading_apply (b : B) (L : E b →ₗ[𝕜] E' b) (v : F) :
    e.frameReading 𝕜 e' b L v = e'.continuousLinearMapAt 𝕜 b (L (e.symmL 𝕜 b v)) :=
  (rfl)

/-- **Change of frames.** Over the base sets of linear trivializations `e`, `e₀` of `E` and `e'`,
`e₀'` of `E'`, the reading of a linear map in `e₀`, `e₀'` is its reading in `e`, `e'` between the
coordinate changes. -/
theorem frameReading_apply_eq_coordChangeL (e₀ : Trivialization F (π F E)) [e₀.IsLinear 𝕜]
    (e₀' : Trivialization F' (π F' E')) [e₀'.IsLinear 𝕜] {b : B}
    (hb : b ∈ e₀.baseSet ∩ e.baseSet) (hb' : b ∈ e'.baseSet ∩ e₀'.baseSet) (L : E b →ₗ[𝕜] E' b)
    (v : F) :
    e₀.frameReading 𝕜 e₀' b L v =
      e'.coordChangeL 𝕜 e₀' b (e.frameReading 𝕜 e' b L (e₀.coordChangeL 𝕜 e b v)) := by
  rw [frameReading_apply, frameReading_apply, e.symmL_coordChangeL 𝕜 e₀ hb]
  conv_lhs => rw [← e'.symmL_continuousLinearMapAt (R := 𝕜) hb'.1 (L (e₀.symmL 𝕜 b v)),
    ← e₀'.symmL_coordChangeL 𝕜 e' hb', e₀'.continuousLinearMapAt_symmL hb'.2]

end FrameReading

end Bundle.Trivialization

namespace Bundle.Trivialization

variable {B : Type*} [TopologicalSpace B]

/-- Over `e₁.baseSet ∩ e₂.baseSet`, the fibrewise inverse `(e₁.prod e₂).symm` acts componentwise. -/
theorem prod_symm_apply' {F₁ F₂ : Type*} {E₁ E₂ : B → Type*} [TopologicalSpace F₁]
    [TopologicalSpace F₂] [TopologicalSpace (TotalSpace F₁ E₁)]
    [TopologicalSpace (TotalSpace F₂ E₂)] [∀ x, Zero (E₁ x)] [∀ x, Zero (E₂ x)]
    (e₁ : Trivialization F₁ (π F₁ E₁)) (e₂ : Trivialization F₂ (π F₂ E₂)) {x : B}
    (hx : x ∈ e₁.baseSet ∩ e₂.baseSet) (w : F₁ × F₂) :
    (e₁.prod e₂).symm x w = (e₁.symm x w.1, e₂.symm x w.2) :=
  (TotalSpace.mk_inj (F := F₁ × F₂) (E := E₁ ×ᵇ E₂)).mp <|
    ((e₁.prod e₂).mk_symm hx w).trans (e₁.prod_symm_apply e₂ x w.1 w.2)

section ProductBaseSet

variable {F₁ : Type*} [TopologicalSpace F₁] {F₂ : Type*} [TopologicalSpace F₂]
  {E₁ : B → Type*} {E₂ : B → Type*}
  [∀ x, Zero (E₁ x)] [∀ x, Zero (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  {e₁ : Trivialization F₁ (π F₁ E₁)} {e₂ : Trivialization F₂ (π F₂ E₂)}

/-- A point in both chart base sets belongs to the base set of their product chart. -/
theorem mem_prod_baseSet {x : B} (hx₁ : x ∈ e₁.baseSet) (hx₂ : x ∈ e₂.baseSet) :
    x ∈ (e₁.prod e₂).baseSet := by
  simpa only [Trivialization.prod_baseSet, Set.mem_inter_iff] using And.intro hx₁ hx₂

variable {B' : Type*} [TopologicalSpace B']
  {T : Type*} [FunLike T B' B] [ContinuousMapClass T B' B]

/-- Membership in both original base sets gives membership in the product of pulled-back charts. -/
theorem mem_prod_pullback_baseSet (f : T) {y : B'}
    (hx₁ : f y ∈ e₁.baseSet) (hx₂ : f y ∈ e₂.baseSet) :
    letI : ∀ x, Zero ((f *ᵖ E₁) x) := inferInstanceAs (∀ x, Zero (E₁ (f x)))
    letI : ∀ x, Zero ((f *ᵖ E₂) x) := inferInstanceAs (∀ x, Zero (E₂ (f x)))
    y ∈ ((e₁.pullback f).prod (e₂.pullback f)).baseSet := by
  simpa only [Trivialization.prod_baseSet, Trivialization.pullback_baseSet,
    Set.mem_inter_iff, Set.mem_preimage] using (mem_prod_baseSet hx₁ hx₂)

end ProductBaseSet

section LinearProduct

variable {K : Type*} [NontriviallyNormedField K]
  {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace K F₁]
  [NormedAddCommGroup F₂] [NormedSpace K F₂]
  {E₁ E₂ : B → Type*} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module K (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module K (E₂ x)]
  [∀ x, TopologicalSpace (E₁ x)] [∀ x, TopologicalSpace (E₂ x)]
  [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
  [FiberBundle F₁ E₁] [FiberBundle F₂ E₂]

/-- The linear equivalence of the product chart is the product of the two fibre equivalences. -/
theorem linearEquivAt_prod
    (e₁ : Trivialization F₁ (π F₁ E₁)) (e₂ : Trivialization F₂ (π F₂ E₂))
    [e₁.IsLinear K] [e₂.IsLinear K] {x : B} (hx₁ : x ∈ e₁.baseSet) (hx₂ : x ∈ e₂.baseSet) :
    (e₁.prod e₂).linearEquivAt K x
      (mem_prod_baseSet hx₁ hx₂) =
      (e₁.linearEquivAt K x hx₁).prodCongr (e₂.linearEquivAt K x hx₂) := by
  exact congrArg ContinuousLinearEquiv.toLinearEquiv
    (Trivialization.continuousLinearEquivAt_prod (𝕜 := K)
      (mem_prod_baseSet hx₁ hx₂))

end LinearProduct

/-- The preferred trivialization of `E₁ ×ᵇ E₂` at `b` is `(trivializationAt F₁ E₁ b).prod
(trivializationAt F₂ E₂ b)`. -/
theorem _root_.FiberBundle.trivializationAt_prod (F₁ : Type*) (E₁ : B → Type*) (F₂ : Type*)
    (E₂ : B → Type*) [TopologicalSpace F₁] [TopologicalSpace F₂]
    [TopologicalSpace (TotalSpace F₁ E₁)] [TopologicalSpace (TotalSpace F₂ E₂)]
    [∀ x, Zero (E₁ x)] [∀ x, Zero (E₂ x)] [∀ x, TopologicalSpace (E₁ x)]
    [∀ x, TopologicalSpace (E₂ x)] [FiberBundle F₁ E₁] [FiberBundle F₂ E₂] (b : B) :
    FiberBundle.trivializationAt (F₁ × F₂) (E₁ ×ᵇ E₂) b =
      (FiberBundle.trivializationAt F₁ E₁ b).prod (FiberBundle.trivializationAt F₂ E₂ b) :=
  -- `FiberBundle.prod` defines `trivializationAt'` directly as `(trivializationAt F₁ E₁ b).prod …`.
  (rfl)

/-- A `𝕜`-linear trivialization is also `𝕜'`-linear for any compatible scalar action `𝕜'`. -/
theorem isLinear_restrictScalars (𝕜' 𝕜 : Type*) [Semiring 𝕜'] [Semiring 𝕜] [SMul 𝕜' 𝕜]
    {F : Type*} {E : B → Type*} [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
    [AddCommMonoid F] [Module 𝕜' F] [Module 𝕜 F] [IsScalarTower 𝕜' 𝕜 F]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)] [∀ x, Module 𝕜 (E x)]
    [∀ x, IsScalarTower 𝕜' 𝕜 (E x)] (e : Trivialization F (π F E)) [e.IsLinear 𝕜] :
    e.IsLinear 𝕜' where
  linear b hb :=
    { map_add := (e.linear 𝕜 hb).map_add
      map_smul r v := by rw [← smul_one_smul 𝕜 r v, (e.linear 𝕜 hb).map_smul, smul_one_smul] }

/-- Restricting scalars of a `𝕜`-linear coordinate change recovers the `𝕜'`-linear coordinate
change. -/
theorem restrictScalars_coordChangeL (𝕜' 𝕜 : Type*)
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] [NormedAlgebra 𝕜' 𝕜]
    {F : Type*} {E : B → Type*} [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F]
    [IsScalarTower 𝕜' 𝕜 F] [TopologicalSpace (TotalSpace F E)]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)] [∀ x, Module 𝕜 (E x)]
    (e e' : Trivialization F (π F E)) [e.IsLinear 𝕜'] [e'.IsLinear 𝕜'] [e.IsLinear 𝕜]
    [e'.IsLinear 𝕜] {b : B} :
    (e.coordChangeL 𝕜 e' b : F →L[𝕜] F).restrictScalars 𝕜' = e.coordChangeL 𝕜' e' b := by
  by_cases hb : b ∈ e.baseSet ∩ e'.baseSet
  · ext v; simp [Trivialization.coordChangeL_apply' e e' hb]
  · ext v; simp [Trivialization.coordChangeL, hb]

/-- A trivialization that is linear over both `𝕜'` and `𝕜` has the same continuous linear map at
every point over either field. In particular the `𝕜'`-linear map of a trivialization of a
`VectorBundle 𝕜 F E`, restricted to `𝕜'` by `VectorBundle.restrictScalars`, is `𝕜`-linear. -/
theorem coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt (𝕜' 𝕜 : Type*)
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] {F : Type*} {E : B → Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module 𝕜' (E x)] [∀ x, Module 𝕜 (E x)] [TopologicalSpace (TotalSpace F E)]
    [∀ x, TopologicalSpace (E x)] [FiberBundle F E] (e : Trivialization F (π F E))
    [e.IsLinear 𝕜'] [e.IsLinear 𝕜] (b : B) :
    ⇑(e.continuousLinearMapAt 𝕜' b) = e.continuousLinearMapAt 𝕜 b := by
  ext v
  simp only [continuousLinearMapAt_apply, coe_linearMapAt]

/-- The fibre-coordinate map of a trivialization over `𝕜'` is the scalar restriction of the
fibre-coordinate map over `𝕜`, including its zero extension off the base set. Only compatibility
of the two scalar actions is needed, not a field extension. -/
@[simp]
theorem restrictScalars_continuousLinearMapAt (𝕜' 𝕜 : Type*)
    [NontriviallyNormedField 𝕜'] [NontriviallyNormedField 𝕜] {F : Type*} {E : B → Type*}
    [NormedAddCommGroup F] [NormedSpace 𝕜' F] [NormedSpace 𝕜 F] [∀ x, AddCommMonoid (E x)]
    [∀ x, Module 𝕜' (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, LinearMap.CompatibleSMul (E x) F 𝕜' 𝕜]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜'] [e.IsLinear 𝕜] (b : B) :
    (e.continuousLinearMapAt 𝕜 b).restrictScalars 𝕜' = e.continuousLinearMapAt 𝕜' b :=
  DFunLike.coe_injective
    (coe_continuousLinearMapAt_eq_coe_continuousLinearMapAt 𝕜' 𝕜 e b).symm

/-- Over its base set, the continuous `𝕜`-linear inverse of a trivialization commutes with
scalar multiplication by any ring `𝕜'` over which the trivialization is also linear, for example
the real scalars of a complex vector bundle that is also a real one. -/
theorem symmL_apply_smul {𝕜' 𝕜 : Type*} [Semiring 𝕜'] [NontriviallyNormedField 𝕜]
    {F : Type*} {E : B → Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [Module 𝕜' F]
    [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜' (E x)] [∀ x, Module 𝕜 (E x)]
    [TopologicalSpace (TotalSpace F E)] [∀ x, TopologicalSpace (E x)] [FiberBundle F E]
    (e : Trivialization F (π F E)) [e.IsLinear 𝕜'] [e.IsLinear 𝕜] {b : B} (hb : b ∈ e.baseSet)
    (c : 𝕜') (v : F) :
    e.symmL 𝕜 b (c • v) = c • e.symmL 𝕜 b v := by
  rw [e.symmL_apply hb, e.symm_apply_smul hb, e.symmL_apply hb]

end Bundle.Trivialization

namespace VectorBundle

variable (𝕜 : Type*) [NontriviallyNormedField 𝕜] {B : Type*} [TopologicalSpace B]
  (F : Type*) [NormedAddCommGroup F] [NormedSpace 𝕜 F] (E : B → Type*)
  [∀ x, TopologicalSpace (E x)] [TopologicalSpace (TotalSpace F E)] [FiberBundle F E]

/-- The fibres of a topological vector bundle are topological additive groups: the preferred
trivialization at `b` restricts to a linear homeomorphism of the fibre onto the model fibre. -/
protected theorem isTopologicalAddGroup [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)]
    [VectorBundle 𝕜 F E] (b : B) : IsTopologicalAddGroup (E b) :=
  let e := (trivializationAt F E b).continuousLinearEquivAt 𝕜 b
    (FiberBundle.mem_baseSet_trivializationAt' b)
  e.toHomeomorph.isInducing.isTopologicalAddGroup e

/-- The fibres of a topological vector bundle have continuous scalar multiplication: the preferred
trivialization at `b` restricts to a linear homeomorphism of the fibre onto the model fibre. -/
protected theorem continuousSMul [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)]
    [VectorBundle 𝕜 F E] (b : B) : ContinuousSMul 𝕜 (E b) :=
  let e := (trivializationAt F E b).continuousLinearEquivAt 𝕜 b
    (FiberBundle.mem_baseSet_trivializationAt' b)
  e.toHomeomorph.isInducing.continuousSMul continuous_id fun {c x} ↦ e.map_smul c x

/-- The fibres of a topological vector bundle are normable spaces: a fibre is linearly homeomorphic
to the normed model fibre, so its topology is that of a norm, although it carries no preferred one.
This is the hypothesis under which the two arguments of continuous bilinear maps between fibres can
be exchanged (`ContinuousLinearMap.flip`). -/
theorem isNormableSpace [∀ x, AddCommGroup (E x)] [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E]
    (b : B) : IsNormableSpace 𝕜 (E b) :=
  (VectorBundle.continuousLinearEquivAt 𝕜 F E b).isNormableSpace

/-- A subspace of a fibre of a topological vector bundle with finite-dimensional model fibre over a
complete field is closed: the preferred trivialization at `b` maps it onto a finite-dimensional
subspace of the model fibre. -/
theorem isClosed_submodule [CompleteSpace 𝕜] [FiniteDimensional 𝕜 F] [∀ x, AddCommGroup (E x)]
    [∀ x, Module 𝕜 (E x)] [VectorBundle 𝕜 F E] (b : B) (L : Submodule 𝕜 (E b)) :
    IsClosed (L : Set (E b)) := by
  let e := (trivializationAt F E b).continuousLinearEquivAt 𝕜 b
    (FiberBundle.mem_baseSet_trivializationAt' b)
  rw [← e.toHomeomorph.isClosed_image]
  exact (L.map (e : E b →ₗ[𝕜] F)).isClosed_of_finiteDimensional

end VectorBundle

namespace Bundle.Trivialization

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {B : Type*} [TopologicalSpace B] {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : B → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)]
  (e e' : Trivialization F (π F V)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜]

/-- Lifting continuous model vectors through a linear chart gives a continuous bundle map. -/
theorem continuous_mk_symmL [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    {X : Type*} [TopologicalSpace X] {b : X → B} {v : X → F}
    (hb : Continuous b) (hv : Continuous v) (he : ∀ x, b x ∈ e.baseSet) :
    Continuous (fun x ↦ (⟨b x, e.symmL 𝕜 (b x) (v x)⟩ : TotalSpace F V)) := by
  refine (e.continuousOn_symm.comp_continuous (hb.prodMk hv) fun x ↦ ?_).congr ?_
  · exact ⟨he x, Set.mem_univ _⟩
  · intro x
    simp only [Function.comp_apply, e.symmL_apply (he x)]

/-- The scalar change from a rank-one coordinate of `e` to one of `e'`. The coordinate
isomorphisms allow any one-dimensional normed model, with no normalization of its basis. -/
def scalarCoordChange (q q' : F ≃L[𝕜] 𝕜) (x : B) : 𝕜 :=
  q' (e.coordChangeL 𝕜 e' x (q.symm 1))

/-- The scalar coefficient is the actual linear coordinate change evaluated at the scalar unit. -/
theorem scalarCoordChange_def (q q' : F ≃L[𝕜] 𝕜) (x : B) :
    e.scalarCoordChange e' q q' x = q' (e.coordChangeL 𝕜 e' x (q.symm 1)) := by rfl

/-- A scalar coordinate change multiplies every coordinate by its value on the unit vector. -/
theorem apply_coordChangeL_eq_scalarCoordChange_mul (q q' : F ≃L[𝕜] 𝕜) (x : B) (v : F) :
    q' (e.coordChangeL 𝕜 e' x v) = e.scalarCoordChange e' q q' x * q v := by
  have hv : q v • q.symm 1 = v := by
    rw [← map_smul, smul_eq_mul, mul_one, q.symm_apply_apply]
  calc
    q' (e.coordChangeL 𝕜 e' x v) = q' (e.coordChangeL 𝕜 e' x (q v • q.symm 1)) := by rw [hv]
    _ = q v * q' (e.coordChangeL 𝕜 e' x (q.symm 1)) := by rw [map_smul, map_smul, smul_eq_mul]
    _ = _ := mul_comm _ _

/-- Scalar frame changes never vanish. -/
theorem scalarCoordChange_ne_zero (q q' : F ≃L[𝕜] 𝕜) (x : B) :
    e.scalarCoordChange e' q q' x ≠ 0 := by
  simp [scalarCoordChange]

/-- Reading a vector in the second frame multiplies its first scalar coordinate by the
actual transition scalar. -/
theorem scalarCoordChange_mul_coordinate [∀ x, TopologicalSpace (V x)] [FiberBundle F V]
    (q q' : F ≃L[𝕜] 𝕜) {x : B}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (v : V x) :
    e.scalarCoordChange e' q q' x * q (e.continuousLinearMapAt 𝕜 x v) =
      q' (e'.continuousLinearMapAt 𝕜 x v) := by
  rw [← apply_coordChangeL_eq_scalarCoordChange_mul]
  rw [continuousLinearMapAt_apply_of_mem 𝕜 e hx v,
    continuousLinearMapAt_apply_of_mem 𝕜 e' hx' v,
    e.coordChangeL_apply_snd 𝕜 e' (p := ⟨x, v⟩) hx hx']

/-- The scalar coordinate change of a frame with itself is one on its base set. -/
@[simp]
theorem scalarCoordChange_self (q : F ≃L[𝕜] 𝕜) {x : B} (hx : x ∈ e.baseSet) :
    e.scalarCoordChange e q q x = 1 := by
  rw [scalarCoordChange, e.coordChangeL_same_apply 𝕜 hx, q.apply_symm_apply]

/-- Scalar coordinate changes satisfy the cocycle law on triple intersections. -/
theorem scalarCoordChange_mul_scalarCoordChange (e'' : Trivialization F (π F V)) [e''.IsLinear 𝕜]
    (q q' q'' : F ≃L[𝕜] 𝕜) {x : B}
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (hx'' : x ∈ e''.baseSet) :
    e'.scalarCoordChange e'' q' q'' x * e.scalarCoordChange e' q q' x =
      e.scalarCoordChange e'' q q'' x := by
  simpa only [scalarCoordChange, e.coordChangeL_coordChangeL_apply 𝕜 e' e'' hx hx' hx''] using
    (e'.apply_coordChangeL_eq_scalarCoordChange_mul e'' q' q'' x
      (e.coordChangeL 𝕜 e' x (q.symm 1))).symm

/-! ### Ratios of vectors in a line bundle -/

section LineBundle

variable {𝕜 : Type*} [DivisionSemiring 𝕜] [TopologicalSpace 𝕜] {B : Type*} [TopologicalSpace B]
  {L : B → Type*} [TopologicalSpace (TotalSpace 𝕜 L)]
  [∀ x, AddCommMonoid (L x)] [∀ x, Module 𝕜 (L x)]
  (e : Trivialization 𝕜 (π 𝕜 L)) [e.IsLinear 𝕜] {x : B}

/-- In a bundle with model fibre `𝕜`, the ratio `w / v` of two vectors of a fibre, read in a
trivialization `e`. Over `e.baseSet` it is the scalar `c` with `w = c • v`, for `v ≠ 0`. -/
def coordRatio (v w : L x) : 𝕜 :=
  e.linearMapAt 𝕜 x w / e.linearMapAt 𝕜 x v

/-- The defining equation of `Bundle.Trivialization.coordRatio`. -/
theorem coordRatio_def (v w : L x) :
    e.coordRatio v w = e.linearMapAt 𝕜 x w / e.linearMapAt 𝕜 x v :=
  (rfl)

/-- Over the base set of a trivialization, `coordRatio` is the ratio of the fibre coordinates. -/
theorem coordRatio_eq_div_snd (hx : x ∈ e.baseSet) (v w : L x) :
    e.coordRatio v w = (e ⟨x, w⟩).2 / (e ⟨x, v⟩).2 := by
  rw [coordRatio_def, e.coe_linearMapAt_of_mem hx]

/-- The ratio of a vector to `0`, read in a trivialization, is `0`. -/
@[simp]
theorem coordRatio_zero_left (w : L x) : e.coordRatio 0 w = 0 := by
  rw [coordRatio_def, map_zero, div_zero]

/-- The ratio of `0` to a vector, read in a trivialization, is `0`. -/
@[simp]
theorem coordRatio_zero_right (v : L x) : e.coordRatio v 0 = 0 := by
  rw [coordRatio_def, map_zero, zero_div]

/-- The ratio read in a trivialization is linear in its second argument: scaling `w` by `c`
scales its ratio to `v` by `c`. -/
@[simp]
theorem coordRatio_smul_right (v w : L x) (c : 𝕜) :
    e.coordRatio v (c • w) = c * e.coordRatio v w := by
  rw [coordRatio_def, coordRatio_def, map_smul, smul_eq_mul, mul_div_assoc]

/-- Over the base set of a trivialization of a bundle with model fibre `𝕜`, the ratio of a
nonzero vector to itself, read in the trivialization, is `1`. -/
@[simp]
theorem coordRatio_self (hx : x ∈ e.baseSet) {v : L x} (hv : v ≠ 0) : e.coordRatio v v = 1 := by
  rw [coordRatio_def, e.linearMapAt_def_of_mem hx, LinearEquiv.coe_toLinearMap]
  exact div_self ((e.linearEquivAt 𝕜 x hx).map_ne_zero_iff.mpr hv)

/-- Over the base set of a trivialization of a bundle with model fibre `𝕜`, every vector `w` is
the multiple of a nonzero vector `v` by their ratio read in the trivialization. -/
theorem eq_coordRatio_smul (hx : x ∈ e.baseSet) {v : L x} (hv : v ≠ 0) (w : L x) :
    w = e.coordRatio v w • v := by
  apply (e.linearEquivAt 𝕜 x hx).injective
  rw [map_smul, smul_eq_mul, coordRatio_def, e.linearMapAt_def_of_mem hx,
    LinearEquiv.coe_toLinearMap]
  exact (div_mul_cancel₀ _ ((e.linearEquivAt 𝕜 x hx).map_ne_zero_iff.mpr hv)).symm

/-- Over the base set of a trivialization of a bundle with model fibre `𝕜`, the ratio of
`w = c • v` to a nonzero vector `v`, read in the trivialization, is `c`. -/
theorem coordRatio_eq_of_eq_smul (hx : x ∈ e.baseSet) {v : L x} (hv : v ≠ 0) {w : L x} {c : 𝕜}
    (hw : w = c • v) : e.coordRatio v w = c := by
  rw [hw, coordRatio_smul_right, coordRatio_self e hx hv, mul_one]

/-- Over the base sets of two trivializations of a bundle with model fibre `𝕜`, the ratio of two
vectors does not depend on the trivialization it is read in. -/
theorem coordRatio_eq_coordRatio (e' : Trivialization 𝕜 (π 𝕜 L)) [e'.IsLinear 𝕜]
    (hx : x ∈ e.baseSet) (hx' : x ∈ e'.baseSet) (v w : L x) :
    e.coordRatio v w = e'.coordRatio v w := by
  rcases eq_or_ne v 0 with rfl | hv
  · rw [coordRatio_zero_left, coordRatio_zero_left]
  · exact coordRatio_eq_of_eq_smul e hx hv (eq_coordRatio_smul e' hx' hv w)

end LineBundle

/-! ### Coordinate changes of bundles with model fibre `𝕜` -/

section ScalarFibre

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] (R : Type*) [Semiring R] [Module R 𝕜]
  {B : Type*} [TopologicalSpace B] {V : B → Type*} [TopologicalSpace (TotalSpace 𝕜 V)]
  [∀ x, AddCommMonoid (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, Module R (V x)]
  (e e' : Trivialization 𝕜 (π 𝕜 V)) [e.IsLinear 𝕜] [e'.IsLinear 𝕜] [e.IsLinear R] [e'.IsLinear R]
  {x : B}

/-- The coordinate change over `R` between two trivializations of a bundle with model fibre `𝕜`,
both linear over `𝕜`, is multiplication by its value at `1`. -/
theorem coordChangeL_apply_eq_mul (hx : x ∈ e.baseSet ∩ e'.baseSet) (v : 𝕜) :
    e.coordChangeL R e' x v = e.coordChangeL R e' x 1 * v := by
  -- The coordinate changes over `R` and over `𝕜` are the same map, and the one over `𝕜` is scalar.
  have h (w : 𝕜) := e.coordChangeL_apply (R := 𝕜) e' hx w
  have hs := e.apply_coordChangeL_eq_scalarCoordChange_mul e' (ContinuousLinearEquiv.refl 𝕜 𝕜)
    (ContinuousLinearEquiv.refl 𝕜 𝕜) x v
  rw [scalarCoordChange_def] at hs
  rw [coordChangeL_apply _ _ hx, coordChangeL_apply _ _ hx, ← h, ← h]
  simpa using hs

/-- The values at `1` of the coordinate changes over `R` in the two directions between two
trivializations of a bundle with model fibre `𝕜`, both linear over `𝕜`, are inverse to each
other. -/
theorem coordChangeL_one_mul_coordChangeL_one (hx : x ∈ e.baseSet ∩ e'.baseSet) :
    e'.coordChangeL R e x 1 * e.coordChangeL R e' x 1 = 1 := by
  rw [← coordChangeL_apply_eq_mul R e' e ⟨hx.2, hx.1⟩, ← symm_coordChangeL _ _ hx,
    ContinuousLinearEquiv.apply_symm_apply]

end ScalarFibre

end Bundle.Trivialization

namespace VectorBundle

open Set

variable {𝕜 M : Type*} (F : Type*) [NontriviallyNormedField 𝕜]
  [TopologicalSpace M] [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module 𝕜 (V x)] [∀ x, TopologicalSpace (V x)]
  [FiberBundle F V] [VectorBundle 𝕜 F V]

/-- A family spanning a fiber with nontrivial model contains a nonzero member.
Neither the index set nor the fiber needs to be finite, and no regularity is required. -/
theorem exists_ne_zero_of_span_range_eq_top [Nontrivial F] {x : M} {ι : Type*}
    {v : ι → V x} (hspan : Submodule.span 𝕜 (range v) = ⊤) : ∃ i, v i ≠ 0 := by
  have : Nontrivial (V x) := (continuousLinearEquivAt 𝕜 F V x).toEquiv.nontrivial
  by_contra! hall
  exact top_ne_bot (hspan.symm.trans (Submodule.span_eq_bot.mpr (forall_mem_range.mpr hall)))

variable (𝕜) in
include 𝕜 in
/-- A vector bundle with nontrivial model fibre has a section which is continuous and nonzero near
any given point: the inverse of the trivialization at that point applied to a fixed nonzero vector
(`Bundle.Trivialization.exists_forall_mem_baseSet_continuousAt_and_ne_zero`). -/
theorem exists_eventually_continuousAt_and_ne_zero [Nontrivial F] (x₀ : M) :
    ∃ s : ∀ x, V x, ∀ᶠ x in 𝓝 x₀,
      ContinuousAt (fun x ↦ TotalSpace.mk' F x (s x)) x ∧ s x ≠ 0 := by
  obtain ⟨s, hs⟩ :=
    (trivializationAt F V x₀).exists_forall_mem_baseSet_continuousAt_and_ne_zero 𝕜
  exact ⟨s, Filter.eventually_of_mem ((trivializationAt F V x₀).open_baseSet.mem_nhds
    (FiberBundle.mem_baseSet_trivializationAt' x₀)) hs⟩

end VectorBundle

namespace TauCeti.VectorBundle

open Set

variable {𝕜 B : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B] {E : B → Type*}
  [∀ b, AddCommGroup (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]

section LineCoord

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] (hF : Module.finrank 𝕜 F = 1)

section Fibre

variable {b : B} {v : E b} (hv : v ≠ 0)

/-- **The coordinate along a nonzero vector of a line.** A fibre `E b` of a vector bundle whose
model fibre `F` has dimension one is a line, so a nonzero vector `v ∈ E b` is a basis: every
`w ∈ E b` is `c • v` for a unique scalar `c`. This is the continuous linear equivalence `w ↦ c`,
with inverse `c ↦ c • v` (`TauCeti.VectorBundle.lineCoord_symm_apply`). -/
def lineCoord : E b ≃L[𝕜] 𝕜 :=
  letI := FiberBundle.t2Space F E b
  letI := VectorBundle.isTopologicalAddGroup 𝕜 F E b
  letI := VectorBundle.continuousSMul 𝕜 F E b
  let φ := (FiniteDimensional.basisSingleton Unit ((VectorBundle.finrank_eq 𝕜 F E b).trans hF) v
    hv).equivFun.trans (LinearEquiv.funUnique Unit 𝕜 𝕜)
  have hφ (c : 𝕜) : φ.symm c = c • v := by simp [φ, Module.Basis.equivFun_symm_apply]
  { φ with
    -- A linear form is continuous when its kernel, here `{0}`, is closed.
    continuous_toFun := (LinearMap.continuous_iff_isClosed_ker φ.toLinearMap).2 <| by
      rw [LinearEquiv.ker, Submodule.bot_coe]
      exact isClosed_singleton
    continuous_invFun := (continuous_id.smul continuous_const).congr fun c ↦ (hφ c).symm }

@[simp]
theorem lineCoord_symm_apply (c : 𝕜) : (lineCoord hF hv).symm c = c • v := by
  rw [← ContinuousLinearEquiv.coe_symm_toLinearEquiv]
  simp [lineCoord, Module.Basis.equivFun_symm_apply]

theorem lineCoord_apply_smul (c : 𝕜) : lineCoord hF hv (c • v) = c := by
  rw [← lineCoord_symm_apply hF hv, ContinuousLinearEquiv.apply_symm_apply]

@[simp]
theorem lineCoord_self : lineCoord hF hv v = 1 := by
  simpa using lineCoord_apply_smul hF hv (1 : 𝕜)

/-- Every vector of the line is its coordinate times `v`. -/
@[simp]
theorem lineCoord_smul_self (w : E b) : lineCoord hF hv w • v = w := by
  rw [← lineCoord_symm_apply hF hv, ContinuousLinearEquiv.symm_apply_apply]

theorem lineCoord_eq_iff {w : E b} {c : 𝕜} : lineCoord hF hv w = c ↔ w = c • v := by
  rw [← lineCoord_symm_apply hF hv, ContinuousLinearEquiv.eq_symm_apply]

end Fibre

/-- **The coordinate along a nowhere-vanishing section is continuous.** If `s` is a continuous
section of a line bundle vanishing nowhere, the coordinate `v ↦ c` of `v = c • s(π v)` is a
continuous function on the total space. -/
theorem continuous_lineCoord {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' F b (s b))
    (hs₀ : ∀ b, s b ≠ 0) :
    Continuous fun v : TotalSpace F E ↦ lineCoord hF (hs₀ v.proj) v.snd := by
  have hφ : Continuous fun v : TotalSpace F E ↦ TotalSpace.mk' F v.proj (s v.proj) :=
    hs.comp (FiberBundle.continuous_proj F E)
  refine continuous_iff_continuousAt.2 fun v₀ ↦
    continuousAt_of_eventually_eq_smul hφ.continuousAt continuousAt_id
      (Filter.Eventually.of_forall fun v ↦ ?_) (hs₀ v₀.proj)
  simp only [TotalSpace.mk', lineCoord_smul_self, id]

include hF in
/-- Wherever a section `τ` of a line bundle does not vanish, every section is a multiple of `τ`. No
continuity is assumed. -/
theorem exists_forall_eq_smul (σ τ : ∀ b, E b) :
    ∃ c : B → 𝕜, ∀ b, τ b ≠ 0 → σ b = c b • τ b := by
  choose! c hc using fun b (hb : τ b ≠ 0) ↦
    (⟨lineCoord hF hb (σ b), (lineCoord_smul_self hF hb _).symm⟩ : ∃ c : 𝕜, σ b = c • τ b)
  exact ⟨c, hc⟩

include hF in
/-- **The transition between two local frames of a line bundle.** If `τ` is a local frame near
`b₀`, continuous and vanishing nowhere, then near `b₀` every section `σ` is `c • τ` for a scalar
function `c` that is continuous wherever `σ` is continuous and nonzero wherever `σ` is nonzero. -/
theorem exists_eventually_eq_smul_and_continuousAt {σ τ : ∀ b, E b} {b₀ : B}
    (hτ : ∀ᶠ b in 𝓝 b₀, ContinuousAt (fun b ↦ TotalSpace.mk' F b (τ b)) b ∧ τ b ≠ 0) :
    ∃ c : B → 𝕜, ∀ᶠ b in 𝓝 b₀, σ b = c b • τ b ∧
      (ContinuousAt (fun b ↦ TotalSpace.mk' F b (σ b)) b → ContinuousAt c b) ∧
      (σ b ≠ 0 → c b ≠ 0) := by
  obtain ⟨c, hc₁⟩ := exists_forall_eq_smul hF σ τ
  have hc : ∀ᶠ b in 𝓝 b₀, σ b = c b • τ b := hτ.mono fun b hb ↦ hc₁ b hb.2
  refine ⟨c, ?_⟩
  filter_upwards [hτ, hc.eventually_nhds] with b ⟨hτc, hτ₀⟩ hcb
  refine ⟨hcb.self_of_nhds, fun hσc ↦ continuousAt_of_eventually_eq_smul
    (φ := fun b ↦ TotalSpace.mk' F b (τ b)) hτc hσc (hcb.mono fun b hb ↦ by simp [← hb]) hτ₀,
    fun hσ₀ hc₀ ↦ hσ₀ (by rw [hcb.self_of_nhds, hc₀, zero_smul])⟩

end LineCoord

variable [TopologicalSpace (TotalSpace 𝕜 E)] [FiberBundle 𝕜 E] [VectorBundle 𝕜 𝕜 E]

variable {s : ∀ b, E b} (hs : Continuous fun b ↦ TotalSpace.mk' 𝕜 b (s b)) (hs₀ : ∀ b, s b ≠ 0)
include hs

/-- **A nowhere-vanishing section trivializes a line bundle.** A continuous section `s` of a vector
bundle with model fibre `𝕜` that vanishes nowhere gives a linear trivialization over the whole base,
sending `c • s b` to `(b, c)`: its inverse is `(b, c) ↦ c • s b`
(`TauCeti.VectorBundle.sectionTrivialization_symm_apply`). -/
def sectionTrivialization : Trivialization 𝕜 (π 𝕜 E) where
  toFun v := (v.proj, lineCoord (Module.finrank_self 𝕜) (hs₀ v.proj) v.snd)
  invFun q := ⟨q.1, q.2 • s q.1⟩
  source := univ
  target := univ
  map_source' _ _ := mem_univ _
  map_target' _ _ := mem_univ _
  left_inv' v _ := by simp
  right_inv' q _ := by simp
  open_source := isOpen_univ
  open_target := isOpen_univ
  continuousOn_toFun :=
    ((FiberBundle.continuous_proj 𝕜 E).prodMk
      (continuous_lineCoord (Module.finrank_self 𝕜) hs hs₀)).continuousOn
  continuousOn_invFun := (continuous_snd.smul_totalSpace (hs.comp continuous_fst)).continuousOn
  baseSet := univ
  open_baseSet := isOpen_univ
  source_eq := by simp
  target_eq := by simp
  proj_toFun _ _ := rfl

@[simp]
theorem sectionTrivialization_baseSet : (sectionTrivialization hs hs₀).baseSet = univ :=
  (rfl)

@[simp]
theorem sectionTrivialization_apply (v : TotalSpace 𝕜 E) :
    sectionTrivialization hs hs₀ v =
      (v.proj, lineCoord (Module.finrank_self 𝕜) (hs₀ v.proj) v.snd) :=
  (rfl)

instance isLinear_sectionTrivialization : (sectionTrivialization hs hs₀).IsLinear 𝕜 :=
  ⟨fun b _ ↦ (lineCoord (Module.finrank_self 𝕜) (hs₀ b)).toLinearEquiv.toLinearMap.isLinear⟩

@[simp]
theorem sectionTrivialization_symm_apply (b : B) (c : 𝕜) :
    (sectionTrivialization hs hs₀).symm b c = c • s b := by
  simpa [lineCoord_apply_smul] using
    (sectionTrivialization hs hs₀).symm_apply_apply_mk (mem_univ b) (c • s b)

omit hs in
/-- **Line bundles with a nowhere-vanishing section are trivial.** A vector bundle with model fibre
`𝕜` has a linear trivialization over the whole base exactly when it has a continuous section that
vanishes nowhere. -/
theorem exists_trivialization_baseSet_eq_univ_iff_exists_continuous_forall_ne_zero :
    (∃ e : Trivialization 𝕜 (π 𝕜 E), e.IsLinear 𝕜 ∧ e.baseSet = univ) ↔
      ∃ s : ∀ b, E b, (Continuous fun b ↦ TotalSpace.mk' 𝕜 b (s b)) ∧ ∀ b, s b ≠ 0 :=
  ⟨fun ⟨e, _, hbase⟩ ↦ e.exists_continuous_forall_ne_zero_of_baseSet_eq_univ 𝕜 hbase,
    fun ⟨_, hs, hs₀⟩ ↦ ⟨sectionTrivialization hs hs₀, inferInstance, rfl⟩⟩

end TauCeti.VectorBundle

namespace TauCeti.VectorBundle

variable (𝕜 : Type*) {B F : Type*} {E : B → Type*} [NontriviallyNormedField 𝕜]
  [TopologicalSpace B] [LocallyCompactSpace B]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [ProperSpace F]
  [∀ b, AddCommMonoid (E b)] [∀ b, Module 𝕜 (E b)] [∀ b, TopologicalSpace (E b)]
  [TopologicalSpace (TotalSpace F E)] [FiberBundle F E] [VectorBundle 𝕜 F E]

/-- Near every point of a locally compact base, the nonzero vectors of a vector bundle with proper
model fibre are, up to nonzero scalars, elements of a compact set of nonzero vectors: the vectors
of norm between `1 / ‖c‖` and `1` in the coordinates of the trivialization at the point, over a
compact neighbourhood, where `c` is a scalar with `1 < ‖c‖`. -/
theorem exists_isCompact_forall_smul_mem (x₀ : B) :
    ∃ Z : Set (TotalSpace F E), IsCompact Z ∧ (∀ v ∈ Z, v.snd ≠ 0) ∧
      ∀ᶠ x in 𝓝 x₀, ∀ v : E x, v ≠ 0 → ∃ r : 𝕜, r ≠ 0 ∧ (⟨x, r • v⟩ : TotalSpace F E) ∈ Z := by
  let e := trivializationAt F E x₀
  obtain ⟨K, hK, hKe, hKc⟩ := local_compact_nhds
    (e.open_baseSet.mem_nhds (FiberBundle.mem_baseSet_trivializationAt' x₀))
  have hlin {x : B} (hx : x ∈ e.baseSet) : IsLinearMap 𝕜 fun v : E x ↦ (e ⟨x, v⟩).2 :=
    e.linear 𝕜 hx
  obtain ⟨c, hc⟩ := NormedField.exists_one_lt_norm 𝕜
  have hc0 : 0 < 1 / ‖c‖ := one_div_pos.2 (zero_lt_one.trans hc)
  refine ⟨e.toOpenPartialHomeomorph.symm ''
      (K ×ˢ (Metric.closedBall (0 : F) 1 ∩ {w | 1 / ‖c‖ ≤ ‖w‖})),
    (hKc.prod ((isCompact_closedBall 0 1).inter_right
      (isClosed_le continuous_const continuous_norm))).image_of_continuousOn
      (e.toOpenPartialHomeomorph.continuousOn_symm.mono fun p hp ↦ e.mem_target.2 (hKe hp.1)),
    ?_, Filter.mem_of_superset hK fun x hx v hv0 ↦ ?_⟩
  · rintro _ ⟨⟨x, w⟩, ⟨hx, -, hw⟩, rfl⟩
    rw [← e.mk_symm (hKe hx) w]
    intro h0
    have h1 : (e ⟨x, e.symm x w⟩).2 = w := by rw [e.apply_mk_symm (hKe hx)]
    rw [show e.symm x w = 0 from h0, (hlin (hKe hx)).map_zero] at h1
    rw [← h1, Set.mem_ofPred_eq, norm_zero] at hw
    exact hw.not_gt hc0
  · -- Rescale `v` in the coordinates of `e`.
    have hxe := hKe hx
    have hw : (e ⟨x, v⟩).2 ≠ 0 := fun hw ↦ hv0 ((e.linearEquivAt 𝕜 x hxe).map_eq_zero_iff.1 hw)
    obtain ⟨d, hd, hd1, hdc, -⟩ := rescale_to_shell hc zero_lt_one hw
    refine ⟨d, hd, e ⟨x, d • v⟩, ⟨?_, ?_⟩, ?_⟩
    · rwa [e.coe_fst' hxe]
    · rw [(hlin hxe).map_smul]
      exact ⟨mem_closedBall_zero_iff.2 hd1.le, hdc⟩
    · exact e.toOpenPartialHomeomorph.left_inv (e.mem_source.2 hxe)

end TauCeti.VectorBundle
