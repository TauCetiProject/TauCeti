/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.Module.LocallyConvex
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.Topology.Algebra.Group.LocallyConstant.CompactSupport
import Mathlib.Topology.LocallyConstant.Algebra
import TauCeti.Algebra.Group.Subgroup.Pointwise
import TauCeti.Topology.Algebra.Group.LocallyConstant
import TauCeti.Topology.Algebra.Group.OpenSubgroup.Basic

/-!
# Functions with prescribed support and two-sided level

Let `G` be a group, `V` an `R`-module, `C ⊆ G` a set and `J` a subgroup of `G`. This file studies
the module `TauCeti.biInvariantSupportedIn R V C J` of the functions `φ : G → V` that vanish
outside `C` and satisfy `φ (u * h) = φ h = φ (h * u)` for `u ∈ J`. If `V` has a topology, the module
carries the topology of pointwise convergence, as a subspace of `G → V`.

For a topological group `G`, compact sets `C` and open subgroups `J`, these modules exhaust the
locally constant functions `G → V` with compact support
(`TauCeti.exists_mem_biInvariantSupportedIn_iff`). They are the pieces with a fixed support and a
fixed level from which one builds the topologies of spaces of test functions on a product of a Lie
group and a locally profinite group, where `V` is a space of functions on the Lie group.

For `C` compact and `J` open, a function in the module is determined by its values at finitely many
points, which do not depend on the function. So the topology is that of a finite power of `V`
(`TauCeti.biInvariantSupportedIn.exists_finset_isInducing`), and the function is a combination, with
these values as coefficients, of indicators of cosets of `J`
(`TauCeti.biInvariantSupportedIn.exists_finset_forall_apply_eq_sum`).

## Main definitions

* `TauCeti.biInvariantSupportedIn R V C J`: the functions `G → V` that vanish outside `C` and are
  invariant under left and right translation by `J`.
* `TauCeti.biInvariantSupportedIn.toCompactlySupported`: for `C` compact and `J` open, these
  functions as elements of `C_c^∞(G, V)`.

## Main results

* `TauCeti.isClosed_biInvariantSupportedIn`: the module is closed in `G → V`; hence it is complete
  if `V` is.
* `TauCeti.biInvariantSupportedIn.comp_mul_right_mem`,
  `TauCeti.biInvariantSupportedIn.comp_mul_left_mem`,
  `TauCeti.biInvariantSupportedIn.comp_inv_mem`: the effect of translations and inversion on
  supports and levels.
* `TauCeti.biInvariantSupportedIn.metrizableSpace`: for `C` compact and `J` open, the module is
  metrizable if `V` is.
* `TauCeti.exists_isCompact_openSubgroup_of_ne_zero`: a topological group with a nonzero locally
  constant function of compact support has a compact open subgroup.

## References

* J. Bernstein, *Representations of p-adic groups*, Harvard lectures 1992, written by
  K. Rumelhart, Chapter I, §1.2.
-/

public section

open Function LocallyConstant Set Topology
open scoped Pointwise

namespace TauCeti

variable {G R V : Type*} [Group G] [Semiring R] [AddCommMonoid V] [Module R V]

variable (R V) in
/-- The functions `G → V` that vanish outside the set `C` and are invariant under left and right
translation by the subgroup `J`, an `R`-submodule of `G → V`. For a topological module `V` it
carries the topology of pointwise convergence. -/
def biInvariantSupportedIn (C : Set G) (J : Subgroup G) : Submodule R (G → V) where
  carrier := {φ | (∀ h ∉ C, φ h = 0) ∧ ∀ u ∈ J, ∀ h, φ (u * h) = φ h ∧ φ (h * u) = φ h}
  add_mem' hφ hψ := ⟨fun h hh ↦ by simp [hφ.1 h hh, hψ.1 h hh], fun u hu h ↦ by
    simp [(hφ.2 u hu h).1, (hφ.2 u hu h).2, (hψ.2 u hu h).1, (hψ.2 u hu h).2]⟩
  zero_mem' := by simp
  smul_mem' c φ hφ := ⟨fun h hh ↦ by simp [hφ.1 h hh], fun u hu h ↦ by
    simp [(hφ.2 u hu h).1, (hφ.2 u hu h).2]⟩

variable {C C' : Set G} {J J' : Subgroup G} {φ : G → V}

theorem mem_biInvariantSupportedIn :
    φ ∈ biInvariantSupportedIn R V C J ↔
      (∀ h ∉ C, φ h = 0) ∧ ∀ u ∈ J, ∀ h, φ (u * h) = φ h ∧ φ (h * u) = φ h :=
  Iff.rfl

/-- A larger support and a smaller level give a larger module. All these modules carry the topology
of pointwise convergence, so this inclusion is a topological embedding. -/
theorem biInvariantSupportedIn_mono (hC : C ⊆ C') (hJ : J' ≤ J) :
    biInvariantSupportedIn R V C J ≤ biInvariantSupportedIn R V C' J' :=
  fun _ hφ ↦ ⟨fun h hh ↦ hφ.1 h (notMem_subset hC hh), fun u hu ↦ hφ.2 u (hJ hu)⟩

namespace biInvariantSupportedIn

/-! ### Supports and levels -/

/-- A map that preserves zero, applied to all values, preserves supports and levels. -/
theorem comp_mem {S W : Type*} [Semiring S] [AddCommMonoid W] [Module S W]
    (hφ : φ ∈ biInvariantSupportedIn R V C J) {T : V → W} (hT : T 0 = 0) :
    T ∘ φ ∈ biInvariantSupportedIn S W C J := by
  rw [mem_biInvariantSupportedIn] at hφ ⊢
  exact ⟨fun h hh ↦ by rw [comp_apply, hφ.1 h hh, hT], fun u hu h ↦ by
    simp only [comp_apply, (hφ.2 u hu h).1, (hφ.2 u hu h).2, and_self]⟩

/-- Right translation by `y` maps the functions of support `C` and level `J` to functions of support
`C y⁻¹` and level `J ∩ y J y⁻¹`. -/
theorem comp_mul_right_mem (hφ : φ ∈ biInvariantSupportedIn R V C J) (y : G) :
    (fun h ↦ φ (h * y)) ∈
      biInvariantSupportedIn R V ((· * y⁻¹) '' C) (J ⊓ MulAut.conj y • J) := by
  rw [mem_biInvariantSupportedIn] at hφ ⊢
  refine ⟨fun h hh ↦ hφ.1 _ fun hmem ↦ hh ⟨_, hmem, by simp⟩, fun u hu h ↦ ⟨?_, ?_⟩⟩
  · rw [mul_assoc, (hφ.2 u hu.1 _).1]
  · have hu' : y⁻¹ * u * y ∈ J := (mem_conj_smul y J u).1 hu.2
    simpa [mul_assoc] using (hφ.2 _ hu' (h * y)).2

/-- Left translation by `y` maps the functions of support `C` and level `J` to functions of support
`y C` and level `J ∩ y J y⁻¹`. -/
theorem comp_mul_left_mem (hφ : φ ∈ biInvariantSupportedIn R V C J) (y : G) :
    (fun h ↦ φ (y⁻¹ * h)) ∈
      biInvariantSupportedIn R V ((y * ·) '' C) (J ⊓ MulAut.conj y • J) := by
  rw [mem_biInvariantSupportedIn] at hφ ⊢
  refine ⟨fun h hh ↦ hφ.1 _ fun hmem ↦ hh ⟨_, hmem, by simp⟩, fun u hu h ↦ ⟨?_, ?_⟩⟩
  · have hu' : y⁻¹ * u * y ∈ J := (mem_conj_smul y J u).1 hu.2
    simpa [mul_assoc] using (hφ.2 _ hu' (y⁻¹ * h)).1
  · rw [← mul_assoc, (hφ.2 u hu.1 _).2]

/-- Inversion maps the functions of support `C` and level `J` to functions of support `C⁻¹` and
level `J`. -/
theorem comp_inv_mem (hφ : φ ∈ biInvariantSupportedIn R V C J) :
    (fun h ↦ φ h⁻¹) ∈ biInvariantSupportedIn R V C⁻¹ J := by
  rw [mem_biInvariantSupportedIn] at hφ ⊢
  exact ⟨fun h hh ↦ hφ.1 _ hh, fun u hu h ↦ by
    simp only [mul_inv_rev, (hφ.2 _ (inv_mem hu) h⁻¹).1, (hφ.2 _ (inv_mem hu) h⁻¹).2, and_self]⟩

end biInvariantSupportedIn

/-! ### Locally constant functions with compact support -/

section LocallyConstant

variable [TopologicalSpace G]

section SeparatelyContinuousMul

variable [SeparatelyContinuousMul G]

/-- A function with an open level is locally constant. -/
theorem isLocallyConstant_of_mem_biInvariantSupportedIn (hJ : IsOpen (J : Set G))
    (hφ : φ ∈ biInvariantSupportedIn R V C J) : IsLocallyConstant φ :=
  isLocallyConstant_of_le_rightTranslationStabilizer hJ fun u hu ↦
    mem_rightTranslationStabilizer.2 fun h ↦ (hφ.2 u hu h).2

/-- A function with an open level that vanishes outside a compact set has compact support. -/
theorem hasCompactSupport_of_mem_biInvariantSupportedIn (hC : IsCompact C)
    (hJ : IsOpen (J : Set G)) (hφ : φ ∈ biInvariantSupportedIn R V C J) : HasCompactSupport φ :=
  (isLocallyConstant_of_mem_biInvariantSupportedIn hJ hφ).hasCompactSupport_of_support_subset hC
    fun h hh ↦ by_contra fun hC ↦ hh (hφ.1 h hC)

/-- For `C` compact and `J` open, a function supported in `C` and of level `J` as a locally constant
function with compact support. -/
def biInvariantSupportedIn.toCompactlySupported (hC : IsCompact C) (hJ : IsOpen (J : Set G)) :
    biInvariantSupportedIn R V C J →ₗ[R] compactlySupported R G V where
  toFun φ := ⟨⟨φ.val, isLocallyConstant_of_mem_biInvariantSupportedIn hJ φ.property⟩,
    mem_compactlySupported.2 (hasCompactSupport_of_mem_biInvariantSupportedIn hC hJ φ.property)⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem biInvariantSupportedIn.toCompactlySupported_apply (hC : IsCompact C)
    (hJ : IsOpen (J : Set G)) (φ : biInvariantSupportedIn R V C J) (h : G) :
    (toCompactlySupported hC hJ φ : LocallyConstant G V) h = φ.val h :=
  (rfl)

end SeparatelyContinuousMul

/-- **The locally constant functions with compact support** `G → V` are the functions with some
compact support and some open two-sided level. -/
theorem exists_mem_biInvariantSupportedIn_iff [IsTopologicalGroup G] :
    (∃ (C : TopologicalSpace.Compacts G) (J : OpenSubgroup G),
      φ ∈ biInvariantSupportedIn R V (C : Set G) (J : Subgroup G)) ↔
      IsLocallyConstant φ ∧ HasCompactSupport φ := by
  constructor
  · rintro ⟨C, J, hφ⟩
    exact ⟨isLocallyConstant_of_mem_biInvariantSupportedIn J.isOpen hφ,
      hasCompactSupport_of_mem_biInvariantSupportedIn C.isCompact J.isOpen hφ⟩
  · rintro ⟨hlc, hc⟩
    obtain ⟨J, hJ⟩ := LocallyConstant.exists_openSubgroup_forall_mul_eq (f := ⟨φ, hlc⟩) hc
    exact ⟨⟨tsupport φ, hc⟩, J, fun h hh ↦ image_eq_zero_of_notMem_tsupport hh, hJ⟩

/-- A topological group with a nonzero locally constant function of compact support has a
compact open subgroup. -/
theorem exists_isCompact_openSubgroup_of_ne_zero [IsTopologicalGroup G]
    {f : compactlySupported R G V} (hf : f ≠ 0) : ∃ J : OpenSubgroup G, IsCompact (J : Set G) := by
  obtain ⟨C, J, hC, hJ⟩ := (exists_mem_biInvariantSupportedIn_iff (R := R)).2
    ⟨(f : LocallyConstant G V).isLocallyConstant, mem_compactlySupported.1 f.property⟩
  obtain ⟨s, hs⟩ : ∃ s, (f : LocallyConstant G V) s ≠ 0 := by
    contrapose! hf
    exact Subtype.ext (LocallyConstant.ext hf)
  -- The function does not vanish on the coset `s J`, which is therefore contained in `C`.
  refine ⟨J, (C.isCompact.image (continuous_const_mul s⁻¹)).of_isClosed_subset J.isClosed
    fun u hu ↦ ⟨s * u, by_contra fun h ↦ hs ?_, by simp⟩⟩
  exact (hJ u hu s).2.symm.trans (hC _ h)

namespace biInvariantSupportedIn

variable [SeparatelyContinuousMul G]

variable (R V) in
/-- **Finitely many values suffice.** For `C` compact and `J` open, there are finitely many points
such that at every point of `G`, either all functions supported in `C` and of level `J` vanish, or
they all have the same value as at one of the chosen points. -/
theorem exists_finset_forall_apply_eq (hC : IsCompact C) (hJ : IsOpen (J : Set G)) :
    ∃ t : Finset G, ∀ h, (∀ φ ∈ biInvariantSupportedIn R V C J, φ h = 0) ∨
      ∃ s ∈ t, ∀ φ ∈ biInvariantSupportedIn R V C J, φ h = φ s := by
  obtain ⟨t, -, ht⟩ := hC.elim_nhds_subcover (fun s ↦ (s⁻¹ * ·) ⁻¹' (J : Set G)) fun s _ ↦
    (hJ.preimage (continuous_const_mul s⁻¹)).mem_nhds (by simp)
  refine ⟨t, fun h ↦ ?_⟩
  by_cases hh : h ∈ C
  · obtain ⟨s, hs, hsh⟩ := mem_iUnion₂.1 (ht hh)
    exact .inr ⟨s, hs, fun φ hφ ↦ by simpa using (hφ.2 _ hsh s).2⟩
  · exact .inl fun φ hφ ↦ hφ.1 h hh

variable (R V) in
/-- **Expansion in indicators of cosets.** For `C` compact and `J` open, every function `φ`
supported in `C` and of level `J` is the combination `∑ s ∈ t, φ s • e s` of finitely many locally
constant functions `e s` with compact support, which do not depend on `φ`. -/
theorem exists_finset_forall_apply_eq_sum (hC : IsCompact C) (hJ : IsOpen (J : Set G)) :
    ∃ (t : Finset G) (e : G → compactlySupported R G R),
      ∀ φ ∈ biInvariantSupportedIn R V C J, ∀ h,
        φ h = ∑ s ∈ t, (e s : LocallyConstant G R) h • φ s := by
  classical
  let W : OpenSubgroup G := ⟨J, hJ⟩
  have hclopen (s : G) : IsClopen (s • (J : Set G)) := ⟨W.isClosed.smul s, hJ.smul s⟩
  -- `t` represents the cosets of `J` that meet `C`, and `e s` is the indicator of `s J` if this
  -- coset is contained in `C`. For the other cosets `φ s = 0`.
  let e (s : G) : compactlySupported R G R :=
    if hs : s • (J : Set G) ⊆ C then
      ⟨charFn R (hclopen s), mem_compactlySupported.2 <|
        .intro' (hC.of_isClosed_subset (hclopen s).isClosed hs) (hclopen s).isClosed
          fun h hh ↦ by simp [coe_charFn, hh]⟩
    else 0
  refine ⟨(hC.finite_image_mk W).toFinset.image Quotient.out, e, fun φ hφ h ↦ ?_⟩
  have he (s : G) : (e s : LocallyConstant G R) h • φ s = if s⁻¹ * h ∈ J then φ h else 0 := by
    split_ifs with hsh
    · have hφs : φ h = φ s := by simpa using (hφ.2 _ hsh s).2
      by_cases hs : s • (J : Set G) ⊆ C
      · simp [e, hs, hφs, coe_charFn, mem_smul_set_iff_inv_smul_mem, hsh]
      · obtain ⟨_, ⟨u, hu, rfl⟩, huC⟩ := not_subset.1 hs
        have h0 : φ s = 0 := (hφ.2 u hu s).2.symm.trans (hφ.1 _ huC)
        rw [hφs, h0, smul_zero]
    · by_cases hs : s • (J : Set G) ⊆ C
      · simp [e, hs, coe_charFn, mem_smul_set_iff_inv_smul_mem, hsh]
      · simp [e, hs]
  simp only [he]
  by_cases h0 : φ h = 0
  · simp [h0]
  have hhC : h ∈ C := by_contra fun hh ↦ h0 (hφ.1 h hh)
  have hout (s : G ⧸ J) : s.out⁻¹ * h ∈ J ↔ s = h := by
    rw [← QuotientGroup.eq, QuotientGroup.out_eq']
  rw [Finset.sum_image fun _ _ _ _ hst ↦ Quotient.out_injective hst]
  simp only [hout]
  rw [Finset.sum_ite_eq', ite_eq_left]
  exact (Set.Finite.mem_toFinset _).2 (mem_image_of_mem _ hhC)

end biInvariantSupportedIn

end LocallyConstant

/-! ### The topology of pointwise convergence -/

section Topology

variable [TopologicalSpace V]

/-- **The module is closed** in the space of all functions `G → V`. -/
theorem isClosed_biInvariantSupportedIn [T2Space V] (C : Set G) (J : Subgroup G) :
    IsClosed (biInvariantSupportedIn R V C J : Set (G → V)) := by
  have h : (biInvariantSupportedIn R V C J : Set (G → V)) =
      (⋂ h ∈ Cᶜ, {φ | φ h = 0}) ∩
        ⋂ u ∈ J, ⋂ h, {φ | φ (u * h) = φ h} ∩ {φ | φ (h * u) = φ h} := by
    ext φ
    simp [mem_biInvariantSupportedIn]
  rw [h]
  exact (isClosed_biInter fun h _ ↦ isClosed_eq (continuous_apply h) continuous_const).inter <|
    isClosed_biInter fun u _ ↦ isClosed_iInter fun h ↦
      (isClosed_eq (continuous_apply (u * h)) (continuous_apply h)).inter
        (isClosed_eq (continuous_apply (h * u)) (continuous_apply h))

namespace biInvariantSupportedIn

/-- For `C` compact and `J` open, the topology is induced by evaluation at finitely many points. -/
theorem exists_finset_isInducing [TopologicalSpace G] [SeparatelyContinuousMul G]
    (hC : IsCompact C) (hJ : IsOpen (J : Set G)) :
    ∃ t : Finset G, IsInducing fun (φ : biInvariantSupportedIn R V C J) (s : t) ↦ φ.val s := by
  obtain ⟨t, ht⟩ := exists_finset_forall_apply_eq R V hC hJ
  refine ⟨t, ⟨le_antisymm (continuous_iff_le_induced.1 <| continuous_pi fun s ↦
    (continuous_apply (s : G)).comp continuous_subtypeVal) ?_⟩⟩
  let f (φ : biInvariantSupportedIn R V C J) (s : t) : V := φ.val s
  let := TopologicalSpace.induced f inferInstance
  refine continuous_iff_le_induced.1 (continuous_pi fun h ↦ ?_)
  obtain h0 | ⟨s, hs, hsh⟩ := ht h
  · exact continuous_const.congr fun φ : biInvariantSupportedIn R V C J ↦ (h0 φ.val φ.property).symm
  · exact ((continuous_apply (⟨s, hs⟩ : t)).comp (continuous_induced_dom (f := f))).congr
      fun φ ↦ (hsh φ.val φ.property).symm

/-- For `C` compact and `J` open, the module is first countable if `V` is. -/
theorem firstCountableTopology [FirstCountableTopology V] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (hC : IsCompact C) (hJ : IsOpen (J : Set G)) :
    FirstCountableTopology (biInvariantSupportedIn R V C J) :=
  have ⟨_, ht⟩ := exists_finset_isInducing (R := R) (V := V) hC hJ
  ht.firstCountableTopology

/-- For `C` compact and `J` open, the module is metrizable if `V` is. -/
theorem metrizableSpace [TopologicalSpace.MetrizableSpace V] [TopologicalSpace G]
    [SeparatelyContinuousMul G] (hC : IsCompact C) (hJ : IsOpen (J : Set G)) :
    TopologicalSpace.MetrizableSpace (biInvariantSupportedIn R V C J) :=
  have ⟨_, ht⟩ := exists_finset_isInducing (R := R) (V := V) hC hJ
  ht.isEmbedding.metrizableSpace

/-- If `V` is locally convex, so is the module. -/
instance instLocallyConvexSpace {𝕜 : Type*} [Semiring 𝕜] [PartialOrder 𝕜] [SMul 𝕜 R] [Module 𝕜 V]
    [IsScalarTower 𝕜 R V] [LocallyConvexSpace 𝕜 V] :
    LocallyConvexSpace 𝕜 (biInvariantSupportedIn R V C J) :=
  .induced ((biInvariantSupportedIn R V C J).subtype.restrictScalars 𝕜)

end biInvariantSupportedIn

end Topology

/-- If `V` is complete and Hausdorff, the module is complete. -/
instance biInvariantSupportedIn.instCompleteSpace [UniformSpace V] [T2Space V] [CompleteSpace V] :
    CompleteSpace (biInvariantSupportedIn R V C J) :=
  (isClosed_biInvariantSupportedIn C J).isComplete.completeSpace_coe

end TauCeti
