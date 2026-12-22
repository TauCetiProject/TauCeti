/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.DeformationSpace.Basic
import Mathlib.Topology.LocalAtTarget
import TauCeti.Topology.Algebra.GroupAction.Quotient
import TauCeti.Topology.Algebra.ProperAction.Basic
import TauCeti.Topology.Constructions.Pi

/-!
# The finite quotient of a deformation support

For `I ⊆ J ⊆ B`, the support `Z_K` in the deformation space consists of triples `(0, t, x)`
over zeros of the Kuranishi map on `X_J`. Its quotient by `Γ_B` remembers only the parameters
on `I` and the base point `y` under `x`. The parameter faces that occur depend on `y`: writing
`S` for the indices of the strictly positive parameters, the precise condition is
`y ∈ K ∩ (V_S ∩ V_J)`. In particular the part with all parameters positive is the product of
the open orthant with `K ∩ (V_I ∩ V_J)`.

`Core.deformationSupportProj` is an open quotient map to this locus, proper with finite fibres,
as needed for finite quotient descent in compactly supported Čech cohomology. No freeness is
required: even the whole factor indexed by `B ∖ J` acts trivially on the support.
`Core.deformationSupportQuotientHomeomorph` uses `IsQuotientMap.orbitRelQuotientHomeomorph`
to identify the orbit space with this locus.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), Definition 4.2.1 and Lemmas 4.3.1–4.3.2.
-/

public section

open Set Topology

namespace TauCeti.ImplicitAtlas

variable {A : Type*}

/-- Restricting parameters to a set containing all positive indices preserves the positive set. -/
@[simp]
theorem positiveIndices_restrict₂ {I B : Finset A} (hIB : I ⊆ B) {t : B → ℝ}
    (ht : positiveIndices t ⊆ I) :
    positiveIndices (Finset.restrict₂ (π := fun _ ↦ ℝ) hIB t) = positiveIndices t := by
  ext α
  refine ⟨fun h ↦ ?_, fun h ↦ mem_positiveIndices.2 ⟨ht h, ?_⟩⟩
  · obtain ⟨hi, hpos⟩ := mem_positiveIndices.1 h
    exact mem_positiveIndices.2 ⟨hIB hi, hpos⟩
  · obtain ⟨_, hpos⟩ := mem_positiveIndices.1 h
    exact hpos

namespace Core

variable [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type*} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type*} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] (𝒜 : ImplicitAtlas.Core Γ E ρ T act X)

/-- The parameter and footprint locus of the deformation support modulo isotropy. -/
def deformationSupportLocus (I J : Finset A) (K : Set X) : Set ((I → ℝ) × X) :=
  {p | (∀ α, 0 ≤ p.1 α) ∧ p.2 ∈ K ∩ (𝒜.footprint (positiveIndices p.1) ∩ 𝒜.footprint J)}

variable {𝒜} {I J B : Finset A}

section Locus

variable {K : Set X}

theorem mem_deformationSupportLocus {p : (I → ℝ) × X} :
    p ∈ 𝒜.deformationSupportLocus I J K ↔
      (∀ α, 0 ≤ p.1 α) ∧ p.2 ∈ K ∩ (𝒜.footprint (positiveIndices p.1) ∩ 𝒜.footprint J) :=
  Iff.rfl

/-- On the open orthant the footprint condition is independent of the parameters. -/
theorem deformationSupportLocus_inter_pos :
    𝒜.deformationSupportLocus I J K ∩ {p | ∀ α, 0 < p.1 α} =
      {t : I → ℝ | ∀ α, 0 < t α} ×ˢ (K ∩ (𝒜.footprint I ∩ 𝒜.footprint J)) := by
  ext ⟨t, y⟩
  simp only [mem_inter_iff, mem_deformationSupportLocus, mem_ofPred_eq, mem_prod]
  by_cases ht : ∀ α, 0 < t α
  · have hpos : positiveIndices t = I := by ext; simp [ht]
    have hnn : ∀ α, 0 ≤ t α := fun α ↦ (ht α).le
    rw [hpos, and_iff_right hnn, and_iff_left ht, and_iff_right ht]
  · simp only [ht, and_false, false_and]

end Locus

variable (𝒜) (hIJ : I ⊆ J) (hJB : J ⊆ B) (K : Set X)

/-- Over the support locus, replacing `y` by a lift to the zero set in `X_J` recovers the
support. The inverse extends the parameters by zero outside `I`. -/
private noncomputable def supportHomeomorph :
    𝒜.deformationSupport I hJB K ≃ₜ
      ↥(Prod.map (id : (I → ℝ) → _) (𝒜.baseHomeomorph ∘ 𝒜.footprintMap (Finset.empty_subset J))
        ⁻¹' 𝒜.deformationSupportLocus I J K) where
  toFun p := by
    have he := (mem_deformationSupport.1 p.property).1
    let x : kuranishiZeroSet 𝒜.kuranishi ∅ J :=
      ⟨_, mem_kuranishiZeroSet_empty_of_eq_zero p.val.property he⟩
    refine ⟨(Finset.restrict₂ (π := fun _ ↦ ℝ) (hIJ.trans hJB) p.val.val.2.1, x), ?_⟩
    obtain ⟨ht, htI, _, hSJ, _, hreg⟩ := mem_deformationSpace.1 p.val.property
    refine mem_deformationSupportLocus.2 ⟨fun _ ↦ ht _,
        (mem_deformationSupport_iff_of_eq_zero he).1 p.property, ?_,
        (𝒜.baseHomeomorph_footprintMap_mem_footprint_iff x).2
          (mem_regLocus_of_mem_deformationSpace p.val.property)⟩
    simp only [Prod.map_fst, id_eq, positiveIndices_restrict₂ _ (positiveIndices_subset htI)]
    exact (𝒜.baseHomeomorph_footprintMap_mem_footprint_iff_of_subset hSJ x).2 hreg
  invFun p := by
    obtain ⟨⟨t, x⟩, hp⟩ := p
    obtain ⟨ht, hK, hS, -⟩ := mem_deformationSupportLocus.1 hp
    let u := Finset.extendByZero₂ (π := fun _ ↦ ℝ) B t
    have hu : ∀ α : B, α.val ∉ I → u α = 0 :=
      fun α h ↦ Finset.extendByZero₂_of_notMem _ α h
    have hpos : positiveIndices t = positiveIndices u := by
      simpa only [u, Finset.restrict₂_extendByZero₂] using
        positiveIndices_restrict₂ (hIJ.trans hJB) (positiveIndices_subset hu)
    have hreg : 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset J) x) ∈
        𝒜.footprint (positiveIndices u) := hpos ▸ hS
    refine ⟨⟨(0, u, x.val), mem_deformationSpace_of_footprintMap_mem hIJ hJB
      (Finset.extendByZero₂_nonneg (π := fun _ ↦ ℝ) ht) hu (fun α ↦ ?_)
      ((𝒜.baseHomeomorph_footprintMap_mem_footprint_iff_of_subset
        ((positiveIndices_subset hu).trans hIJ) x).1 hreg)⟩,
      mem_deformationSupport.2 ⟨rfl, x.property, hK⟩⟩
    simp only [Pi.zero_apply, smul_zero]
    exact mem_kuranishiZeroSet.1 x.property α (Finset.notMem_empty _)
  left_inv p := Subtype.ext (Subtype.ext (Prod.ext (mem_deformationSupport.1 p.property).1.symm
    (Prod.ext (Finset.extendByZero₂_restrict₂ (π := fun _ ↦ ℝ) (hIJ.trans hJB)
      (mem_deformationSpace.1 p.val.property).2.1) rfl)))
  right_inv p := Subtype.ext (Prod.ext
    (Finset.restrict₂_extendByZero₂ (π := fun _ ↦ ℝ) (hIJ.trans hJB) p.val.1) rfl)
  continuous_toFun := by
    have hc : Continuous fun p : 𝒜.deformationSupport I hJB K ↦ p.val.val :=
      continuous_subtypeVal.comp continuous_subtypeVal
    exact (((Finset.continuous_restrict₂ (A := fun _ ↦ ℝ) (hIJ.trans hJB)).comp hc.snd.fst).prodMk
      (hc.snd.snd.subtype_mk _)).subtype_mk _
  continuous_invFun := by
    exact ((continuous_const.prodMk
      (((Finset.continuous_extendByZero₂ (π := fun _ ↦ ℝ) B).comp continuous_subtypeVal.fst).prodMk
        (continuous_subtypeVal.comp continuous_subtypeVal.snd))).subtype_mk _).subtype_mk _

/-- The projection of `Z_K` to its parameter and footprint locus, `(0,t,x) ↦ (t|_I, ψ_∅J(x))`. -/
noncomputable def deformationSupportProj :
    𝒜.deformationSupport I hJB K → 𝒜.deformationSupportLocus I J K :=
  (𝒜.deformationSupportLocus I J K).restrictPreimage
    (Prod.map id (𝒜.baseHomeomorph ∘ 𝒜.footprintMap (Finset.empty_subset J))) ∘
      supportHomeomorph 𝒜 hIJ hJB K

@[simp]
theorem val_deformationSupportProj (p : 𝒜.deformationSupport I hJB K) :
    (𝒜.deformationSupportProj hIJ hJB K p).val =
      (Finset.restrict₂ (π := fun _ ↦ ℝ) (hIJ.trans hJB) p.val.val.2.1,
        𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset J)
          ⟨_, mem_kuranishiZeroSet_empty_of_eq_zero p.val.property
            (mem_deformationSupport.1 p.property).1⟩)) :=
  (rfl)

/-- The projection is an open quotient map, even over an arbitrary subset of the base. -/
theorem isOpenQuotientMap_deformationSupportProj :
    IsOpenQuotientMap (𝒜.deformationSupportProj hIJ hJB K) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨⟨t, y⟩, hy⟩
    obtain ⟨x, -, rfl⟩ := 𝒜.mem_footprint.1 (mem_deformationSupportLocus.1 hy).2.2.2
    refine ⟨(supportHomeomorph 𝒜 hIJ hJB K).symm ⟨(t, x), hy⟩, ?_⟩
    rw [deformationSupportProj, Function.comp_apply, Homeomorph.apply_symm_apply]
    rfl
  · exact (continuous_id.prodMap (𝒜.baseHomeomorph.continuous.comp
      (𝒜.continuous_footprintMap _))).restrictPreimage.comp
        (supportHomeomorph 𝒜 hIJ hJB K).continuous
  · exact ((IsOpenMap.id.prodMap (𝒜.baseHomeomorph.isOpenMap.comp
      (𝒜.isOpenMap_footprintMap _))).restrictPreimage _).comp
        (supportHomeomorph 𝒜 hIJ hJB K).isOpenMap

/-! ### Fibres of the projection -/

/-- The restriction to `Z_K` of the action on the deformation space. -/
instance instMulActionDeformationSupport (I : Finset A) :
    MulAction ((α : B) → Γ α) (𝒜.deformationSupport I hJB K) :=
  SubMulAction.mulAction (⟨𝒜.deformationSupport I hJB K, fun g _ hp ↦ by
    rw [deformationSpace_smul_def, deformationAction_mem_deformationSupport_iff]
    exact hp⟩ : SubMulAction ((α : B) → Γ α) (𝒜.deformationSpace I hJB))

@[simp]
theorem val_smul_deformationSupport (g : (α : B) → Γ α) (p : 𝒜.deformationSupport I hJB K) :
    (g • p).val = g • p.val :=
  (rfl)

instance (I : Finset A) : ContinuousConstSMul ((α : B) → Γ α) (𝒜.deformationSupport I hJB K) :=
  IsInducing.subtypeVal.continuousConstSMul id fun {g p} ↦ val_smul_deformationSupport 𝒜 hJB K g p

/-- Isotropy changes the lift but not the parameter or base point. -/
@[simp]
theorem deformationSupportProj_smul (g : (α : B) → Γ α) (p : 𝒜.deformationSupport I hJB K) :
    𝒜.deformationSupportProj hIJ hJB K (g • p) = 𝒜.deformationSupportProj hIJ hJB K p := by
  apply Subtype.ext
  rw [val_deformationSupportProj, val_deformationSupportProj]
  refine Prod.ext ?_ (congrArg 𝒜.baseHomeomorph ?_)
  · simp only [val_smul_deformationSupport, deformationSpace_smul_def, val_deformationAction_apply]
  · rw [eq_comm, 𝒜.footprintMap_eq_footprintMap_iff]
    refine ⟨Finset.restrict₂ hJB g, Subsingleton.elim _ _, ?_⟩
    simp only [val_smul_deformationSupport, deformationSpace_smul_def, val_deformationAction_apply]

/-- The fibres of the projection are exactly the `Γ_B`-orbits, including at the parameter faces. -/
theorem deformationSupportProj_eq_iff_mem_orbit (p q : 𝒜.deformationSupport I hJB K) :
    𝒜.deformationSupportProj hIJ hJB K p = 𝒜.deformationSupportProj hIJ hJB K q ↔
      p ∈ MulAction.orbit ((α : B) → Γ α) q := by
  refine ⟨fun h ↦ ?_, fun ⟨g, hg⟩ ↦ hg ▸ 𝒜.deformationSupportProj_smul hIJ hJB K g q⟩
  have heq := congrArg Subtype.val h.symm
  rw [val_deformationSupportProj, val_deformationSupportProj, Prod.mk.injEq,
    𝒜.baseHomeomorph.injective.eq_iff, 𝒜.footprintMap_eq_footprintMap_iff] at heq
  obtain ⟨ht, g, -, hg⟩ := heq
  refine ⟨B.restrict (Function.updateFinset 1 J g), Subtype.ext (Subtype.ext ?_)⟩
  rw [val_smul_deformationSupport, deformationSpace_smul_def, val_deformationAction_apply]
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simp only [(mem_deformationSupport.1 p.property).1, (mem_deformationSupport.1 q.property).1,
      Pi.zero_apply, map_zero, Pi.zero_def]
  · apply_fun Finset.extendByZero₂ (π := fun _ ↦ ℝ) B at ht
    rwa [Finset.extendByZero₂_restrict₂ _ (mem_deformationSpace.1 q.val.property).2.1,
      Finset.extendByZero₂_restrict₂ _ (mem_deformationSpace.1 p.val.property).2.1] at ht
  · rw [← Function.comp_apply (f := Finset.restrict₂ hJB), Finset.restrict₂_comp_restrict,
      Function.restrict_updateFinset]
    exact hg

/-- The orbit space of the deformation support, with its quotient topology, is the parameter
and footprint locus with its subspace topology. -/
noncomputable def deformationSupportQuotientHomeomorph :
    MulAction.orbitRel.Quotient ((α : B) → Γ α) (𝒜.deformationSupport I hJB K) ≃ₜ
      𝒜.deformationSupportLocus I J K :=
  (𝒜.isOpenQuotientMap_deformationSupportProj hIJ hJB K).isQuotientMap.orbitRelQuotientHomeomorph
    (𝒜.deformationSupportProj_eq_iff_mem_orbit hIJ hJB K)

@[simp]
theorem deformationSupportQuotientHomeomorph_mk (p : 𝒜.deformationSupport I hJB K) :
    𝒜.deformationSupportQuotientHomeomorph hIJ hJB K (Quotient.mk _ p) =
      𝒜.deformationSupportProj hIJ hJB K p :=
  IsQuotientMap.orbitRelQuotientHomeomorph_mk _ _ p

@[simp]
theorem deformationSupportQuotientHomeomorph_symm_apply (p : 𝒜.deformationSupport I hJB K) :
    (𝒜.deformationSupportQuotientHomeomorph hIJ hJB K).symm
      (𝒜.deformationSupportProj hIJ hJB K p) = Quotient.mk _ p :=
  IsQuotientMap.orbitRelQuotientHomeomorph_symm_apply _ _ p

/-- The projection has finite fibres, without assuming that `K` is compact. -/
theorem finite_preimage_singleton_deformationSupportProj (y : 𝒜.deformationSupportLocus I J K) :
    (𝒜.deformationSupportProj hIJ hJB K ⁻¹' {y}).Finite := by
  obtain ⟨p, rfl⟩ := (𝒜.isOpenQuotientMap_deformationSupportProj hIJ hJB K).surjective y
  exact (Finite.finite_mulAction_orbit p).subset fun q hq ↦
    (𝒜.deformationSupportProj_eq_iff_mem_orbit hIJ hJB K q p).1 hq

/-- The projection is proper, so compact supports pull back to compact supports. -/
theorem isProperMap_deformationSupportProj : IsProperMap (𝒜.deformationSupportProj hIJ hJB K) := by
  let : TopologicalSpace ((α : B) → Γ α) := ⊥
  have : DiscreteTopology ((α : B) → Γ α) := ⟨rfl⟩
  have : ContinuousSMul ((α : B) → Γ α) (𝒜.deformationSupport I hJB K) :=
    ⟨continuous_prod_of_discrete_left.mpr continuous_const_smul⟩
  simpa only [Function.comp_def, deformationSupportQuotientHomeomorph_mk] using
    (𝒜.deformationSupportQuotientHomeomorph hIJ hJB K).isProperMap.comp
      MulAction.isProperMap_quotientMk_of_compactSpace

end Core

end TauCeti.ImplicitAtlas
