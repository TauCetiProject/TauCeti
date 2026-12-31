/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.RegularLift
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Topology.Sheaves.LocalPredicate

/-!
# The virtual orientation sheaf of a locally orientable implicit atlas

Let `𝒜` be a locally orientable implicit atlas on `X`. This file constructs its **virtual
orientation sheaf** `o_X` (Pardon, Definition 4.1.3), a sheaf of abelian groups on `X`
(`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationSheaf`).

The orientation lines `o_z(X_I) ⊗ o(E_I)^∨` at the zeros `z` of `s_I` in the regular loci of the
thickenings `X_I` are the fibres of sheaves on these zero sets, whose sections are the locally
represented families (`TauCeti.IsLocallyRepresentedAt`). Over a point `y` of `X`, the lines at all
its regular lifts are identified by the transitions, which gives the fibre
`TauCeti.ImplicitAtlas.virtualOrientationFiber` of `o_X`. A section of `o_X` over an open set `U` is
a family of elements of the fibres over `U` whose value in the line of `z`
(`TauCeti.ImplicitAtlas.sectionReading`), as `z` varies over the regular zeros of each `X_I`
over `U`, is a section of `o(X_I) ⊗ o(E_I)^∨`
(`TauCeti.ImplicitAtlas.IsLocallyRepresentedSection`). This is a local condition, so these families
form a sheaf.

The main result about the condition is that near a point `y` it need only be tested at one lift
of `y` (`TauCeti.ImplicitAtlas.IsLocallyOrientable.isLocallyRepresentedAt_sectionReading_iff`). For
lifts to `X_I` and `X_J` with `I ⊆ J` this is the local constancy of the transitions, since the
footprint maps are open; two arbitrary lifts are compared through a lift to `X_(I ∪ J)`.

The stalks of `o_X`, its local triviality and its uniqueness are in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Sheaf.Stalks`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases) and Definitions 4.1.1–4.1.3 (orientation lines, local orientability and the virtual
  orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Filter Module Opposite Set TopologicalSpace Topology

universe u

namespace TauCeti.ImplicitAtlas

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {d : ℤ}

/-- The points of `X_I` lying over an open subset `U` of `X`: the zeros of `s_I` in the regular
locus of `X_I` whose image in `X` lies in `U`. -/
@[expose] def regularZerosOver (𝒜 : ImplicitAtlas Γ E ρ T act X d) (I : Finset A) (U : Opens X) :
    Set (kuranishiZeroSet 𝒜.kuranishi ∅ I) :=
  {z | z.val ∈ 𝒜.regLocus I ∧ 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z) ∈ U}

variable {𝒜 : ImplicitAtlas Γ E ρ T act X d} {I J : Finset A} {U V : Opens X}

/-- Membership in `TauCeti.ImplicitAtlas.regularZerosOver`. -/
theorem mem_regularZerosOver {z : kuranishiZeroSet 𝒜.kuranishi ∅ I} :
    z ∈ 𝒜.regularZerosOver I U ↔ z.val ∈ 𝒜.regLocus I ∧
      𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z) ∈ U := Iff.rfl

/-- The regular zeros over `U` are open in `Z_∅I`. -/
theorem isOpen_regularZerosOver : IsOpen (𝒜.regularZerosOver I U) :=
  ((𝒜.isOpen_regLocus I).preimage continuous_subtypeVal).inter
    (U.isOpen.preimage (𝒜.baseHomeomorph.continuous.comp
      (𝒜.continuous_footprintMap (Finset.empty_subset I))))

/-- The regular zeros over a smaller open set are regular zeros over the larger one. -/
@[gcongr]
theorem regularZerosOver_mono (h : V ≤ U) :
    𝒜.regularZerosOver I V ⊆ 𝒜.regularZerosOver I U := fun _ hz ↦ ⟨hz.1, h hz.2⟩

/-- The image in `U` of a regular zero over `U`. -/
abbrev regularZerosOver.base (z : 𝒜.regularZerosOver I U) : U :=
  ⟨𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z), z.property.2⟩

/-- The map from the regular zeros over `U` to `U` is open. -/
theorem regularZerosOver.isOpenMap_base :
    IsOpenMap (regularZerosOver.base (𝒜 := 𝒜) (I := I) (U := U)) :=
  (𝒜.baseHomeomorph.isOpenMap.comp ((𝒜.isOpenMap_footprintMap (Finset.empty_subset I)).comp
    isOpen_regularZerosOver.isOpenMap_subtypeVal)).subtype_mk _

/-- The map from the regular zeros over `U` to `U` is continuous. -/
theorem regularZerosOver.continuous_base :
    Continuous (regularZerosOver.base (𝒜 := 𝒜) (I := I) (U := U)) :=
  (𝒜.baseHomeomorph.continuous.comp ((𝒜.continuous_footprintMap (Finset.empty_subset I)).comp
    continuous_subtypeVal)).subtype_mk _

/-- A regular zero over `U`, as a regular lift of its image. -/
abbrev regularZerosOver.lift (z : 𝒜.regularZerosOver I U) :
    𝒜.RegularLift (regularZerosOver.base z).val where
  idx := I
  pt := z
  mem_regLocus := z.property.1
  baseHomeomorph_footprintMap := rfl

/-- The value of a family `s` of elements of the fibres over `U` in the line of the regular zero `z`
over `U`: the element of `o_z(X_I) ⊗ o(E_I)^∨` corresponding to the value of `s` at the image
of `z`. -/
def sectionReading (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (z : 𝒜.regularZerosOver I U) :
    OrientationLine E I z.val.val (finrank ℝ ((α : ↥(I \ ∅)) → E α))
      (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat :=
  (s (regularZerosOver.base z)).val (regularZerosOver.lift z)

/-- Unfolding `TauCeti.ImplicitAtlas.sectionReading`. -/
theorem sectionReading_def (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val)
    (z : 𝒜.regularZerosOver I U) :
    sectionReading s z = (s (regularZerosOver.base z)).val (regularZerosOver.lift z) := (rfl)

/-- **The sections of the virtual orientation sheaf** over `U`: families `s` of elements of the
fibres which, read in each thickening `X_I`, are sections of `o(X_I) ⊗ o(E_I)^∨`. That is, for every
class `o` of `E_I` the classes `sectionReading s z o` at the regular zeros `z` over `U` are locally
restrictions of one local homology class of `X_I`. -/
def IsLocallyRepresentedSection (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) : Prop :=
  ∀ (I : Finset A) (z₀ : 𝒜.regularZerosOver I U) (o),
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
      (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
      (fun z ↦ sectionReading s z o) z₀

/-- Unfolding `TauCeti.ImplicitAtlas.IsLocallyRepresentedSection`. -/
theorem isLocallyRepresentedSection_iff {s : ∀ y : U, 𝒜.virtualOrientationFiber y.val} :
    IsLocallyRepresentedSection s ↔ ∀ (I : Finset A) (z₀ : 𝒜.regularZerosOver I U) (o),
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
      (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
      (fun z ↦ sectionReading s z o) z₀ := Iff.rfl

/-- A regular lift of a point of `U`, as a regular zero over `U`. -/
abbrev RegularLift.toZerosOver {y : X} (p : 𝒜.RegularLift y) (hy : y ∈ U) :
    𝒜.regularZerosOver p.idx U :=
  ⟨p.pt, p.mem_regLocus, p.baseHomeomorph_footprintMap.symm ▸ hy⟩

/-- The value of `s` in the line of a regular lift `p` of `y` is the component at `p` of its value
at `y`. -/
theorem sectionReading_toZerosOver (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) {y : X}
    (hy : y ∈ U) (p : 𝒜.RegularLift y) :
    sectionReading s (p.toZerosOver hy) = (s ⟨y, hy⟩).val p := by
  obtain ⟨I, x, hx, rfl⟩ := p
  rfl

/-- The values of a family in the lines of two regular zeros with the same image in `X` correspond
under the transition. -/
theorem orientationLineTransition_sectionReading (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val)
    (hIJ : I ⊆ J) (z : 𝒜.regularZerosOver I U) (w : 𝒜.regularZerosOver J U)
    (h : 𝒜.footprintMap (Finset.empty_subset I) z = 𝒜.footprintMap (Finset.empty_subset J) w)
    {r : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r) (hm) (hn) :
    𝒜.orientationLineTransition hIJ z.property.1 h hr hm hn (sectionReading s z) =
      sectionReading s w := by
  subst hr
  let q : 𝒜.RegularLift (regularZerosOver.base z).val :=
    ⟨J, w, w.property.1, congrArg 𝒜.baseHomeomorph h.symm⟩
  have hq := mem_virtualOrientationFiber.1 (s (regularZerosOver.base z)).property
    (regularZerosOver.lift z) q hIJ
  rw [RegularLift.transition_def] at hq
  exact hq.trans (sectionReading_toZerosOver s z.property.2 q).symm

/-- In a locally orientable atlas, the values of a family at two regular zeros of one thickening
with the same image in `X` correspond under the lift transport. -/
theorem IsLocallyOrientable.sectionReading_eq_liftTransport (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (z w : 𝒜.regularZerosOver I U)
    (h : 𝒜.footprintMap (Finset.empty_subset I) z = 𝒜.footprintMap (Finset.empty_subset I) w)
    (o) : sectionReading s w o = 𝒜.liftTransport h _ (sectionReading s z o) := by
  have hm : finrank ℝ ((α : ↥(I \ I)) → E α) = 0 := by
    have : IsEmpty ↥(I \ I) := ⟨fun α ↦ by simpa using α.property⟩
    exact finrank_zero_of_subsingleton
  rw [← orientationLineTransition_sectionReading s subset_rfl z w h hm (zero_add _) (zero_add _),
    h𝒜.orientationLineTransition_self_apply z.property.1 h hm (zero_add _) (zero_add _)
      (regularZerosOver.lift z).natCast_toNat]

/-- The value of the restriction of a family to `V ≤ U` in the line of a regular zero over `V` is
the value of the family in the line of that zero, as a regular zero over `U`. -/
theorem sectionReading_comp_inclusion (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (h : V ≤ U)
    (z : 𝒜.regularZerosOver I V) :
    sectionReading (fun y : V ↦ s (inclusion h y)) z =
      sectionReading s (inclusion (regularZerosOver_mono h) z) := (rfl)

/-- The value of a multiple `y ↦ f y • s y` of a family by integers in the line of a regular zero
`z` is the multiple of the value of `s` by `f` at the image of `z`. -/
theorem sectionReading_smul (f : U → ℤ) (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val)
    (z : 𝒜.regularZerosOver I U) :
    sectionReading (fun y ↦ f y • s y) z = f (regularZerosOver.base z) • sectionReading s z := (rfl)

/-- Let `a` and `b` be continuous open maps to the regular zeros of `X_I` and `X_J`, for `I ⊆ J`,
with the same image in `X`. A family of elements of the fibres is locally represented in `X_J` at
`b y₀` exactly when it is locally represented in `X_I` at `a y₀`. -/
private theorem isLocallyRepresentedAt_sectionReading_comp_iff (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (hIJ : I ⊆ J) {Y : Type*} [TopologicalSpace Y]
    {a : Y → 𝒜.regularZerosOver I U} {b : Y → 𝒜.regularZerosOver J U} (ha : Continuous a)
    (ha' : IsOpenMap a) (hb : Continuous b) (hb' : IsOpenMap b)
    (h : ∀ y, 𝒜.footprintMap (Finset.empty_subset I) (a y) =
      𝒜.footprintMap (Finset.empty_subset J) (b y)) (y₀ : Y) :
    (∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver J U ↦ z.val.val) (d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) (b y₀)) ↔
      ∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) (a y₀) := by
  have hd (y : Y) := RegularLift.finrank_add_toNat (p := regularZerosOver.lift (a y))
    (q := ⟨J, b y, (b y).property.1, congrArg 𝒜.baseHomeomorph (h y).symm⟩) hIJ
  have key := h𝒜.isLocallyRepresentedAt_orientationLineTransition_iff hIJ (y₀ := y₀)
    (a := fun y ↦ (a y).val) (b := fun y ↦ (b y).val)
    (continuous_subtypeVal.comp ha).continuousAt (continuous_subtypeVal.comp hb).continuousAt
    (fun y ↦ (a y).property.1) h rfl
    (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset I) hIJ) (hd y₀)
    (regularZerosOver.lift (a y₀)).natCast_toNat (fun y ↦ sectionReading s (a y))
  simp only [orientationLineTransition_sectionReading] at key
  refine Iff.trans (forall_congr' fun o ↦ ?_) (key.trans (forall_congr' fun o ↦ ?_))
  · exact (IsLocallyRepresentedAt.comp_iff
      (p := fun z : 𝒜.regularZerosOver J U ↦ z.val.val) (q := b)
      (α := fun z ↦ sectionReading s z o) hb.continuousAt (isOpenMap_iff_nhds_le.1 hb' y₀)).symm
  · exact IsLocallyRepresentedAt.comp_iff (p := fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (q := a)
      (α := fun z ↦ sectionReading s z o) ha.continuousAt (isOpenMap_iff_nhds_le.1 ha' y₀)

/-- Local representability does not depend on the lift within one thickening, as two lifts differ by
the action of `Γ_I`. -/
private theorem isLocallyRepresentedAt_sectionReading_iff_same (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (z z' : 𝒜.regularZerosOver I U)
    (h : 𝒜.footprintMap (Finset.empty_subset I) z = 𝒜.footprintMap (Finset.empty_subset I) z') :
    (∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) z') ↔
      ∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) z := by
  obtain ⟨g, hg, hgz⟩ := (𝒜.footprintMap_eq_footprintMap_iff _ _ _).1 h
  have hinv (w : kuranishiZeroSet 𝒜.kuranishi ∅ I) :
      𝒜.footprintMap (Finset.empty_subset I) w =
        𝒜.footprintMap (Finset.empty_subset I) (𝒜.zeroSetAct ∅ g w) :=
    (𝒜.footprintMap_eq_footprintMap_iff _ _ _).2 ⟨g, hg, (𝒜.coe_zeroSetAct_apply ∅ g w).symm⟩
  have hmaps : MapsTo (𝒜.zeroSetAct ∅ g) (𝒜.regularZerosOver I U) (𝒜.regularZerosOver I U) :=
    fun w hw ↦ ⟨(𝒜.coe_zeroSetAct_apply ∅ g w).symm ▸ 𝒜.act_mem_regLocus I g w hw.1,
      hinv w ▸ hw.2⟩
  have hz : hmaps.restrict _ _ _ z = z' :=
    Subtype.ext (Subtype.ext ((𝒜.coe_zeroSetAct_apply ∅ g z.val).trans hgz))
  exact hz ▸ isLocallyRepresentedAt_sectionReading_comp_iff h𝒜 s subset_rfl continuous_id
    IsOpenMap.id (((𝒜.zeroSetAct ∅ g).continuous.comp continuous_subtypeVal).subtype_mk _)
    ((𝒜.zeroSetAct ∅ g).isOpenMap.mapsToRestrict isOpen_regularZerosOver hmaps)
    (fun w ↦ hinv w.val) z

/-- For `I ⊆ J`, local representability at a lift to `X_J` and at a lift to `X_I` agree. -/
private theorem isLocallyRepresentedAt_sectionReading_iff_of_subset (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (hIJ : I ⊆ J) (z : 𝒜.regularZerosOver I U)
    (w : 𝒜.regularZerosOver J U)
    (h : 𝒜.footprintMap (Finset.empty_subset I) z = 𝒜.footprintMap (Finset.empty_subset J) w) :
    (∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver J U ↦ z.val.val) (d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) w) ↔
      ∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) z := by
  -- Near `w` the points of `X_J` have regular images in `X_I`.
  let Y : Set (𝒜.regularZerosOver J U) := {v | (𝒜.footprintLift hIJ v.val).val ∈ 𝒜.regLocus I}
  have hY : IsOpen Y := (𝒜.isOpen_regLocus I).preimage (continuous_subtypeVal.comp
    ((𝒜.continuous_footprintLift hIJ).comp continuous_subtypeVal))
  let a (v : Y) : 𝒜.regularZerosOver I U := ⟨𝒜.footprintLift hIJ v.val.val, v.property,
    (𝒜.footprintMap_footprintLift hIJ v.val.val).symm ▸ v.val.property.2⟩
  have hw : w ∈ Y := 𝒜.footprintLift_mem_regLocus hIJ z.property.1 h
  refine (isLocallyRepresentedAt_sectionReading_comp_iff h𝒜 s hIJ (a := a)
    (((𝒜.continuous_footprintLift hIJ).comp
      (continuous_subtypeVal.comp continuous_subtypeVal)).subtype_mk _)
    (((𝒜.isOpenMap_footprintLift hIJ).comp
      (isOpen_regularZerosOver.isOpenMap_subtypeVal.comp hY.isOpenMap_subtypeVal)).subtype_mk _)
    continuous_subtypeVal hY.isOpenMap_subtypeVal
    (fun v ↦ 𝒜.footprintMap_footprintLift hIJ v.val.val) ⟨w, hw⟩).trans
    (isLocallyRepresentedAt_sectionReading_iff_same h𝒜 s z _ ?_)
  exact 𝒜.footprintMap_eq_footprintMap_footprintLift hIJ h

/-- **Local representability can be tested at one lift.** In a locally orientable atlas, let `z` and
`w` be regular zeros of two thickenings with the same image in `X`. A family of elements of the
fibres is locally represented at `z` exactly when it is locally represented at `w`. -/
theorem IsLocallyOrientable.isLocallyRepresentedAt_sectionReading_iff (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (z : 𝒜.regularZerosOver I U)
    (w : 𝒜.regularZerosOver J U) (h : regularZerosOver.base z = regularZerosOver.base w) :
    (∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) z) ↔
      ∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun z : 𝒜.regularZerosOver J U ↦ z.val.val) (d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ)).toNat
        (fun z ↦ sectionReading s z o) w := by
  let q : 𝒜.RegularLift (regularZerosOver.base z).val :=
    ⟨J, w, w.property.1, congrArg Subtype.val h.symm⟩
  obtain ⟨r, hr, hr'⟩ := (regularZerosOver.lift z).exists_idx_subset q
  exact (isLocallyRepresentedAt_sectionReading_iff_of_subset h𝒜 s hr z (r.toZerosOver z.property.2)
      ((regularZerosOver.lift z).footprintMap_eq r)).symm.trans
    (isLocallyRepresentedAt_sectionReading_iff_of_subset h𝒜 s hr' w (r.toZerosOver z.property.2)
      (q.footprintMap_eq r))

/-! ### The sheaf -/

/-- The restriction of a section to a smaller open set is a section. -/
theorem IsLocallyRepresentedSection.mono {s : ∀ y : U, 𝒜.virtualOrientationFiber y.val}
    (hs : IsLocallyRepresentedSection s) (h : V ≤ U) :
    IsLocallyRepresentedSection fun y : V ↦ s (inclusion h y) := fun I z₀ o ↦
  ((hs I (inclusion (regularZerosOver_mono h) z₀) o).comp
    (continuous_inclusion (regularZerosOver_mono h)).continuousAt).congr
    (.of_forall fun z ↦ by rw [sectionReading_comp_inclusion])

/-- A family of elements of the fibres which is a section near every point is a section. -/
theorem isLocallyRepresentedSection_of_forall_exists
    {s : ∀ y : U, 𝒜.virtualOrientationFiber y.val}
    (h : ∀ y : U, ∃ (V : Opens X) (_ : y.val ∈ V) (hVU : V ≤ U),
      IsLocallyRepresentedSection fun y : V ↦ s (inclusion hVU y)) :
    IsLocallyRepresentedSection s := fun I z₀ o ↦ by
  obtain ⟨V, hV, hVU, hsV⟩ := h (regularZerosOver.base z₀)
  exact (IsLocallyRepresentedAt.comp_iff
    (p := fun z : 𝒜.regularZerosOver I U ↦ z.val.val) (α := fun z ↦ sectionReading s z o)
    (q := inclusion (regularZerosOver_mono hVU))
    (z₀ := (⟨z₀.val, z₀.property.1, hV⟩ : 𝒜.regularZerosOver I V))
    (continuous_inclusion (regularZerosOver_mono hVU)).continuousAt
    (isOpenMap_iff_nhds_le.1 (isOpen_regularZerosOver.isOpenMap_inclusion _) _)).1
    ((hsV I _ o).congr (.of_forall fun z ↦ by rw [sectionReading_comp_inclusion]))

variable (𝒜) in
/-- The sections of the virtual orientation sheaf, as a local predicate. -/
private def sectionPredicate :
    TopCat.LocalPredicate (X := TopCat.of X) fun y ↦ 𝒜.virtualOrientationFiber y where
  pred s := IsLocallyRepresentedSection s
  res i _ hs := hs.mono i.le
  locality _ hs := isLocallyRepresentedSection_of_forall_exists fun y ↦
    let ⟨V, hV, i, hsV⟩ := hs y
    ⟨V, hV, i.le, hsV⟩

@[simp]
theorem sectionReading_zero (z : 𝒜.regularZerosOver I U) :
    sectionReading (0 : ∀ y : U, 𝒜.virtualOrientationFiber y.val) z = 0 := (rfl)

@[simp]
theorem sectionReading_add (s t : ∀ y : U, 𝒜.virtualOrientationFiber y.val)
    (z : 𝒜.regularZerosOver I U) :
    sectionReading (s + t) z = sectionReading s z + sectionReading t z := (rfl)

@[simp]
theorem sectionReading_neg (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val)
    (z : 𝒜.regularZerosOver I U) : sectionReading (-s) z = -sectionReading s z := (rfl)

/-- The value of an integer multiple of a family is the multiple of its value. -/
@[simp]
theorem sectionReading_zsmul (n : ℤ) (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val)
    (z : 𝒜.regularZerosOver I U) : sectionReading (n • s) z = n • sectionReading s z := (rfl)

variable (𝒜) in
/-- The group of sections of the virtual orientation sheaf over `U`. -/
def virtualOrientationSections (U : Opens X) :
    AddSubgroup (∀ y : U, 𝒜.virtualOrientationFiber y.val) where
  carrier := {s | IsLocallyRepresentedSection s}
  zero_mem' I z₀ o := by simp [sectionReading_zero]
  add_mem' hs ht I z₀ o := by
    simpa only [sectionReading_add, add_apply] using (hs I z₀ o).add (ht I z₀ o)
  neg_mem' hs I z₀ o := by
    simpa only [sectionReading_neg, neg_apply, neg_one_smul] using
      (hs I z₀ o).smul (-1)

/-- Membership in the group of sections is `TauCeti.ImplicitAtlas.IsLocallyRepresentedSection`. -/
@[simp]
theorem mem_virtualOrientationSections {s : ∀ y : U, 𝒜.virtualOrientationFiber y.val} :
    s ∈ 𝒜.virtualOrientationSections U ↔ IsLocallyRepresentedSection s := Iff.rfl

variable (𝒜) in
/-- The presheaf of sections, with restriction of families. -/
private def virtualOrientationPresheaf : TopCat.Presheaf AddCommGrpCat.{u} (TopCat.of X) where
  obj U := AddCommGrpCat.of (𝒜.virtualOrientationSections U.unop)
  map i := AddCommGrpCat.ofHom
    { toFun s := ⟨fun y ↦ s.val (inclusion i.unop.le y), s.property.mono i.unop.le⟩
      map_zero' := rfl
      map_add' _ _ := rfl }
  map_id _ := rfl
  map_comp _ _ := rfl

namespace IsLocallyOrientable

/-- **The virtual orientation sheaf `o_X`** of a locally orientable implicit atlas on `X` (Pardon,
Definition 4.1.3). Its sections over `U` are the families of elements of the fibres
`𝒜.virtualOrientationFiber y`, for `y ∈ U`, which are sections of `o(X_I) ⊗ o(E_I)^∨` when read in
each thickening `X_I` (`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationSectionsEquiv`).
The construction makes sense for every atlas, but its stalks are identified with the orientation
lines only under local orientability, which is therefore an argument; nothing is claimed
otherwise. -/
def virtualOrientationSheaf (_h𝒜 : 𝒜.IsLocallyOrientable) :
    TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X) where
  obj := 𝒜.virtualOrientationPresheaf
  property := by
    -- The underlying presheaf of sets is the subsheaf cut out by the local predicate.
    refine Presheaf.isSheaf_of_isSheaf_comp _ _ (forget AddCommGrpCat.{u}) ?_
    exact TopCat.Presheaf.isSheaf_of_iso (NatIso.ofComponents (fun _ ↦ (Equiv.refl _).toIso)
      fun _ ↦ rfl) (TopCat.subsheafToTypes 𝒜.sectionPredicate).property

/-- The sections of `o_X` over `U`, as families of elements of the fibres. -/
def virtualOrientationSectionsEquiv (h𝒜 : 𝒜.IsLocallyOrientable) (U : Opens X) :
    h𝒜.virtualOrientationSheaf.presheaf.obj (op U) ≃+ 𝒜.virtualOrientationSections U :=
  AddEquiv.refl _

/-- Restriction of sections of `o_X` is restriction of families. -/
@[simp]
theorem virtualOrientationSectionsEquiv_map_apply (h𝒜 : 𝒜.IsLocallyOrientable) (i : V ⟶ U)
    (s : h𝒜.virtualOrientationSheaf.presheaf.obj (op U)) (y : V) :
    (h𝒜.virtualOrientationSectionsEquiv V (h𝒜.virtualOrientationSheaf.presheaf.map i.op s)).val y =
      (h𝒜.virtualOrientationSectionsEquiv U s).val (inclusion i.le y) := (rfl)

end IsLocallyOrientable

end TauCeti.ImplicitAtlas
