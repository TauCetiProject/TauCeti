/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Sheaf.Basic
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.Sheaves.Stalks
import TauCeti.Topology.Sheaves.Stalks

/-!
# Stalks, local triviality and uniqueness of the virtual orientation sheaf

Let `𝒜` be a locally orientable implicit atlas on `X`, with virtual orientation sheaf `o_X`
(`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationSheaf`; Pardon, Definition 4.1.3).

* **Stalks.** The stalk of `o_X` at `y` is the fibre `TauCeti.ImplicitAtlas.virtualOrientationFiber`
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationStalkEquiv`), and so the orientation
  line `o_x(X_I) ⊗ o(E_I)^∨` of each regular lift `x` of `y`. The point is that every element of
  such a line extends to a section near `y`
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.exists_isLocallyRepresentedSection`): extend its value
  at an orientation of `E_I` to a locally represented family on `X_I`. As the atlas is locally
  orientable, `x` has a neighbourhood such that the transport along any `g ∈ Γ_I` preserves this
  family at every `z` for which both `z` and `g z` lie in the neighbourhood, so the family descends
  to `X`.
* **Local triviality.** The sheaf `o_X` is locally constant of rank one: near every point it has a
  section of which every section over a smaller open set is a unique locally constant integer
  multiple
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.exists_forall_existsUnique_locallyConstant`), and
  every locally constant integer multiple of a local generator is a section
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.isLocallyRepresentedSection_zsmul_iff`). Such a
  section is a local choice of orientation. A global one need not exist.
* **Uniqueness.** Maps from the stalks of a sheaf `F` to the fibres of `o_X` which carry sections
  to sections are the stalk maps of a unique morphism `F ⟶ o_X`
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.homToVirtualOrientationSheaf`,
  `TauCeti.ImplicitAtlas.IsLocallyOrientable.eq_homToVirtualOrientationSheaf`). So a sheaf whose
  stalks are identified with the orientation lines, compatibly with the transitions and with
  sections, is isomorphic to `o_X` by a unique isomorphism compatible with the identifications
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.existsUnique_iso_virtualOrientationSheaf`).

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

namespace TauCeti.ImplicitAtlas.IsLocallyOrientable

open Core

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type u} [TopologicalSpace X] {d : ℤ}
  {𝒜 : ImplicitAtlas Γ E ρ T act X d} {I J : Finset A} {U V : Opens X}

/-- A locally represented family `c` on `X_I` near a regular zero `x` is locally represented on an
open neighbourhood `N` of `x`, and preserved by the transport along every `g ∈ Γ_I` from a point of
`N` to a point of `N`. -/
private theorem exists_isOpen_forall_orientationTransport_eq (h𝒜 : 𝒜.IsLocallyOrientable) {x : T I}
    (hx : x ∈ 𝒜.regLocus I) (hx₀ : x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) {n : ℕ}
    (hn : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    {c : ∀ z : T I, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {z} n : ModuleCat.{0} ℤ)}
    (hc : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun z ↦ z) n c x) :
    ∃ N : Set (T I), IsOpen N ∧ x ∈ N ∧
      (∀ z ∈ N, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun z ↦ z) n c z) ∧
      ∀ z ∈ N, ∀ z' ∈ N, ∀ (g : (α : I) → Γ α) (hg : act I g z = z'),
        orientationTransport ρ g hg n (c z) = c z' := by
  obtain ⟨N₁, hN₁, hinv⟩ := (eventually_prod_self_iff (r := fun a b ↦
    ∀ (g : (α : I) → Γ α) (hg : act I g a = b), orientationTransport ρ g hg n (c a) = c b)).1
    (nhds_prod_eq (x := x) (y := x) ▸ h𝒜.eventually_prod_orientationTransport_eq hx hx₀ hn hc)
  obtain ⟨N, hN, hNo, hxN⟩ := mem_nhds_iff.1 (inter_mem hN₁ (hc.eventually continuousAt_id))
  exact ⟨N, hNo, hxN, fun z hz ↦ (hN hz).2, fun z hz z' hz' ↦ hinv z (hN hz).1 z' (hN hz').1⟩

/-- **Existence of sections.** In a locally orientable atlas, every element of the line of a regular
lift of `y` is the value of a section of the virtual orientation sheaf near `y`. -/
theorem exists_isLocallyRepresentedSection (h𝒜 : 𝒜.IsLocallyOrientable) {y : X}
    (p : 𝒜.RegularLift y) (ℓ : p.Line) :
    ∃ (V : Opens X) (hy : y ∈ V) (s : ∀ y : V, 𝒜.virtualOrientationFiber y.val),
      IsLocallyRepresentedSection s ∧ (s ⟨y, hy⟩).val p = ℓ := by
  obtain ⟨I, x, hx, rfl⟩ := p
  obtain ⟨o₀⟩ := LocalOrientation.nonempty (M := (α : ↥(I \ ∅)) → E α)
    (E := (α : ↥(I \ ∅)) → E α) rfl 0
  set n := (d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ)).toNat
  have hnd : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ) :=
    Int.toNat_of_nonneg (𝒜.nonneg_of_mem_regLocus hx)
  obtain ⟨c, hc, hcx⟩ := exists_isLocallyRepresentedAt (N := ModuleCat.of ℤ (ULift.{0} ℤ))
    (p := fun z : T I ↦ z) (y₀ := x.val) (k := n) continuousAt_id (ℓ o₀.val)
  obtain ⟨N, hNo, hxN, hrep, hinv⟩ :=
    h𝒜.exists_isOpen_forall_orientationTransport_eq hx x.property hnd hc
  let W : Set (kuranishiZeroSet 𝒜.kuranishi ∅ I) := {z | z.val ∈ N ∧ z.val ∈ 𝒜.regLocus I}
  have hW : IsOpen W := (hNo.inter (𝒜.isOpen_regLocus I)).preimage continuous_subtypeVal
  let V : Opens X := ⟨(fun z ↦ 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) z)) '' W,
    (𝒜.baseHomeomorph.isOpenMap.comp (𝒜.isOpenMap_footprintMap (Finset.empty_subset I))) W hW⟩
  choose z hzW hzy using fun y : V ↦ y.property
  let q (y : V) : 𝒜.RegularLift y.val := ⟨I, z y, (hzW y).2, hzy y⟩
  let s (y : V) : 𝒜.virtualOrientationFiber y.val :=
    (h𝒜.virtualOrientationFiberEquiv (q y)).symm
      ((OrientationLine.evalEquiv _ rfl o₀ n).symm (c (z y).val))
  have hsq (y : V) : (s y).val (q y) o₀.val = c (z y).val := by
    rw [virtualOrientationFiberEquiv_symm_apply_self, ← OrientationLine.evalEquiv_apply _ rfl,
      AddEquiv.apply_symm_apply]
  -- On all lifts in `N` the section has the values of `c`.
  have key (w : 𝒜.regularZerosOver I V) (hw : w.val.val ∈ N) :
      sectionReading s w o₀.val = c w.val.val := by
    have hqw := (q (regularZerosOver.base w)).footprintMap_eq (regularZerosOver.lift w)
    rw [h𝒜.sectionReading_eq_liftTransport s
        ((q (regularZerosOver.base w)).toZerosOver (regularZerosOver.base w).property) w hqw,
      sectionReading_toZerosOver, hsq]
    obtain ⟨g, hg, hgw⟩ := 𝒜.exists_liftTransport_eq hqw n
    rw [hgw]
    exact hinv _ (hzW _).1 _ hw g hg
  have hyV : 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset I) x) ∈ V :=
    ⟨x, ⟨hxN, hx⟩, rfl⟩
  refine ⟨V, hyV, s, isLocallyRepresentedSection_iff.2 fun J z₀ ↦ ?_, ?_⟩
  · -- It suffices to consider the chosen lift in `N` of the image of `z₀`.
    let y := regularZerosOver.base z₀
    refine (h𝒜.isLocallyRepresentedAt_sectionReading_iff s ((q y).toZerosOver y.property) z₀
      (Subtype.ext (q y).baseHomeomorph_footprintMap)).1 fun o ↦ ?_
    obtain ⟨k, rfl⟩ := (isLocalOrientation_iff _ _ _).1 o₀.property o
    have hcont : Continuous fun w : 𝒜.regularZerosOver I V ↦ w.val.val := by fun_prop
    refine (((hrep _ (hzW y).1).comp (q := fun w : 𝒜.regularZerosOver I V ↦ w.val.val)
      (z₀ := (q y).toZerosOver y.property) hcont.continuousAt).smul k).congr ?_
    filter_upwards [hcont.continuousAt.eventually_mem (hNo.mem_nhds (hzW y).1)] with w hw
    rw [map_zsmul, key w hw]
    exact int_smul_eq_zsmul _ _ _
  · refine (OrientationLine.evalEquiv x.val rfl o₀ n).injective ?_
    rw [OrientationLine.evalEquiv_apply, OrientationLine.evalEquiv_apply, ← hcx]
    have hkey := key ⟨x, mem_regularZerosOver.2 ⟨hx, hyV⟩⟩ hxN
    rwa [sectionReading_def] at hkey

/-- An element of the line of a regular lift is zero if its value at a local orientation is. -/
private theorem eq_zero_of_apply_eq_zero {y : X} (p : 𝒜.RegularLift y)
    (o₀ : LocalOrientation ((α : ↥(p.idx \ ∅)) → E α) 0 _) {ℓ : p.Line} (h : ℓ o₀.val = 0) :
    ℓ = 0 :=
  (OrientationLine.evalEquiv p.pt.val rfl o₀ _).injective (by simpa using h)

/-- **Uniqueness of germs.** A section of the virtual orientation sheaf which vanishes at a point
vanishes near that point. -/
theorem eventually_apply_eq_zero (h𝒜 : 𝒜.IsLocallyOrientable)
    {s : ∀ y : U, 𝒜.virtualOrientationFiber y.val} (hs : IsLocallyRepresentedSection s) {y₀ : U}
    (h₀ : s y₀ = 0) : ∀ᶠ y in 𝓝 y₀, s y = 0 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (𝒜.RegularLift y₀.val))
  obtain ⟨o₀⟩ := LocalOrientation.nonempty (M := (α : ↥(p.idx \ ∅)) → E α)
    (E := (α : ↥(p.idx \ ∅)) → E α) rfl 0
  let z₀ := p.toZerosOver y₀.property
  have hz₀ : regularZerosOver.base z₀ = y₀ := Subtype.ext p.baseHomeomorph_footprintMap
  have hzero := (isLocallyRepresentedSection_iff.1 hs p.idx z₀ o₀.val).eventually_eq
    IsLocallyRepresentedAt.zero (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt
    (by rw [sectionReading_toZerosOver, h₀, ZeroMemClass.coe_zero, Pi.zero_apply,
      zero_apply])
  -- The image in `X` of a neighbourhood of the lift is a neighbourhood of `y₀`.
  have hev := (isOpenMap_iff_nhds_le.1 regularZerosOver.isOpenMap_base z₀)
    (Filter.image_mem_map hzero)
  rw [hz₀] at hev
  filter_upwards [hev]
  rintro _ ⟨z, hz, rfl⟩
  refine (h𝒜.virtualOrientationFiberEquiv (regularZerosOver.lift z)).injective ?_
  rw [map_zero, virtualOrientationFiberEquiv_apply, ← sectionReading_def]
  exact eq_zero_of_apply_eq_zero (regularZerosOver.lift z) o₀ hz

/-! ### Stalks -/

/-- Evaluation at `y` of the sections of `o_X` over an open set containing `y`. -/
private def sectionsEval (h𝒜 : 𝒜.IsLocallyOrientable) (U : Opens X) {y : X} (hy : y ∈ U) :
    (h𝒜.virtualOrientationSheaf.presheaf.obj (op U) : AddCommGrpCat.{u}) →+
      ULift.{u} (𝒜.virtualOrientationFiber y) :=
  AddMonoidHom.mk' (fun s ↦ ⟨(h𝒜.virtualOrientationSectionsEquiv U s).val ⟨y, hy⟩⟩) fun s t ↦
    ULift.ext <| by rw [ULift.add_down, map_add, AddSubgroup.coe_add, Pi.add_apply]

private theorem sectionsEval_map (h𝒜 : 𝒜.IsLocallyOrientable) (i : V ⟶ U) {y : X} (hy : y ∈ V)
    (s : h𝒜.virtualOrientationSheaf.presheaf.obj (op U)) :
    h𝒜.sectionsEval V hy (h𝒜.virtualOrientationSheaf.presheaf.map i.op s) =
      h𝒜.sectionsEval U (i.le hy) s :=
  congrArg ULift.up (h𝒜.virtualOrientationSectionsEquiv_map_apply i s ⟨y, hy⟩)

/-- Evaluation of germs of sections of `o_X` at their base point. -/
private def germEval (h𝒜 : 𝒜.IsLocallyOrientable) (y : X) :
    (TopCat.Presheaf.stalk (X := TopCat.of X) h𝒜.virtualOrientationSheaf.presheaf y :
      AddCommGrpCat.{u}) →+ 𝒜.virtualOrientationFiber y :=
  AddEquiv.ulift.toAddMonoidHom.comp
    (TopCat.Presheaf.stalkLiftAddHom h𝒜.virtualOrientationSheaf.presheaf y
      (fun _ hy ↦ h𝒜.sectionsEval _ hy) fun i hy s ↦ h𝒜.sectionsEval_map i hy s)

private theorem germEval_germ (h𝒜 : 𝒜.IsLocallyOrientable) {y : X} (hy : y ∈ U)
    (s : h𝒜.virtualOrientationSheaf.presheaf.obj (op U)) :
    h𝒜.germEval y (h𝒜.virtualOrientationSheaf.presheaf.germ U y hy s) =
      (h𝒜.virtualOrientationSectionsEquiv U s).val ⟨y, hy⟩ :=
  congrArg ULift.down (TopCat.Presheaf.stalkLiftAddHom_germ h𝒜.virtualOrientationSheaf.presheaf y
    (fun _ hy ↦ h𝒜.sectionsEval _ hy) (fun i hy s ↦ h𝒜.sectionsEval_map i hy s) U hy s)

private theorem bijective_germEval (h𝒜 : 𝒜.IsLocallyOrientable) (y : X) :
    Function.Bijective (h𝒜.germEval y) := by
  constructor
  · refine (injective_iff_map_eq_zero _).2 fun t ht ↦ ?_
    obtain ⟨U, hy, s, rfl⟩ :=
      TopCat.Presheaf.exists_germ_eq h𝒜.virtualOrientationSheaf.presheaf (x := y) t
    rw [germEval_germ] at ht
    obtain ⟨V', hV', hV'o, hyV'⟩ := mem_nhds_iff.1
      (h𝒜.eventually_apply_eq_zero
        (mem_virtualOrientationSections.1 (h𝒜.virtualOrientationSectionsEquiv U s).property) ht)
    let V : Opens X := ⟨Subtype.val '' V', U.isOpen.isOpenMap_subtypeVal V' hV'o⟩
    have hVU : V ≤ U := Subtype.coe_image_subset _ _
    have hres : h𝒜.virtualOrientationSheaf.presheaf.map (homOfLE hVU).op s = 0 := by
      refine (h𝒜.virtualOrientationSectionsEquiv V).injective (Subtype.ext (funext fun v ↦ ?_))
      obtain ⟨_, v, hv, rfl⟩ := v
      rw [virtualOrientationSectionsEquiv_map_apply, map_zero, ZeroMemClass.coe_zero, Pi.zero_apply]
      exact hV' hv
    have hyV : y ∈ V := ⟨_, hyV', rfl⟩
    rw [← TopCat.Presheaf.germ_res_apply _ (homOfLE hVU) y hyV s, hres, map_zero]
  · intro v
    obtain ⟨p⟩ := (inferInstance : Nonempty (𝒜.RegularLift y))
    obtain ⟨V, hy, s, hs, hsp⟩ := h𝒜.exists_isLocallyRepresentedSection p (v.val p)
    refine ⟨h𝒜.virtualOrientationSheaf.presheaf.germ V y hy
      ((h𝒜.virtualOrientationSectionsEquiv V).symm ⟨s, mem_virtualOrientationSections.2 hs⟩), ?_⟩
    rw [germEval_germ, AddEquiv.apply_symm_apply]
    exact (h𝒜.virtualOrientationFiberEquiv p).injective (by
      rw [virtualOrientationFiberEquiv_apply, virtualOrientationFiberEquiv_apply, hsp])

/-- **The stalks of the virtual orientation sheaf.** Evaluation of germs identifies the stalk of
`o_X` at `y` with the fibre `𝒜.virtualOrientationFiber y`, and so with the line
`o_x(X_I) ⊗ o(E_I)^∨` of each regular lift `x` of `y`
(`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationFiberEquiv`). -/
def virtualOrientationStalkEquiv (h𝒜 : 𝒜.IsLocallyOrientable) (y : X) :
    (TopCat.Presheaf.stalk (X := TopCat.of X) h𝒜.virtualOrientationSheaf.presheaf y :
      AddCommGrpCat.{u}) ≃+ 𝒜.virtualOrientationFiber y :=
  AddEquiv.ofBijective (h𝒜.germEval y) (h𝒜.bijective_germEval y)

/-- The germ at `y` of a section corresponds to the value of the section at `y`. -/
@[simp]
theorem virtualOrientationStalkEquiv_germ (h𝒜 : 𝒜.IsLocallyOrientable) {y : X} (hy : y ∈ U)
    (s : h𝒜.virtualOrientationSheaf.presheaf.obj (op U)) :
    h𝒜.virtualOrientationStalkEquiv y (h𝒜.virtualOrientationSheaf.presheaf.germ U y hy s) =
      (h𝒜.virtualOrientationSectionsEquiv U s).val ⟨y, hy⟩ :=
  h𝒜.germEval_germ hy s

/-! ### Local triviality -/

/-- The value of a family at the image of `z` generates the fibre freely if its value in the line of
`z` takes an orientation of `E_I` to a local orientation of `X_I` at `z`. -/
private theorem bijective_zsmul (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : ∀ y : U, 𝒜.virtualOrientationFiber y.val) (z : 𝒜.regularZerosOver I U)
    (o₀ : LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 (finrank ℝ ((α : ↥(I \ ∅)) → E α)))
    (h : IsLocalOrientation z.val.val _ (sectionReading s z o₀.val)) :
    Function.Bijective fun c : ℤ ↦ c • s (regularZerosOver.base z) := by
  obtain ⟨e⟩ := 𝒜.nonempty_localHomology_iso_of_mem_regLocus (ModuleCat.of ℤ (ULift.{0} ℤ))
    (mem_regularZerosOver.1 z.property).1
  let F := (h𝒜.virtualOrientationFiberEquiv (regularZerosOver.lift z)).trans
    (OrientationLine.evalEquiv _ rfl o₀ _)
  refine (Function.Bijective.of_comp_iff' F.bijective _).1 ?_
  have hF : (F ∘ fun c : ℤ ↦ c • s (regularZerosOver.base z)) = h.linearEquiv e := by
    funext c
    rw [Function.comp_apply, map_zsmul, IsLocalOrientation.linearEquiv_apply, sectionReading_def]
    simp [F]
  rw [hF]
  exact (h.linearEquiv e).bijective

/-- **Local generators.** In a locally orientable atlas, every point of `X` has a neighbourhood `V`
with a section of the virtual orientation sheaf over `V` whose value at each point of `V` generates
the fibre freely. In particular the fibres are infinite cyclic. -/
theorem exists_forall_bijective_zsmul (h𝒜 : 𝒜.IsLocallyOrientable) (y₀ : X) :
    ∃ (V : Opens X) (_ : y₀ ∈ V) (s : ∀ y : V, 𝒜.virtualOrientationFiber y.val),
      IsLocallyRepresentedSection s ∧ ∀ y, Function.Bijective fun c : ℤ ↦ c • s y := by
  obtain ⟨p⟩ := (inferInstance : Nonempty (𝒜.RegularLift y₀))
  obtain ⟨o₀⟩ := LocalOrientation.nonempty (M := (α : ↥(p.idx \ ∅)) → E α)
    (E := (α : ↥(p.idx \ ∅)) → E α) rfl 0
  obtain ⟨e⟩ := 𝒜.nonempty_localHomology_iso_of_mem_regLocus (ModuleCat.of ℤ (ULift.{0} ℤ))
    p.mem_regLocus
  -- A section whose value at the lift `p` takes `o₀` to a generator.
  obtain ⟨U, hy, s, hs, hsp⟩ := h𝒜.exists_isLocallyRepresentedSection p
    ((OrientationLine.evalEquiv _ rfl o₀ _).symm (e.inv 1))
  let z₀ := p.toZerosOver hy
  have hz₀ : sectionReading s z₀ o₀.val = e.inv 1 := by
    rw [sectionReading_toZerosOver, hsp, ← OrientationLine.evalEquiv_apply _ rfl,
      AddEquiv.apply_symm_apply]
  obtain ⟨n, -, φ, hφ⟩ := 𝒜.exists_openPartialHomeomorph_of_mem_regLocus p.mem_regLocus
  have hev := (isLocallyRepresentedSection_iff.1 hs p.idx z₀ o₀.val).eventually_isLocalOrientation
    (continuous_subtypeVal.comp continuous_subtypeVal).continuousAt φ hφ
    (hz₀ ▸ isLocalOrientation_inv_one e)
  -- Shrink the neighbourhood of `y₀` to the image of the lifts where the value is a generator.
  obtain ⟨W, hW, hWo, hz₀W⟩ := mem_nhds_iff.1 hev
  let V : Opens X := ⟨Subtype.val '' (regularZerosOver.base '' W),
    U.isOpen.isOpenMap_subtypeVal _ (regularZerosOver.isOpenMap_base W hWo)⟩
  have hVU : V ≤ U := Subtype.coe_image_subset _ _
  refine ⟨V, ⟨_, ⟨z₀, hz₀W, rfl⟩, p.baseHomeomorph_footprintMap⟩, fun y ↦ s (inclusion hVU y),
    hs.mono hVU, ?_⟩
  rintro ⟨_, _, ⟨z, hz, rfl⟩, rfl⟩
  exact h𝒜.bijective_zsmul s z o₀ (hW hz)

/-- Let `s` be a section over `U` whose value at every point has infinite order, for instance a
nonzero multiple of a local generator. A multiple `f • s` by a function `f : U → ℤ` is a section
exactly when `f` is locally constant. -/
theorem isLocallyRepresentedSection_zsmul_iff (h𝒜 : 𝒜.IsLocallyOrientable)
    {s : ∀ y : U, 𝒜.virtualOrientationFiber y.val} (hs : IsLocallyRepresentedSection s)
    (hinj : ∀ y, Function.Injective fun c : ℤ ↦ c • s y) (f : U → ℤ) :
    IsLocallyRepresentedSection (fun y ↦ f y • s y) ↔ IsLocallyConstant f := by
  constructor
  · intro hf
    refine (IsLocallyConstant.iff_eventually_eq f).2 fun y₀ ↦ ?_
    have hdiff : (fun y ↦ f y • s y) - f y₀ • s ∈ 𝒜.virtualOrientationSections U :=
      sub_mem (mem_virtualOrientationSections.2 hf)
        (zsmul_mem (mem_virtualOrientationSections.2 hs) _)
    filter_upwards [h𝒜.eventually_apply_eq_zero (mem_virtualOrientationSections.1 hdiff)
      (y₀ := y₀) (by rw [Pi.sub_apply, Pi.smul_apply, sub_self])] with y hy
    rw [Pi.sub_apply, Pi.smul_apply, sub_eq_zero] at hy
    exact hinj y hy
  · intro hf
    refine isLocallyRepresentedSection_iff.2 fun I z₀ o ↦ ?_
    have hcont := regularZerosOver.continuous_base (𝒜 := 𝒜.toCore) (I := I) (U := U)
    refine ((isLocallyRepresentedSection_iff.1 hs I z₀ o).smul
      (f (regularZerosOver.base z₀))).congr ?_
    filter_upwards [hcont.continuousAt.eventually ((IsLocallyConstant.iff_eventually_eq f).1 hf _)]
      with z hz
    rw [sectionReading_smul, ← hz]
    -- The multiple of a homomorphism is evaluated pointwise, by `zsmul` in the target.
    exact int_smul_eq_zsmul _ _ _

/-- **Sections are locally constant multiples of a local section.** Every point of `X` has an open
neighbourhood `V` with a section `s` of `o_X` over `V` such that, over every open `W ⊆ V`, each
section `t` of `o_X` is `f • s` for a unique locally constant function `f : W → ℤ`. This gives an
injection of the sections over `W` into the locally constant functions `W → ℤ`. For the converse,
that every locally constant multiple of a local generator is a section, see
`TauCeti.ImplicitAtlas.IsLocallyOrientable.isLocallyRepresentedSection_zsmul_iff`, which applies to
the local generators of `TauCeti.ImplicitAtlas.IsLocallyOrientable.exists_forall_bijective_zsmul`.
-/
theorem exists_forall_existsUnique_locallyConstant (h𝒜 : 𝒜.IsLocallyOrientable) (y₀ : X) :
    ∃ (V : Opens X) (_ : y₀ ∈ V) (s : 𝒜.virtualOrientationSections V), ∀ (W : Opens X) (hW : W ≤ V)
      (t : 𝒜.virtualOrientationSections W),
      ∃! f : LocallyConstant W ℤ, ∀ y : W, t.val y = f y • s.val (inclusion hW y) := by
  obtain ⟨V, hV, s, hs, hbij⟩ := h𝒜.exists_forall_bijective_zsmul y₀
  refine ⟨V, hV, ⟨s, mem_virtualOrientationSections.2 hs⟩, fun W hW t ↦ ?_⟩
  choose f hf using fun y : W ↦ (hbij (inclusion hW y)).2 (t.val y)
  have hfc : IsLocallyConstant f := (h𝒜.isLocallyRepresentedSection_zsmul_iff (hs.mono hW)
    (fun y ↦ (hbij (inclusion hW y)).1) f).1
      ((funext hf : (fun y ↦ f y • s (inclusion hW y)) = t.val) ▸
        mem_virtualOrientationSections.1 t.property)
  exact ⟨⟨f, hfc⟩, fun y ↦ (hf y).symm, fun f' hf' ↦ LocallyConstant.ext fun y ↦
    (hbij (inclusion hW y)).1 ((hf' y).symm.trans (hf y).symm)⟩

/-! ### Uniqueness -/

section Uniqueness

variable (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X))
  (φ : ∀ y : X, (TopCat.Presheaf.stalk (X := TopCat.of X) F.presheaf y : AddCommGrpCat.{u}) →+
    𝒜.virtualOrientationFiber y)
  (hφ : ∀ (U : Opens X) (s : F.presheaf.obj (op U)),
    IsLocallyRepresentedSection fun y : U ↦ φ y.val (F.presheaf.germ U y.val y.property s))

/-- The maps on sections underlying
`TauCeti.ImplicitAtlas.IsLocallyOrientable.homToVirtualOrientationSheaf`. -/
private def homToVirtualOrientationSheafApp (h𝒜 : 𝒜.IsLocallyOrientable) (U : Opens X) :
    (F.presheaf.obj (op U) : AddCommGrpCat.{u}) →+
      (h𝒜.virtualOrientationSheaf.presheaf.obj (op U) : AddCommGrpCat.{u}) :=
  AddMonoidHom.mk' (fun s ↦ (h𝒜.virtualOrientationSectionsEquiv U).symm
    ⟨_, mem_virtualOrientationSections.2 (hφ U s)⟩) fun s t ↦ by
      rw [← map_add]
      exact congrArg _ (Subtype.ext (funext fun y ↦ by simp))

private theorem sectionsEquiv_homToVirtualOrientationSheafApp (h𝒜 : 𝒜.IsLocallyOrientable)
    (s : F.presheaf.obj (op U)) (y : U) :
    (h𝒜.virtualOrientationSectionsEquiv U
      (homToVirtualOrientationSheafApp F φ hφ h𝒜 U s)).val y =
      φ y.val (F.presheaf.germ U y.val y.property s) :=
  congrArg (fun t ↦ t.val y) ((h𝒜.virtualOrientationSectionsEquiv U).apply_symm_apply _)

/-- **Morphisms to the virtual orientation sheaf.** Let `F` be a sheaf of abelian groups on `X` with
homomorphisms `φ y` from its stalks to the fibres of `o_X`, such that `y ↦ φ y (s_y)` is a section
of `o_X` for every section `s` of `F` with germs `s_y`. These homomorphisms are the stalks of a
morphism `F ⟶ o_X`. -/
def homToVirtualOrientationSheaf (h𝒜 : 𝒜.IsLocallyOrientable) : F ⟶ h𝒜.virtualOrientationSheaf where
  hom :=
    { app U := AddCommGrpCat.ofHom (homToVirtualOrientationSheafApp F φ hφ h𝒜 U.unop)
      naturality U V i := by
        ext s
        refine (h𝒜.virtualOrientationSectionsEquiv V.unop).injective
          (Subtype.ext (funext fun y ↦ ?_))
        refine (sectionsEquiv_homToVirtualOrientationSheafApp F φ hφ h𝒜 _ y).trans (.trans ?_
          (h𝒜.virtualOrientationSectionsEquiv_map_apply i.unop
            (homToVirtualOrientationSheafApp F φ hφ h𝒜 U.unop s) y).symm)
        rw [sectionsEquiv_homToVirtualOrientationSheafApp]
        exact congrArg (φ y.val)
          (TopCat.Presheaf.germ_res_apply F.presheaf i.unop y.val y.property s) }

/-- The morphism `TauCeti.ImplicitAtlas.IsLocallyOrientable.homToVirtualOrientationSheaf` is `φ y`
on the stalks at `y`. The stalk map is written as a homomorphism between the types
`TopCat.Presheaf.stalk _ y`, the simp normal form of `(TopCat.Presheaf.stalkFunctor _ y).obj _`. -/
@[simp]
theorem virtualOrientationStalkEquiv_map_homToVirtualOrientationSheaf
    (h𝒜 : 𝒜.IsLocallyOrientable) (y : X)
    (t : (TopCat.Presheaf.stalk (X := TopCat.of X) F.presheaf y : AddCommGrpCat.{u})) :
    h𝒜.virtualOrientationStalkEquiv y
      (ConcreteCategory.hom (X := TopCat.Presheaf.stalk (X := TopCat.of X) F.presheaf y)
        (Y := TopCat.Presheaf.stalk (X := TopCat.of X) h𝒜.virtualOrientationSheaf.presheaf y)
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := TopCat.of X) y).map
          (h𝒜.homToVirtualOrientationSheaf F φ hφ).hom) t) = φ y t := by
  obtain ⟨U, hy, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf (x := y) t
  rw [TopCat.Presheaf.stalkFunctor_map_germ_apply]
  exact (h𝒜.virtualOrientationStalkEquiv_germ hy _).trans
    (sectionsEquiv_homToVirtualOrientationSheafApp F φ hφ h𝒜 s ⟨y, hy⟩)

/-- The morphism `TauCeti.ImplicitAtlas.IsLocallyOrientable.homToVirtualOrientationSheaf` takes a
section `s` of `F` to the family `y ↦ φ y (s_y)`. -/
@[simp]
theorem virtualOrientationSectionsEquiv_homToVirtualOrientationSheaf_app
    (h𝒜 : 𝒜.IsLocallyOrientable) (s : F.presheaf.obj (op U)) (y : U) :
    (h𝒜.virtualOrientationSectionsEquiv U
      ((h𝒜.homToVirtualOrientationSheaf F φ hφ).hom.app (op U) s)).val y =
      φ y.val (F.presheaf.germ U y.val y.property s) :=
  sectionsEquiv_homToVirtualOrientationSheafApp F φ hφ h𝒜 s y

/-- **Uniqueness of morphisms to the virtual orientation sheaf.** A morphism `F ⟶ o_X` which is
`φ y` on the stalks at every `y` is
`TauCeti.ImplicitAtlas.IsLocallyOrientable.homToVirtualOrientationSheaf`. -/
theorem eq_homToVirtualOrientationSheaf (h𝒜 : 𝒜.IsLocallyOrientable)
    (g : F ⟶ h𝒜.virtualOrientationSheaf)
    (hg : ∀ (y : X) (t : (TopCat.Presheaf.stalk (X := TopCat.of X) F.presheaf y :
      AddCommGrpCat.{u})), h𝒜.virtualOrientationStalkEquiv y
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := TopCat.of X) y).map g.hom t) =
        φ y t) :
    g = h𝒜.homToVirtualOrientationSheaf F φ hφ :=
  TopCat.Sheaf.hom_ext_of_stalkFunctor_map_eq fun y ↦ ConcreteCategory.hom_ext _ _ fun t ↦
    (h𝒜.virtualOrientationStalkEquiv y).injective ((hg y t).trans
      (h𝒜.virtualOrientationStalkEquiv_map_homToVirtualOrientationSheaf F φ hφ y t).symm)

end Uniqueness

/-- **Uniqueness of the virtual orientation sheaf.** Let `F` be a sheaf of abelian groups on `X`
with isomorphisms `φ y` from its stalks to the fibres of `o_X`, that is, with isomorphisms from the
stalk at each `y` to the lines `o_x(X_I) ⊗ o(E_I)^∨` of all regular lifts `x` of `y`, compatible
with the transitions. If these identifications carry sections of `F` to sections of the sheaves
`o(X_I) ⊗ o(E_I)^∨`, then there is a unique isomorphism `F ≅ o_X` compatible with them. -/
theorem existsUnique_iso_virtualOrientationSheaf (h𝒜 : 𝒜.IsLocallyOrientable)
    (F : TopCat.Sheaf AddCommGrpCat.{u} (TopCat.of X))
    (φ : ∀ y : X, (TopCat.Presheaf.stalk (X := TopCat.of X) F.presheaf y : AddCommGrpCat.{u}) ≃+
      𝒜.virtualOrientationFiber y)
    (hφ : ∀ (U : Opens X) (s : F.presheaf.obj (op U)),
      IsLocallyRepresentedSection fun y : U ↦ φ y.val (F.presheaf.germ U y.val y.property s)) :
    ∃! e : F ≅ h𝒜.virtualOrientationSheaf, ∀ (y : X)
      (t : (TopCat.Presheaf.stalk (X := TopCat.of X) F.presheaf y : AddCommGrpCat.{u})),
      h𝒜.virtualOrientationStalkEquiv y
        ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (X := TopCat.of X) y).map e.hom.hom t) =
        φ y t := by
  let f := h𝒜.homToVirtualOrientationSheaf F (fun y ↦ (φ y).toAddMonoidHom) hφ
  have hf := h𝒜.virtualOrientationStalkEquiv_map_homToVirtualOrientationSheaf F
    (fun y ↦ (φ y).toAddMonoidHom) hφ
  have hiso (y : TopCat.of X) :
      IsIso ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} y).map f.hom) := by
    rw [ConcreteCategory.isIso_iff_bijective]
    refine (Function.Bijective.of_comp_iff' (h𝒜.virtualOrientationStalkEquiv y).bijective _).1 ?_
    exact (funext (hf y) : h𝒜.virtualOrientationStalkEquiv y ∘ _ = φ y) ▸ (φ y).bijective
  have := TopCat.Presheaf.isIso_of_stalkFunctor_map_iso f
  exact ⟨asIso f, hf, fun e he ↦ Iso.ext (h𝒜.eq_homToVirtualOrientationSheaf F _ hφ e.hom he)⟩

end TauCeti.ImplicitAtlas.IsLocallyOrientable
