/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.OrientationLine

/-!
# Local constancy of the identifications of orientation lines of an implicit atlas

Let `𝒜` be an implicit atlas. The virtual orientation sheaf `o_X` (Pardon, Definition 4.1.3) is
glued from the orientation lines `o_x(X_I) ⊗ o(E_I)^∨` of the regular loci of the thickenings along
transitions built from two kinds of ingredients: the coordinate changes `c ↦ o × c` from `X_I` to
`X_J`, for `I ⊆ J` (`TauCeti.ImplicitAtlas.localHomologyCoordinateChange`), which the transitions
combine with the dual lines `o(E_I)^∨` so that `o` cancels
(`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transition`), and the transports between the
lifts of a point of `X` to one thickening (`TauCeti.ImplicitAtlas.liftTransport`). These are given
point by point. This file proves that they are locally constant, that is, that they are
isomorphisms of sheaves and not only of stalks: a family of local homology classes is locally the
family of restrictions of a single class (`TauCeti.IsLocallyRepresentedAt`) exactly when its image
is. In the degrees of the orientation lines, such families are the sections of the orientation
sheaves of the regular loci.

* **Coordinate changes.** Along the zero set `Z_IJ ⊆ X_J`, over the regular locus of `X_I`, the
  cross product with any class `o` of `H_r(E_(J ∖ I), E_(J ∖ I) ∖ 0; ℤ)` preserves locally
  represented families
  (`TauCeti.ImplicitAtlas.isLocallyRepresentedAt_localHomologyCoordinateChange`), and the cross
  product with an orientation also reflects them
  (`TauCeti.ImplicitAtlas.isLocallyRepresentedAt_localHomologyCoordinateChange_iff`).
* **Transport along a group element.** The orientation transport along a fixed `g ∈ Γ_I` preserves
  and reflects locally represented families
  (`TauCeti.ImplicitAtlas.isLocallyRepresentedAt_orientationTransport_iff`).
* **Transport between lifts.** Let `p` and `p'` be two continuous families of regular lifts of the
  same points of `X`. The group element which carries `p y` to `p' y` may jump with `y`. In a
  locally orientable atlas the lift transports from `p y` to `p' y` nevertheless preserve and
  reflect locally represented families
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.isLocallyRepresentedAt_liftTransport_iff`), because an
  element fixing a regular zero `x` fixes the germs at `x` of locally represented families
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.eventually_orientationTransport_eq`). So such a
  family is invariant under all of `Γ_I` near `x`
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.eventually_prod_orientationTransport_eq`).

The sheaf `o_X` is constructed from these identifications in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Sheaf.Basic`.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases) and Definitions 4.1.1–4.1.3 (orientation lines, local orientability and the virtual
  orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Filter Module Set Topology

namespace TauCeti.ImplicitAtlas

variable {Y : Type*} [TopologicalSpace Y] {y₀ : Y}

/-! ### Coordinate changes -/

section CoordinateChange

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d) {I J : Finset A}

/-- **Coordinate changes preserve locally represented families.** Let `q y ∈ Z_IJ` be points over
the regular locus of `X_I`, and let `c y` be local homology classes of `X_I` at the points
`ψ_IJ (q y)`. If this family is locally represented at `y₀`, then so is the family `o × c y` of
local homology classes of `X_J` at the points `q y`, for every class `o` of `E_(J ∖ I)` at `0`. -/
theorem isLocallyRepresentedAt_localHomologyCoordinateChange (hIJ : I ⊆ J)
    {q : Y → kuranishiZeroSet 𝒜.kuranishi I J}
    (hreg : ∀ y, 𝒜.footprintMap hIJ (q y) ∈ 𝒜.regLocus I) (hq : ContinuousAt q y₀) {r : ℕ}
    (o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r) {k : ℕ}
    {c : ∀ y, (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      {𝒜.footprintMap hIJ (q y)} k : ModuleCat.{0} ℤ)}
    (hc : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
      (fun y ↦ 𝒜.footprintMap hIJ (q y)) k c y₀) :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (q y).val) (r + k)
      (fun y ↦ 𝒜.localHomologyCoordinateChange hIJ (q y) (hreg y) o k (c y)) y₀ := by
  -- The family `c`, read in the zero set `Z_IJ`.
  have hc' : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) q k
      (fun y ↦ (𝒜.localHomologyFootprintMapIso (ModuleCat.of ℤ (ULift.{0} ℤ)) hIJ (q y)
        (hreg y) k).inv (c y)) y₀ :=
    (𝒜.isLocallyRepresentedAt_localHomologyFootprintMapIso_hom_iff _ hIJ hreg hq).1
      (hc.congr (.of_forall fun y ↦ (Iso.inv_hom_id_apply _ _).symm))
  -- One chart at `q y₀` computes the coordinate changes at all nearby points.
  obtain ⟨m, -, e, hxe, he⟩ := 𝒜.exists_openPartialHomeomorph_fst hIJ (q y₀) (hreg y₀)
  have hq' : ContinuousAt (fun y ↦ (q y).val) y₀ := continuous_subtypeVal.continuousAt.comp hq
  refine hc'.sliceCross e (𝒜.mem_kuranishiZeroSet_iff_fst_eq_zero he) hq o
    ((hq'.eventually_mem (e.open_source.mem_nhds hxe)).mono fun y hy ↦ ⟨hy, ?_⟩)
  rw [𝒜.localHomologyCoordinateChange_eq hIJ (q y) (hreg y) e hy he, ConcreteCategory.comp_apply]

/-- **The coordinate changes of orientation lines are locally constant.** For an orientation `o` of
the normal directions `E_(J ∖ I)`, a family `c y` of local homology classes of `X_I` at the points
`ψ_IJ (q y)` is locally represented at `y₀` exactly when the family `o × c y` of local homology
classes of `X_J` at the points `q y` is. -/
theorem isLocallyRepresentedAt_localHomologyCoordinateChange_iff (hIJ : I ⊆ J)
    {q : Y → kuranishiZeroSet 𝒜.kuranishi I J}
    (hreg : ∀ y, 𝒜.footprintMap hIJ (q y) ∈ 𝒜.regLocus I) (hq : ContinuousAt q y₀) {r : ℕ}
    (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r)
    {o : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r} (ho : IsLocalOrientation 0 r o) {k : ℕ}
    {c : ∀ y, (localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      {𝒜.footprintMap hIJ (q y)} k : ModuleCat.{0} ℤ)} :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (q y).val) (r + k)
        (fun y ↦ 𝒜.localHomologyCoordinateChange hIJ (q y) (hreg y) o k (c y)) y₀ ↔
      IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ))
        (fun y ↦ 𝒜.footprintMap hIJ (q y)) k c y₀ :=
  ⟨.of_map _ (fun _ ↦ 𝒜.isLocallyRepresentedAt_localHomologyCoordinateChange hIJ hreg hq o)
    (.of_forall fun y ↦ ((ConcreteCategory.isIso_iff_bijective _).1
      (𝒜.isIso_localHomologyCoordinateChange hIJ (q y) (hreg y) hr ho k)).1)
    ((𝒜.continuous_footprintMap hIJ).continuousAt.comp hq)
    (continuous_subtypeVal.continuousAt.comp hq),
  𝒜.isLocallyRepresentedAt_localHomologyCoordinateChange hIJ hreg hq o⟩

end CoordinateChange

/-! ### Transport along a group element -/

variable {A : Type*} {Γ : A → Type*} [∀ α, Group (Γ α)] {E : A → Type*} {T : Finset A → Type}
  [∀ I, TopologicalSpace (T I)] {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {I : Finset A}

/-- **The orientation transport along a fixed group element is locally constant.** For `g ∈ Γ_I`
and points with `g (p y) = p' y`, a family of local homology classes of `X_I` at the points `p y` is
locally represented at `y₀` exactly when its transport along `g` to the points `p' y` is. -/
theorem isLocallyRepresentedAt_orientationTransport_iff [∀ α, AddCommGroup (E α)]
    [∀ α, Module ℝ (E α)] (ρ : ∀ α, Representation ℝ (Γ α) (E α)) [T2Space (T I)]
    (g : (α : I) → Γ α) {p p' : Y → T I} (hg : ∀ y, act I g (p y) = p' y)
    (hp : ContinuousAt p y₀) {k : ℕ}
    {c : ∀ y, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {p y} k : ModuleCat.{0} ℤ)} :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p' k
        (fun y ↦ orientationTransport ρ g (hg y) k (c y)) y₀ ↔
      IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p k c y₀ := by
  have key : ∀ c : ∀ y, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {p y} k : ModuleCat.{0} ℤ),
      IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p k c y₀ →
        IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) p' k
          (fun y ↦ orientationTransport ρ g (hg y) k (c y)) y₀ := by
    intro c hc
    have hsmul {P Q : ModuleCat.{0} ℤ} (f : P ⟶ Q) (n : ℤ) (z : P) :
        n • ConcreteCategory.hom f z = ConcreteCategory.hom (n • f) z := by simp
    have hmap := hc.localHomologyIso hp (act I g).toOpenPartialHomeomorph (p' := p')
      (α' := fun y ↦ localHomologyMap (ModuleCat.of ℤ (ULift.{0} ℤ)) (act I g).toContinuousMap
        (Homeomorph.preimage_singleton_subset_of_apply_eq (hg y)) k (c y))
      (.of_forall fun y ↦ ⟨by simp, by simpa using hg y, by
        rw [OpenPartialHomeomorph.localHomologyIso_hom_eq_localHomologyMap _ _ _ _
          (j := (act I g).toContinuousMap) (.of_forall fun _ ↦ by simp)]⟩)
    refine (hmap.smul (SignType.sign (LinearMap.det
      (Representation.externalPi (fun α : I ↦ ρ α) g)) : ℤ)).congr (.of_forall fun y ↦ ?_)
    rw [orientationTransport_def]
    -- The scalar action of the `ℤ`-module and the one of its additive group agree.
    exact (int_smul_eq_zsmul _ _ _).trans (hsmul _ _ _)
  have hp' : ContinuousAt p' y₀ := by
    rw [← funext hg]
    exact (act I g).continuous.continuousAt.comp hp
  refine ⟨.of_map _ key (.of_forall fun y ↦ ?_) hp hp', key c⟩
  rw [← orientationTransportIso_hom]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1

/-! ### Transport between lifts -/

namespace IsLocallyOrientable

variable [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  {ρ : ∀ α, Representation ℝ (Γ α) (E α)} [DecidableEq A] [∀ α, Finite (Γ α)]
  [∀ α, FiniteDimensional ℝ (E α)] [∀ I, T2Space (T I)] {X : Type*} [TopologicalSpace X] {d : ℤ}
  {𝒜 : ImplicitAtlas Γ E ρ T act X d} {n : ℕ}

/-- **Stabilizers fix germs of locally represented families.** In a locally orientable atlas, let
`g ∈ Γ_I` fix a regular zero `x`, and let `c` be a family of classes in the degree
`n = d + dim E_I` which is locally represented at `x`. Then the orientation transport along `g`
carries `c z` to `c (g z)` for all `z ∈ X_I` near `x`, whether or not `z` is a zero. -/
theorem eventually_orientationTransport_eq (h𝒜 : 𝒜.IsLocallyOrientable) {x : T I}
    (hx : x ∈ 𝒜.regLocus I) (hx₀ : x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) {g : (α : I) → Γ α}
    (hg : act I g x = x) (hn : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    {c : ∀ z : T I, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {z} n : ModuleCat.{0} ℤ)}
    (hc : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun z ↦ z) n c x) :
    ∀ᶠ z in 𝓝 x, ∀ (z' : T I) (hz : act I g z = z'),
      orientationTransport ρ g hz n (c z) = c z' := by
  have hgc : ContinuousAt (act I g) x := (act I g).continuous.continuousAt
  -- Both families along `z ↦ g z` are locally represented at `x`, where they agree.
  have h₁ := (isLocallyRepresentedAt_orientationTransport_iff ρ g (p := fun z ↦ z)
    (p' := fun z ↦ act I g z) (fun _ ↦ rfl) continuousAt_id).2 hc
  have h₂ : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun z ↦ act I g z) n
      (fun z ↦ c (act I g z)) x :=
    IsLocallyRepresentedAt.comp (p := fun z ↦ z) (α := c) (hg.symm ▸ hc) hgc
  have h₀ : ∀ x' (hx' : act I g x = x'), orientationTransport ρ g hx' n (c x) = c x' := by
    intro x' hx'
    obtain rfl : x = x' := hg.symm.trans hx'
    rw [h𝒜.orientationTransport_eq_id hx hx₀ hx' hn, ConcreteCategory.id_apply]
  filter_upwards [h₁.eventually_eq h₂ hgc (h₀ _ rfl)] with z hz z' hz'
  subst hz'
  exact hz

/-- **Locally represented families are invariant under the isotropy group.** In a locally orientable
atlas, let `x` be a regular zero in `X_I` and `c` a family of classes in the degree
`n = d + dim E_I` which is locally represented at `x`. Then for all `z` and `z'` near `x` and all
`g ∈ Γ_I` with `g z = z'`, the orientation transport along `g` carries `c z` to `c z'`. -/
theorem eventually_prod_orientationTransport_eq (h𝒜 : 𝒜.IsLocallyOrientable) {x : T I}
    (hx : x ∈ 𝒜.regLocus I) (hx₀ : x ∈ kuranishiZeroSet 𝒜.kuranishi ∅ I) {n : ℕ}
    (hn : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    {c : ∀ z : T I, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {z} n : ModuleCat.{0} ℤ)}
    (hc : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun z ↦ z) n c x) :
    ∀ᶠ q : T I × T I in 𝓝 (x, x), ∀ (g : (α : I) → Γ α) (hg : act I g q.1 = q.2),
      orientationTransport ρ g hg n (c q.1) = c q.2 := by
  refine eventually_all.2 fun g ↦ ?_
  by_cases hg : act I g x = x
  · exact (continuous_fst.tendsto (x, x)).eventually
      (h𝒜.eventually_orientationTransport_eq hx hx₀ hg hn hc) |>.mono fun q hq hgq ↦ hq _ hgq
  · have h₁ : ContinuousAt (fun q : T I × T I ↦ act I g q.1) (x, x) :=
      ((act I g).continuous.comp continuous_fst).continuousAt
    exact ((h₁.ne_iff_eventually_ne continuous_snd.continuousAt).1 hg).mono
      fun q hq hgq ↦ absurd hgq hq

/-- **The transports between lifts preserve locally represented families.** In a locally orientable
atlas, let `p y` and `p' y` be lifts to `X_I` of the same point of `X`, varying continuously at
`y₀`, with `p y₀` regular. If a family of classes at the points `p y`, in the degree
`n = d + dim E_I` of the orientation lines, is locally represented at `y₀`, then so is its image
under the lift transports to the points `p' y`. -/
theorem isLocallyRepresentedAt_liftTransport (h𝒜 : 𝒜.IsLocallyOrientable)
    {p p' : Y → kuranishiZeroSet 𝒜.kuranishi ∅ I}
    (h : ∀ y, 𝒜.footprintMap (Finset.empty_subset I) (p y) =
      𝒜.footprintMap (Finset.empty_subset I) (p' y))
    (hreg : (p y₀).val ∈ 𝒜.regLocus I) (hp : ContinuousAt p y₀) (hp' : ContinuousAt p' y₀)
    (hn : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    {c : ∀ y, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {(p y).val} n : ModuleCat.{0} ℤ)}
    (hc : IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (p y).val) n c y₀) :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (p' y).val) n
      (fun y ↦ 𝒜.liftTransport (h y) n (c y)) y₀ := by
  have hpv : ContinuousAt (fun y ↦ (p y).val) y₀ := continuous_subtypeVal.continuousAt.comp hp
  have hpv' : ContinuousAt (fun y ↦ (p' y).val) y₀ := continuous_subtypeVal.continuousAt.comp hp'
  -- Transport along one element `g₀` with `g₀ (p y₀) = p' y₀`, and extend the result to a family
  -- `a` on a neighbourhood of `p' y₀`.
  obtain ⟨g₀, -, hg₀⟩ := (𝒜.footprintMap_eq_footprintMap_iff _ _ _).1 (h y₀)
  have hreg' : (p' y₀).val ∈ 𝒜.regLocus I := 𝒜.mem_regLocus_of_footprintMap_eq _ (h y₀) hreg
  obtain ⟨a, ha, hac⟩ := ((isLocallyRepresentedAt_orientationTransport_iff ρ g₀
    (p' := fun y ↦ act I g₀ (p y).val) (fun _ ↦ rfl) hpv).2 hc).exists_eventually_eq_comp
  rw [hg₀] at ha
  have hpg : Tendsto (fun y ↦ act I g₀ (p y).val) (𝓝 y₀) (𝓝 (p' y₀).val) :=
    hg₀ ▸ (act I g₀).continuous.continuousAt.comp hpv
  -- For `y` near `y₀`, every `g` with `g (p y) = p' y` also satisfies `g (p y₀) = p' y₀`, so
  -- `g g₀⁻¹` fixes `p' y₀` and hence the germ of `a`.
  have key : ∀ᶠ y in 𝓝 y₀, ∀ (g : (α : I) → Γ α) (hg : act I g (p y).val = (p' y).val),
      orientationTransport ρ g hg n (c y) = a (p' y).val := by
    refine eventually_all.2 fun g ↦ ?_
    by_cases hg : act I g (p y₀).val = (p' y₀).val
    · have hfix : act I (g * g₀⁻¹) (p' y₀).val = (p' y₀).val :=
        Homeomorph.map_mul_apply_eq (Homeomorph.map_inv_apply_eq hg₀) hg
      filter_upwards [hac, hpg.eventually
        (h𝒜.eventually_orientationTransport_eq hreg' (p' y₀).property hfix hn ha)] with y hy hya hgy
      have hgy' : act I (g * g₀⁻¹) (act I g₀ (p y).val) = (p' y).val :=
        Homeomorph.map_mul_apply_eq (Homeomorph.map_inv_apply_eq rfl) hgy
      rw [← hya _ hgy', hy, ← ConcreteCategory.comp_apply, orientationTransport_comp,
        orientationTransport_congr ρ (inv_mul_cancel_right g g₀)]
    · have hgp : ContinuousAt (fun y ↦ act I g (p y).val) y₀ :=
        (act I g).continuous.continuousAt.comp hpv
      exact ((hgp.ne_iff_eventually_ne hpv').1 hg).mono fun y hy hgy ↦ absurd hgy hy
  refine (ha.comp (q := fun y ↦ (p' y).val) hpv').congr (key.mono fun y hy ↦ ?_)
  obtain ⟨g, hg, hgy⟩ := 𝒜.exists_liftTransport_eq (h y) n
  rw [hgy, hy g hg]

/-- **The transports between lifts are locally constant.** In a locally orientable atlas, let `p y`
and `p' y` be lifts to `X_I` of the same point of `X`, varying continuously at `y₀`, with `p y₀`
regular. In the degree `n = d + dim E_I` of the orientation lines, a family of classes at the points
`p y` is locally represented at `y₀` exactly when its image under the lift transports to the points
`p' y` is. -/
theorem isLocallyRepresentedAt_liftTransport_iff (h𝒜 : 𝒜.IsLocallyOrientable)
    {p p' : Y → kuranishiZeroSet 𝒜.kuranishi ∅ I}
    (h : ∀ y, 𝒜.footprintMap (Finset.empty_subset I) (p y) =
      𝒜.footprintMap (Finset.empty_subset I) (p' y))
    (hreg : (p y₀).val ∈ 𝒜.regLocus I) (hp : ContinuousAt p y₀) (hp' : ContinuousAt p' y₀)
    (hn : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    {c : ∀ y, (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {(p y).val} n : ModuleCat.{0} ℤ)} :
    IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (p' y).val) n
        (fun y ↦ 𝒜.liftTransport (h y) n (c y)) y₀ ↔
      IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (p y).val) n c y₀ := by
  have hpv : ContinuousAt (fun y ↦ (p y).val) y₀ := continuous_subtypeVal.continuousAt.comp hp
  refine ⟨.of_map _ (fun _ ↦ h𝒜.isLocallyRepresentedAt_liftTransport h hreg hp hp' hn) ?_ hpv
    (continuous_subtypeVal.continuousAt.comp hp'),
    h𝒜.isLocallyRepresentedAt_liftTransport h hreg hp hp' hn⟩
  filter_upwards [hpv.eventually_mem ((𝒜.isOpen_regLocus I).mem_nhds hreg)] with y hy
  rw [← h𝒜.liftTransportIso_hom hy (h y) hn]
  exact ((ConcreteCategory.isIso_iff_bijective _).1 inferInstance).1

end IsLocallyOrientable

end TauCeti.ImplicitAtlas
