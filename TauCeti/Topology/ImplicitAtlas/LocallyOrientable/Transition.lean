/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Cocycle
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.LocallyConstant

/-!
# Transitions between the orientation lines of an implicit atlas

Let `𝒜` be an implicit atlas of virtual dimension `d`, and let `x` be a zero of `s_I` in the regular
locus of the thickening `X_I`. At the image of `x` in `X`, the virtual orientation sheaf `o_X` has
the line `o_x(X_I) ⊗ o(E_I)^∨`, where `o_x(X_I) = Hₙ(X_I, X_I ∖ {x}; ℤ)` for `n = d + dim E_I` and
`o(E_I) = H_m(E_I, E_I ∖ 0; ℤ)` for `m = dim E_I` (Pardon, Definition 4.1.3). This file treats that
line as the group of homomorphisms `o(E_I) → o_x(X_I)`
(`TauCeti.ImplicitAtlas.OrientationLine`), which evaluation at an orientation of `E_I` identifies
with `o_x(X_I)` (`TauCeti.ImplicitAtlas.OrientationLine.evalEquiv`). It assembles the coordinate
changes and the lift transports into isomorphisms between the lines at different lifts of one point
of `X`.

Let `I ⊆ J`, and let `x ∈ X_I` and `y ∈ X_J` lift the same point of `X`, with `x` regular. The
**transition** (`TauCeti.ImplicitAtlas.orientationLineTransition`) is the isomorphism from the line
at `x` to the line at `y` which takes `ℓ : o(E_I) → o_x(X_I)` to the homomorphism `ℓ'` with

`ℓ' (o' × o) = o' × ℓ o`  for `o' ∈ o(E_(J ∖ I))` and `o ∈ o(E_I)`

(`TauCeti.ImplicitAtlas.orientationLineTransition_apply`). On the left `o' × o` is the product of
normal classes `TauCeti.localHomologySdiffCross`; on the right `ℓ o` is first moved from `x` to the
lift `ψ_IJ y` by the lift transport and then multiplied by `o'` through the coordinate change
`TauCeti.ImplicitAtlas.localHomologyCoordinateChange`. Since `o'` occurs on both sides, the
transition does not depend on an orientation of `E_(J ∖ I)`.

In a locally orientable atlas the transitions have two further properties:

* **Independence of the lifts.** They are compatible with the lift transports in the source and in
  the target
  (`TauCeti.ImplicitAtlas.IsLocallyOrientable.orientationLineTransition_liftTransport`,
  `TauCeti.ImplicitAtlas.IsLocallyOrientable.liftTransport_orientationLineTransition`), so between
  the lines at regular lifts to `X_I` and to `X_J` of a point of `X` they give one identification.
* **Local constancy.** Along continuous families of lifts they preserve and reflect locally
  represented families of homomorphisms, that is, sections of the orientation sheaves:
  `TauCeti.ImplicitAtlas.IsLocallyOrientable.isLocallyRepresentedAt_orientationLineTransition_iff`.

The composition of the transitions for `I ⊆ J ⊆ K` and the sheaf glued from them are not treated
here.

## Implementation notes

The degrees `m` and `n` are parameters of the lines, and the degrees of source and target of a
transition are related by equations `r + m = m'` and `r + n = n'`, with `r = dim E_(J ∖ I)`. The
equality of `r + (dim E_I)` and `dim E_J` holds only propositionally, and with these equations as
hypotheses no cast appears in the type of a line. The space `E_I` is written as the product over
`I ∖ ∅`, the form in which `TauCeti.localHomologySdiffCross` multiplies its orientations.

## References

* J. Pardon, *An algebraic approach to virtual fundamental cycles on moduli spaces of
  pseudo-holomorphic curves*, Geom. Topol. 20 (2016), 779–1034, Definition 3.1.1 (implicit
  atlases) and Definitions 4.1.1–4.1.3 (orientation lines, local orientability and the virtual
  orientation sheaf).
-/

public section

noncomputable section

open CategoryTheory Module Set Topology

namespace TauCeti.ImplicitAtlas

/-! ### Orientation lines -/

section Line

variable {A : Type} [DecidableEq A] {E : A → Type} [∀ α, NormedAddCommGroup (E α)]
  [∀ α, NormedSpace ℝ (E α)]

variable (E) in
/-- The line `Hₙ(M, M ∖ {x}; ℤ) ⊗ H_m(E_I, E_I ∖ 0; ℤ)^∨`, as the group of homomorphisms from the
local homology of the obstruction space `E_I` at `0` to that of the space `M` at the point `x`. For
`M = X_I`, `m = dim E_I` and `n = d + dim E_I` it is the line `o_x(X_I) ⊗ o(E_I)^∨` of a regular
zero `x`. -/
abbrev OrientationLine {M : Type} [TopologicalSpace M] (I : Finset A) (x : M) (m n : ℕ) : Type :=
  (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(I \ ∅)) → E α)) m :
      ModuleCat.{0} ℤ) →+
    (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} n : ModuleCat.{0} ℤ)

variable [∀ α, FiniteDimensional ℝ (E α)] {I J : Finset A}

/-- For `I ⊆ J` and an orientation `o'` of `E_(J ∖ I)`, the isomorphism `o ↦ o' × o` from the local
homology of `E_I` at `0` to that of `E_J`. -/
def obstructionCrossEquiv (hIJ : I ⊆ J) {r : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r)
    (o' : LocalOrientation ((α : ↥(J \ I)) → E α) 0 r) {m m' : ℕ} (hm : r + m = m') :
    (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(I \ ∅)) → E α)) m :
        ModuleCat.{0} ℤ) ≃+
      (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(J \ ∅)) → E α)) m' :
        ModuleCat.{0} ℤ) :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun o ↦ eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ((α : ↥(J \ ∅)) → E α))) hm)
      (localHomologySdiffCross (Finset.empty_subset I) hIJ o'.val o)) fun o₁ o₂ ↦ by
        rw [localHomologySdiffCross_add_right, map_add])
    ((ConcreteCategory.bijective_of_isIso (eqToHom (congrArg (localHomology
        (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(J \ ∅)) → E α))) hm))).comp
      (o'.property.bijective_localHomologySdiffCross _ hIJ hr m))

/-- `TauCeti.ImplicitAtlas.obstructionCrossEquiv` is the product of normal classes with `o'`. -/
@[simp]
theorem obstructionCrossEquiv_apply (hIJ : I ⊆ J) {r : ℕ}
    (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r)
    (o' : LocalOrientation ((α : ↥(J \ I)) → E α) 0 r) {m m' : ℕ} (hm : r + m = m')
    (o : (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(I \ ∅)) → E α)) m :
        ModuleCat.{0} ℤ)) :
    obstructionCrossEquiv hIJ hr o' hm o =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
        ({0} : Set ((α : ↥(J \ ∅)) → E α))) hm)
      (localHomologySdiffCross (Finset.empty_subset I) hIJ o'.val o) := (rfl)

/-- **A line is a local homology group.** A local orientation `o` of `E_I` identifies the group of
homomorphisms from the local homology of `E_I` in the dimension `m = dim E_I` to `Hₙ(M, M ∖ {x}; ℤ)`
with `Hₙ(M, M ∖ {x}; ℤ)`, by evaluation at `o`. -/
def OrientationLine.evalEquiv {M : Type} [TopologicalSpace M] (x : M) {m : ℕ}
    (hm : finrank ℝ ((α : ↥(I \ ∅)) → E α) = m) (o : LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 m)
    (n : ℕ) : OrientationLine E I x m n ≃+
      (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {x} n : ModuleCat.{0} ℤ) :=
  (LocalOrientation.linearEquiv hm o).toAddEquiv.symm.addMonoidHomCongrLeft.trans
    (zmultiplesAddHom _).symm

/-- `TauCeti.ImplicitAtlas.OrientationLine.evalEquiv` is evaluation at the orientation. -/
@[simp]
theorem OrientationLine.evalEquiv_apply {M : Type} [TopologicalSpace M] (x : M) {m : ℕ}
    (hm : finrank ℝ ((α : ↥(I \ ∅)) → E α) = m) (o : LocalOrientation ((α : ↥(I \ ∅)) → E α) 0 m)
    (n : ℕ) (ℓ : OrientationLine E I x m n) : evalEquiv x hm o n ℓ = ℓ o.val := by
  simp [evalEquiv]

end Line

/-! ### Transitions -/

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ} (𝒜 : ImplicitAtlas Γ E ρ T act X d) {I J : Finset A}

/-- **The transition between orientation lines.** Let `I ⊆ J`, and let `x ∈ X_I` and `y ∈ X_J` lift
the same point of `X`, with `x` regular. The transition is the isomorphism from the line of `x` to
the line of `y` which takes `ℓ` to the homomorphism with the value `o' × ℓ o` at `o' × o`
(`TauCeti.ImplicitAtlas.orientationLineTransition_apply`). It is defined through a choice of an
orientation `o'` of `E_(J ∖ I)`, on which it does not depend. -/
def orientationLineTransition (hIJ : I ⊆ J) {x : kuranishiZeroSet 𝒜.kuranishi ∅ I}
    {y : kuranishiZeroSet 𝒜.kuranishi ∅ J} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset J) y)
    {r m n m' n' : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r) (hm : r + m = m')
    (hn : r + n = n') : OrientationLine E I x.val m n ≃+ OrientationLine E J y.val m' n' :=
  let o' : LocalOrientation ((α : ↥(J \ I)) → E α) 0 r :=
    (LocalOrientation.nonempty (E := (α : ↥(J \ I)) → E α) hr 0).some
  (obstructionCrossEquiv hIJ hr o' hm).addMonoidHomCongrLeft.trans
    (asIso (𝒜.liftTransport (𝒜.footprintMap_eq_footprintLift hIJ h) n) ≪≫
      𝒜.localHomologyCoordinateChangeIso hIJ (𝒜.liftToZeroSet I y)
        (𝒜.footprintLift_mem_regLocus hIJ hx h) hr o'.property n ≪≫
      eqToIso (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {y.val})
        hn)).toLinearEquiv.toAddEquiv.addMonoidHomCongrRight

/-- **Characterization of the transition.** The transition of `ℓ` takes the value `o' × ℓ o` at
`o' × o`, for all classes `o'` of `E_(J ∖ I)` and `o` of `E_I`, where `ℓ o` is moved to the lift
`ψ_IJ y` by the lift transport and then multiplied by `o'` through the coordinate change. -/
@[simp]
theorem orientationLineTransition_apply (hIJ : I ⊆ J) {x : kuranishiZeroSet 𝒜.kuranishi ∅ I}
    {y : kuranishiZeroSet 𝒜.kuranishi ∅ J} (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset J) y)
    {r m n m' n' : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r) (hm : r + m = m')
    (hn : r + n = n') (ℓ : OrientationLine E I x.val m n)
    (o' : localHomology (A := ModuleCat.{0} ℤ) (ModuleCat.of ℤ (ULift.{0} ℤ))
      ({0} : Set ((α : ↥(J \ I)) → E α)) r)
    (o : (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) ({0} : Set ((α : ↥(I \ ∅)) → E α)) m :
        ModuleCat.{0} ℤ)) :
    𝒜.orientationLineTransition hIJ hx h hr hm hn ℓ
        (eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ))
          ({0} : Set ((α : ↥(J \ ∅)) → E α))) hm)
          (localHomologySdiffCross (Finset.empty_subset I) hIJ o' o)) =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {y.val}) hn)
        (𝒜.localHomologyCoordinateChange hIJ (𝒜.liftToZeroSet I y)
          (𝒜.footprintLift_mem_regLocus hIJ hx h) o' n
          (𝒜.liftTransport (𝒜.footprintMap_eq_footprintLift hIJ h) n (ℓ o))) := by
  set o₀ : LocalOrientation ((α : ↥(J \ I)) → E α) 0 r :=
    (LocalOrientation.nonempty (E := (α : ↥(J \ I)) → E α) hr 0).some with ho₀
  have key : 𝒜.orientationLineTransition hIJ hx h hr hm hn ℓ
        (obstructionCrossEquiv hIJ hr o₀ hm o) =
      eqToHom (congrArg (localHomology (ModuleCat.of ℤ (ULift.{0} ℤ)) {y.val}) hn)
        (𝒜.localHomologyCoordinateChange hIJ (𝒜.liftToZeroSet I y)
          (𝒜.footprintLift_mem_regLocus hIJ hx h) o₀.val n
          (𝒜.liftTransport (𝒜.footprintMap_eq_footprintLift hIJ h) n (ℓ o))) := by
    simp [orientationLineTransition, ← ho₀, -obstructionCrossEquiv_apply]
  obtain ⟨c, rfl⟩ := (isLocalOrientation_iff _ _ _).1 o₀.property o'
  rw [obstructionCrossEquiv_apply] at key
  rw [localHomologySdiffCross_zsmul_left, localHomologyCoordinateChange_zsmul, map_zsmul, map_zsmul,
    key]
  simp

namespace IsLocallyOrientable

variable {𝒜}

/-- **The transition does not depend on the lift in the source.** In a locally orientable atlas, let
`x` and `x'` in `X_I` and `y` in `X_J` lift the same point of `X`, with `x` regular. In the degree
`n = d + dim E_I` of the orientation lines, moving a homomorphism from `x` to `x'` by the lift
transport and then applying the transition from `x'` to `y` is applying the transition from `x`
to `y`. -/
theorem orientationLineTransition_liftTransport (h𝒜 : 𝒜.IsLocallyOrientable) (hIJ : I ⊆ J)
    {x x' : kuranishiZeroSet 𝒜.kuranishi ∅ I} {y : kuranishiZeroSet 𝒜.kuranishi ∅ J}
    (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset I) x')
    (h' : 𝒜.footprintMap (Finset.empty_subset I) x' = 𝒜.footprintMap (Finset.empty_subset J) y)
    {r m n m' n' : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r) (hm : r + m = m')
    (hn : r + n = n') (hnd : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (ℓ : OrientationLine E I x.val m n) :
    𝒜.orientationLineTransition hIJ (𝒜.mem_regLocus_of_footprintMap_eq _ h hx) h' hr hm hn
        ((𝒜.liftTransport h n).hom.toAddMonoidHom.comp ℓ) =
      𝒜.orientationLineTransition hIJ hx (h.trans h') hr hm hn ℓ := by
  obtain ⟨o'⟩ := LocalOrientation.nonempty (M := (α : ↥(J \ I)) → E α) hr 0
  ext w
  obtain ⟨o, rfl⟩ := (obstructionCrossEquiv hIJ hr o' hm).surjective w
  rw [obstructionCrossEquiv_apply, orientationLineTransition_apply, orientationLineTransition_apply]
  have := ConcreteCategory.congr_hom (h𝒜.liftTransport_comp hx h
    (𝒜.footprintMap_eq_footprintLift hIJ h') hnd) (ℓ o)
  rw [ConcreteCategory.comp_apply] at this
  rw [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, this]

/-- **The transition does not depend on the lift in the target.** In a locally orientable atlas, let
`x` in `X_I` and `y` and `y'` in `X_J` lift the same point of `X`, with `x` regular. In the degrees
`n = d + dim E_I` and `n' = d + dim E_J` of the orientation lines, the transition from `x` to `y`
followed by the lift transport from `y` to `y'` is the transition from `x` to `y'`. -/
theorem liftTransport_orientationLineTransition (h𝒜 : 𝒜.IsLocallyOrientable) (hIJ : I ⊆ J)
    {x : kuranishiZeroSet 𝒜.kuranishi ∅ I} {y y' : kuranishiZeroSet 𝒜.kuranishi ∅ J}
    (hx : x.val ∈ 𝒜.regLocus I)
    (h : 𝒜.footprintMap (Finset.empty_subset I) x = 𝒜.footprintMap (Finset.empty_subset J) y)
    (h' : 𝒜.footprintMap (Finset.empty_subset J) y = 𝒜.footprintMap (Finset.empty_subset J) y')
    {r m n m' n' : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r) (hm : r + m = m')
    (hn : r + n = n') (hnd : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (hnd' : (n' : ℤ) = d + ∑ α ∈ J, (finrank ℝ (E α) : ℤ))
    (ℓ : OrientationLine E I x.val m n) :
    (𝒜.liftTransport h' n').hom.toAddMonoidHom.comp
        (𝒜.orientationLineTransition hIJ hx h hr hm hn ℓ) =
      𝒜.orientationLineTransition hIJ hx (h.trans h') hr hm hn ℓ := by
  subst hm hn
  obtain ⟨o'⟩ := LocalOrientation.nonempty (M := (α : ↥(J \ I)) → E α) hr 0
  have hmaps : 𝒜.liftTransport (𝒜.footprintMap_eq_footprintLift hIJ h) n ≫
        𝒜.localHomologyCoordinateChange hIJ (𝒜.liftToZeroSet I y)
          (𝒜.footprintLift_mem_regLocus hIJ hx h) o'.val n ≫ 𝒜.liftTransport h' (r + n) =
      𝒜.liftTransport (𝒜.footprintMap_eq_footprintLift hIJ (h.trans h')) n ≫
        𝒜.localHomologyCoordinateChange hIJ (𝒜.liftToZeroSet I y')
          (𝒜.footprintLift_mem_regLocus hIJ hx (h.trans h')) o'.val n := by
    rw [h𝒜.localHomologyCoordinateChange_comp_liftTransport hIJ h' _ hnd hnd',
      h𝒜.liftTransport_comp_assoc hx _ _ hnd]
  ext w
  obtain ⟨o, rfl⟩ := (obstructionCrossEquiv hIJ hr o' rfl).surjective w
  have := ConcreteCategory.congr_hom hmaps (ℓ o)
  simp only [ConcreteCategory.comp_apply] at this
  rw [AddMonoidHom.comp_apply, obstructionCrossEquiv_apply, orientationLineTransition_apply,
    orientationLineTransition_apply]
  simp only [eqToHom_refl, ConcreteCategory.id_apply]
  exact this

/-- **The transitions are locally constant.** In a locally orientable atlas, let `a y ∈ X_I` and
`b y ∈ X_J` be lifts of the same points of `X` which are continuous at `y₀`, with `a y` regular. Let
`ℓ y` be homomorphisms in the lines at the points `a y`, in the degree `n = d + dim E_I` of the
orientation lines. The families `y ↦ ℓ y o` are locally
represented at `y₀` for all `o` exactly when the families of values of the transitions of `ℓ y` to
the points `b y` are. -/
theorem isLocallyRepresentedAt_orientationLineTransition_iff
    (h𝒜 : 𝒜.IsLocallyOrientable) (hIJ : I ⊆ J) {Y : Type*} [TopologicalSpace Y] {y₀ : Y}
    {a : Y → kuranishiZeroSet 𝒜.kuranishi ∅ I} {b : Y → kuranishiZeroSet 𝒜.kuranishi ∅ J}
    (ha : ContinuousAt a y₀) (hb : ContinuousAt b y₀) (hreg : ∀ y, (a y).val ∈ 𝒜.regLocus I)
    (h : ∀ y, 𝒜.footprintMap (Finset.empty_subset I) (a y) =
      𝒜.footprintMap (Finset.empty_subset J) (b y))
    {r m n m' n' : ℕ} (hr : finrank ℝ ((α : ↥(J \ I)) → E α) = r) (hm : r + m = m')
    (hn : r + n = n') (hnd : (n : ℤ) = d + ∑ α ∈ I, (finrank ℝ (E α) : ℤ))
    (ℓ : ∀ y, OrientationLine E I (a y).val m n) :
    (∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (b y).val) n'
        (fun y ↦ 𝒜.orientationLineTransition hIJ (hreg y) (h y) hr hm hn (ℓ y) o) y₀) ↔
      ∀ o, IsLocallyRepresentedAt (ModuleCat.of ℤ (ULift.{0} ℤ)) (fun y ↦ (a y).val) n
        (fun y ↦ ℓ y o) y₀ := by
  obtain ⟨o₁⟩ := LocalOrientation.nonempty (M := (α : ↥(J \ I)) → E α) hr 0
  rw [(obstructionCrossEquiv hIJ hr o₁ hm).surjective.forall]
  refine forall_congr' fun o ↦ ?_
  subst hm hn
  have hreg' (y : Y) : 𝒜.footprintMap hIJ (𝒜.liftToZeroSet I (b y)) ∈ 𝒜.regLocus I :=
    𝒜.footprintLift_mem_regLocus hIJ (hreg y) (h y)
  have hb' : ContinuousAt (fun y ↦ 𝒜.liftToZeroSet I (b y)) y₀ :=
    (𝒜.continuous_liftToZeroSet I).continuousAt.comp hb
  have hφ : ContinuousAt (fun y ↦ 𝒜.footprintLift hIJ (b y)) y₀ :=
    (𝒜.continuous_footprintLift hIJ).continuousAt.comp hb
  have h₁ := 𝒜.isLocallyRepresentedAt_localHomologyCoordinateChange_iff hIJ
    (q := fun y ↦ 𝒜.liftToZeroSet I (b y)) hreg' hb' hr o₁.property (k := n)
    (c := fun y ↦ 𝒜.liftTransport (𝒜.footprintMap_eq_footprintLift hIJ (h y)) n (ℓ y o))
  have h₂ := h𝒜.isLocallyRepresentedAt_liftTransport_iff (p := a)
    (p' := fun y ↦ 𝒜.footprintLift hIJ (b y))
    (fun y ↦ 𝒜.footprintMap_eq_footprintLift hIJ (h y)) (hreg y₀) ha hφ hnd
    (c := fun y ↦ ℓ y o)
  refine Iff.trans (iff_of_eq (congrArg (IsLocallyRepresentedAt _ _ _ · y₀) (funext fun y ↦ ?_)))
    (h₁.trans h₂)
  rw [obstructionCrossEquiv_apply, orientationLineTransition_apply]
  simp only [eqToHom_refl, ConcreteCategory.id_apply]

end IsLocallyOrientable

end TauCeti.ImplicitAtlas
