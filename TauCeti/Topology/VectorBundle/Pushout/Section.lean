/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorSquare.PatchedModule
public import TauCeti.Topology.VectorBundle.ContinuousSection.Pullback
public import TauCeti.Topology.VectorBundle.Pushout.Basic
import TauCeti.Topology.FiberBundle.Separation
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The sections of a clutched bundle form the patched module

Let `i : S ⟶ X` and `j : S ⟶ Y` be maps of compact Hausdorff spaces with pushout
`M = pushout i j`. The ring `C(M, 𝕜)` is the fibre product `D` of the restrictions
`C(X, 𝕜) → C(S, 𝕜)` and `C(Y, 𝕜) → C(S, 𝕜)` (`CompHaus.continuousMapPushoutRingEquiv`). For a
matrix `u ∈ GLₙ(C(S, 𝕜))`, this file compares:

* a vector bundle `E` over `M` clutched along `u`, presented by `TauCeti.ClutchingFrames i j u E`;
  one exists when restriction to `S` is surjective on one of the two legs
  (`TauCeti.exists_clutchingFrames`);
* the patched module `M(u) = {(a, b) | u a|_S = b|_S}` over `D`, `RingHom.patchedSubgroup`.

For every such `E`, reading a continuous section in the two frames of `E` is an isomorphism of the
module of continuous sections of `E` onto `M(u)`, semilinear along `C(M, 𝕜) ≃ D`
(`TauCeti.ClutchingFrames.sectionsEquiv`). Patched modules are right modules, hence modules over
`Dᵐᵒᵖ`, and the scalars are identified by `CompHaus.continuousMapPushoutOpRingEquiv`.

## Main definitions

* `TauCeti.ClutchingFrames.coordInl` and `TauCeti.ClutchingFrames.coordInr`: the coordinates of a
  section in the two frames.
* `TauCeti.ClutchingFrames.sectionsEquiv`: the sections of the clutched bundle are the patched
  module.

## Main results

* `TauCeti.ClutchingFrames.finite_continuousSection` and
  `TauCeti.ClutchingFrames.projective_continuousSection`: when one of the restrictions to `S` is
  surjective, the sections of the clutched bundle form a finitely generated projective module over
  `C(M, 𝕜)`.
* `TauCeti.ClutchingFrames.finite_continuousSection_of_homeomorph` and
  `TauCeti.ClutchingFrames.projective_continuousSection_of_homeomorph`: the same for a bundle on a
  space homeomorphic to `M` whose pullback to `M` is clutched.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Patching Theorem 2.7,
  Clutching Construction 4.7 and Exercise 4.9.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
-/

public section

noncomputable section

open Bundle CategoryTheory CompHaus Limits Matrix

namespace TauCeti

universe v₁ v₂ v₃

variable {X Y S : CompHaus.{v₁}} {i : S ⟶ X} {j : S ⟶ Y} {n : Type*} [Fintype n] [DecidableEq n]

variable {𝕜 : Type v₂} [NontriviallyNormedField 𝕜] {u : GL n C(S, 𝕜)}

namespace ClutchingFrames

variable [CompleteSpace 𝕜]
  {E : ↥(pushout i j) → Type v₃} [∀ m, NormedAddCommGroup (E m)] [∀ m, NormedSpace 𝕜 (E m)]
  [TopologicalSpace (TotalSpace (n → 𝕜) E)] [FiberBundle (n → 𝕜) E] [VectorBundle 𝕜 (n → 𝕜) E]
  (a : ClutchingFrames i j u E)

/-- The coordinates of a continuous section in the frame along `X`, as continuous functions on
`X`. -/
def coordInl (σ : ContinuousSection 𝕜 (n → 𝕜) E) (k : n) : C(X, 𝕜) where
  toFun x := (a.inl x).symm (σ (pushout.inl i j x)) k
  continuous_toFun := (continuous_apply k).comp <|
    continuous_symm_apply_of_continuous_frame a.continuous_inl
      (σ.continuous.comp (ConcreteCategory.hom (pushout.inl i j)).continuous)

/-- The coordinates of a continuous section in the frame along `Y`, as continuous functions on
`Y`. -/
def coordInr (σ : ContinuousSection 𝕜 (n → 𝕜) E) (k : n) : C(Y, 𝕜) where
  toFun y := (a.inr y).symm (σ (pushout.inr i j y)) k
  continuous_toFun := (continuous_apply k).comp <|
    continuous_symm_apply_of_continuous_frame a.continuous_inr
      (σ.continuous.comp (ConcreteCategory.hom (pushout.inr i j)).continuous)

@[simp]
theorem coordInl_apply (σ : ContinuousSection 𝕜 (n → 𝕜) E) (k : n) (x : X) :
    a.coordInl σ k x = (a.inl x).symm (σ (pushout.inl i j x)) k :=
  (rfl)

@[simp]
theorem coordInr_apply (σ : ContinuousSection 𝕜 (n → 𝕜) E) (k : n) (y : Y) :
    a.coordInr σ k y = (a.inr y).symm (σ (pushout.inr i j y)) k :=
  (rfl)

/-- The coordinates of a section in the two frames form an element of the patched module. -/
theorem coord_mem_patchedSubgroup (σ : ContinuousSection 𝕜 (n → 𝕜) E) :
    (a.coordInl σ, a.coordInr σ) ∈
      (compRightRingHom 𝕜 i).patchedSubgroup (compRightRingHom 𝕜 j) u := by
  refine mem_patchedSubgroup_compRightRingHom_iff.2 fun s ↦ (a.mk_inl_eq_mk_inr_iff s _ _).1 ?_
  have h : pushout.inl i j (i s) = pushout.inr i j (j s) :=
    congr($(pushout.condition (f := i) (g := j)) s)
  simp only [coordInl_apply, coordInr_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [h]

/-- Reading a section in the two frames, as a semilinear map to the patched module. -/
private def sectionCoord : ContinuousSection 𝕜 (n → 𝕜) E →ₛₗ[
    (continuousMapPushoutOpRingEquiv i j 𝕜 : C(↥(pushout i j), 𝕜) →+*
      ((compRightRingHom 𝕜 i).pullback (compRightRingHom 𝕜 j))ᵐᵒᵖ)]
      (compRightRingHom 𝕜 i).patchedSubgroup (compRightRingHom 𝕜 j) u where
  toFun σ := ⟨_, a.coord_mem_patchedSubgroup σ⟩
  map_add' σ τ := Subtype.ext <| Prod.ext (by ext; simp) (by ext; simp)
  map_smul' f σ := Subtype.ext <| by
    rw [RingHom.patchedSubgroup.coe_smul]
    ext <;> simp [mul_comm]

private theorem coe_sectionCoord (σ : ContinuousSection 𝕜 (n → 𝕜) E) :
    (a.sectionCoord σ : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))) = (a.coordInl σ, a.coordInr σ) :=
  rfl

private theorem bijective_sectionCoord : Function.Bijective a.sectionCoord := by
  refine ⟨fun σ τ h ↦ ContinuousSection.ext fun m ↦ ?_, fun p ↦ ?_⟩
  · have h' := congrArg Subtype.val h
    rw [coe_sectionCoord, coe_sectionCoord, Prod.mk.injEq] at h'
    obtain ⟨x, rfl⟩ | ⟨y, rfl⟩ := pushout_jointly_surjective i j m
    · exact (a.inl x).symm.injective (funext fun k ↦ by simpa using congr($(h'.1) k x))
    · exact (a.inr y).symm.injective (funext fun k ↦ by simpa using congr($(h'.2) k y))
  · obtain ⟨σ, hσ, hl, hr⟩ := exists_continuous_section_pushout
      (a := fun x ↦ a.inl x fun k ↦ p.val.1 k x) (b := fun y ↦ a.inr y fun k ↦ p.val.2 k y)
      (a.continuous_inl.comp (continuous_id.prodMk
        (continuous_pi fun k ↦ (p.val.1 k).continuous)))
      (a.continuous_inr.comp (continuous_id.prodMk
        (continuous_pi fun k ↦ (p.val.2 k).continuous)))
      fun s ↦ (a.mk_inl_eq_mk_inr_iff s _ _).2
        (mem_patchedSubgroup_compRightRingHom_iff.1 p.property s)
    refine ⟨.mk 𝕜 σ hσ, Subtype.ext ?_⟩
    rw [coe_sectionCoord]
    exact Prod.ext (by ext; simp [hl]) (by ext; simp [hr])

/-- **The sections of a clutched bundle form the patched module.** For a bundle `E` over
`pushout i j` clutched along `u ∈ GLₙ(C(S, 𝕜))`, reading a continuous section in the two frames is
an isomorphism of `ContinuousSection 𝕜 (n → 𝕜) E` with the patched module
`{(a, b) | u a|_S = b|_S}`, semilinear along the identification
`CompHaus.continuousMapPushoutOpRingEquiv` of the rings of scalars. -/
def sectionsEquiv : ContinuousSection 𝕜 (n → 𝕜) E ≃ₛₗ[
    (continuousMapPushoutOpRingEquiv i j 𝕜 : C(↥(pushout i j), 𝕜) →+*
      ((compRightRingHom 𝕜 i).pullback (compRightRingHom 𝕜 j))ᵐᵒᵖ)]
      (compRightRingHom 𝕜 i).patchedSubgroup (compRightRingHom 𝕜 j) u :=
  LinearEquiv.ofBijective a.sectionCoord a.bijective_sectionCoord

/-- The element of the patched module attached to a section consists of its coordinates in the two
frames. -/
@[simp]
theorem coe_sectionsEquiv_apply (σ : ContinuousSection 𝕜 (n → 𝕜) E) :
    (a.sectionsEquiv σ : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))) = (a.coordInl σ, a.coordInr σ) :=
  a.coe_sectionCoord σ

/-- Along `X`, the section attached to an element `(p, q)` of the patched module has coordinates `p`
in the frame of the clutched bundle. -/
@[simp]
theorem sectionsEquiv_symm_apply_inl
    (p : (compRightRingHom 𝕜 i).patchedSubgroup (compRightRingHom 𝕜 j) u) (x : X) :
    a.sectionsEquiv.symm p (pushout.inl i j x) =
      a.inl x fun k ↦ (p : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))).1 k x := by
  obtain ⟨σ, rfl⟩ := a.sectionsEquiv.surjective p
  simp

/-- Along `Y`, the section attached to an element `(p, q)` of the patched module has coordinates `q`
in the frame of the clutched bundle. -/
@[simp]
theorem sectionsEquiv_symm_apply_inr
    (p : (compRightRingHom 𝕜 i).patchedSubgroup (compRightRingHom 𝕜 j) u) (y : Y) :
    a.sectionsEquiv.symm p (pushout.inr i j y) =
      a.inr y fun k ↦ (p : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))).2 k y := by
  obtain ⟨σ, rfl⟩ := a.sectionsEquiv.surjective p
  simp

include a in
/-- If restriction to `S` is surjective on one of the two legs, the continuous sections of a
clutched bundle form a finitely generated module over the continuous functions. -/
theorem finite_continuousSection
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    Module.Finite C(↥(pushout i j), 𝕜) (ContinuousSection 𝕜 (n → 𝕜) E) :=
  have := RingHom.finite_patchedSubgroup h u
  .of_surjective a.sectionsEquiv.symm.toLinearMap a.sectionsEquiv.symm.surjective

include a in
/-- If restriction to `S` is surjective on one of the two legs, the continuous sections of a
clutched bundle form a projective module over the continuous functions. -/
theorem projective_continuousSection
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    Module.Projective C(↥(pushout i j), 𝕜) (ContinuousSection 𝕜 (n → 𝕜) E) :=
  have := RingHom.projective_patchedSubgroup h u
  .of_equiv a.sectionsEquiv.symm

section Homeomorph

variable {M : Type*} [TopologicalSpace M] {F : M → Type*} [∀ m, NormedAddCommGroup (F m)]
  [∀ m, NormedSpace 𝕜 (F m)] [TopologicalSpace (TotalSpace (n → 𝕜) F)]
  [FiberBundle (n → 𝕜) F] [VectorBundle 𝕜 (n → 𝕜) F] {e : (pushout i j : CompHaus) ≃ₜ M}

attribute [local instance] RingHomInvPair.of_ringEquiv RingHomInvPair.of_ringEquiv_symm

/-- The continuous sections of a bundle on `M ≃ₜ pushout i j` form a finitely generated module over
the continuous functions, if the pullback of the bundle to `pushout i j` is clutched and restriction
to `S` is surjective on one of the two legs. -/
theorem finite_continuousSection_of_homeomorph (a : ClutchingFrames i j u (e.toContinuousMap *ᵖ F))
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    Module.Finite C(M, 𝕜) (ContinuousSection 𝕜 (n → 𝕜) F) :=
  have := a.finite_continuousSection h
  .of_surjective (ContinuousSection.pullbackEquiv e).symm.toLinearMap
    (ContinuousSection.pullbackEquiv e).symm.surjective

/-- The continuous sections of a bundle on `M ≃ₜ pushout i j` form a projective module over the
continuous functions, if the pullback of the bundle to `pushout i j` is clutched and restriction to
`S` is surjective on one of the two legs. -/
theorem projective_continuousSection_of_homeomorph
    (a : ClutchingFrames i j u (e.toContinuousMap *ᵖ F))
    (h : Function.Surjective (compRightRingHom 𝕜 i) ∨ Function.Surjective (compRightRingHom 𝕜 j)) :
    Module.Projective C(M, 𝕜) (ContinuousSection 𝕜 (n → 𝕜) F) :=
  have := a.projective_continuousSection h
  .of_equiv (ContinuousSection.pullbackEquiv e).symm

end Homeomorph

end ClutchingFrames

end TauCeti
