/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.MilnorSquare.PatchedModule
public import TauCeti.Topology.VectorBundle.ContinuousSection
public import TauCeti.Topology.VectorBundle.Pushout.Basic
import TauCeti.Topology.VectorBundle.Contractible

/-!
# The sections of a clutched bundle form the patched module

Let `i : S ⟶ X` and `j : S ⟶ Y` be maps of compact Hausdorff spaces with pushout
`M = pushout i j`. The ring `C(M, 𝕜)` is the fibre product `D` of the restrictions
`C(X, 𝕜) → C(S, 𝕜)` and `C(Y, 𝕜) → C(S, 𝕜)` (`CompHaus.continuousMapPushoutRingEquiv`). A matrix
`u ∈ GLₙ(C(S, 𝕜))` therefore determines two objects over `M`:

* the bundle `E` over `M` clutched along `u`, presented by `CompHaus.ClutchingFrames i j u E`;
* the patched module `M(u) = {(a, b) | u a|_S = b|_S}` over `D`, `RingHom.patchedSubgroup`.

This file proves that the second is the module of continuous sections of the first: reading a
section in the two frames of `E` is an isomorphism onto `M(u)`, semilinear along `C(M, 𝕜) ≃ D`
(`CompHaus.ClutchingFrames.sectionsEquiv`). Patched modules are right modules, hence modules over
`Dᵐᵒᵖ`, and the scalars are identified by `CompHaus.continuousMapPushoutOpRingEquiv`.

## Main definitions

* `CompHaus.continuousMapPushoutOpRingEquiv i j 𝕜`: the isomorphism `C(M, 𝕜) ≃+* Dᵐᵒᵖ`.
* `CompHaus.ClutchingFrames.coordInl` and `CompHaus.ClutchingFrames.coordInr`: the coordinates of a
  section in the two frames.
* `CompHaus.ClutchingFrames.sectionsEquiv`: the sections of the clutched bundle are the patched
  module.

## Main results

* `CompHaus.ClutchingFrames.finite_continuousSection` and
  `CompHaus.ClutchingFrames.projective_continuousSection`: when one of the restrictions to `S` is
  surjective, the sections of the clutched bundle form a finitely generated projective module over
  `C(M, 𝕜)`.

## References

* C. A. Weibel, *The K-book: An Introduction to Algebraic K-theory*, Graduate Studies in
  Mathematics 145, American Mathematical Society (2013), Chapter I, Patching Theorem 2.7,
  Clutching Construction 4.7 and Exercise 4.9.
* J. Milnor, *Introduction to Algebraic K-Theory*, Annals of Mathematics Studies 72 (1971), §2.
-/

public section

noncomputable section

open Bundle CategoryTheory Limits Matrix TauCeti

namespace CompHaus

universe v₁ v₂ v₃

variable {X Y S : CompHaus.{v₁}} (i : S ⟶ X) (j : S ⟶ Y)
  (𝕜 : Type v₂) [NontriviallyNormedField 𝕜]

/-- The ring of functions on a pushout is commutative, so it is also the opposite of the fibre
product of the rings of functions on the two legs. This is
`CompHaus.continuousMapPushoutRingEquiv` as an identification of the scalars of left modules over
`C(pushout i j, 𝕜)` with those of right modules over the fibre product. -/
def continuousMapPushoutOpRingEquiv : C(↥(pushout i j), 𝕜) ≃+*
    ((restrictRingHom 𝕜 i).pullback (restrictRingHom 𝕜 j))ᵐᵒᵖ :=
  (continuousMapPushoutRingEquiv i j 𝕜).trans (RingEquiv.toOpposite _)

@[simp]
theorem continuousMapPushoutOpRingEquiv_apply (f : C(↥(pushout i j), 𝕜)) :
    continuousMapPushoutOpRingEquiv i j 𝕜 f = .op (continuousMapPushoutRingEquiv i j 𝕜 f) :=
  (rfl)

@[simp]
theorem continuousMapPushoutOpRingEquiv_symm_apply
    (d : ((restrictRingHom 𝕜 i).pullback (restrictRingHom 𝕜 j))ᵐᵒᵖ) :
    (continuousMapPushoutOpRingEquiv i j 𝕜).symm d =
      (continuousMapPushoutRingEquiv i j 𝕜).symm d.unop :=
  (rfl)

/-- `CompHaus.continuousMapPushoutOpRingEquiv` and its inverse form an inverse pair of ring
homomorphisms, so that one can speak of semilinear equivalences along it. -/
instance continuousMapPushoutOpRingEquivInvPair :
    RingHomInvPair (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j 𝕜))
      (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j 𝕜).symm) :=
  RingHomInvPair.of_ringEquiv _

/-- The inverse of `CompHaus.continuousMapPushoutOpRingEquiv` and the equivalence itself form an
inverse pair of ring homomorphisms. -/
instance continuousMapPushoutOpRingEquivInvPairSymm :
    RingHomInvPair (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j 𝕜).symm)
      (RingHomClass.toRingHom (continuousMapPushoutOpRingEquiv i j 𝕜)) :=
  RingHomInvPair.of_ringEquiv_symm _

variable {i j 𝕜} {n : Type*} [Fintype n] [DecidableEq n] {u : GL n C(S, 𝕜)}

/-- A pair of vectors of functions on `X` and `Y` lies in the patched module of `u` exactly when
`u(s)` carries the first vector at `i s` to the second at `j s`, for every `s ∈ S`. -/
theorem mem_patchedSubgroup_restrictRingHom_iff {p : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))} :
    p ∈ (restrictRingHom 𝕜 i).patchedSubgroup (restrictRingHom 𝕜 j) u ↔
      ∀ s, (u : Matrix n n C(S, 𝕜)).map (fun f ↦ f s) *ᵥ (fun k ↦ p.1 k (i s)) =
        fun k ↦ p.2 k (j s) := by
  simp only [RingHom.mem_patchedSubgroup, funext_iff, ContinuousMap.ext_iff, mulVec, dotProduct,
    FunLike.coe_sum, Finset.sum_apply, mul_apply, Function.comp_apply,
    restrictRingHom_apply_apply, map_apply]
  exact forall_comm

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
      (restrictRingHom 𝕜 i).patchedSubgroup (restrictRingHom 𝕜 j) u := by
  refine mem_patchedSubgroup_restrictRingHom_iff.2 fun s ↦ (a.mk_inl_eq_mk_inr_iff s _ _).1 ?_
  have h : pushout.inl i j (i s) = pushout.inr i j (j s) :=
    congr($(pushout.condition (f := i) (g := j)) s)
  simp only [coordInl_apply, coordInr_apply, ContinuousLinearEquiv.apply_symm_apply]
  rw [h]

/-- Reading a section in the two frames, as a semilinear map to the patched module. -/
private def sectionCoord : ContinuousSection 𝕜 (n → 𝕜) E →ₛₗ[
    (continuousMapPushoutOpRingEquiv i j 𝕜 : C(↥(pushout i j), 𝕜) →+*
      ((restrictRingHom 𝕜 i).pullback (restrictRingHom 𝕜 j))ᵐᵒᵖ)]
      (restrictRingHom 𝕜 i).patchedSubgroup (restrictRingHom 𝕜 j) u where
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
        (mem_patchedSubgroup_restrictRingHom_iff.1 p.property s)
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
      ((restrictRingHom 𝕜 i).pullback (restrictRingHom 𝕜 j))ᵐᵒᵖ)]
      (restrictRingHom 𝕜 i).patchedSubgroup (restrictRingHom 𝕜 j) u :=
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
    (p : (restrictRingHom 𝕜 i).patchedSubgroup (restrictRingHom 𝕜 j) u) (x : X) :
    a.sectionsEquiv.symm p (pushout.inl i j x) =
      a.inl x fun k ↦ (p : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))).1 k x := by
  obtain ⟨σ, rfl⟩ := a.sectionsEquiv.surjective p
  simp

/-- Along `Y`, the section attached to an element `(p, q)` of the patched module has coordinates `q`
in the frame of the clutched bundle. -/
@[simp]
theorem sectionsEquiv_symm_apply_inr
    (p : (restrictRingHom 𝕜 i).patchedSubgroup (restrictRingHom 𝕜 j) u) (y : Y) :
    a.sectionsEquiv.symm p (pushout.inr i j y) =
      a.inr y fun k ↦ (p : (n → C(X, 𝕜)) × (n → C(Y, 𝕜))).2 k y := by
  obtain ⟨σ, rfl⟩ := a.sectionsEquiv.surjective p
  simp

include a in
/-- If restriction to `S` is surjective on one of the two legs, the continuous sections of a
clutched bundle form a finitely generated module over the continuous functions. -/
theorem finite_continuousSection
    (h : Function.Surjective (restrictRingHom 𝕜 i) ∨ Function.Surjective (restrictRingHom 𝕜 j)) :
    Module.Finite C(↥(pushout i j), 𝕜) (ContinuousSection 𝕜 (n → 𝕜) E) :=
  have := RingHom.finite_patchedSubgroup h u
  .of_surjective a.sectionsEquiv.symm.toLinearMap a.sectionsEquiv.symm.surjective

include a in
/-- If restriction to `S` is surjective on one of the two legs, the continuous sections of a
clutched bundle form a projective module over the continuous functions. -/
theorem projective_continuousSection
    (h : Function.Surjective (restrictRingHom 𝕜 i) ∨ Function.Surjective (restrictRingHom 𝕜 j)) :
    Module.Projective C(↥(pushout i j), 𝕜) (ContinuousSection 𝕜 (n → 𝕜) E) :=
  have := RingHom.projective_patchedSubgroup h u
  .of_equiv a.sectionsEquiv.symm

end ClutchingFrames

end CompHaus
