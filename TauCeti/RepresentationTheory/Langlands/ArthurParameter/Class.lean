/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.AdmissibleParameter.Tempered
public import TauCeti.RepresentationTheory.Langlands.ArthurParameter.Basic
import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map

/-!
# Conjugacy classes of Arthur parameters

Let `G(k) ⋊ W` be an L-group. This file studies Arthur parameters `ψ` up to conjugation by `G(k)`.
An Arthur parameter is *bounded* if the `G(k)`-coordinates of its values on `W` are relatively
compact. This is a property of the conjugacy class.

Let `k = ℂ` and let `W` be the Weil group of a local field `F`. The sets of all classes and of
bounded classes of Arthur parameters over `F` are usually called `Ψ⁺(G)` and `Ψ(G)`.

* If `F` is nonarchimedean and `I` is its inertia group, these are `ArthurParameterClass σ I` and
  its subset of bounded classes.
* If `F` is archimedean, the Langlands group of `F` is `W`, without a factor `SL₂(ℂ)`. In this case
  `Ψ⁺(G)` and `Ψ(G)` consist of the classes, respectively bounded classes, in
  `ArthurParameterClass σ ⊥` which satisfy `ArthurParameterClass.IsTrivialOnLanglandsSL2`, that is,
  are trivial on the first factor `SL₂(ℂ)`. The map `ψ ↦ φ_ψ` preserves this condition.

The set `Ψ⁺(G)` is needed because the localizations of a global parameter are not known to be
bounded.

The map `ψ ↦ φ_ψ` descends to conjugacy classes. Tempered Langlands parameters are the same as
bounded Arthur parameters trivial on the Arthur `SL₂`, up to conjugation, and `φ_ψ = φ` if `ψ`
corresponds to `φ`.

## Main definitions

* `TauCeti.Langlands.ArthurParameter.IsBounded`: bounded Arthur parameters.
* `TauCeti.Langlands.ArthurParameterClass σ I`: conjugacy classes of Arthur parameters.
* `TauCeti.Langlands.ArthurParameterClass.IsBounded`,
  `TauCeti.Langlands.ArthurParameterClass.IsTrivialOnArthurSL2`,
  `TauCeti.Langlands.ArthurParameterClass.IsTrivialOnLanglandsSL2`: bounded classes, and classes
  trivial on the second factor `SL₂`, the Arthur `SL₂`, or on the first one.
* `TauCeti.Langlands.ArthurParameterClass.admissibleClass`: the map `ψ ↦ φ_ψ` on conjugacy classes.
* `TauCeti.Langlands.AdmissibleParameter.arthurClass`: the map from classes of admissible
  parameters to classes of Arthur parameters.
* `TauCeti.Langlands.AdmissibleParameter.temperedClassEquiv`: the bijection from tempered classes
  to bounded classes trivial on the Arthur `SL₂`.

## Main results

* `TauCeti.Langlands.ArthurParameterClass.admissibleClass_inv`: the characters `χ` and `χ⁻¹` define
  the same map on conjugacy classes.
* `TauCeti.Langlands.AdmissibleParameter.admissibleClass_arthurClass`: the class of `φ_ψ` is that of
  `φ` if `ψ` is the extension of `φ`.

## References

* J. Arthur, *Unipotent automorphic representations: conjectures*, Astérisque 171–172 (1989),
  §4 and §6.
* J. Arthur, *The endoscopic classification of representations*, §1.
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, §2.2.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat
open scoped MatrixGroups SemidirectProduct

namespace TauCeti.Langlands

universe u v

variable {k : Type u} [Field k] [TopologicalSpace k] {H : _root_.CommHopfAlgCat.{u} k}
  {W : Type v} [Group W] [TopologicalSpace W] {σ : W →* Aut H} [Finite σ.range] {I : Subgroup W}

/-! ### Bounded parameters -/

namespace ArthurParameter

/-- An Arthur parameter `ψ` is **bounded** if the `G(k)`-coordinates of its values on `W` are
relatively compact in `G(k)`, that is, if its restriction to `W × SL₂(k)` is tempered. -/
def IsBounded (ψ : ArthurParameter σ I) : Prop :=
  ψ.restrict.IsTempered

@[simp]
theorem isTempered_restrict_iff {ψ : ArthurParameter σ I} :
    ψ.restrict.IsTempered ↔ ψ.IsBounded :=
  .rfl

theorem isBounded_iff {ψ : ArthurParameter σ I} :
    ψ.IsBounded ↔ IsCompact (closure (Set.range fun w ↦ (ψ ((w, 1), 1)).left)) := by
  simp [← isTempered_restrict_iff, AdmissibleParameter.isTempered_iff]

/-- Conjugate Arthur parameters are simultaneously bounded. -/
@[simp]
theorem isBounded_smul_iff [IsTopologicalRing k] [SeparatelyContinuousMul (LGroup σ k)]
    (x : (rightHom : LGroup σ k →* W).ker) (ψ : ArthurParameter σ I) :
    (x • ψ).IsBounded ↔ ψ.IsBounded := by
  rw [← isTempered_restrict_iff, restrict_smul, AdmissibleParameter.isTempered_smul_iff,
    isTempered_restrict_iff]

end ArthurParameter

/-- An admissible parameter is tempered exactly when it is bounded as an Arthur parameter. -/
@[simp]
theorem AdmissibleParameter.isBounded_toArthurParameter_iff {φ : AdmissibleParameter σ I} :
    φ.toArthurParameter.IsBounded ↔ φ.IsTempered := by
  rw [← ArthurParameter.isTempered_restrict_iff, restrict_toArthurParameter]

/-- Whether `(x, s) ↦ φ x * θ s` is bounded does not depend on `θ`. -/
@[simp]
theorem AdmissibleParameter.isBounded_prodSL2_iff [IsTopologicalRing k]
    [ContinuousMul (LGroup σ k)] {φ : AdmissibleParameter σ I} {θ : SL(2, k) →* LGroup σ k}
    (hθ : LGroup.IsAlgebraic θ) (h : ∀ x s, Commute (φ x) (θ s)) :
    (φ.prodSL2 θ hθ h).IsBounded ↔ φ.IsTempered := by
  rw [← ArthurParameter.isTempered_restrict_iff, restrict_prodSL2]

/-! ### Conjugacy classes -/

variable [SeparatelyContinuousMul (LGroup σ k)]

variable (σ I) in
/-- The **conjugacy classes of Arthur parameters** under `G(k)`, the kernel of the projection of the
L-group to `W`. For `k = ℂ` and the Weil group and inertia group of a nonarchimedean local field
this is the set usually called `Ψ⁺(G)`. For an archimedean local field `Ψ⁺(G)` is the subset, for
`I = ⊥`, of the classes which are trivial on the first factor `SL₂(ℂ)`. -/
abbrev ArthurParameterClass : Type _ :=
  MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (ArthurParameter σ I)

namespace ArthurParameterClass

/-- A conjugacy class of Arthur parameters is **bounded** if its members are. For `k = ℂ` and the
Weil group and inertia group of a nonarchimedean local field the set of bounded classes is usually
called `Ψ(G)`. For an archimedean local field `Ψ(G)` is the set, for `I = ⊥`, of the bounded classes
which are trivial on the first factor `SL₂(ℂ)`. -/
def IsBounded [IsTopologicalRing k] : ArthurParameterClass σ I → Prop :=
  MulAction.orbitRelQuotientLift ArthurParameter.IsBounded fun x ψ ↦
    propext (ψ.isBounded_smul_iff x)

@[simp]
theorem isBounded_mk [IsTopologicalRing k] (ψ : ArthurParameter σ I) :
    IsBounded (Quotient.mk _ ψ) ↔ ψ.IsBounded :=
  (MulAction.orbitRelQuotientLift_mk (f := ArthurParameter.IsBounded) ψ).to_iff

/-- A conjugacy class of Arthur parameters is **trivial on the Arthur `SL₂`** if its members
are. -/
def IsTrivialOnArthurSL2 : ArthurParameterClass σ I → Prop :=
  MulAction.orbitRelQuotientLift (fun ψ ↦ ψ.arthurSL2 = 1) fun x ψ ↦ propext <| by
    simp [MonoidHom.ext_iff]

@[simp]
theorem isTrivialOnArthurSL2_mk (ψ : ArthurParameter σ I) :
    IsTrivialOnArthurSL2 (Quotient.mk _ ψ) ↔ ψ.arthurSL2 = 1 :=
  (MulAction.orbitRelQuotientLift_mk (f := fun ψ : ArthurParameter σ I ↦ ψ.arthurSL2 = 1) ψ).to_iff

/-- A conjugacy class of Arthur parameters is **trivial on the Langlands `SL₂`**, the factor
`SL₂(k)` of `W × SL₂(k)`, if its members are. For an archimedean local field these are the classes
which come from its Langlands group, the Weil group `W`. -/
def IsTrivialOnLanglandsSL2 : ArthurParameterClass σ I → Prop :=
  MulAction.orbitRelQuotientLift (fun ψ ↦ ∀ s, ψ ((1, s), 1) = 1) fun x ψ ↦ propext <| by simp

@[simp]
theorem isTrivialOnLanglandsSL2_mk (ψ : ArthurParameter σ I) :
    IsTrivialOnLanglandsSL2 (Quotient.mk _ ψ) ↔ ∀ s, ψ ((1, s), 1) = 1 :=
  (MulAction.orbitRelQuotientLift_mk
    (f := fun ψ : ArthurParameter σ I ↦ ∀ s, ψ ((1, s), 1) = 1) ψ).to_iff

/-- **The associated Langlands parameter on conjugacy classes**: the map induced by `ψ ↦ φ_ψ`, where
`φ_ψ (w, s) = ψ ((w, s), diag(χ w, (χ w)⁻¹))`. -/
def admissibleClass (χ : W →ₜ* kˣ) (hχ : ∀ w ∈ I, χ w = 1) : ArthurParameterClass σ I →
    MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I) :=
  MulActionHom.orbitRelQuotientMap (σ := id)
    ⟨fun ψ ↦ ψ.admissibleParameter χ hχ, fun x ψ ↦ ψ.admissibleParameter_smul χ hχ x⟩

@[simp]
theorem admissibleClass_mk (χ : W →ₜ* kˣ) (hχ : ∀ w ∈ I, χ w = 1) (ψ : ArthurParameter σ I) :
    admissibleClass χ hχ (Quotient.mk _ ψ) = Quotient.mk _ (ψ.admissibleParameter χ hχ) :=
  MulActionHom.orbitRelQuotientMap_mk _ ψ

/-- **The character and its inverse define the same map on conjugacy classes.** -/
theorem admissibleClass_inv [ContinuousMul k] (χ : W →ₜ* kˣ) (hχ : ∀ w ∈ I, χ w = 1) :
    admissibleClass (σ := σ) χ⁻¹ (fun w hw ↦ by simp [hχ w hw]) = admissibleClass χ hχ :=
  funext <| Quotient.ind fun ψ ↦ by
    rw [admissibleClass_mk, admissibleClass_mk, ψ.admissibleParameter_inv χ hχ]
    exact MulAction.orbitRel.Quotient.quotient_smul_eq

end ArthurParameterClass

namespace AdmissibleParameter

/-- The conjugacy class of Arthur parameters trivial on the Arthur `SL₂` defined by a conjugacy
class of admissible parameters. -/
def arthurClass : MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker
    (AdmissibleParameter σ I) → ArthurParameterClass σ I :=
  MulActionHom.orbitRelQuotientMap (σ := id)
    ⟨toArthurParameter, fun x φ ↦ φ.toArthurParameter_smul x⟩

@[simp]
theorem arthurClass_mk (φ : AdmissibleParameter σ I) :
    arthurClass (Quotient.mk _ φ) = Quotient.mk _ φ.toArthurParameter :=
  MulActionHom.orbitRelQuotientMap_mk _ φ

/-- **The Langlands parameter associated with the extension of `φ` is `φ`**, on conjugacy
classes. -/
@[simp]
theorem admissibleClass_arthurClass (χ : W →ₜ* kˣ) (hχ : ∀ w ∈ I, χ w = 1)
    (c : MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I)) :
    (arthurClass c).admissibleClass χ hχ = c := by
  induction c using Quotient.inductionOn with
  | h φ =>
    rw [arthurClass_mk, ArthurParameterClass.admissibleClass_mk,
      admissibleParameter_toArthurParameter]

theorem arthurClass_injective : Function.Injective (arthurClass (σ := σ) (I := I)) :=
  Function.LeftInverse.injective (admissibleClass_arthurClass 1 fun _ _ ↦ rfl)

@[simp]
theorem isTrivialOnArthurSL2_arthurClass
    (c : MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I)) :
    (arthurClass c).IsTrivialOnArthurSL2 := by
  induction c using Quotient.inductionOn with
  | h φ => simp

/-- The classes of Arthur parameters that come from admissible parameters are those which are
trivial on the Arthur `SL₂`. -/
theorem mem_range_arthurClass {c : ArthurParameterClass σ I} :
    c ∈ Set.range (arthurClass (σ := σ) (I := I)) ↔ c.IsTrivialOnArthurSL2 := by
  refine ⟨?_, fun hc ↦ ?_⟩
  · rintro ⟨c, rfl⟩
    exact isTrivialOnArthurSL2_arthurClass c
  · induction c using Quotient.inductionOn with
    | h ψ =>
      obtain ⟨φ, rfl⟩ := mem_range_toArthurParameter.mpr
        ((ArthurParameterClass.isTrivialOnArthurSL2_mk ψ).mp hc)
      exact ⟨Quotient.mk _ φ, arthurClass_mk φ⟩

/-- The class of `φ_ψ` is trivial on `SL₂` exactly when that of `ψ` is trivial on the Langlands
`SL₂`. -/
@[simp]
theorem isTrivialOnLanglandsSL2_arthurClass_admissibleClass (χ : W →ₜ* kˣ) (hχ : ∀ w ∈ I, χ w = 1)
    (c : ArthurParameterClass σ I) :
    (arthurClass (c.admissibleClass χ hχ)).IsTrivialOnLanglandsSL2 ↔ c.IsTrivialOnLanglandsSL2 := by
  induction c using Quotient.inductionOn with
  | h ψ => simp

variable [IsTopologicalRing k]

@[simp]
theorem isBounded_arthurClass_iff
    {c : MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I)} :
    (arthurClass c).IsBounded ↔ IsTemperedClass c := by
  induction c using Quotient.inductionOn with
  | h φ => simp

variable (σ I) in
/-- **Tempered Langlands parameters are the bounded Arthur parameters trivial on the Arthur `SL₂`**,
up to conjugation. The inverse is the map `ψ ↦ φ_ψ`, for any character `χ`. -/
def temperedClassEquiv :
    {c : MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker (AdmissibleParameter σ I) //
      IsTemperedClass c} ≃
    {c : ArthurParameterClass σ I // c.IsBounded ∧ c.IsTrivialOnArthurSL2} :=
  Equiv.ofBijective
    (fun c ↦ ⟨arthurClass c.val, isBounded_arthurClass_iff.mpr c.property,
      isTrivialOnArthurSL2_arthurClass c.val⟩)
    ⟨fun _ _ h ↦ Subtype.ext (arthurClass_injective (congrArg Subtype.val h)), by
      rintro ⟨c, hb, ht⟩
      obtain ⟨c, rfl⟩ := mem_range_arthurClass.mpr ht
      exact ⟨⟨c, isBounded_arthurClass_iff.mp hb⟩, rfl⟩⟩

@[simp]
theorem coe_temperedClassEquiv_apply
    (c : {c : MulAction.orbitRel.Quotient (rightHom : LGroup σ k →* W).ker
      (AdmissibleParameter σ I) // IsTemperedClass c}) :
    (temperedClassEquiv σ I c : ArthurParameterClass σ I) = arthurClass c.val :=
  (rfl)

/-- The tempered class corresponding to a bounded class trivial on the Arthur `SL₂` is the class of
its associated Langlands parameter, for any character `χ`. -/
theorem coe_temperedClassEquiv_symm_apply (χ : W →ₜ* kˣ) (hχ : ∀ w ∈ I, χ w = 1)
    (c : {c : ArthurParameterClass σ I // c.IsBounded ∧ c.IsTrivialOnArthurSL2}) :
    ((temperedClassEquiv σ I).symm c).val = c.val.admissibleClass χ hχ := by
  obtain ⟨c, rfl⟩ := (temperedClassEquiv σ I).surjective c
  rw [Equiv.symm_apply_apply, coe_temperedClassEquiv_apply, admissibleClass_arthurClass]

end AdmissibleParameter

end TauCeti.Langlands
