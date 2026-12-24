/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.End
public import TauCeti.GroupTheory.CrossedCocycle.NonabelianH1
public import TauCeti.GroupTheory.GroupExtension.NonabelianH1
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Trivial
public import TauCeti.Topology.Algebra.Group.Semidirect.ContinuousSection

/-!
# Restriction, conjugation and classes of continuous lifts

Let `H ⋊[β] Q` be a semidirect product. Lifts of a fixed homomorphism `η : Γ →ₜ* Q` are
conjugated by the kernel `H`. For instance a dual group acts on the Galois parameters
of a finite form of an L-group [Buzzard–Gee, arXiv:1009.0785, §§2.1, 3.2].

The conjugacy classes are computed by `TauCeti.NonabelianH1` with the pullback action.
Conjugation by `(x,1)` uses the element `x⁻¹` in the cohomology convention.
We relate this description to `GroupExtension.ContinuousConjClasses` and show that
restriction and change of coefficients descend to classes.
-/

public section

noncomputable section

open SemidirectProduct

namespace TauCeti.SemidirectProduct

variable {Q H J : Type*} [Group Q] [Group H] [Group J]
  [TopologicalSpace Q] [TopologicalSpace H] [TopologicalSpace J]
  {β : Q →* MulAut H} {β' : Q →* MulAut J}

namespace ContinuousLift

section Monoid

variable {Γ Δ : Type*} [Monoid Γ] [Monoid Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]
  {η : Γ →ₜ* Q}

/-- Precomposing a lift of `η` with `f` gives a lift of the composite. -/
def restrict (f : Δ →ₜ* Γ) (s : ContinuousLift β η) : ContinuousLift β (η.comp f) :=
  ⟨s.val.comp f, MonoidHom.ext fun g ↦ s.right_apply (f g)⟩

@[simp] theorem restrict_val (f : Δ →ₜ* Γ) (s : ContinuousLift β η) :
    (restrict f s).val = s.val.comp f :=
  (rfl)

/-- Apply an equivariant continuous homomorphism to the first coordinate of a lift. -/
def map (u : H →ₜ* J) (hu : ∀ q x, u (β q x) = β' q (u x))
    (s : ContinuousLift β η) : ContinuousLift β' η :=
  equiv β' η ⟨(cocycle s).map u.toMonoidHom (fun g ↦ hu (η g)),
    CrossedCocycle.continuous_map _ (continuous_cocycle s) u.continuous⟩

@[simp] theorem map_left (u : H →ₜ* J) (hu : ∀ q x, u (β q x) = β' q (u x))
    (s : ContinuousLift β η) (g : Γ) : ((map u hu s).val g).left = u (s.val g).left := by
  simp [map]

@[simp] theorem map_id (s : ContinuousLift β η) :
    map (β' := β) (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) s = s :=
  ext fun g ↦ map_left _ _ _ g

theorem map_comp {K : Type*} [Group K] [TopologicalSpace K] {ω : Q →* MulAut K}
    (u : H →ₜ* J) (v : J →ₜ* K)
    (hu : ∀ g x, u (β g x) = β' g (u x)) (hv : ∀ g x, v (β' g x) = ω g (v x))
    (s : ContinuousLift β η) :
    map (β' := ω) (v.comp u) (fun g x ↦ (congrArg v (hu g x)).trans (hv g (u x))) s =
      map v hv (map u hu s) := by
  apply ext
  intro g
  exact (map_left (β' := ω) (v.comp u) _ s g).trans
    ((map_left v hv (map u hu s) g).trans (congrArg v (map_left u hu s g))).symm

/-- An equivariant change of the kernel commutes with precomposition. -/
theorem map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ q x, u (β q x) = β' q (u x)) (s : ContinuousLift β η) :
    map u hu (restrict f s) = restrict f (map u hu s) := by
  apply ext
  intro g
  simp

/-- The homomorphism built from the first coordinate of a lift is the lift itself. -/
@[simp] theorem toSemidirectHom_cocycle (s : ContinuousLift β η) :
    (cocycle s).toSemidirectHom = s.val.toMonoidHom := by
  ext g
  · exact (CrossedCocycle.left_toSemidirectHom _ g).trans (cocycle_apply s g)
  · exact (CrossedCocycle.right_toSemidirectHom _ g).trans (s.right_apply g).symm

section Conjugation

variable [IsTopologicalGroup H]

/-- Conjugation at every argument by the same element `(x,1)`. Only the orbit map
of this element along `η` needs to be continuous. -/
def conjugate (x : H) (hx : Continuous fun g ↦ β (η g) x)
    (s : ContinuousLift β η) : ContinuousLift β η :=
  equiv β η ⟨x • cocycle s, CrossedCocycle.continuous_smul (continuous_cocycle s) hx⟩

@[simp] theorem conjugate_left (x : H) (hx : Continuous fun g ↦ β (η g) x)
    (s : ContinuousLift β η) (g : Γ) :
    ((conjugate x hx s).val g).left = x * (s.val g).left * (β (η g) x)⁻¹ := by
  simp [conjugate]

/-- Gauge change by `x` conjugates the lift by its left inclusion. -/
theorem conjugate_apply (x : H) (hx : Continuous fun g ↦ β (η g) x)
    (s : ContinuousLift β η) (g : Γ) :
    (conjugate x hx s).val g = inl x * s.val g * (inl x)⁻¹ := by
  apply SemidirectProduct.ext <;> simp [← map_inv]

/-- Restriction preserves the conjugating element. -/
theorem conjugate_restrict (f : Δ →ₜ* Γ) (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousLift β η) :
    conjugate (η := η.comp f) x (hx.comp f.continuous) (restrict f s) =
      restrict f (conjugate x hx s) := by
  apply ext
  intro g
  rw [conjugate_left (η := η.comp f) x (hx.comp f.continuous) (restrict f s) g]
  simp

/-- Changing coefficients by `u` takes conjugation by `x` to conjugation by `u x`. -/
theorem map_conjugate [IsTopologicalGroup J]
    (u : H →ₜ* J) (hu : ∀ q x, u (β q x) = β' q (u x)) (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousLift β η) :
    map u hu (conjugate x hx s) = conjugate (u x)
      ((u.continuous.comp hx).congr fun g ↦ hu (η g) x) (map u hu s) := by
  apply ext
  intro g
  simp [hu]

end Conjugation

end Monoid

end ContinuousLift

variable {Γ Δ : Type*} [Group Γ] [Group Δ] [TopologicalSpace Γ] [TopologicalSpace Δ]
  {η : Γ →ₜ* Q} {μ : Γ →* MulAut H} {ν : Γ →* MulAut J}

namespace ContinuousSection

/-- Sections of `H ⋊[β ∘ η] Γ` correspond to lifts of `η` to `H ⋊[β] Q`.
For an L-group this projects a section to the form defined by the quotient `η`. -/
def project (β : Q →* MulAut H) (η : Γ →ₜ* Q) :
    ContinuousSection (β.comp (η : Γ →* Q)) ≃ ContinuousLift β η :=
  (equiv _).symm.trans (ContinuousLift.equiv β η)

@[simp] theorem project_left (β : Q →* MulAut H) (η : Γ →ₜ* Q)
    (s : ContinuousSection (β.comp (η : Γ →* Q))) (g : Γ) :
    ((project β η s).val g).left = (s.val g).left :=
  (ContinuousLift.equiv_apply_left (β := β) (η := η) ((equiv _).symm s) g).trans
    ((DFunLike.congr_fun (equiv_symm_val s) g).trans (ContinuousLift.cocycle_apply s g))

@[simp] theorem project_symm_left (t : ContinuousLift β η) (g : Γ) :
    (((project β η).symm t).val g).left = (t.val g).left := by
  rw [← project_left β η ((project β η).symm t), Equiv.apply_symm_apply]

/-- Pull back a section along `f` to the new source. The action is pulled back along `f`
and the second coordinate becomes the identity of the new source. -/
def restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    ContinuousSection (μ.comp (f : Δ →* Γ)) :=
  (project μ f).symm (ContinuousLift.restrict f s)

@[simp] theorem restrict_left (f : Δ →ₜ* Γ) (s : ContinuousSection μ) (g : Δ) :
    ((restrict f s).val g).left = (s.val (f g)).left := by
  exact (project_symm_left (β := μ) (η := f) (ContinuousLift.restrict f s) g).trans
    (congrArg (fun r : Δ →ₜ* H ⋊[μ] Γ ↦ (r g).left) (ContinuousLift.restrict_val f s))

@[simp] theorem restrict_id (s : ContinuousSection μ) :
    restrict (ContinuousMonoidHom.id Γ) s = s :=
  ContinuousLift.ext fun g ↦ restrict_left _ _ g

theorem restrict_comp (f : Δ →ₜ* Γ) (k : Q →ₜ* Δ) (s : ContinuousSection μ) :
    restrict (f.comp k) s = restrict k (restrict f s) := by
  apply ContinuousLift.ext
  intro g
  exact (restrict_left (f.comp k) s g).trans
    ((restrict_left k (restrict f s) g).trans (restrict_left f s (k g))).symm

/-- Projecting a restricted section recovers its composite with the restricting map. -/
theorem project_restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    (project μ f (restrict f s)).val = s.val.comp f := by
  exact (congrArg Subtype.val ((project μ f).apply_symm_apply
    (ContinuousLift.restrict f s))).trans (ContinuousLift.restrict_val f s)

/-- Restricting a section is compatible with equivariant change of coefficients. -/
theorem map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ g x) = ν g (u x)) (s : ContinuousSection μ) :
    ContinuousLift.map (β' := ν.comp (f : Δ →* Γ)) u (fun g ↦ hu (f g)) (restrict f s) =
      restrict f (ContinuousLift.map u hu s) := by
  apply ContinuousLift.ext
  intro g
  simp

/-- Conjugating a section changes the first coordinate by the original action. -/
@[simp] theorem conjugate_left [IsTopologicalGroup H] (x : H)
    (hx : Continuous fun g ↦ μ g x) (s : ContinuousSection μ) (g : Γ) :
    ((ContinuousLift.conjugate x hx s).val g).left = x * (s.val g).left * (μ g x)⁻¹ :=
  ContinuousLift.conjugate_left x hx s g

/-- Projection commutes with conjugation by the kernel. -/
theorem project_conjugate [IsTopologicalGroup H] (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousSection (β.comp (η : Γ →* Q))) :
    project β η (ContinuousLift.conjugate x hx s) =
      ContinuousLift.conjugate x hx (project β η s) := by
  apply ContinuousLift.ext
  intro g
  rw [project_left, conjugate_left (μ := β.comp (η : Γ →* Q)) x hx s,
    ContinuousLift.conjugate_left, project_left]
  simp

/-- Conjugating a section before or after restriction gives the same section. -/
theorem conjugate_restrict [IsTopologicalGroup H] (f : Δ →ₜ* Γ) (x : H)
    (hx : Continuous fun g ↦ μ g x) (s : ContinuousSection μ) :
    ContinuousLift.conjugate (β := μ.comp (f : Δ →* Γ)) (η := ContinuousMonoidHom.id Δ)
      x (hx.comp f.continuous) (restrict f s) =
      restrict f (ContinuousLift.conjugate x hx s) := by
  apply ContinuousLift.ext
  intro g
  simp

/-- Continuous nonabelian cohomology for the specified action. Its elements are the
classes of sections modulo conjugation by the kernel. -/
abbrev Classes (μ : Γ →* MulAut H) :=
  letI := MulDistribMulAction.compHom H μ
  NonabelianH1 Γ H

/-- Simultaneously pull a class back along `f` and change coefficients by `u`. -/
def Classes.map {ν : Δ →* MulAut J} (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ (f g) x) = ν g (u x)) : Classes μ → Classes ν :=
  letI := MulDistribMulAction.compHom H μ
  letI := MulDistribMulAction.compHom J ν
  NonabelianH1.map f u hu

end ContinuousSection

open ContinuousSection (Classes)

namespace ContinuousLift

/-- The class of a lift, computed with the pullback action. -/
def classOf (s : ContinuousLift β η) : Classes (β.comp (η : Γ →* Q)) :=
  letI := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  NonabelianH1.mk (CrossedCocycle.continuousNonabelianCocycleEquiv
    (fun _ _ ↦ rfl) ((equiv β η).symm s))

/-- The class of a lift is represented by its first coordinate. -/
theorem classOf_def (s : ContinuousLift β η) :
    classOf s =
      letI := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
      NonabelianH1.mk ⟨cocycle s, continuous_cocycle s, (cocycle s).apply_mul⟩ := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  unfold classOf
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  rw [CrossedCocycle.continuousNonabelianCocycleEquiv_apply, equiv_symm_val,
    NonabelianH1.Cocycle.coe_mk]

theorem classOf_surjective : Function.Surjective (classOf (β := β) (η := η)) := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  exact NonabelianH1.mk_surjective.comp
    ((CrossedCocycle.continuousNonabelianCocycleEquiv (α := β.comp (η : Γ →* Q))
      (fun _ _ ↦ rfl)).surjective.comp (equiv β η).symm.surjective)

/-- Equal classes correspond to gauge equivalent first coordinates. -/
theorem classOf_eq_iff_exists_smul (s t : ContinuousLift β η) :
    classOf s = classOf t ↔ ∃ x : H, x • cocycle s = cocycle t := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  rw [classOf, classOf, NonabelianH1.mk_eq_mk_iff, ← NonabelianH1.Cocycle.equiv_iff,
    CrossedCocycle.continuousNonabelianCocycleEquiv_equiv_iff, equiv_symm_val, equiv_symm_val]

/-- Two lifts have the same class exactly when a single `(x,1)` conjugates one to the other
at every argument. -/
theorem classOf_eq_classOf_iff (s t : ContinuousLift β η) :
    classOf s = classOf t ↔ ∃ x : H, ∀ g, inl x * s.val g * (inl x)⁻¹ = t.val g := by
  rw [classOf_eq_iff_exists_smul]
  refine exists_congr fun x ↦ ?_
  rw [← CrossedCocycle.toSemidirectHom_inj (β := β) (η := (η : Γ →* Q)), DFunLike.ext_iff]
  simp [CrossedCocycle.toSemidirectHom_smul]

@[simp] theorem classOf_conjugate [IsTopologicalGroup H] (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousLift β η) :
    classOf (conjugate x hx s) = classOf s :=
  ((classOf_eq_classOf_iff _ _).mpr ⟨x, fun g ↦ (conjugate_apply x hx s g).symm⟩).symm

/-- Pulling back a class gives the class of the lift obtained by precomposition. -/
@[simp] theorem restrict_classOf (f : Δ →ₜ* Γ) (s : ContinuousLift β η) :
    Classes.map (ν := β.comp ((η.comp f) : Δ →* Q)) f (ContinuousMonoidHom.id H)
      (fun _ _ ↦ rfl) (classOf s) = classOf (restrict f s) := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  let := MulDistribMulAction.compHom H (β.comp ((η.comp f) : Δ →* Q))
  rw [classOf_def s, classOf_def]
  unfold Classes.map
  refine (NonabelianH1.map_mk f (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) _).trans ?_
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  refine (NonabelianH1.Cocycle.map_apply f (ContinuousMonoidHom.id H)
    (fun _ _ ↦ rfl) _ g).trans ?_
  rw [NonabelianH1.Cocycle.coe_mk, NonabelianH1.Cocycle.coe_mk, cocycle_apply, cocycle_apply,
    restrict_val]
  simp

/-- An equivariant homomorphism induces a map taking a lift's class to the class of
the lift with the new coefficients. -/
@[simp] theorem map_classOf (u : H →ₜ* J) (hu : ∀ q x, u (β q x) = β' q (u x))
    (s : ContinuousLift β η) :
    Classes.map (ν := β'.comp (η : Γ →* Q)) (ContinuousMonoidHom.id Γ) u
      (fun g ↦ hu (η g)) (classOf s) = classOf (map u hu s) := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  let := MulDistribMulAction.compHom J (β'.comp (η : Γ →* Q))
  rw [classOf_def s, classOf_def]
  unfold Classes.map
  refine (NonabelianH1.map_mk (ContinuousMonoidHom.id Γ) u (fun g ↦ hu (η g)) _).trans ?_
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  refine (NonabelianH1.Cocycle.map_apply (ContinuousMonoidHom.id Γ) u
    (fun g ↦ hu (η g)) _ g).trans ?_
  simp

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

/-- For the trivial action on a commutative kernel every conjugate is the original lift. -/
theorem conjugate_eq_self_of_trivial_action [IsTopologicalGroup A] (x : A)
    (s : ContinuousLift (1 : Q →* MulAut A) η) :
    conjugate (β := 1) x continuous_const s = s := by
  apply ext
  intro g
  rw [conjugate_left (β := (1 : Q →* MulAut A)) x continuous_const s g, one_apply,
    MulAut.one_apply, mul_comm x, mul_inv_cancel_right]

/-- For the trivial action on a commutative kernel the class determines the lift.
This applies in particular to parameters for split tori. -/
theorem classOf_injective_of_trivial_action :
    Function.Injective (classOf (β := (1 : Q →* MulAut A)) (η := η)) := by
  let := MulDistribMulAction.compHom A (1 : Γ →* MulAut A)
  have h : ∀ (g : Γ) (a : A), g • a = a := fun _ _ ↦ rfl
  intro s t he
  rw [classOf_def, classOf_def] at he
  have eq := congrArg
    ((NonabelianH1.equivOfTrivial h).trans NonabelianH1.quotientConjSetoidEquiv) he
  apply ext
  intro g
  rw [← cocycle_apply s g, ← cocycle_apply t g]
  simpa only [Equiv.trans_apply, NonabelianH1.equivOfTrivial_mk,
    NonabelianH1.quotientConjSetoidEquiv_mk, NonabelianH1.Cocycle.equivOfTrivial_apply,
    NonabelianH1.Cocycle.coe_mk] using DFunLike.congr_fun eq g

end ContinuousLift

namespace ContinuousSection

open ContinuousLift (classOf)

/-- The class of the section attached to a continuous cocycle is its cohomology class. -/
@[simp] theorem classOf_equiv (c : {c : CrossedCocycle μ // Continuous c}) :
    classOf (equiv μ c) =
      letI := MulDistribMulAction.compHom H μ
      NonabelianH1.mk (CrossedCocycle.continuousNonabelianCocycleEquiv (fun _ _ ↦ rfl) c) := by
  let := MulDistribMulAction.compHom H μ
  have he : (ContinuousLift.equiv μ (ContinuousMonoidHom.id Γ)).symm (equiv μ c) = c := by
    apply Subtype.ext
    apply CrossedCocycle.ext
    intro g
    exact (ContinuousLift.equiv_symm_apply (equiv μ c) g).trans (equiv_apply_left c g)
  exact congrArg (fun d ↦ NonabelianH1.mk
    (CrossedCocycle.continuousNonabelianCocycleEquiv (α := μ) (fun _ _ ↦ rfl) d)) he

/-- Projecting a section to a lift preserves its cohomology class. -/
@[simp] theorem classOf_project (s : ContinuousSection (β.comp (η : Γ →* Q))) :
    classOf (project β η s) = classOf s := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  rw [ContinuousLift.classOf_def, ContinuousLift.classOf_def]
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  simpa using (ContinuousLift.cocycle_apply s g).symm

/-- Pullback of a section induces pullback in continuous nonabelian cohomology. -/
@[simp] theorem restrict_classOf (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    Classes.map (μ := μ) (ν := μ.comp (f : Δ →* Γ)) f (ContinuousMonoidHom.id H)
      (fun _ _ ↦ rfl) (classOf s) = classOf (restrict f s) := by
  rw [← classOf_project (β := μ) (η := f)]
  exact (ContinuousLift.restrict_classOf f s).trans (congrArg
    (classOf (β := μ) (η := f)) ((project μ f).apply_symm_apply (ContinuousLift.restrict f s)).symm)

/-- The class of the underlying splitting agrees with equality of the cohomology classes
of sections. -/
theorem splittingEquiv_isConj_iff (s t : ContinuousSection μ) :
    (toGroupExtension μ).IsConj (splittingEquiv μ s).val (splittingEquiv μ t).val ↔
      (classOf s : Classes μ) = classOf t := by
  rw [splittingEquiv_apply, splittingEquiv_apply]
  exact (CrossedCocycle.isConj_toSplitting_iff (c := ContinuousLift.cocycle s)
    (c' := ContinuousLift.cocycle t)).trans
      ((ContinuousLift.classOf_eq_iff_exists_smul t s).symm.trans eq_comm)

open GroupExtension.ContinuousConjClasses (mk mk_eq_mk_iff)

/-- The classes of continuous splittings of the extension identify with the classes
of sections. This does not require joint continuity of the action. -/
def classesEquiv (μ : Γ →* MulAut H) :
    (toGroupExtension μ).ContinuousConjClasses ≃ Classes μ := by
  let f : ∀ t : (toGroupExtension μ).Splitting, Continuous t → Classes μ :=
    fun t ht ↦ classOf ((splittingEquiv μ).symm ⟨t, ht⟩)
  refine Equiv.ofBijective (GroupExtension.ContinuousConjClasses.lift f ?_) ?_
  · intro t u ht hu h
    dsimp only [f]
    apply (splittingEquiv_isConj_iff _ _).mp
    rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]
    exact h
  constructor
  · intro a b
    induction a using GroupExtension.ContinuousConjClasses.induction_on with
    | mk t ht =>
      induction b using GroupExtension.ContinuousConjClasses.induction_on with
      | mk u hu =>
        rw [GroupExtension.ContinuousConjClasses.lift_mk,
          GroupExtension.ContinuousConjClasses.lift_mk, mk_eq_mk_iff]
        intro h
        have h' := (splittingEquiv_isConj_iff
          ((splittingEquiv μ).symm ⟨t, ht⟩) ((splittingEquiv μ).symm ⟨u, hu⟩)).mpr h
        simpa using h'
  · intro a
    obtain ⟨s, rfl⟩ := ContinuousLift.classOf_surjective
      (β := μ) (η := ContinuousMonoidHom.id Γ) a
    refine ⟨mk (splittingEquiv μ s).val (splittingEquiv μ s).property, ?_⟩
    rw [GroupExtension.ContinuousConjClasses.lift_mk]
    exact congrArg (classOf (β := μ) (η := ContinuousMonoidHom.id Γ))
      ((splittingEquiv μ).symm_apply_apply s)

@[simp] theorem classesEquiv_mk (t : (toGroupExtension μ).Splitting) (ht : Continuous t) :
    classesEquiv μ (mk t ht) = classOf ((splittingEquiv μ).symm ⟨t, ht⟩) := by
  unfold classesEquiv
  exact GroupExtension.ContinuousConjClasses.lift_mk _ _ _ _

end ContinuousSection

end TauCeti.SemidirectProduct
