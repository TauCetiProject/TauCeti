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

/-- Conjugation at every argument by the same element `(x,1)`. For a topological group
`H`, the only continuity required of the action is continuity of the orbit map
`g ↦ β (η g) x`. Joint continuity is unnecessary. -/
def conjugate (x : H) (hx : Continuous fun g ↦ β (η g) x)
    (s : ContinuousLift β η) : ContinuousLift β η :=
  equiv β η ⟨x • cocycle s, CrossedCocycle.continuous_smul (continuous_cocycle s)
    (hx.inv.congr fun g ↦ (map_inv (β (η g)) x).symm)⟩

@[simp] theorem conjugate_left (x : H) (hx : Continuous fun g ↦ β (η g) x)
    (s : ContinuousLift β η) (g : Γ) :
    ((conjugate x hx s).val g).left = x * (s.val g).left * (β (η g) x)⁻¹ := by
  simp [conjugate]

/-- Gauge change by `x` conjugates the lift by its left inclusion. -/
theorem conjugate_apply (x : H) (hx : Continuous fun g ↦ β (η g) x)
    (s : ContinuousLift β η) (g : Γ) :
    (conjugate x hx s).val g = inl x * s.val g * (inl x)⁻¹ := by
  apply SemidirectProduct.ext <;> simp [← map_inv]

@[simp] theorem conjugate_one (h : Continuous fun g ↦ β (η g) 1) (s : ContinuousLift β η) :
    conjugate 1 h s = s := by
  apply ext
  intro g
  simp

/-- Consecutive conjugations act by the product in the kernel, in left action order. -/
theorem conjugate_conjugate (y : H) (hy : Continuous fun g ↦ β (η g) y)
    (x : H) (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousLift β η) :
    conjugate y hy (conjugate x hx s) =
      conjugate (y * x) ((hy.mul hx).congr fun g ↦ (map_mul _ _ _).symm) s := by
  apply ext
  intro g
  simp [mul_assoc]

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

@[simp] theorem conjugate_one [IsTopologicalGroup H] (h : Continuous fun g ↦ μ g 1)
    (s : ContinuousSection μ) : ContinuousLift.conjugate 1 h s = s :=
  ContinuousLift.conjugate_one h s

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

namespace Classes

variable {ρ : Δ →* MulAut J}

/-- On representatives the induced map is pullback followed by change of coefficients. -/
@[simp] theorem map_mk (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ (f g) x) = ρ g (u x)) :
    letI := MulDistribMulAction.compHom H μ
    letI := MulDistribMulAction.compHom J ρ
    ∀ c : NonabelianH1.Cocycle Γ H,
      map (μ := μ) (ν := ρ) f u hu (NonabelianH1.mk c) =
        NonabelianH1.mk (c.map f u hu) := by
  let := MulDistribMulAction.compHom H μ
  let := MulDistribMulAction.compHom J ρ
  exact NonabelianH1.map_mk f u hu

@[simp] theorem map_id :
    map (μ := μ) (ν := μ) (ContinuousMonoidHom.id Γ) (ContinuousMonoidHom.id H)
      (fun _ _ ↦ rfl) = (id : Classes μ → Classes μ) := by
  let := MulDistribMulAction.compHom H μ
  exact NonabelianH1.map_id

theorem map_map {K : Type*} [Group K] [TopologicalSpace K] {ω : Q →* MulAut K}
    (f : Δ →ₜ* Γ) (u : H →ₜ* J) (hu : ∀ g x, u (μ (f g) x) = ρ g (u x))
    (k : Q →ₜ* Δ) (v : J →ₜ* K) (hv : ∀ q y, v (ρ (k q) y) = ω q (v y))
    (c : Classes μ) :
    map (μ := ρ) (ν := ω) k v hv (map (μ := μ) (ν := ρ) f u hu c) =
      map (μ := μ) (ν := ω) (f.comp k) (v.comp u)
        (fun q x ↦ (congrArg v (hu (k q) x)).trans (hv q (u x))) c := by
  let := MulDistribMulAction.compHom H μ
  let := MulDistribMulAction.compHom J ρ
  let := MulDistribMulAction.compHom K ω
  exact NonabelianH1.map_map f u hu k v hv c

end Classes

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

/-- A simultaneous change of source and coefficients acts on classes through the
corresponding map in continuous nonabelian cohomology. -/
theorem classOf_map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ q x, u (β q x) = β' q (u x)) (s : ContinuousLift β η) :
    classOf (map u hu (restrict f s)) =
      Classes.map (ν := β'.comp ((η.comp f) : Δ →* Q)) f u
        (fun g ↦ hu (η (f g))) (classOf s) := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  let := MulDistribMulAction.compHom J (β'.comp ((η.comp f) : Δ →* Q))
  rw [classOf_def s, classOf_def]
  refine Eq.trans ?_ (Classes.map_mk (μ := β.comp (η : Γ →* Q))
    (ρ := β'.comp ((η.comp f) : Δ →* Q)) f u (fun g ↦ hu (η (f g))) _).symm
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  refine Eq.trans ?_ (NonabelianH1.Cocycle.map_apply f u (fun g ↦ hu (η (f g))) _ g).symm
  rw [NonabelianH1.Cocycle.coe_mk, NonabelianH1.Cocycle.coe_mk, cocycle_apply, cocycle_apply,
    map_left, restrict_val]
  simp

/-- The class of a lift obtained by precomposition is the pullback of its class. -/
@[simp] theorem classOf_restrict (f : Δ →ₜ* Γ) (s : ContinuousLift β η) :
    classOf (restrict f s) = Classes.map (ν := β.comp ((η.comp f) : Δ →* Q)) f
      (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) (classOf s) := by
  simpa only [map_id] using
    classOf_map_restrict (β' := β) f (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) s

/-- Changing coefficients induces the corresponding map of cohomology classes. -/
@[simp] theorem classOf_map (u : H →ₜ* J) (hu : ∀ q x, u (β q x) = β' q (u x))
    (s : ContinuousLift β η) :
    classOf (map u hu s) = Classes.map (ν := β'.comp (η : Γ →* Q)) (ContinuousMonoidHom.id Γ)
      u (fun g ↦ hu (η g)) (classOf s) :=
  -- Restriction along the identity leaves the homomorphism and its projection
  -- unchanged by definition. In particular η.comp (id Γ) reduces to η.
  classOf_map_restrict (ContinuousMonoidHom.id Γ) u hu s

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
  let := MulDistribMulAction.compHom A ((1 : Q →* MulAut A).comp (η : Γ →* Q))
  have h (g : Γ) (a : A) : g • a = a := by
    change ((1 : Q →* MulAut A).comp (η : Γ →* Q)) g a = a
    rw [MonoidHom.comp_apply, one_apply, MulAut.one_apply]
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
  rw [ContinuousLift.classOf_def]
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  rw [NonabelianH1.Cocycle.coe_mk]
  have he := (equiv_symm_val (equiv μ c)).symm.trans
    (congrArg Subtype.val ((equiv μ).symm_apply_apply c))
  exact (DFunLike.congr_fun he g).trans
    (CrossedCocycle.continuousNonabelianCocycleEquiv_apply
      (α := μ) (fun _ _ ↦ rfl) c g).symm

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
@[simp] theorem classOf_restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    classOf (restrict f s) = Classes.map (μ := μ) (ν := μ.comp (f : Δ →* Γ)) f
      (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) (classOf s) := by
  rw [← classOf_project (β := μ) (η := f)]
  exact (congrArg (classOf (β := μ) (η := f))
    ((project μ f).apply_symm_apply (ContinuousLift.restrict f s))).trans
      (ContinuousLift.classOf_restrict f s)

/-- The target action only needs to be defined on the new source. -/
theorem classOf_map_restrict {ρ : Δ →* MulAut J} (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ (f g) x) = ρ g (u x)) (s : ContinuousSection μ) :
    classOf (ContinuousLift.map (β' := ρ) u hu (restrict f s)) =
      Classes.map (μ := μ) (ν := ρ) f u hu (classOf s) := by
  rw [ContinuousLift.classOf_map, classOf_restrict]
  -- The projection of a section is the identity. Composing f and u with the
  -- two identity homomorphisms leaves their functions unchanged.
  exact Classes.map_map (μ := μ) (ρ := μ.comp (f : Δ →* Γ)) (ω := ρ) f
    (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) (ContinuousMonoidHom.id Δ) u hu (classOf s)

open GroupExtension.ContinuousConjClasses (mk mk_eq_mk_iff)

private theorem continuous_iff_sectionDiff_inr (t : (toGroupExtension μ).Splitting) :
    Continuous t ↔ Continuous (GroupExtension.sectionDiff t.toSection
      (inr_splitting μ).toSection) := by
  rw [SemidirectProduct.continuous_iff, funext (sectionDiff_inr_apply t)]
  rw [and_iff_left_iff_imp]
  exact fun _ ↦ continuous_id.congr fun g ↦ (right_splitting t g).symm

/-- Classes of continuous splittings of the semidirect product extension identify with
classes of sections via the difference with the canonical splitting. -/
def classesEquiv (μ : Γ →* MulAut H) :
    (toGroupExtension μ).ContinuousConjClasses ≃ Classes μ :=
  letI := MulDistribMulAction.compHom H μ
  -- The action is evaluation of μ, and the canonical splitting evaluates to inr.
  (inr_splitting μ).continuousNonabelianH1EquivOf (fun g x ↦ (conjAct_inr μ g x).symm)
    continuous_iff_sectionDiff_inr

@[simp] theorem classesEquiv_mk (t : (toGroupExtension μ).Splitting) (ht : Continuous t) :
    classesEquiv μ (mk t ht) = classOf ((splittingEquiv μ).symm ⟨t, ht⟩) := by
  let := MulDistribMulAction.compHom H μ
  have ha (g : Γ) (x : H) : g • x = (toGroupExtension μ).conjAct (inr_splitting μ g) x :=
    (conjAct_inr μ g x).symm
  rw [ContinuousLift.classOf_def]
  refine ((inr_splitting μ).continuousNonabelianH1EquivOf_mk ha
    continuous_iff_sectionDiff_inr t ht).trans ?_
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  refine Eq.trans ?_ (DFunLike.congr_fun (cocycle_splittingEquiv_symm
    (μ := μ) ⟨t, ht⟩) g).symm
  exact ((inr_splitting μ).toCocycleOf_apply ha t
    ((continuous_iff_sectionDiff_inr t).mp ht) g).trans
      ((sectionDiff_inr_apply t g).trans (t.toCrossedCocycle_apply g).symm)

-- Use the class formula before simplifying the underlying splitting to a cocycle.
@[simp↓] theorem classesEquiv_mk_splittingEquiv (s : ContinuousSection μ) :
    classesEquiv μ (mk (splittingEquiv μ s).val (splittingEquiv μ s).property) = classOf s := by
  rw [classesEquiv_mk, Subtype.coe_eta, Equiv.symm_apply_apply]

@[simp] theorem classesEquiv_symm_classOf (s : ContinuousSection μ) :
    (classesEquiv μ).symm (classOf s) =
      mk (splittingEquiv μ s).val (splittingEquiv μ s).property :=
  (classesEquiv μ).symm_apply_eq.mpr (classesEquiv_mk_splittingEquiv s).symm

/-- Two sections give conjugate splittings exactly when their classes agree. -/
theorem isConj_splittingEquiv_iff (s t : ContinuousSection μ) :
    (toGroupExtension μ).IsConj (splittingEquiv μ s).val (splittingEquiv μ t).val ↔
      (classOf s : Classes μ) = classOf t := by
  rw [← mk_eq_mk_iff (ht := (splittingEquiv μ s).property)
      (hu := (splittingEquiv μ t).property), ← (classesEquiv μ).injective.eq_iff,
    classesEquiv_mk_splittingEquiv, classesEquiv_mk_splittingEquiv]
  -- The action μ.comp (id Γ) in the class of a lift reduces to μ for a section.
  exact Iff.rfl

end ContinuousSection

end TauCeti.SemidirectProduct
