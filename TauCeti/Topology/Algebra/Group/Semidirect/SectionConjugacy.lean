/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.End
public import TauCeti.GroupTheory.CrossedCocycle.Continuous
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

@[simp] theorem restrict_id (s : ContinuousLift β η) :
    restrict (ContinuousMonoidHom.id Γ) s = s := by
  apply ext
  intro g
  rw [restrict_val, ContinuousMonoidHom.coe_comp, Function.comp_apply, ContinuousMonoidHom.coe_id,
    id_eq]

theorem restrict_comp {Λ : Type*} [Monoid Λ] [TopologicalSpace Λ]
    (f : Δ →ₜ* Γ) (k : Λ →ₜ* Δ) (s : ContinuousLift β η) :
    restrict (f.comp k) s = restrict k (restrict f s) := by
  apply ext
  intro g
  simp only [restrict_val, ContinuousMonoidHom.coe_comp, Function.comp_apply]

/-- Change the first coordinate of a lift by a continuous homomorphism. Equivariance
is needed only along the image of `η`. -/
def map (u : H →ₜ* J) (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x))
    (s : ContinuousLift β η) : ContinuousLift β' η :=
  equiv β' η ⟨(cocycle s).map u.toMonoidHom hu,
    CrossedCocycle.continuous_map _ (continuous_cocycle s) u.continuous⟩

@[simp] theorem map_left (u : H →ₜ* J) (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x))
    (s : ContinuousLift β η) (g : Γ) : ((map u hu s).val g).left = u (s.val g).left := by
  simp [map]

@[simp] theorem map_id (s : ContinuousLift β η) :
    map (β' := β) (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) s = s :=
  ext fun g ↦ map_left _ _ _ g

theorem map_comp {K : Type*} [Group K] [TopologicalSpace K] {ω : Q →* MulAut K}
    (u : H →ₜ* J) (v : J →ₜ* K)
    (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x))
    (hv : ∀ g x, v (β' (η g) x) = ω (η g) (v x))
    (s : ContinuousLift β η) :
    map (β' := ω) (v.comp u) (fun g x ↦ (congrArg v (hu g x)).trans (hv g (u x))) s =
      map v hv (map u hu s) := by
  apply ext
  intro g
  exact (map_left (β' := ω) (v.comp u) _ s g).trans
    ((map_left v hv (map u hu s) g).trans (congrArg v (map_left u hu s g))).symm

/-- An equivariant change of the kernel commutes with precomposition. -/
theorem map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x)) (s : ContinuousLift β η) :
    map u (fun g ↦ hu (f g)) (restrict f s) = restrict f (map u hu s) := by
  apply ext
  intro g
  rw [restrict_val, ContinuousMonoidHom.coe_comp, Function.comp_apply]
  refine (map_left (β' := β') u (fun g ↦ hu (f g)) (restrict f s) g).trans ?_
  refine Eq.trans ?_ (map_left u hu s (f g)).symm
  rw [restrict_val, ContinuousMonoidHom.coe_comp, Function.comp_apply]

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
    (u : H →ₜ* J) (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x)) (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousLift β η) :
    map u hu (conjugate x hx s) = conjugate (u x)
      ((u.continuous.comp hx).congr fun g ↦ hu g x) (map u hu s) := by
  apply ext
  intro g
  simp [hu]

/-- A central element fixed by each `β (η g)` acts trivially on lifts of `η`. -/
theorem conjugate_eq_self_of_forall_apply_eq (x : H) (hc : x ∈ Subgroup.center H)
    (hx : ∀ g, β (η g) x = x) (s : ContinuousLift β η) :
    conjugate x (continuous_const.congr fun g ↦ (hx g).symm) s = s := by
  apply ext
  intro g
  rw [conjugate_left, hx, ← Subgroup.mem_center_iff.mp hc _, mul_inv_cancel_right]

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

/-- Projection to the quotient commutes with changing the coefficient group
by a homomorphism equivariant along `η`. -/
theorem project_map (η : Γ →ₜ* Q) (u : H →ₜ* J)
    (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x))
    (s : ContinuousSection (β.comp (η : Γ →* Q))) :
    project β' η (ContinuousLift.map (β' := β'.comp (η : Γ →* Q)) u hu s) =
      ContinuousLift.map u hu (project β η s) := by
  apply ContinuousLift.ext
  intro g
  rw [project_left, ContinuousLift.map_left u hu (project β η s), project_left]
  exact ContinuousLift.map_left (β' := β'.comp (η : Γ →* Q)) u hu s g

/-- Pull back a section along `f` to the new source. The action is pulled back along `f`
and the second coordinate becomes the identity of the new source. -/
def restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    ContinuousSection (μ.comp (f : Δ →* Γ)) :=
  -- The index (ContinuousMonoidHom.id Γ).comp f reduces to f, so the restriction is a lift
  -- of f. The lemmas restrict_left and project_restrict use this same identification.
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

/-- Projecting to a fixed quotient after changing the source gives the restriction of
the projected lift. -/
theorem project_comp_restrict (β : Q →* MulAut H) (η : Γ →ₜ* Q) (f : Δ →ₜ* Γ)
    (s : ContinuousSection (β.comp (η : Γ →* Q))) :
    project β (η.comp f) (restrict f s) = ContinuousLift.restrict f (project β η s) := by
  apply ContinuousLift.ext
  intro g
  rw [ContinuousLift.restrict_val]
  exact (project_left β (η.comp f) (restrict f s) g).trans
    ((restrict_left f s g).trans (project_left β η s (f g)).symm)

/-- Restricting a section is compatible with equivariant change of coefficients. -/
theorem map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ g x) = ν g (u x)) (s : ContinuousSection μ) :
    ContinuousLift.map (β' := ν.comp (f : Δ →* Γ)) u (fun g ↦ hu (f g)) (restrict f s) =
      restrict f (ContinuousLift.map u hu s) := by
  apply ContinuousLift.ext
  intro g
  rw [restrict_left]
  refine (ContinuousLift.map_left (β' := ν.comp (f : Δ →* Γ)) u
    (fun g ↦ hu (f g)) (restrict f s) g).trans ?_
  rw [restrict_left]
  exact (ContinuousLift.map_left (β' := ν) u hu s (f g)).symm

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

/-- Pullback and change of coefficients preserve the class of the trivial cocycle. -/
@[simp] theorem map_one (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ (f g) x) = ρ g (u x)) :
    map (μ := μ) (ν := ρ) f u hu 1 = 1 := by
  let := MulDistribMulAction.compHom H μ
  let := MulDistribMulAction.compHom J ρ
  exact NonabelianH1.map_one f u hu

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

/-- A lift built from a crossed cocycle represents that cocycle's class
for the pullback action. -/
@[simp] theorem classOf_equiv (c : {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c}) :
    classOf (equiv β η c) =
      letI := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
      NonabelianH1.mk (CrossedCocycle.continuousNonabelianCocycleEquiv (fun _ _ ↦ rfl) c) := by
  rw [classOf, Equiv.symm_apply_apply]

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

/-- The canonical lift represents the base point of nonabelian cohomology. -/
@[simp] theorem classOf_canonical (β : Q →* MulAut H) (η : Γ →ₜ* Q) :
    classOf (canonical β η) = 1 := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  rw [classOf_def, NonabelianH1.one_def]
  apply congrArg NonabelianH1.mk
  ext g
  rw [NonabelianH1.Cocycle.coe_mk, cocycle_apply, canonical_apply, left_inr,
    NonabelianH1.Cocycle.one_apply]

/-- A lift is in the base class exactly when it is conjugate to the canonical lift. -/
theorem classOf_eq_one_iff (s : ContinuousLift β η) :
    classOf s = 1 ↔ ∃ x : H, ∀ g, inl x * inr (η g) * (inl x)⁻¹ = s.val g := by
  rw [eq_comm, ← classOf_canonical β η, classOf_eq_classOf_iff]
  simp only [canonical_apply]

@[simp] theorem classOf_conjugate [IsTopologicalGroup H] (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousLift β η) :
    classOf (conjugate x hx s) = classOf s :=
  ((classOf_eq_classOf_iff _ _).mpr ⟨x, fun g ↦ (conjugate_apply x hx s g).symm⟩).symm

/-- A simultaneous change of source and coefficients acts on classes through the
corresponding map in continuous nonabelian cohomology. Only equivariance along
the composite `η.comp f` is required. -/
theorem classOf_map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (β (η (f g)) x) = β' (η (f g)) (u x)) (s : ContinuousLift β η) :
    classOf (map u hu (restrict f s)) =
      Classes.map (ν := β'.comp ((η.comp f) : Δ →* Q)) f u hu (classOf s) := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  let := MulDistribMulAction.compHom J (β'.comp ((η.comp f) : Δ →* Q))
  rw [classOf_def s, classOf_def]
  refine Eq.trans ?_ (Classes.map_mk (μ := β.comp (η : Γ →* Q))
    (ρ := β'.comp ((η.comp f) : Δ →* Q)) f u hu _).symm
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  refine Eq.trans ?_ (NonabelianH1.Cocycle.map_apply f u hu _ g).symm
  rw [NonabelianH1.Cocycle.coe_mk, NonabelianH1.Cocycle.coe_mk, cocycle_apply, cocycle_apply]
  refine (map_left (β' := β') u hu (restrict f s) g).trans ?_
  rw [restrict_val, ContinuousMonoidHom.coe_comp, Function.comp_apply]

/-- The class of a lift obtained by precomposition is the pullback of its class. -/
@[simp] theorem classOf_restrict (f : Δ →ₜ* Γ) (s : ContinuousLift β η) :
    classOf (restrict f s) = Classes.map (ν := β.comp ((η.comp f) : Δ →* Q)) f
      (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) (classOf s) := by
  simpa only [map_id] using
    classOf_map_restrict (β' := β) f (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) s

/-- Changing coefficients induces the corresponding map of cohomology classes. -/
@[simp] theorem classOf_map (u : H →ₜ* J) (hu : ∀ g x, u (β (η g) x) = β' (η g) (u x))
    (s : ContinuousLift β η) :
    classOf (map u hu s) = Classes.map (ν := β'.comp (η : Γ →* Q)) (ContinuousMonoidHom.id Γ)
      u hu (classOf s) :=
  -- Restriction along the identity leaves the homomorphism and its projection
  -- unchanged by definition. In particular η.comp (id Γ) reduces to η.
  classOf_map_restrict (ContinuousMonoidHom.id Γ) u hu s

variable {A : Type*} [CommGroup A] [TopologicalSpace A] {β : Q →* MulAut A}

/-- If each `η g` acts trivially on a commutative kernel, the class determines the lift.
For tori this applies after restriction to any place where the torus splits. -/
theorem classOf_injective_of_trivial_action (hβ : ∀ g a, β (η g) a = a) :
    Function.Injective (classOf (β := β) (η := η)) := by
  let := MulDistribMulAction.compHom A (β.comp (η : Γ →* Q))
  have h (g : Γ) (a : A) : g • a = a := by
    rw [MulAction.compHom_smul_def, MulAut.smul_def, MonoidHom.comp_apply]
    exact hβ g a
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

/-- A splitting of the semidirect product extension is continuous precisely when
its difference with the canonical splitting is continuous. -/
theorem _root_.GroupExtension.Splitting.continuous_iff_continuous_sectionDiff_inr_splitting
    (t : (toGroupExtension μ).Splitting) :
    Continuous t ↔ Continuous (GroupExtension.sectionDiff t.toSection
      (inr_splitting μ).toSection) := by
  rw [SemidirectProduct.continuous_iff, funext (sectionDiff_inr_splitting_apply t)]
  rw [and_iff_left_iff_imp]
  exact fun _ ↦ continuous_id.congr fun g ↦ (right_splitting t g).symm

namespace ContinuousSection

open ContinuousLift (classOf)

/-- The class of the section attached to a continuous cocycle is its cohomology class. -/
@[simp] theorem classOf_equiv (c : {c : CrossedCocycle μ // Continuous c}) :
    classOf (equiv μ c) =
      letI := MulDistribMulAction.compHom H μ
      NonabelianH1.mk (CrossedCocycle.continuousNonabelianCocycleEquiv (fun _ _ ↦ rfl) c) := by
  have he : equiv μ c = ContinuousLift.equiv μ (ContinuousMonoidHom.id Γ) c :=
    ContinuousLift.ext fun g ↦ (equiv_apply_left c g).trans
      (ContinuousLift.equiv_apply_left (β := μ) (η := ContinuousMonoidHom.id Γ) c g).symm
  rw [he]
  -- Pulling μ back along the identity gives the same action instance on H.
  exact ContinuousLift.classOf_equiv (β := μ) (η := ContinuousMonoidHom.id Γ) c

/-- Projecting a section to a lift preserves its cohomology class. -/
@[simp] theorem classOf_project (s : ContinuousSection (β.comp (η : Γ →* Q))) :
    classOf (project β η s) = classOf s := by
  let := MulDistribMulAction.compHom H (β.comp (η : Γ →* Q))
  rw [ContinuousLift.classOf_def, ContinuousLift.classOf_def]
  -- The section uses the pullback of β.comp η along id Γ, which reduces to β.comp η.
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  simpa using (ContinuousLift.cocycle_apply s g).symm

/-- Pullback of a section induces pullback in continuous nonabelian cohomology. -/
@[simp] theorem classOf_restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    classOf (restrict f s) = Classes.map (μ := μ) (ν := μ.comp (f : Δ →* Γ)) f
      (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) (classOf s) := by
  rw [← classOf_project (β := μ) (η := f)]
  -- The identity composed with f reduces to f both in the index of the restricted lift
  -- and in the action on its target classes, which therefore reduces to μ.comp f.
  exact (congrArg (classOf (β := μ) (η := f))
    ((project μ f).apply_symm_apply (ContinuousLift.restrict f s))).trans
      (ContinuousLift.classOf_restrict f s)

/-- Restriction along `f` followed by change of coefficients along `u` acts
on a section's class by `Classes.map f u`. Here the target action `ρ` only needs to
be defined on the new source `Δ`. -/
theorem classOf_map_restrict {ρ : Δ →* MulAut J} (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ (f g) x) = ρ g (u x)) (s : ContinuousSection μ) :
    classOf (ContinuousLift.map (β' := ρ) u hu (restrict f s)) =
      Classes.map (μ := μ) (ν := ρ) f u hu (classOf s) := by
  refine (ContinuousLift.classOf_map (β' := ρ) u hu (restrict f s)).trans ?_
  rw [classOf_restrict]
  -- The projection of a section is the identity. Composing f and u with the
  -- two identity homomorphisms leaves their functions unchanged.
  exact Classes.map_map (μ := μ) (ρ := μ.comp (f : Δ →* Γ)) (ω := ρ) f
    (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) (ContinuousMonoidHom.id Δ) u hu (classOf s)

open GroupExtension.ContinuousConjClasses (mk mk_eq_mk_iff)

/-- Classes of continuous splittings of the semidirect product extension identify with
classes of sections via the difference with the canonical splitting. -/
def classesEquiv (μ : Γ →* MulAut H) :
    (toGroupExtension μ).ContinuousConjClasses ≃ Classes μ :=
  letI := MulDistribMulAction.compHom H μ
  -- The action is evaluation of μ, and the canonical splitting evaluates to inr.
  (inr_splitting μ).continuousNonabelianH1EquivOf
    (fun g x ↦ DFunLike.congr_fun (μ.toGroupExtension_conjAct_inr g).symm x)
    GroupExtension.Splitting.continuous_iff_continuous_sectionDiff_inr_splitting

@[simp] theorem classesEquiv_mk (t : (toGroupExtension μ).Splitting) (ht : Continuous t) :
    classesEquiv μ (mk t ht) = classOf ((splittingEquiv μ).symm ⟨t, ht⟩) := by
  let := MulDistribMulAction.compHom H μ
  have ha (g : Γ) (x : H) : g • x = (toGroupExtension μ).conjAct (inr_splitting μ g) x :=
    DFunLike.congr_fun (μ.toGroupExtension_conjAct_inr g).symm x
  rw [ContinuousLift.classOf_def]
  -- The cohomology classes here use μ and its definitionally equal pullback along id.
  refine ((inr_splitting μ).continuousNonabelianH1EquivOf_mk ha
    GroupExtension.Splitting.continuous_iff_continuous_sectionDiff_inr_splitting t ht).trans ?_
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  refine Eq.trans ?_ (DFunLike.congr_fun (cocycle_splittingEquiv_symm
    (μ := μ) ⟨t, ht⟩) g).symm
  exact ((inr_splitting μ).toCocycleOf_apply ha t
    (t.continuous_iff_continuous_sectionDiff_inr_splitting.mp ht) g).trans
      ((sectionDiff_inr_splitting_apply t g).trans (t.toCrossedCocycle_apply g).symm)

-- Compute the base point before classesEquiv_mk expands the representative.
/-- The class of the standard splitting corresponds to the trivial cohomology class. -/
@[simp↓] theorem classesEquiv_mk_inr_splitting (μ : Γ →* MulAut H) :
    classesEquiv μ (mk (inr_splitting μ)
      (continuous_inr.congr fun g ↦ (inr_splitting_apply μ g).symm)) = 1 := by
  rw [classesEquiv_mk]
  -- The pullback along the identity has the same base point as the original action.
  exact (ContinuousLift.classOf_eq_one_iff _).mpr ⟨1, fun g ↦ by simp⟩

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
