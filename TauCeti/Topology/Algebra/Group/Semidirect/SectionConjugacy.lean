/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.End
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Nonabelian.Basic
public import TauCeti.Topology.Algebra.Group.Semidirect.ContinuousSection

/-!
# Dual conjugation and restriction of sections

We use `TauCeti.NonabelianH1` for the quotient by simultaneous conjugation.
The element `x` conjugating a section corresponds to `x⁻¹` in the convention
of `TauCeti.NonabelianH1.mk_eq_mk_iff`.
Projection to a form through which the action factors, restriction to
a decomposition group, and continuous changes of coefficients preserve
dual conjugation. In the split commutative case every orbit is a singleton.
-/

public section

noncomputable section

open TauCeti

namespace SemidirectProduct.ContinuousSection

variable {Γ Δ Q H J : Type*} [Group Γ] [Group Δ] [Group Q] [Group H] [Group J]
  [TopologicalSpace Γ] [TopologicalSpace Δ] [TopologicalSpace Q]
  [TopologicalSpace H] [TopologicalSpace J]
  {μ : Γ →* MulAut H} {ν : Γ →* MulAut J}

/-- Projection to a form of the L-group, in particular a finite Galois form.
A lift of the specified quotient map retains exactly the original cocycle. -/
def project (β : Q →* MulAut H) (η : Γ →ₜ* Q) :
    ContinuousSection (β.comp (η : Γ →* Q)) ≃ ContinuousLift β η :=
  (equiv _).symm.trans (ContinuousLift.equiv β η)

@[simp] theorem project_left (β : Q →* MulAut H) (η : Γ →ₜ* Q)
    (s : ContinuousSection (β.comp (η : Γ →* Q))) (g : Γ) :
    ((project β η s).val g).left = (s.val g).left :=
  (ContinuousLift.equiv_apply_left (β := β) (η := η) ((equiv _).symm s) g).trans
    ((DFunLike.congr_fun (equiv_symm_val s) g).trans (cocycle_apply s g))

/-- Pullback changes the second coordinate to the identity on the local group. -/
def restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    ContinuousSection (μ.comp (f : Δ →* Γ)) :=
  equiv _ ⟨(cocycle s).comap f.toMonoidHom,
    CrossedCocycle.continuous_comap (continuous_cocycle s) f.continuous⟩

@[simp] theorem restrict_left (f : Δ →ₜ* Γ) (s : ContinuousSection μ) (g : Δ) :
    ((restrict f s).val g).left = (s.val (f g)).left := by
  simp [restrict]

@[simp] theorem restrict_id (s : ContinuousSection μ) :
    restrict (ContinuousMonoidHom.id Γ) s = s := by
  apply ext
  intro g
  exact restrict_left _ _ _

theorem restrict_comp (f : Δ →ₜ* Γ) (k : Q →ₜ* Δ) (s : ContinuousSection μ) :
    restrict (f.comp k) s = restrict k (restrict f s) := by
  apply ext
  intro g
  exact (restrict_left (f.comp k) s g).trans
    ((restrict_left k (restrict f s) g).trans (restrict_left f s (k g))).symm

theorem project_restrict (f : Δ →ₜ* Γ) (s : ContinuousSection μ) :
    (project μ f (restrict f s)).val = s.val.comp f := by
  apply ContinuousMonoidHom.ext
  intro g
  exact SemidirectProduct.ext
    ((project_left μ f (restrict f s) g).trans (restrict_left f s g))
    ((ContinuousLift.right_apply _ g).trans (ContinuousLift.right_apply s (f g)).symm)

/-- For Galois representations the coefficient homomorphism is continuous.
The comparison of single Satake parameters allows abstract coefficient maps. -/
def map (u : H →ₜ* J) (hu : ∀ g x, u (μ g x) = ν g (u x))
    (s : ContinuousSection μ) : ContinuousSection ν :=
  equiv _ ⟨(cocycle s).map u.toMonoidHom hu,
    CrossedCocycle.continuous_map hu (continuous_cocycle s) u.continuous⟩

@[simp] theorem map_left (u : H →ₜ* J) (hu : ∀ g x, u (μ g x) = ν g (u x))
    (s : ContinuousSection μ) (g : Γ) : ((map u hu s).val g).left = u (s.val g).left := by
  simp [map]

@[simp] theorem map_id (s : ContinuousSection μ) :
    map (ν := μ) (ContinuousMonoidHom.id H) (fun _ _ ↦ rfl) s = s := by
  apply ext
  intro g
  exact map_left _ _ _ _

theorem map_comp {K : Type*} [Group K] [TopologicalSpace K] {ω : Γ →* MulAut K}
    (u : H →ₜ* J) (v : J →ₜ* K)
    (hu : ∀ g x, u (μ g x) = ν g (u x)) (hv : ∀ g x, v (ν g x) = ω g (v x))
    (s : ContinuousSection μ) :
    map (ν := ω) (v.comp u) (fun g x ↦ (congrArg v (hu g x)).trans (hv g (u x))) s =
      map v hv (map u hu s) := by
  apply ext
  intro g
  exact (map_left (ν := ω) (v.comp u) _ s g).trans
    ((map_left v hv (map u hu s) g).trans (congrArg v (map_left u hu s g))).symm

theorem map_restrict (f : Δ →ₜ* Γ) (u : H →ₜ* J)
    (hu : ∀ g x, u (μ g x) = ν g (u x)) (s : ContinuousSection μ) :
    map (ν := ν.comp (f : Δ →* Γ)) u (fun g ↦ hu (f g)) (restrict f s) =
      restrict f (map u hu s) := by
  apply ext
  intro g
  rw [map_left, restrict_left f s, restrict_left f (map u hu s), map_left]

section Conjugation

variable [IsTopologicalGroup H]

/-- Conjugation at every argument by the same element (x,1). -/
def conjugate (x : H) (hx : Continuous fun g ↦ μ g x)
    (s : ContinuousSection μ) : ContinuousSection μ :=
  equiv μ ⟨x • cocycle s, CrossedCocycle.continuous_smul (continuous_cocycle s) hx⟩

@[simp] theorem conjugate_left (x : H) (hx : Continuous fun g ↦ μ g x)
    (s : ContinuousSection μ) (g : Γ) :
    ((conjugate x hx s).val g).left = x * (s.val g).left * (μ g x)⁻¹ := by
  simp [conjugate]

theorem conjugate_apply (x : H) (hx : Continuous fun g ↦ μ g x) (s : ContinuousSection μ) (g : Γ) :
    (conjugate x hx s).val g = inl x * s.val g * (inl x)⁻¹ := by
  apply SemidirectProduct.ext <;> simp [← map_inv]

end Conjugation

/-- Conjugacy classes of sections, expressed as continuous nonabelian cohomology
for the specified action. -/
abbrev Classes (μ : Γ →* MulAut H) :=
  letI := MulDistribMulAction.compHom H μ
  NonabelianH1 Γ H

/-- The conjugacy class of a section. -/
def classOf (s : ContinuousSection μ) : Classes μ :=
  letI := MulDistribMulAction.compHom H μ
  NonabelianH1.mk ⟨cocycle s, continuous_cocycle s, (cocycle s).apply_mul⟩

theorem classOf_surjective : Function.Surjective (classOf (μ := μ)) := by
  let := MulDistribMulAction.compHom H μ
  intro a
  obtain ⟨c, rfl⟩ := NonabelianH1.mk_surjective a
  have hμ : ∀ g x, μ g x = g • x := fun _ _ ↦ rfl
  let d : {d : CrossedCocycle μ // Continuous d} :=
    ⟨c.toCrossedCocycle hμ, by simpa using c.continuous⟩
  refine ⟨equiv μ d, ?_⟩
  unfold classOf
  apply congrArg NonabelianH1.mk
  apply NonabelianH1.Cocycle.ext
  intro g
  change cocycle (equiv μ d) g = c g
  rw [cocycle_equiv]
  exact congrFun (c.coe_toCrossedCocycle hμ) g

theorem class_eq_iff (s t : ContinuousSection μ) :
    classOf s = classOf t ↔ ∃ x : H, ∀ g, inl x * s.val g * (inl x)⁻¹ = t.val g := by
  let := MulDistribMulAction.compHom H μ
  rw [classOf, classOf, NonabelianH1.mk_eq_mk_iff]
  change (∃ a : H, ∀ g, cocycle t g = a⁻¹ * cocycle s g * μ g a) ↔ _
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a⁻¹, fun g ↦ ?_⟩
    apply SemidirectProduct.ext
    · simpa using (ha g).symm
    · simp
  · rintro ⟨x, hx⟩
    exact ⟨x⁻¹, fun g ↦ by simpa using congrArg SemidirectProduct.left (hx g).symm⟩

section Conjugation

variable [IsTopologicalGroup H]

@[simp] theorem classOf_conjugate (x : H) (hx : Continuous fun g ↦ μ g x)
    (s : ContinuousSection μ) : classOf (conjugate x hx s) = classOf s :=
  ((class_eq_iff _ _).mpr ⟨x, fun g ↦ (conjugate_apply x hx s g).symm⟩).symm

theorem project_conjugate (β : Q →* MulAut H) (η : Γ →ₜ* Q) (x : H)
    (hx : Continuous fun g ↦ β (η g) x) (s : ContinuousSection (β.comp (η : Γ →* Q))) (g : Γ) :
    (project β η (conjugate x hx s)).val g =
      inl x * (project β η s).val g * (inl x)⁻¹ := by
  apply SemidirectProduct.ext
  · rw [project_left β η (conjugate x hx s), conjugate_left, mul_left, mul_left,
      project_left β η s]
    simp
  · simp [← map_inv]

theorem conjugate_restrict (f : Δ →ₜ* Γ) (x : H)
    (hx : Continuous fun g ↦ μ g x) (s : ContinuousSection μ) :
    conjugate (μ := μ.comp (f : Δ →* Γ)) x (hx.comp f.continuous)
      (restrict f s) = restrict f (conjugate x hx s) := by
  apply ext
  intro g
  rw [conjugate_left, restrict_left f s, restrict_left f (conjugate x hx s), conjugate_left]
  rfl

theorem map_conjugate [IsTopologicalGroup J]
    (u : H →ₜ* J) (hu : ∀ g x, u (μ g x) = ν g (u x)) (x : H)
    (hx : Continuous fun g ↦ μ g x) (s : ContinuousSection μ) :
    map u hu (conjugate x hx s) = conjugate (u x)
      ((u.continuous.comp hx).congr fun g ↦ hu g x) (map u hu s) := by
  apply ext
  intro g
  simp [hu]

end Conjugation

variable {A : Type*} [CommGroup A] [TopologicalSpace A]

theorem split_comm_conjugate [IsTopologicalGroup A] (x : A)
    (s : ContinuousSection (1 : Γ →* MulAut A)) :
    conjugate (μ := 1) x continuous_const s = s := by
  apply ext
  intro g
  rw [conjugate_left (μ := (1 : Γ →* MulAut A)) x continuous_const s g]
  change x * (s.val g).left * x⁻¹ = (s.val g).left
  rw [mul_comm x, mul_inv_cancel_right]

/-- There is no loss of information on passing to classes for a split torus. -/
theorem split_comm_classOf_injective :
    Function.Injective (classOf (μ := (1 : Γ →* MulAut A))) := by
  intro s t e
  obtain ⟨x, hx⟩ := (class_eq_iff s t).mp e
  apply ext
  intro g
  simpa [mul_comm x] using congrArg SemidirectProduct.left (hx g)

end SemidirectProduct.ContinuousSection
