/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Continuous
public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.Topology.Algebra.Group.Semidirect.Product

/-!
# Continuous sections of a semidirect product

A lift of a continuous homomorphism `η : Γ →ₜ* Q` to `H ⋊[β] Q` amounts to a continuous
crossed cocycle for the pullback action. The topology on the semidirect product is the
product topology, so the prescribed second coordinate is already continuous.
Restriction changes the source by precomposition. Projection identifies sections of
the pulled back product with lifts of the prescribed second coordinate. Equivariant
changes of the kernel commute with both operations.

In the application to L-groups [Buzzard–Gee, arXiv:1009.0785, §§2.1, 3.2], `H` is the
group of points of the dual group and `Γ` is an absolute Galois group. Taking `η` to be
the identity gives continuous sections. For a finite Galois form one takes `η` to be
the quotient map. In the split case the cocycle is an ordinary homomorphism.
-/

public section

noncomputable section

open SemidirectProduct

namespace TauCeti.SemidirectProduct

variable {H : Type*} [Group H] [TopologicalSpace H]

section Lift

variable {Γ Q : Type*} [Monoid Γ] [Group Q] [TopologicalSpace Γ] [TopologicalSpace Q]

/-- A continuous homomorphism whose composite with the projection equals `η`. -/
abbrev ContinuousLift (β : Q →* MulAut H) (η : Γ →ₜ* Q) :=
  {s : Γ →ₜ* (H ⋊[β] Q) // rightHom.comp s.toMonoidHom = η.toMonoidHom}

/-- Continuous crossed cocycles for the pullback action `β ∘ η` correspond to
continuous lifts of `η`. The lift of `c` sends `g` to `(c g, η g)`, and the inverse
takes the first coordinate. -/
def ContinuousLift.equiv (β : Q →* MulAut H) (η : Γ →ₜ* Q) :
    {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c} ≃ ContinuousLift β η where
  toFun c :=
    ⟨⟨(CrossedCocycle.semidirectHomEquiv c.val).val, by
        rw [CrossedCocycle.coe_semidirectHomEquiv_apply]
        exact SemidirectProduct.continuous_iff.mpr
          ⟨c.property.congr fun g ↦ (c.val.left_toSemidirectHom g).symm,
            η.continuous.congr fun g ↦ (c.val.right_toSemidirectHom g).symm⟩⟩,
      (CrossedCocycle.semidirectHomEquiv c.val).property⟩
  invFun s :=
    ⟨CrossedCocycle.semidirectHomEquiv.symm ⟨s.val.toMonoidHom, s.property⟩, by
      rw [CrossedCocycle.semidirectHomEquiv_symm_apply]
      exact (SemidirectProduct.continuous_iff.mp s.val.continuous).1.congr fun g ↦
        (CrossedCocycle.ofSemidirectHom_apply _ _ g).symm⟩
  left_inv c := Subtype.ext (CrossedCocycle.semidirectHomEquiv.symm_apply_apply c.val)
  right_inv s := Subtype.ext (ContinuousMonoidHom.toMonoidHom_injective
    (congrArg Subtype.val (CrossedCocycle.semidirectHomEquiv.apply_symm_apply
      ⟨s.val.toMonoidHom, s.property⟩)))

variable {β : Q →* MulAut H} {η : Γ →ₜ* Q}

@[simp] theorem ContinuousLift.right_apply (s : ContinuousLift β η) (g : Γ) :
    (s.val g).right = η g :=
  DFunLike.congr_fun s.property g

@[simp] theorem ContinuousLift.equiv_apply_left
    (c : {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c}) (g : Γ) :
    ((ContinuousLift.equiv β η c).val g).left = c.val g :=
  (congrArg SemidirectProduct.left
    (DFunLike.congr_fun (CrossedCocycle.coe_semidirectHomEquiv_apply c.val) g)).trans
    (c.val.left_toSemidirectHom g)

namespace ContinuousLift

/-- The lift with trivial first coordinate. -/
def canonical (β : Q →* MulAut H) (η : Γ →ₜ* Q) : ContinuousLift β η :=
  ⟨⟨inr.comp η.toMonoidHom, continuous_inr.comp η.continuous⟩, by
    ext g
    exact rightHom_inr (φ := β) (η g)⟩

@[simp] theorem canonical_apply (β : Q →* MulAut H) (η : Γ →ₜ* Q) (g : Γ) :
    (canonical β η).val g = inr (η g) :=
  MonoidHom.comp_apply inr η.toMonoidHom g

/-- The crossed cocycle of a lift for the pullback action. -/
def cocycle (s : ContinuousLift β η) : CrossedCocycle (β.comp (η : Γ →* Q)) :=
  ((equiv β η).symm s).val

@[simp] theorem equiv_symm_val (s : ContinuousLift β η) :
    ((equiv β η).symm s).val = cocycle s :=
  (rfl)

@[simp] theorem cocycle_apply (s : ContinuousLift β η) (g : Γ) :
    cocycle s g = (s.val g).left :=
  (DFunLike.congr_fun (CrossedCocycle.semidirectHomEquiv_symm_apply
    ⟨s.val.toMonoidHom, s.property⟩) g).trans (CrossedCocycle.ofSemidirectHom_apply _ _ g)

@[simp] theorem cocycle_equiv
    (c : {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c}) :
    cocycle (equiv β η c) = c.val :=
  congrArg Subtype.val ((equiv β η).symm_apply_apply c)

/-- The homomorphism built from the first coordinate of a lift is the lift itself. -/
@[simp] theorem toSemidirectHom_cocycle (s : ContinuousLift β η) :
    (cocycle s).toSemidirectHom = s.val.toMonoidHom := by
  ext g
  · exact (CrossedCocycle.left_toSemidirectHom _ g).trans (cocycle_apply s g)
  · exact (CrossedCocycle.right_toSemidirectHom _ g).trans (s.right_apply g).symm

theorem continuous_cocycle (s : ContinuousLift β η) : Continuous (cocycle s) :=
  ((equiv β η).symm s).property

@[ext] theorem ext {s t : ContinuousLift β η} (h : ∀ g, (s.val g).left = (t.val g).left) :
    s = t :=
  Subtype.ext (ContinuousMonoidHom.ext fun g ↦ SemidirectProduct.ext (h g)
    ((s.right_apply g).trans (t.right_apply g).symm))

/-- If every `η g` acts trivially on the kernel, the first coordinate identifies lifts of
`η` with continuous homomorphisms into the kernel, even for a monoid source. -/
def continuousMonoidHomEquiv (h : ∀ g x, β (η g) x = x) :
    (Γ →ₜ* H) ≃ ContinuousLift β η := by
  let e := CrossedCocycle.mapEquiv (α := β.comp (η : Γ →* Q)) (α' := 1)
    (MulEquiv.refl H) h
  let e' : {c : CrossedCocycle (β.comp (η : Γ →* Q)) // Continuous c} ≃
      {c : CrossedCocycle (1 : Γ →* MulAut H) // Continuous c} :=
    e.subtypeEquiv fun c ↦
      (CrossedCocycle.continuous_mapEquiv_iff (c := c) (β := 1) (e := MulEquiv.refl H)
        h continuous_id continuous_id).symm
  exact (e'.trans CrossedCocycle.equivContinuousMonoidHom).symm.trans (equiv β η)

@[simp] theorem continuousMonoidHomEquiv_apply_left (h : ∀ g x, β (η g) x = x)
    (r : Γ →ₜ* H) (g : Γ) :
    ((continuousMonoidHomEquiv h r).val g).left = r g := by
  rw [continuousMonoidHomEquiv, Equiv.trans_apply, equiv_apply_left, Equiv.symm_trans_apply,
    Equiv.subtypeEquiv_symm]
  exact (CrossedCocycle.mapEquiv_symm_apply (α := β.comp (η : Γ →* Q)) (α' := 1)
    (MulEquiv.refl H) h (CrossedCocycle.equivContinuousMonoidHom.symm r).val g).trans
    (CrossedCocycle.equivContinuousMonoidHom_symm_apply r g)

@[simp] theorem continuousMonoidHomEquiv_symm_apply (h : ∀ g x, β (η g) x = x)
    (s : ContinuousLift β η) (g : Γ) :
    (continuousMonoidHomEquiv h).symm s g = (s.val g).left := by
  rw [continuousMonoidHomEquiv, Equiv.symm_trans_apply, Equiv.symm_symm_apply,
    Equiv.trans_apply, CrossedCocycle.equivContinuousMonoidHom_apply]
  exact (CrossedCocycle.mapEquiv_apply (α := β.comp (η : Γ →* Q)) (α' := 1)
    (MulEquiv.refl H) h s.cocycle g).trans (s.cocycle_apply g)

variable {Δ : Type*} [Monoid Δ] [TopologicalSpace Δ]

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

variable {J : Type*} [Group J] [TopologicalSpace J] {β' : Q →* MulAut J}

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

end ContinuousLift

end Lift

variable {Γ : Type*} [Group Γ] [TopologicalSpace Γ]

/-- A continuous section of the projection to the second factor. -/
abbrev ContinuousSection (μ : Γ →* MulAut H) := ContinuousLift μ (ContinuousMonoidHom.id Γ)

namespace ContinuousSection

variable {μ : Γ →* MulAut H}

/-- Continuous sections of a semidirect product correspond to continuous crossed cocycles. -/
def equiv (μ : Γ →* MulAut H) :
    {c : CrossedCocycle μ // Continuous c} ≃ ContinuousSection μ :=
  -- The action μ.comp (MonoidHom.id Γ) reduces to μ. All section formulas use
  -- this identification of the cocycles for the two actions.
  ContinuousLift.equiv μ (ContinuousMonoidHom.id Γ)

@[simp] theorem equiv_apply_left (c : {c : CrossedCocycle μ // Continuous c}) (g : Γ) :
    ((equiv μ c).val g).left = c.val g :=
  ContinuousLift.equiv_apply_left (β := μ) (η := ContinuousMonoidHom.id Γ) c g

@[simp] theorem equiv_symm_val (s : ContinuousSection μ) :
    ((equiv μ).symm s).val = ContinuousLift.cocycle s :=
  (rfl)

/-- Continuous sections are the continuous splittings of the semidirect product extension. -/
def splittingEquiv (μ : Γ →* MulAut H) :
    ContinuousSection μ ≃ {t : (toGroupExtension μ).Splitting // Continuous t} :=
  (equiv μ).symm.trans <| CrossedCocycle.splittingEquiv.subtypeEquiv fun c ↦ by
    rw [CrossedCocycle.splittingEquiv_apply, SemidirectProduct.continuous_iff]
    simp only [CrossedCocycle.left_toSplitting, right_splitting, iff_self_and]
    exact fun _ ↦ continuous_id

@[simp] theorem splittingEquiv_apply (s : ContinuousSection μ) :
    (splittingEquiv μ s).val = (ContinuousLift.cocycle s).toSplitting :=
  CrossedCocycle.splittingEquiv_apply (ContinuousLift.cocycle s)

-- Evaluate before simplifying the splitting itself to a cocycle.
@[simp↓] theorem splittingEquiv_apply_apply (s : ContinuousSection μ) (g : Γ) :
    (splittingEquiv μ s).val g = s.val g := by
  rw [splittingEquiv_apply]
  exact SemidirectProduct.ext ((CrossedCocycle.left_toSplitting _ g).trans
    (ContinuousLift.cocycle_apply s g)) ((right_splitting _ g).trans (s.right_apply g).symm)

@[simp] theorem splittingEquiv_symm_apply
    (t : {t : (toGroupExtension μ).Splitting // Continuous t}) (g : Γ) :
    ((splittingEquiv μ).symm t).val g = t.val g := by
  rw [← splittingEquiv_apply_apply, Equiv.apply_symm_apply]

@[simp] theorem cocycle_splittingEquiv_symm
    (t : {t : (toGroupExtension μ).Splitting // Continuous t}) :
    ContinuousLift.cocycle ((splittingEquiv μ).symm t) = t.val.toCrossedCocycle := by
  exact CrossedCocycle.toSplitting_injective (α := μ) <|
    (splittingEquiv_apply ((splittingEquiv μ).symm t)).symm.trans
      ((congrArg Subtype.val ((splittingEquiv μ).apply_symm_apply t)).trans
        (CrossedCocycle.toSplitting_toCrossedCocycle t.val).symm)

variable {Q Δ : Type*} [Group Q] [Group Δ] [TopologicalSpace Q] [TopologicalSpace Δ]
  {β : Q →* MulAut H} {η : Γ →ₜ* Q}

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

variable {J : Type*} [Group J] [TopologicalSpace J] {β' : Q →* MulAut J} {ν : Γ →* MulAut J}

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

end ContinuousSection

end TauCeti.SemidirectProduct
