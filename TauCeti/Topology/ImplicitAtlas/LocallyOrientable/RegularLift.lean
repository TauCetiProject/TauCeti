/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.Dimension.Pi
public import TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Transition

/-!
# The fibres of the virtual orientation sheaf

Let `𝒜` be an implicit atlas on `X` of virtual dimension `d`. A **regular lift** of a point `y` of
`X` (`TauCeti.ImplicitAtlas.RegularLift`) is a finite set `I` of indices and a zero `x` of `s_I` in
the regular locus of `X_I` whose image in `X` is `y`. Every point has one, and any two are dominated
by a third, with a larger set of indices (`TauCeti.ImplicitAtlas.RegularLift.exists_idx_subset`).
A regular lift `p = (I, x)` has the line `o_x(X_I) ⊗ o(E_I)^∨`
(`TauCeti.ImplicitAtlas.RegularLift.Line`), and for lifts `p`, `q` with index sets `I ⊆ J` there is
the transition isomorphism from the line of `p` to the line of `q`
(`TauCeti.ImplicitAtlas.RegularLift.transition`).

The fibre at `y` of the virtual orientation sheaf `o_X` (Pardon, Definition 4.1.3) is the group of
families of elements of the lines of all regular lifts of `y` which correspond to each other under
the transitions (`TauCeti.ImplicitAtlas.virtualOrientationFiber`). If the atlas is locally
orientable, the transitions are functorial, and the fibre projects isomorphically to the line of
each regular lift (`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationFiberEquiv`), so no
lift is preferred. Without local orientability the transition from a regular lift to another lift in
the same thickening may depend on the choice of a group element, and nothing is claimed about the
fibre. The sheaf with these fibres is constructed in
`TauCeti.Topology.ImplicitAtlas.LocallyOrientable.Sheaf.Basic`.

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

variable {A : Type} [DecidableEq A] {Γ : A → Type*} [∀ α, Group (Γ α)] [∀ α, Finite (Γ α)]
  {E : A → Type} [∀ α, NormedAddCommGroup (E α)] [∀ α, NormedSpace ℝ (E α)]
  [∀ α, FiniteDimensional ℝ (E α)] {ρ : ∀ α, Representation ℝ (Γ α) (E α)}
  {T : Finset A → Type} [∀ I, TopologicalSpace (T I)] [∀ I, T2Space (T I)]
  {act : ∀ I : Finset A, ((α : I) → Γ α) →* (T I ≃ₜ T I)}
  {X : Type*} [TopologicalSpace X] {d : ℤ}

/-- A **regular lift** of a point `y` of `X`: a finite set `idx` of indices and a zero of `s_idx` in
the regular locus of the thickening `X_idx`, whose image in `X` under the footprint map is `y`. -/
structure RegularLift (𝒜 : ImplicitAtlas Γ E ρ T act X d) (y : X) where
  /-- The set of indices of the thickening containing the lift. -/
  idx : Finset A
  /-- The lift, as a zero of the Kuranishi map of its thickening. -/
  pt : kuranishiZeroSet 𝒜.kuranishi ∅ idx
  /-- The lift lies in the regular locus. -/
  mem_regLocus : pt.val ∈ 𝒜.regLocus idx
  /-- The lift lies over `y`. -/
  baseHomeomorph_footprintMap : 𝒜.baseHomeomorph (𝒜.footprintMap (Finset.empty_subset idx) pt) = y

variable {𝒜 : ImplicitAtlas Γ E ρ T act X d}

namespace RegularLift

variable {y : X}

/-- Two regular lifts of `y` have the same image under the footprint maps. -/
theorem footprintMap_eq (p q : 𝒜.RegularLift y) :
    𝒜.footprintMap (Finset.empty_subset p.idx) p.pt =
      𝒜.footprintMap (Finset.empty_subset q.idx) q.pt :=
  𝒜.baseHomeomorph.injective
    (p.baseHomeomorph_footprintMap.trans q.baseHomeomorph_footprintMap.symm)

instance : Nonempty (𝒜.RegularLift y) :=
  let ⟨I, x, hx, hxy⟩ := 𝒜.exists_footprintMap_eq y
  ⟨⟨I, x, hx, hxy⟩⟩

/-- The line `o_x(X_I) ⊗ o(E_I)^∨` of a regular lift `x ∈ X_I`, as the group of homomorphisms from
`H_m(E_I, E_I ∖ 0; ℤ)` to `Hₙ(X_I, X_I ∖ {x}; ℤ)`, where `m = dim E_I` and `n = d + dim E_I`. -/
abbrev Line (p : 𝒜.RegularLift y) : Type :=
  OrientationLine E p.idx p.pt.val (finrank ℝ ((α : ↥(p.idx \ ∅)) → E α))
    (d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ)).toNat

/-- **Regular lifts are directed.** Two regular lifts of `y` have a common refinement: a regular
lift whose set of indices contains both of theirs. -/
theorem exists_idx_subset (p q : 𝒜.RegularLift y) :
    ∃ r : 𝒜.RegularLift y, p.idx ⊆ r.idx ∧ q.idx ⊆ r.idx := by
  obtain ⟨x, hx, hxy⟩ := 𝒜.mem_footprint.1 (𝒜.footprint_inter_footprint_subset_footprint_union
    p.idx q.idx ⟨𝒜.mem_footprint.2 ⟨p.pt, p.mem_regLocus, p.baseHomeomorph_footprintMap⟩,
      𝒜.mem_footprint.2 ⟨q.pt, q.mem_regLocus, q.baseHomeomorph_footprintMap⟩⟩)
  exact ⟨⟨_, x, hx, hxy⟩, Finset.subset_union_left, Finset.subset_union_right⟩

/-- The expected dimension `d + dim E_I` of a thickening `X_I` containing a regular lift is a
natural number. -/
theorem natCast_toNat (p : 𝒜.RegularLift y) :
    ((d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ)).toNat : ℤ) =
      d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ) :=
  Int.toNat_of_nonneg (𝒜.nonneg_of_mem_regLocus p.mem_regLocus)

/-- For regular lifts `p` and `q` with index sets `I ⊆ J`, the expected dimensions of the
thickenings satisfy `dim E_(J ∖ I) + (d + dim E_I) = d + dim E_J`. -/
theorem finrank_add_toNat {p q : 𝒜.RegularLift y} (h : p.idx ⊆ q.idx) :
    finrank ℝ ((α : ↥(q.idx \ p.idx)) → E α) +
        (d + ∑ α ∈ p.idx, (finrank ℝ (E α) : ℤ)).toNat =
      (d + ∑ α ∈ q.idx, (finrank ℝ (E α) : ℤ)).toNat := by
  have hdim := congrArg (Nat.cast : ℕ → ℤ)
    (Module.finrank_pi_sdiff_add_sum_finrank (R := ℝ) (M := E) h)
  have hp := p.natCast_toNat
  have hq := q.natCast_toNat
  push_cast at hdim
  lia

/-- The transition isomorphism from the line of a regular lift `p` of `y` to the line of a regular
lift `q` whose set of indices contains that of `p`. It is
`TauCeti.ImplicitAtlas.orientationLineTransition`, in the degrees of the two lines. -/
def transition {p q : 𝒜.RegularLift y} (h : p.idx ⊆ q.idx) : p.Line ≃+ q.Line :=
  𝒜.orientationLineTransition h p.mem_regLocus (p.footprintMap_eq q) rfl
    (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset _) h)
    (finrank_add_toNat h)

/-- Unfolding `TauCeti.ImplicitAtlas.RegularLift.transition`. -/
theorem transition_def {p q : 𝒜.RegularLift y} (h : p.idx ⊆ q.idx) :
    transition h = 𝒜.orientationLineTransition h p.mem_regLocus (p.footprintMap_eq q) rfl
      (Module.finrank_pi_sdiff_add_finrank_pi_sdiff (Finset.empty_subset _) h)
      (finrank_add_toNat h) :=
  (rfl)

/-- In a locally orientable atlas the transitions compose. -/
theorem transition_transition (h𝒜 : 𝒜.IsLocallyOrientable) {p q r : 𝒜.RegularLift y}
    (hpq : p.idx ⊆ q.idx) (hqr : q.idx ⊆ r.idx) (ℓ : p.Line) :
    transition hqr (transition hpq ℓ) = transition (hpq.trans hqr) ℓ :=
  h𝒜.orientationLineTransition_orientationLineTransition hpq hqr p.mem_regLocus q.mem_regLocus
    (p.footprintMap_eq q) (q.footprintMap_eq r) rfl rfl rfl _ _ _ _ _ _ p.natCast_toNat ℓ

/-- In a locally orientable atlas the transition from a regular lift to itself is the identity. -/
@[simp]
theorem transition_self (h𝒜 : 𝒜.IsLocallyOrientable) (p : 𝒜.RegularLift y) (ℓ : p.Line) :
    transition (subset_refl p.idx) ℓ = ℓ :=
  (transition (subset_refl p.idx)).injective (transition_transition h𝒜 _ _ ℓ)

end RegularLift

variable (𝒜) in
/-- **The fibre at `y` of the virtual orientation sheaf**: the families of elements of the lines of
all regular lifts of `y` which are carried to each other by the transitions. For a locally
orientable atlas it is isomorphic to the line of each regular lift
(`TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationFiberEquiv`). -/
def virtualOrientationFiber (y : X) : AddSubgroup (∀ p : 𝒜.RegularLift y, p.Line) where
  carrier := {ℓ | ∀ (p q : 𝒜.RegularLift y) (h : p.idx ⊆ q.idx),
    RegularLift.transition h (ℓ p) = ℓ q}
  zero_mem' _ _ _ := map_zero _
  add_mem' ha hb p q h := by rw [Pi.add_apply, map_add, ha p q h, hb p q h, Pi.add_apply]
  neg_mem' ha p q h := by rw [Pi.neg_apply, map_neg, ha p q h, Pi.neg_apply]

/-- Membership in the fibre is compatibility with all transitions. -/
theorem mem_virtualOrientationFiber {y : X} {ℓ : ∀ p : 𝒜.RegularLift y, p.Line} :
    ℓ ∈ 𝒜.virtualOrientationFiber y ↔ ∀ (p q : 𝒜.RegularLift y) (h : p.idx ⊆ q.idx),
      RegularLift.transition h (ℓ p) = ℓ q := Iff.rfl

namespace IsLocallyOrientable

/-- In a locally orientable atlas, every element of the line of a regular lift of `y` extends to a
family in the fibre at `y`. -/
private theorem exists_mem_virtualOrientationFiber (h𝒜 : 𝒜.IsLocallyOrientable) {y : X}
    (p : 𝒜.RegularLift y) (ℓ : p.Line) :
    ∃ v ∈ 𝒜.virtualOrientationFiber y, v p = ℓ := by
  choose r hpr hqr using fun q ↦ p.exists_idx_subset q
  let v (q : 𝒜.RegularLift y) : q.Line :=
    (RegularLift.transition (hqr q)).symm (RegularLift.transition (hpr q) ℓ)
  -- In every lift above `q` and `r q`, the value `v q` is the image of `ℓ`.
  have key (q s : 𝒜.RegularLift y) (hrs : (r q).idx ⊆ s.idx) :
      RegularLift.transition ((hqr q).trans hrs) (v q) =
        RegularLift.transition ((hpr q).trans hrs) ℓ := by
    rw [← RegularLift.transition_transition h𝒜 (hqr q) hrs, AddEquiv.apply_symm_apply,
      RegularLift.transition_transition h𝒜]
  refine ⟨v, fun q q' h ↦ ?_, ?_⟩
  · obtain ⟨s, hs, hs'⟩ := (r q).exists_idx_subset (r q')
    refine (RegularLift.transition ((hqr q').trans hs')).injective ?_
    rw [RegularLift.transition_transition h𝒜, key q s hs, key q' s hs']
  · exact (RegularLift.transition (hqr p)).injective (key p (r p) subset_rfl)

/-- **The fibre is the line of any regular lift.** In a locally orientable atlas, evaluation at a
regular lift `p` of `y` is an isomorphism from the fibre at `y` to the line of `p`. -/
def virtualOrientationFiberEquiv (h𝒜 : 𝒜.IsLocallyOrientable) {y : X} (p : 𝒜.RegularLift y) :
    𝒜.virtualOrientationFiber y ≃+ p.Line :=
  AddEquiv.ofBijective ((Pi.evalAddMonoidHom _ p).comp (AddSubgroup.subtype _)) <| by
    refine ⟨(injective_iff_map_eq_zero _).2 fun v (hv : v.val p = 0) ↦ ?_, fun ℓ ↦ ?_⟩
    · refine Subtype.ext (funext fun q ↦ ?_)
      obtain ⟨r, hpr, hqr⟩ := p.exists_idx_subset q
      refine (RegularLift.transition hqr).injective ?_
      rw [v.property q r hqr, ← v.property p r hpr, hv, map_zero, ZeroMemClass.coe_zero,
        Pi.zero_apply, map_zero]
    · obtain ⟨v, hv, hvp⟩ := h𝒜.exists_mem_virtualOrientationFiber p ℓ
      exact ⟨⟨v, hv⟩, hvp⟩

/-- `TauCeti.ImplicitAtlas.IsLocallyOrientable.virtualOrientationFiberEquiv` is evaluation at the
lift. -/
@[simp]
theorem virtualOrientationFiberEquiv_apply (h𝒜 : 𝒜.IsLocallyOrientable) {y : X}
    (p : 𝒜.RegularLift y) (v : 𝒜.virtualOrientationFiber y) :
    h𝒜.virtualOrientationFiberEquiv p v = v.val p := (rfl)

/-- The element of the fibre at `y` with a given value `ℓ` at a regular lift `p` has the value `ℓ`
at `p`. -/
@[simp]
theorem virtualOrientationFiberEquiv_symm_apply_self (h𝒜 : 𝒜.IsLocallyOrientable) {y : X}
    (p : 𝒜.RegularLift y) (ℓ : p.Line) :
    ((h𝒜.virtualOrientationFiberEquiv p).symm ℓ).val p = ℓ :=
  (h𝒜.virtualOrientationFiberEquiv p).apply_symm_apply ℓ

/-- The element of the fibre at `y` with a given value `ℓ` at a regular lift `p` has, at a regular
lift `q` whose set of indices contains that of `p`, the image of `ℓ` under the transition. -/
theorem virtualOrientationFiberEquiv_symm_apply_of_subset (h𝒜 : 𝒜.IsLocallyOrientable) {y : X}
    {p q : 𝒜.RegularLift y} (h : p.idx ⊆ q.idx) (ℓ : p.Line) :
    ((h𝒜.virtualOrientationFiberEquiv p).symm ℓ).val q = RegularLift.transition h ℓ := by
  rw [← ((h𝒜.virtualOrientationFiberEquiv p).symm ℓ).property p q h,
    virtualOrientationFiberEquiv_symm_apply_self]

/-- The identifications of the fibre at `y` with the lines of the regular lifts of `y` are
compatible with the transitions. -/
theorem transition_virtualOrientationFiberEquiv (h𝒜 : 𝒜.IsLocallyOrientable) {y : X}
    {p q : 𝒜.RegularLift y} (h : p.idx ⊆ q.idx) (v : 𝒜.virtualOrientationFiber y) :
    RegularLift.transition h (h𝒜.virtualOrientationFiberEquiv p v) =
      h𝒜.virtualOrientationFiberEquiv q v :=
  mem_virtualOrientationFiber.1 v.property p q h

end IsLocallyOrientable

end TauCeti.ImplicitAtlas
