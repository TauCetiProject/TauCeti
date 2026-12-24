/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.CrossedCocycle.MulMap
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Separation.Hausdorff

/-!
# Tempered and essentially tempered crossed cocycles

Let `W` act on a topological group `G` through `α`. A homomorphism `W → G ⋊ W` over `W` is the
same as a crossed cocycle `c : W → G`, its `G`-coordinate. For the Weil group `W` of a local field
acting on the complex points `G` of a dual group, `G ⋊ W` is the L-group and the continuous
crossed cocycles are the continuous L-homomorphisms `W → ᴸG`. Langlands parameters are those which
moreover have semisimple values. The definitions and results here do not need that condition, so
they are stated for crossed cocycles.

A crossed cocycle `c` is **tempered** if its values are relatively compact in `G`, and
**essentially tempered** if their images are relatively compact in `G ⧸ Z(G)`. A crossed cocycle
`a` with values in the centre can be multiplied into `c`, giving the central twist `w ↦ a w * c w`.
A central twist has the same image in `G ⧸ Z(G)`, so every crossed cocycle with a tempered central
twist is essentially tempered.

The converse needs a complement to a compact subgroup of the centre. Suppose that there is a
continuous equivariant homomorphism `e : G → Z(G)` with `e (e z) = e z` for `z` in the centre, such
that the elements `z` of the centre with `e z = 1` form a compact group. Then `c` is essentially
tempered exactly when some continuous central twist of it is tempered, and `w ↦ (e (c w))⁻¹` is
such a twist. For a complex reductive group, `e` is the projection to the positive real points of
the centre.

## Main definitions

* `TauCeti.CrossedCocycle.centerAction`: the action on the centre.
* `TauCeti.CrossedCocycle.centralTwist`: the product of a crossed cocycle with a central one.
* `TauCeti.CrossedCocycle.IsTempered`, `TauCeti.CrossedCocycle.IsEssentiallyTempered`.

## Main results

* `TauCeti.CrossedCocycle.isTempered_smul_iff`,
  `TauCeti.CrossedCocycle.isEssentiallyTempered_smul_iff`: both properties are invariant under
  conjugation by an element of `G` with relatively compact orbit.
* `TauCeti.CrossedCocycle.isTempered_smul_iff_of_finite_range`,
  `TauCeti.CrossedCocycle.isEssentiallyTempered_smul_iff_of_finite_range`: they are invariant under
  conjugation by `G` when `W` acts through finitely many automorphisms.
* `TauCeti.CrossedCocycle.isTempered_centralTwist_iff`,
  `TauCeti.CrossedCocycle.isEssentiallyTempered_centralTwist_iff`: the behaviour under twists.
* `TauCeti.CrossedCocycle.isEssentiallyTempered_of_isMulCommutative`: for commutative `G` every
  crossed cocycle is essentially tempered.
* `TauCeti.CrossedCocycle.isEssentiallyTempered_iff_exists_isTempered_centralTwist`: the
  criterion for essential temperedness.

## References

* A. Borel, *Automorphic L-functions*, §§8, 10.
* J. Arthur, *The endoscopic classification of representations*.
-/

public section

open Set Subgroup
open scoped IsMulCommutative

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}

/-! ### Central twists -/

/-- The action on the centre induced by an action on a group. -/
def centerAction (α : Γ →* MulAut H) : Γ →* MulAut (Subgroup.center H) :=
  (MulAut.characteristic (Subgroup.center H)).comp α

/-- The action on the centre is the restriction of the action on the group. -/
@[simp]
theorem coe_centerAction_apply (α : Γ →* MulAut H) (γ : Γ) (z : Subgroup.center H) :
    (centerAction α γ z : H) = α γ z := by
  rw [centerAction, MonoidHom.comp_apply, MulAut.characteristic_apply_apply_coe]

/-- The **central twist** `γ ↦ a γ * c γ` of a crossed cocycle `c` by a crossed cocycle `a` with
values in the centre. -/
def centralTwist (c : CrossedCocycle α) (a : CrossedCocycle (centerAction α)) :
    CrossedCocycle α :=
  c.mulMap (Subgroup.center H).subtype (fun γ z ↦ by
    rw [twistAction_apply, eq_mul_inv_iff_mul_eq, subtype_apply, subtype_apply,
      ← coe_centerAction_apply]
    exact (centerAction α γ z).property.comm (c γ)) a

variable (c : CrossedCocycle α) (a b : CrossedCocycle (centerAction α))

@[simp]
theorem centralTwist_apply (γ : Γ) : c.centralTwist a γ = a γ * c γ :=
  mulMap_apply c _ _ a γ

@[simp]
theorem centralTwist_one : c.centralTwist 1 = c :=
  mulMap_one c _ _

/-- Twisting by `a` and then by `b` is twisting by `b * a`. -/
@[simp]
theorem centralTwist_centralTwist :
    (c.centralTwist a).centralTwist b = c.centralTwist (b * a) :=
  ext fun γ ↦ by simp [mul_assoc]

/-- Central twists commute with conjugation. -/
theorem smul_centralTwist (h : H) : h • c.centralTwist a = (h • c).centralTwist a :=
  ext fun γ ↦ by simp [← mul_assoc, ((a γ).property.comm h).eq]

/-! ### Tempered crossed cocycles -/

section Tempered

variable [TopologicalSpace H]

/-- A crossed cocycle with values in a topological group is **tempered** if its values are
relatively compact. -/
def IsTempered (c : CrossedCocycle α) : Prop :=
  IsCompact (closure (range c))

/-- A crossed cocycle with values in a topological group is **essentially tempered** if its values
are relatively compact modulo the centre. -/
def IsEssentiallyTempered (c : CrossedCocycle α) : Prop :=
  IsCompact (closure (range fun γ ↦ (c γ : H ⧸ Subgroup.center H)))

variable {c a}

theorem isTempered_iff : c.IsTempered ↔ IsCompact (closure (range c)) :=
  Iff.rfl

theorem isEssentiallyTempered_iff : c.IsEssentiallyTempered ↔
    IsCompact (closure (range fun γ ↦ (c γ : H ⧸ Subgroup.center H))) :=
  Iff.rfl

/-- A central twist is essentially tempered exactly when the original crossed cocycle is. -/
@[simp]
theorem isEssentiallyTempered_centralTwist_iff :
    (c.centralTwist a).IsEssentiallyTempered ↔ c.IsEssentiallyTempered := by
  have h (γ : Γ) : (c.centralTwist a γ : H ⧸ Subgroup.center H) = c γ := by
    rw [centralTwist_apply, (a γ).property.comm, QuotientGroup.mk_mul_of_mem _ (a γ).property]
  simp_rw [isEssentiallyTempered_iff, h]

/-- Every crossed cocycle with values in a commutative group is essentially tempered. -/
theorem isEssentiallyTempered_of_isMulCommutative [IsMulCommutative H] (c : CrossedCocycle α) :
    c.IsEssentiallyTempered := by
  have : Subsingleton (H ⧸ Subgroup.center H) :=
    QuotientGroup.subsingleton_iff.2 (Subgroup.center_eq_top_iff.2 inferInstance)
  exact (Set.toFinite _).isCompact

/-- Temperedness is preserved by a continuous equivariant change of coefficients. -/
theorem IsTempered.map {K : Type*} [Group K] [TopologicalSpace K] [R1Space K]
    {β : Γ →* MulAut K} (hc : c.IsTempered) {u : H →* K} (hu : ∀ γ x, u (α γ x) = β γ (u x))
    (hu' : Continuous u) : (c.map u hu).IsTempered := by
  rw [isTempered_iff, funext (map_apply u hu c)]
  exact hc.closure_range_comp hu'

variable [IsTopologicalGroup H]

/-- A tempered crossed cocycle is essentially tempered. -/
theorem IsTempered.isEssentiallyTempered (hc : c.IsTempered) : c.IsEssentiallyTempered :=
  hc.closure_range_comp QuotientGroup.continuous_mk

/-- Temperedness is preserved by restriction along a homomorphism. -/
theorem IsTempered.comap {Δ : Type*} [Monoid Δ] (hc : c.IsTempered) (f : Δ →* Γ) :
    (c.comap f).IsTempered := by
  rw [isTempered_iff, funext (comap_apply c f)]
  exact hc.closure_of_subset ((range_comp_subset_range f c).trans subset_closure)

/-- A central twist of a tempered crossed cocycle by a tempered one is tempered. -/
theorem IsTempered.centralTwist (hc : c.IsTempered) (ha : a.IsTempered) :
    (c.centralTwist a).IsTempered := by
  rw [isTempered_iff, funext (centralTwist_apply c a)]
  exact (ha.closure_range_comp continuous_subtypeVal).closure_range_mul hc

/-- A continuous central twist of a continuous crossed cocycle is continuous. -/
theorem continuous_centralTwist [TopologicalSpace Γ] (hc : Continuous c) (ha : Continuous a) :
    Continuous (c.centralTwist a) := by
  rw [funext (centralTwist_apply c a)]
  exact (continuous_subtypeVal.comp ha).mul hc

/-- A crossed cocycle with a tempered central twist is essentially tempered. -/
theorem IsTempered.isEssentiallyTempered_of_centralTwist (h : (c.centralTwist a).IsTempered) :
    c.IsEssentiallyTempered :=
  isEssentiallyTempered_centralTwist_iff.1 h.isEssentiallyTempered

/-- Temperedness is unchanged by a tempered central twist. -/
theorem isTempered_centralTwist_iff (ha : a.IsTempered) :
    (c.centralTwist a).IsTempered ↔ c.IsTempered := by
  refine ⟨fun h ↦ ?_, fun hc ↦ hc.centralTwist ha⟩
  have ha' : a⁻¹.IsTempered := by
    rw [isTempered_iff, funext (inv_apply a)]
    exact IsCompact.closure_range_inv ha
  simpa using h.centralTwist ha'

/-- Conjugation by an element with relatively compact orbit preserves temperedness. -/
theorem IsTempered.smul (hc : c.IsTempered) {h : H}
    (hh : IsCompact (closure (range fun γ ↦ α γ h))) : (h • c).IsTempered := by
  have h₁ : IsCompact (closure (range fun _ : Γ ↦ h)) :=
    isCompact_singleton.closure_of_subset (range_subset_iff.2 fun _ ↦ rfl)
  rw [isTempered_iff, funext (smul_apply h c)]
  exact (h₁.closure_range_mul hc).closure_range_mul hh.closure_range_inv

/-- Temperedness is invariant under conjugation by an element with relatively compact orbit. -/
theorem isTempered_smul_iff {h : H} (hh : IsCompact (closure (range fun γ ↦ α γ h))) :
    (h • c).IsTempered ↔ c.IsTempered := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.smul hh⟩
  simpa using hc.smul (h := h⁻¹) (by simpa using hh.closure_range_inv)

/-- Essential temperedness is preserved by conjugation by an element whose orbit is relatively
compact modulo the centre. -/
theorem IsEssentiallyTempered.smul (hc : c.IsEssentiallyTempered) {h : H}
    (hh : IsCompact (closure (range fun γ ↦ (α γ h : H ⧸ Subgroup.center H)))) :
    (h • c).IsEssentiallyTempered := by
  have h₁ : IsCompact (closure (range fun _ : Γ ↦ (h : H ⧸ Subgroup.center H))) :=
    isCompact_singleton.closure_of_subset (range_subset_iff.2 fun _ ↦ rfl)
  rw [isEssentiallyTempered_iff]
  simp_rw [smul_apply, QuotientGroup.mk_mul, QuotientGroup.mk_inv]
  exact (h₁.closure_range_mul hc).closure_range_mul hh.closure_range_inv

/-- Essential temperedness is invariant under conjugation by an element whose orbit is relatively
compact modulo the centre. -/
theorem isEssentiallyTempered_smul_iff {h : H}
    (hh : IsCompact (closure (range fun γ ↦ (α γ h : H ⧸ Subgroup.center H)))) :
    (h • c).IsEssentiallyTempered ↔ c.IsEssentiallyTempered := by
  refine ⟨fun hc ↦ ?_, fun hc ↦ hc.smul hh⟩
  simpa using hc.smul (h := h⁻¹) (by simpa using hh.closure_range_inv)

/-- Temperedness is invariant under conjugation if the action is through finitely many
automorphisms. -/
theorem isTempered_smul_iff_of_finite_range (hα : (range α).Finite) (h : H) :
    (h • c).IsTempered ↔ c.IsTempered :=
  isTempered_smul_iff ((hα.image fun θ ↦ θ h).subset (range_comp (· h) α).subset).isCompact.closure

/-- Essential temperedness is invariant under conjugation if the action is through finitely many
automorphisms. -/
theorem isEssentiallyTempered_smul_iff_of_finite_range (hα : (range α).Finite) (h : H) :
    (h • c).IsEssentiallyTempered ↔ c.IsEssentiallyTempered :=
  isEssentiallyTempered_smul_iff ((hα.image fun θ ↦ (θ h : H ⧸ Subgroup.center H)).subset
    (range_comp (fun θ : MulAut H ↦ (θ h : H ⧸ Subgroup.center H)) α).subset).isCompact.closure

/-! ### The criterion -/

section Criterion

variable [WeaklyLocallyCompactSpace H] {e : H →* Subgroup.center H}

/-- Let `e : H → Z(H)` be a continuous equivariant homomorphism which is idempotent on the centre
and has compact kernel there. Twisting an essentially tempered crossed cocycle `c` by
`γ ↦ (e (c γ))⁻¹` gives a tempered one. -/
theorem IsEssentiallyTempered.isTempered_centralTwist_inv_map (hc : c.IsEssentiallyTempered)
    (he : Continuous e) (heα : ∀ γ x, e (α γ x) = centerAction α γ (e x))
    (hee : ∀ z : Subgroup.center H, e (e z) = e z)
    (hK : IsCompact {z : Subgroup.center H | e z = 1}) :
    (c.centralTwist (c.map e heα)⁻¹).IsTempered := by
  obtain ⟨L, hL, hcL⟩ := QuotientGroup.exists_isCompact_subset_image_mk hc
  -- The function `x ↦ (e x)⁻¹ * x` maps `L` to a compact set and the centre to the kernel of `e`.
  have hf : Continuous fun x : H ↦ ((e x)⁻¹ : H) * x := by fun_prop
  refine ((hL.image hf).mul (hK.image continuous_subtypeVal)).closure_of_subset ?_
  rintro _ ⟨γ, rfl⟩
  obtain ⟨g, hg, hgc⟩ := hcL (subset_closure ⟨γ, rfl⟩)
  let z : Subgroup.center H := ⟨g⁻¹ * c γ, QuotientGroup.eq.1 hgc⟩
  have hz : c γ = g * z := (mul_inv_cancel_left g (c γ)).symm
  refine ⟨_, mem_image_of_mem _ hg, _, mem_image_of_mem _ (x := (e z)⁻¹ * z) ?_, ?_⟩
  · simp [hee]
  · have hzg : (e z : H)⁻¹ * g = g * (e z : H)⁻¹ := ((e z)⁻¹).property.comm g
    simp only [centralTwist_apply, inv_apply, map_apply, hz, map_mul, mul_inv, coe_mul, coe_inv]
    rw [mul_assoc, mul_assoc, ← mul_assoc g, ← hzg, mul_assoc]

/-- **Essential temperedness and central twists.** Suppose that `e : H → Z(H)` is a continuous
equivariant homomorphism which is idempotent on the centre and has compact kernel there. A
continuous crossed cocycle is essentially tempered if and only if some continuous central twist of
it is tempered. -/
theorem isEssentiallyTempered_iff_exists_isTempered_centralTwist [TopologicalSpace Γ]
    (hc : Continuous c) (he : Continuous e)
    (heα : ∀ γ x, e (α γ x) = centerAction α γ (e x))
    (hee : ∀ z : Subgroup.center H, e (e z) = e z)
    (hK : IsCompact {z : Subgroup.center H | e z = 1}) :
    c.IsEssentiallyTempered ↔
      ∃ a : CrossedCocycle (centerAction α), Continuous a ∧ (c.centralTwist a).IsTempered := by
  refine ⟨fun h ↦ ⟨(c.map e heα)⁻¹, ?_, h.isTempered_centralTwist_inv_map he heα hee hK⟩,
    fun ⟨_, _, h⟩ ↦ h.isEssentiallyTempered_of_centralTwist⟩
  rw [funext (inv_apply _)]
  exact (continuous_map heα hc he).inv

end Criterion

end Tempered

end TauCeti.CrossedCocycle
