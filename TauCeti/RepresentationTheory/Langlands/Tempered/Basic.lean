/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Topology.Algebra.Group.Quotient
public import TauCeti.GroupTheory.CrossedCocycle.CentralTwist
import TauCeti.GroupTheory.CrossedCocycle.Continuous
import TauCeti.Topology.Algebra.Group.Pointwise
import TauCeti.Topology.Algebra.Group.Quotient.Compact
import TauCeti.Topology.Separation.Hausdorff

/-!
# Tempered and essentially tempered crossed cocycles

Let `W` act on a topological group `G` through `α`. A homomorphism `W → G ⋊ W` over `W` is the
same as a crossed cocycle `c : W → G`, its `G`-coordinate. For the Weil group `W` of a local field
acting on the complex points `G` of a dual group, `G ⋊ W` is the L-group and the continuous
crossed cocycles are the continuous L-homomorphisms `W → ᴸG`. A Langlands parameter of an
archimedean field is such a homomorphism with semisimple values. For a nonarchimedean field it is a
homomorphism from `W × SL₂(ℂ)`, and the conditions below are imposed on its restriction to `W`, not
on `SL₂(ℂ)`. Semisimplicity is not needed here, so everything is stated for crossed cocycles.

A crossed cocycle `c` is **tempered** if its values are relatively compact in `G`, and
**essentially tempered** if their images are relatively compact in `G ⧸ Z(G)`. A crossed cocycle
`a` with values in the centre can be multiplied into `c`, giving the central twist `w ↦ a w * c w`.
A central twist has the same image in `G ⧸ Z(G)`, so every crossed cocycle with a tempered central
twist is essentially tempered.

The converse needs a complement to a compact subgroup of the centre. Suppose that `G` is weakly
locally compact and that there is a continuous equivariant homomorphism `e : G → Z(G)` with
`e (e z) = e z` for `z` in the centre, such that the elements `z` of the centre with `e z = 1` form
a compact group. Then a continuous crossed cocycle `c` is essentially tempered exactly when some
continuous central twist of it is tempered, and `w ↦ (e (c w))⁻¹` is such a twist. For a
complex reductive group, `e` is the projection to the positive real points of the centre.

## Main definitions

* `TauCeti.CrossedCocycle.IsTempered`, `TauCeti.CrossedCocycle.IsEssentiallyTempered`.

## Main results

* `TauCeti.CrossedCocycle.isTempered_one`, `TauCeti.CrossedCocycle.IsTempered.mul`,
  `TauCeti.CrossedCocycle.isTempered_inv_iff`: tempered crossed cocycles with values in a
  commutative group are closed under the group operations.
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

open Set
open scoped IsMulCommutative

namespace TauCeti.CrossedCocycle

variable {Γ H : Type*} [Monoid Γ] [Group H] {α : Γ →* MulAut H}
  {c : CrossedCocycle α} {a : CrossedCocycle α.centerAction}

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

theorem isTempered_iff : c.IsTempered ↔ IsCompact (closure (range c)) :=
  Iff.rfl

theorem isEssentiallyTempered_iff : c.IsEssentiallyTempered ↔
    IsCompact (closure (range fun γ ↦ (c γ : H ⧸ Subgroup.center H))) :=
  Iff.rfl

/-- The trivial crossed cocycle is tempered. -/
@[simp]
theorem isTempered_one [R1Space H] : (1 : CrossedCocycle α).IsTempered := by
  rw [isTempered_iff, funext one_apply]
  exact isCompact_singleton.closure_of_subset (range_subset_iff.2 fun _ ↦ rfl)

section CommGroup

variable {A : Type*} [CommGroup A] [TopologicalSpace A] {χ : Γ →* MulAut A}
  {τ τ' : CrossedCocycle χ}

/-- The product of tempered crossed cocycles with values in a commutative group is tempered. -/
theorem IsTempered.mul [ContinuousMul A] [R1Space A] (hτ : τ.IsTempered) (hτ' : τ'.IsTempered) :
    (τ * τ').IsTempered := by
  rw [isTempered_iff, funext (mul_apply τ τ')]
  exact hτ.closure_range_mul hτ'

/-- The inverse of a tempered crossed cocycle with values in a commutative group is tempered. -/
theorem IsTempered.inv [ContinuousInv A] (hτ : τ.IsTempered) : τ⁻¹.IsTempered := by
  rw [isTempered_iff, funext (inv_apply τ)]
  exact hτ.closure_range_inv

/-- A crossed cocycle with values in a commutative group is tempered exactly when its inverse is. -/
@[simp]
theorem isTempered_inv_iff [ContinuousInv A] : τ⁻¹.IsTempered ↔ τ.IsTempered :=
  ⟨fun h ↦ by simpa using h.inv, .inv⟩

end CommGroup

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

/-- Essential temperedness is preserved by a continuous equivariant change of coefficients which
maps the centre into the centre, for instance by a surjective one. -/
theorem IsEssentiallyTempered.map {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] {β : Γ →* MulAut K} (hc : c.IsEssentiallyTempered) {u : H →* K}
    (hu : ∀ γ x, u (α γ x) = β γ (u x)) (hu' : Continuous u)
    (hZ : Subgroup.center H ≤ (Subgroup.center K).comap u) :
    (c.map u hu).IsEssentiallyTempered := by
  rw [isEssentiallyTempered_iff]
  simpa only [Function.comp_def, QuotientGroup.map_mk, map_apply] using
    hc.closure_range_comp (QuotientGroup.continuous_map _ _ u hu' hZ)

/-- Temperedness is preserved by restriction along a homomorphism. -/
theorem IsTempered.comap {Δ : Type*} [Monoid Δ] (hc : c.IsTempered) (f : Δ →* Γ) :
    (c.comap f).IsTempered := by
  rw [isTempered_iff, funext (comap_apply c f)]
  exact hc.of_isClosed_subset isClosed_closure (closure_mono (range_comp_subset_range f c))

/-- Essential temperedness is preserved by restriction along a homomorphism. -/
theorem IsEssentiallyTempered.comap {Δ : Type*} [Monoid Δ] (hc : c.IsEssentiallyTempered)
    (f : Δ →* Γ) : (c.comap f).IsEssentiallyTempered := by
  rw [isEssentiallyTempered_iff]
  simp_rw [comap_apply]
  exact hc.of_isClosed_subset isClosed_closure
    (closure_mono (range_comp_subset_range f fun γ ↦ (c γ : H ⧸ Subgroup.center H)))

/-- Temperedness is invariant under conjugation if the action is through finitely many
automorphisms. Separate continuity of the multiplication is enough here. -/
theorem isTempered_smul_iff_of_finite_range [SeparatelyContinuousMul H] (hα : (range α).Finite)
    (h : H) : (h • c).IsTempered ↔ c.IsTempered := by
  have key (g : H) {c : CrossedCocycle α} (hc : c.IsTempered) : (g • c).IsTempered := by
    -- The values lie in finitely many translates of the closure of the range of `c`.
    let e (θ : MulAut H) : H ≃ₜ H := (Homeomorph.mulLeft g).trans (.mulRight (θ g)⁻¹)
    have hK : IsCompact (⋃ θ ∈ range α, e θ '' closure (range c)) :=
      hα.isCompact_biUnion fun θ _ ↦ hc.image (e θ).continuous
    refine hK.of_isClosed_subset isClosed_closure (closure_minimal ?_ <|
      hα.isClosed_biUnion fun θ _ ↦ (e θ).isClosedMap _ isClosed_closure)
    rintro _ ⟨γ, rfl⟩
    exact mem_biUnion (mem_range_self γ)
      ⟨c γ, subset_closure (mem_range_self γ), by simp [e, smul_apply]⟩
  exact ⟨fun hc ↦ by simpa using key h⁻¹ hc, key h⟩

variable [IsTopologicalGroup H]

/-- A tempered crossed cocycle is essentially tempered. -/
theorem IsTempered.isEssentiallyTempered (hc : c.IsTempered) : c.IsEssentiallyTempered :=
  hc.closure_range_comp QuotientGroup.continuous_mk

/-- A central twist of a tempered crossed cocycle by a tempered one is tempered. -/
theorem IsTempered.centralTwist (hc : c.IsTempered) (ha : a.IsTempered) :
    (c.centralTwist a).IsTempered := by
  rw [isTempered_iff, funext (centralTwist_apply c a)]
  exact (ha.closure_range_comp continuous_subtypeVal).closure_range_mul hc

/-- A crossed cocycle with a tempered central twist is essentially tempered. -/
theorem IsTempered.isEssentiallyTempered_of_centralTwist (h : (c.centralTwist a).IsTempered) :
    c.IsEssentiallyTempered :=
  isEssentiallyTempered_centralTwist_iff.1 h.isEssentiallyTempered

/-- Temperedness is unchanged by a tempered central twist. -/
theorem isTempered_centralTwist_iff (ha : a.IsTempered) :
    (c.centralTwist a).IsTempered ↔ c.IsTempered := by
  refine ⟨fun h ↦ ?_, fun hc ↦ hc.centralTwist ha⟩
  simpa using h.centralTwist ha.inv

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

/-- Essential temperedness is invariant under conjugation if the action is through finitely many
automorphisms. -/
theorem isEssentiallyTempered_smul_iff_of_finite_range (hα : (range α).Finite) (h : H) :
    (h • c).IsEssentiallyTempered ↔ c.IsEssentiallyTempered :=
  isEssentiallyTempered_smul_iff ((hα.image fun θ ↦ (θ h : H ⧸ Subgroup.center H)).subset
    (range_comp (fun θ : MulAut H ↦ (θ h : H ⧸ Subgroup.center H)) α).subset).isCompact.closure

/-! ### The criterion -/

section Criterion

variable [WeaklyLocallyCompactSpace H] {e : H →* Subgroup.center H}

/-- Let `H` be weakly locally compact and let `e : H → Z(H)` be a continuous equivariant
homomorphism which is idempotent on the centre and has compact kernel there. Twisting an
essentially tempered crossed cocycle `c` by `γ ↦ (e (c γ))⁻¹` gives a tempered one. -/
theorem IsEssentiallyTempered.isTempered_centralTwist_inv_map (hc : c.IsEssentiallyTempered)
    (he : Continuous e) (heα : ∀ γ x, e (α γ x) = α.centerAction γ (e x))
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
  · have hzg : Commute (e z : H)⁻¹ g := ((e z)⁻¹).property.comm g
    simp only [centralTwist_apply, inv_apply, map_apply, hz, map_mul, mul_inv, Subgroup.coe_mul,
      Subgroup.coe_inv]
    simp only [mul_assoc, hzg.left_comm]

/-- **Essential temperedness and central twists.** Suppose that `H` is weakly locally compact and
that `e : H → Z(H)` is a continuous
equivariant homomorphism which is idempotent on the centre and has compact kernel there. A
continuous crossed cocycle is essentially tempered if and only if some continuous central twist of
it is tempered. -/
theorem isEssentiallyTempered_iff_exists_isTempered_centralTwist [TopologicalSpace Γ]
    (hc : Continuous c) (he : Continuous e)
    (heα : ∀ γ x, e (α γ x) = α.centerAction γ (e x))
    (hee : ∀ z : Subgroup.center H, e (e z) = e z)
    (hK : IsCompact {z : Subgroup.center H | e z = 1}) :
    c.IsEssentiallyTempered ↔
      ∃ a : CrossedCocycle α.centerAction, Continuous a ∧ (c.centralTwist a).IsTempered := by
  refine ⟨fun h ↦ ⟨(c.map e heα)⁻¹, ?_, h.isTempered_centralTwist_inv_map he heα hee hK⟩,
    fun ⟨_, _, h⟩ ↦ h.isEssentiallyTempered_of_centralTwist⟩
  rw [funext (inv_apply _)]
  exact (continuous_map heα hc he).inv

end Criterion

end Tempered

end TauCeti.CrossedCocycle
