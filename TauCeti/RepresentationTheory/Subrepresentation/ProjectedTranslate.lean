/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Intertwining.Translate
public import TauCeti.LinearAlgebra.Spreading
import TauCeti.RepresentationTheory.Intertwining

/-!
# Normalized translates in a projected representation

Suppose a group acts on an ambient target space and the target of interest is the image of a
central projection. Translate a source map, apply the projection, and then rescale. These maps
have codomain the image subrepresentation, where the dimension used in the spreading condition
is the dimension of the projected space, not that of the ambient space. Normalization by a
nonzero scalar preserves spreading and the images of every subspace of the source.

The construction is the linear-algebra part of `New.Data.normalizedPoincare` in
`New/Reduction/ShortAndEnough.lean` of lsernau/grh-lean (`72fead1`). For a central group-algebra
idempotent, use Mathlib's `Representation.IntertwiningMap.centralAlgebraMul` as the projection.

An equivariant lift that intertwines endomorphisms of the source and target transports the
corresponding translates. When `Θ ∘ P = c • B` with `c` a unit, rescaling by `a * c⁻¹` cancels
`c`, so the transported translate is `a` times the translate of `B`. The transport and
cancellation follow `New.Data.lowerChain_goodProjTranslate_apply` in
`New/UpperBound/Size/ArchimedeanSize.lean` and `New.Data.exists_lowerChain_poincare_eq` in
`New/Reduction/ShortAndEnough.lean` of [lsernau/grh-lean](https://github.com/lsernau/grh-lean/tree/72fead1), as used in
`New.Data.span_short_integralRamified_eq_top`.
The two transport theorems port the approach of @sqrt-of-2,
[Tau Ceti PR #50001](https://github.com/TauCetiProject/TauCeti/pull/50001).
-/

public section

open TauCeti

namespace Representation.IntertwiningMap

section Semiring

variable {A G V W : Type*} [CommSemiring A] [Monoid G]
  [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W]
  {ρ : Representation A G W}

/-- Translate `P` by `g`, apply the intertwining endomorphism `e`, and scale by `c`.
For a central projection `e`, this maps into the projected target representation. -/
def normalizedProjectedTranslate (e : ρ.IntertwiningMap ρ) (P : V →ₗ[A] W) (c : A) (g : G) :
    V →ₗ[A] e.range.toSubmodule :=
  c • (LinearMap.codRestrict e.range.toSubmodule (e.toLinearMap ∘ₗ ρ g ∘ₗ P)
    (fun v ↦ (mem_range ρ ρ e _).2 ⟨ρ g (P v), rfl⟩))

/-- In the ambient space the normalized translate is `c • e (ρ g (P v))`. -/
@[simp] theorem coe_normalizedProjectedTranslate_apply (e : ρ.IntertwiningMap ρ)
    (P : V →ₗ[A] W) (c : A) (g : G) (v : V) :
    (normalizedProjectedTranslate e P c g v : W) = c • e (ρ g (P v)) := (rfl)

/-- The normalization is scalar multiplication of the projected translate at scale `1`. -/
theorem normalizedProjectedTranslate_eq_smul (e : ρ.IntertwiningMap ρ) (P : V →ₗ[A] W)
    (c : A) (g : G) :
    e.normalizedProjectedTranslate P c g = c • e.normalizedProjectedTranslate P 1 g := by
  simp only [normalizedProjectedTranslate, one_smul]

/-- The normalized maps at `g * h` are obtained by translating the normalized maps at `h`
in the image representation. In particular the whole family is obtained from the map at `1`. -/
theorem normalizedProjectedTranslate_mul (e : ρ.IntertwiningMap ρ) (P : V →ₗ[A] W)
    (c : A) (g h : G) :
    normalizedProjectedTranslate e P c (g * h) =
      e.range.toRepresentation g ∘ₗ normalizedProjectedTranslate e P c h := by
  apply LinearMap.ext
  intro v
  symm
  rw [LinearMap.comp_apply, Subrepresentation.toRepresentation_apply_coe]
  simp only [coe_normalizedProjectedTranslate_apply, map_mul, mul_apply_eq_comp, map_smul,
    isIntertwining]

end Semiring

/-- For a group representation, the normalized projected translate of a surjective map at a unit
scale is surjective onto the image of `e`. -/
theorem normalizedProjectedTranslate_surjective {A G V W : Type*} [CommSemiring A] [Group G]
    [AddCommMonoid V] [Module A V] [AddCommMonoid W] [Module A W] {ρ : Representation A G W}
    (e : ρ.IntertwiningMap ρ) {P : V →ₗ[A] W} (hP : Function.Surjective P) {c : A}
    (hc : IsUnit c) (g : G) :
    Function.Surjective (e.normalizedProjectedTranslate P c g) := by
  obtain ⟨c, rfl⟩ := hc
  rintro ⟨_, hy⟩
  obtain ⟨w, rfl⟩ := (mem_range ρ ρ e _).1 hy
  obtain ⟨v, hv⟩ := hP (ρ g⁻¹ w)
  refine ⟨(↑c⁻¹ : A) • v, Subtype.ext ?_⟩
  rw [map_smul, Submodule.coe_smul, coe_normalizedProjectedTranslate_apply, hv,
    Representation.self_inv_apply, smul_smul, Units.inv_mul, one_smul]

/-- A lift `Θ` intertwining the endomorphisms `e` and `d` transports normalized projected
translates into the target representation `σ`: composed with the inclusion of `e.range` and with
`Θ`, the normalized translate at scale `s` is `s • d.translateComp (Θ ∘ P) g`, that is
`u ↦ s • d (σ g (Θ (P u)))`. -/
theorem comp_normalizedProjectedTranslate_of_comp_eq
    {A G U V W : Type*} [CommSemiring A] [Monoid G]
    [AddCommMonoid U] [Module A U] [AddCommMonoid V] [Module A V]
    [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}
    (Θ : ρ.IntertwiningMap σ) (e : ρ.IntertwiningMap ρ) (d : σ.IntertwiningMap σ)
    (h : Θ.comp e = d.comp Θ) (P : U →ₗ[A] V) (s : A) (g : G) :
    (Θ.toLinearMap.comp e.range.toSubmodule.subtype).comp
      (e.normalizedProjectedTranslate P s g) = s • d.translateComp (Θ.toLinearMap.comp P) g := by
  ext u
  have he (v : V) : Θ (e v) = d (Θ v) := by
    simpa only [comp_apply] using DFunLike.congr_fun h v
  simp only [LinearMap.comp_apply, Submodule.subtype_apply, coe_normalizedProjectedTranslate_apply,
    toLinearMap_apply, LinearMap.smul_apply, translateComp_apply, map_smul, he, Θ.isIntertwining]

/-- If `Θ ∘ P = c • B` with `c` a unit and `z` is a central monoid-algebra element, lifting the
translate of `P` followed by the action of `z` and scaled by `a / c` gives the translate of `B`
followed by the action of `z`, scaled by `a`. The element `z` need not be idempotent, and the
lift is restricted to the range of its action on `ρ`. The domain of `P` and `B` need not carry a
monoid action. -/
theorem comp_normalizedProjectedTranslate_of_comp_eq_smul
    {A G U V W : Type*} [CommSemiring A] [Monoid G]
    [AddCommMonoid U] [Module A U] [AddCommMonoid V] [Module A V]
    [AddCommMonoid W] [Module A W] {ρ : Representation A G V} {σ : Representation A G W}
    (Θ : ρ.IntertwiningMap σ) (P : U →ₗ[A] V) (B : U →ₗ[A] W) (c : Aˣ)
    (h : Θ.toLinearMap.comp P = (c : A) • B) {z : MonoidAlgebra A G}
    (hz : z ∈ Submonoid.center (MonoidAlgebra A G)) (a : A) (g : G) :
    (Θ.toLinearMap.comp (centralAlgebraMul ρ hz).range.toSubmodule.subtype).comp
      ((centralAlgebraMul ρ hz).normalizedProjectedTranslate P (a * (↑(c⁻¹) : A)) g) =
        a • (centralAlgebraMul σ hz).translateComp B g := by
  rw [Θ.comp_normalizedProjectedTranslate_of_comp_eq _ _ (Θ.comp_centralAlgebraMul hz), h,
    translateComp_smul, smul_smul, Units.inv_mul_cancel_right]

/-- Normalization does not change the image of any source subspace. This also applies to the
whole source, and to the sum of images for any fixed selection of translates. -/
theorem map_normalizedProjectedTranslate_eq {K G V W : Type*} [Semifield K] [Monoid G]
    [AddCommMonoid V] [Module K V] [AddCommMonoid W] [Module K W]
    {ρ : Representation K G W} (e : ρ.IntertwiningMap ρ) (P : V →ₗ[K] W)
    {c : K} (hc : c ≠ 0) (g : G) (U : Submodule K V) :
    U.map (normalizedProjectedTranslate e P c g) =
      U.map (normalizedProjectedTranslate e P 1 g) := by
  rw [e.normalizedProjectedTranslate_eq_smul, Submodule.map_smul _ _ _ hc]

section Field

variable {K G V W : Type*} [Field K] [Monoid G]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  {ρ : Representation K G W}

/-- The projected translates spread with the same error before and after nonzero rescaling.
Both spreading conditions are measured in the projected target. -/
theorem isSpread_normalizedProjectedTranslate_iff (e : ρ.IntertwiningMap ρ) (P : V →ₗ[K] W)
    {c : K} (hc : c ≠ 0) {η : ℝ} :
    IsSpread (normalizedProjectedTranslate e P c) η ↔
      IsSpread (normalizedProjectedTranslate e P 1) η := by
  have hcomap (F : Submodule K e.range.toSubmodule) (g : G) :
      F.comap (normalizedProjectedTranslate e P c g) =
        F.comap (normalizedProjectedTranslate e P 1 g) := by
    rw [e.normalizedProjectedTranslate_eq_smul, Submodule.comap_smul _ _ _ hc]
  rw [isSpread_iff, isSpread_iff]
  constructor
  · intro h F
    obtain ⟨g, hg⟩ := h F
    exact ⟨g, hcomap F g ▸ hg⟩
  · intro h F
    obtain ⟨g, hg⟩ := h F
    exact ⟨g, (hcomap F g).symm ▸ hg⟩

end Field

end Representation.IntertwiningMap
