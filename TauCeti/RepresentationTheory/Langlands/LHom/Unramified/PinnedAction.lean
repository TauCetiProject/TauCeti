/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Reductive.AbsoluteRootData.PinnedAction
public import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.WeilGroup
import TauCeti.Analysis.Normed.Group.Int

/-!
# L-homomorphisms between reductive groups at almost all places

Let `F` be a number field, and let the global Weil group `W_F` act on the dual group of a reductive
group over `F` through its map to the absolute Galois group. For a finite place `v`, an embedding
`j` of `Fˢ` in `(F_v)ˢ` gives the local Weil map `j.localWeilMap : W_{F_v} → W_F`, and the action of
`W_{F_v}` on the dual group is the restriction along this map. This file shows that for all but
finitely many `v` and every `j` the inertia group of `W_{F_v}` acts trivially on the dual group.

Let `φ` be an L-homomorphism over `W_F` between the complex L-groups of two reductive groups. Then
for all but finitely many `v` and every `j`, the inertia group acts trivially on both dual groups
and the crossed cocycle of the restriction of `φ` is trivial on it. These are the conditions under
which `φ` maps the conjugacy classes over Frobenius in the unramified L-group of the first group at
`v` to those of the second, as in the statement of functoriality.

## Main results

In the namespace `TauCeti.AbsoluteRootData`:

* `eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap`:
  inertia acts trivially on the dual group at almost all places.

In the namespace `TauCeti.Langlands.LHom`:

* `eventually_range_inertiaToWeil_le_ker_coordinate_and_le_ker_cocycle_comap_localWeilMap`:
  L-homomorphisms between reductive groups at almost all places.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§2, 8 and 15.
-/

public section

open CategoryTheory Filter IsDedekindDomain NumberField TauCeti.ClassFieldTheory
  TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti

universe u

variable {F : Type} [Field F] [NumberField F] {f : GlobalWeilGroup F →* Field.absoluteGaloisGroup F}

namespace AbsoluteRootData

/-- **Inertia acts trivially on the dual group at almost all places.** Let `G` be a reductive group
over a number field `F` with an absolute root datum, and let `W_F` act on a pinned dual group of `G`
through a continuous homomorphism to the absolute Galois group. Then for all but finitely many
finite places `v` of `F` and every embedding `j` of `Fˢ` in `(F_v)ˢ`, the inertia group of `W_{F_v}`
acts trivially on the dual group, for the action restricted along the local Weil map of `j`. -/
theorem eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap
    {G : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (D : AbsoluteRootData G ι X Y) {R : Type u} [CommRing R] [IsDomain R] [CharZero R]
    {H : _root_.CommHopfAlgCat.{u} R} [Algebra.Smooth R H] {r : ℕ}
    {p : Pinning R H r} {N : p.torus.RootModel p.borel D.base.flip}
    (L : N.PinnedAction ((D.base.dualGaloisAction D.basedGaloisAction).comp f))
    (hf : Continuous f) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
        (inertiaToWeil (v.adicCompletion F)).range ≤
          (L.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker :=
  MonoidHom.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap _
    ((D.isOpen_ker_pinnedAction_coordinate L hf).mem_nhds (one_mem _))

end AbsoluteRootData

namespace Langlands.LHom

/-- **L-homomorphisms between reductive groups are unramified at almost all places.** Let `G₁` and
`G₂` be reductive groups over a number field `F`, and let `φ = (h, a)` be an L-homomorphism over the
global Weil group `W_F` between their L-groups, with coefficients in a normed domain `E` such as `ℂ`
(`NormSMulClass ℤ E`), admissible or not. Then for all but finitely many finite places `v` of `F`
and every embedding `j` of `Fˢ` in `(F_v)ˢ`, the inertia group of `W_{F_v}` acts trivially on the
two dual groups, and the crossed cocycle of the restriction of `φ` along the local Weil map of `j`
is trivial on it. -/
theorem eventually_range_inertiaToWeil_le_ker_coordinate_and_le_ker_cocycle_comap_localWeilMap
    {G₁ G₂ : FiniteTypeCommHopfAlgCat.{0, 0} F} {ι₁ X₁ Y₁ ι₂ X₂ Y₂ : Type*} [AddCommGroup X₁]
    [AddCommGroup Y₁] [AddCommGroup X₂] [AddCommGroup Y₂] (D₁ : AbsoluteRootData G₁ ι₁ X₁ Y₁)
    (D₂ : AbsoluteRootData G₂ ι₂ X₂ Y₂) {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
    [IsDomain E] {H₁ H₂ : _root_.CommHopfAlgCat.{u} E} [Algebra.Smooth E H₁]
    [Algebra.Smooth E H₂] {r₁ r₂ : ℕ} {p₁ : Pinning E H₁ r₁} {p₂ : Pinning E H₂ r₂}
    {N₁ : p₁.torus.RootModel p₁.borel D₁.base.flip}
    {N₂ : p₂.torus.RootModel p₂.borel D₂.base.flip}
    (L₁ : N₁.PinnedAction ((D₁.base.dualGaloisAction D₁.basedGaloisAction).comp f))
    (L₂ : N₂.PinnedAction ((D₂.base.dualGaloisAction D₂.basedGaloisAction).comp f))
    (φ : LHom L₁.coordinate L₂.coordinate) (hf : Continuous f) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
        (inertiaToWeil (v.adicCompletion F)).range ≤
            (L₁.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker ∧
          (inertiaToWeil (v.adicCompletion F)).range ≤
            (L₂.coordinate.comp (j.localWeilMap : _ →* GlobalWeilGroup F)).ker ∧
          (inertiaToWeil (v.adicCompletion F)).range ≤ (φ.comap j.localWeilMap).cocycle.ker := by
  have := charZero_of_normSMulClass_int E
  filter_upwards [
    D₁.eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap L₁ hf,
    D₂.eventually_range_inertiaToWeil_le_ker_pinnedAction_coordinate_comp_localWeilMap L₂ hf,
    φ.eventually_range_inertiaToWeil_le_ker_cocycle_comap_localWeilMap
      ((D₂.isOpen_ker_pinnedAction_coordinate L₂ hf).mem_nhds (one_mem _))] with v h₁ h₂ h j
  exact ⟨h₁ j, h₂ j, h j⟩

end Langlands.LHom

end TauCeti
