/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.Inertia
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Basic
import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.Global
import TauCeti.Topology.Algebra.PointTopology.NoSmallSubgroups

/-!
# Unramified homomorphisms of L-groups over the Weil groups of a number field

Let `F` be a number field and let `W` be the relative Weil group `W_{L/F}` of a finite Galois
extension or the global Weil group `W_F`. Let `ρ : G₁(K) ⋊ W → G₂(K) ⋊ W` be a homomorphism over `W`
that is continuous on `W`, where `K` is a normed ring such as `ℂ` (`NormSMulClass ℤ K`), `G₂` is of
finite type and a neighbourhood of `1` in `W` acts trivially on `G₂`. This file proves that `ρ` is
unramified on subgroups of `W` that come from the inertia subgroups `relativeLocalWeilInertia` of
the relative local Weil groups `W_{L_w/F_v}`, for all but finitely many finite places `v` of `F`. No
semisimplicity is assumed, so this applies to L-homomorphisms that are not admissible.

* Over `W_{L/F}`, these are the images of the inertia subgroups of `W_{L_w/F_v}` under the local
  Weil maps `W_{L_w/F_v} → W_{L/F}`, for all places `w` of `L` above `v`.
* Over `W_F`, these are the inverse images under `W_F → W_{L/F}` of the subgroups just described,
  for some finite Galois extension `L/F` that depends on `ρ`.
* Let `I v` be a family of subgroups of `W_F` such that for every `L` and almost all `v` the image
  of `I v` in `W_{L/F}` lies in the image of the inertia subgroup of `W_{L_w/F_v}` for some `w`.
  Then `ρ` is unramified on `I v` for almost all `v`.
* For almost all `v` and every embedding `j` of `Fˢ` in `(F_v)ˢ`, `ρ` is unramified on the image of
  the inertia group of `W_{F_v}` under the local Weil map `j.localWeilMap : W_{F_v} → W_F`.

For homomorphisms over the absolute Galois group of `F`, see
`TauCeti.Langlands.LGroup.eventually_isUnramifiedOn_inertiaGroup`.

## Main results

All in the namespace `TauCeti.Langlands.LGroup`:

* `eventually_isUnramifiedOn_map_relativeLocalWeilInertia`: the statement over `W_{L/F}`.
* `exists_eventually_isUnramifiedOn_comap_relativeLocalWeilInertia`: the statement over `W_F` for
  inverse images under `W_F → W_{L/F}`.
* `eventually_isUnramifiedOn_of_eventually_map_le_relativeLocalWeilInertia`: the statement over
  `W_F` for a family of subgroups `I v`, under the condition on their images.
* `eventually_isUnramifiedOn_map_range_inertiaToWeil`: the statement over `W_F` for the images of
  the inertia groups of the local Weil groups `W_{F_v}`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §§8 and 15.
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open CategoryTheory Filter IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  TauCeti.GlobalNumberFields Topology
open scoped AdicCompletionExtension

namespace TauCeti.Langlands.LGroup

universe u

variable {F : Type} [Field F] [NumberField F] {k : Type u} [CommRing k]
  {H₁ H₂ : _root_.CommHopfAlgCat.{u} k} [Algebra.FiniteType k H₂]
  {K : Type*} [NormedCommRing K] [NormSMulClass ℤ K] [Algebra k K]

section Relative

variable {L : Type} [Field L] [NumberField L] [Algebra F L] [IsGalois F L]
  {σ₁ : RelativeGlobalWeilGroup F L →* Aut H₁} {σ₂ : RelativeGlobalWeilGroup F L →* Aut H₂}
  {ρ : LGroup σ₁ K →* LGroup σ₂ K}

/-- **Homomorphisms of L-groups over `W_{L/F}` are unramified on the images of the inertia subgroups
of almost all groups `W_{L_w/F_v}`.** Let `ρ` be a homomorphism of L-groups over `W_{L/F}` whose
restriction to `W_{L/F}` is continuous at `1`, with `G₂` of finite type over `k` and with points in
a normed `k`-algebra `K` such as `ℂ` (`NormSMulClass ℤ K`). Let a neighbourhood of `1` in `W_{L/F}`
act trivially on `G₂`. Then for all but finitely many finite places `v` of `F` and all places `w` of
`L` above `v`, the homomorphism `ρ` is unramified on the image of the inertia subgroup of
`W_{L_w/F_v}`. -/
theorem eventually_isUnramifiedOn_map_relativeLocalWeilInertia (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1)
    (hσ : (σ₂.ker : Set (RelativeGlobalWeilGroup F L)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ (w : HeightOneSpectrum (𝓞 L))
      [w.asIdeal.LiesOver v.asIdeal], IsUnramifiedOn ρ
        ((relativeLocalWeilInertia (v.adicCompletion F) (w.adicCompletion L)).map
          (relativeLocalWeilMap F L v w)) := by
  let j : IdeleClassGroup (𝓞 L) L →ₜ* RelativeGlobalWeilGroup F L :=
    ⟨(relativeGlobalWeilExtension F L).inl,
      (isOpenEmbedding_inl_relativeGlobalWeilExtension F L).continuous⟩
  filter_upwards [eventually_isUnramifiedOn_of_le_unitIdeleClassesAbove hρ hc hσ j
    (I := fun v ↦ (unitIdeleClassesAbove L v).map j.toMonoidHom) (.of_forall fun _ ↦ le_rfl),
    eventually_map_relativeLocalWeilInertia_le F L] with v hv hle w _
  exact hv.mono (hle w _ (relativeLocalWeilMap_inl F L v w))

end Relative

section Global

variable {σ₁ : GlobalWeilGroup F →* Aut H₁} {σ₂ : GlobalWeilGroup F →* Aut H₂}
  {ρ : LGroup σ₁ K →* LGroup σ₂ K}

/-- **Homomorphisms of L-groups over `W_F` are unramified on the inverse images of the inertia
subgroups of almost all groups `W_{L_w/F_v}`, for some `L`.** Let `ρ` be a homomorphism of L-groups
over `W_F` whose restriction to `W_F` is continuous at `1`, with `G₂` of finite type over `k` and
with points in a normed `k`-algebra `K` such as `ℂ` (`NormSMulClass ℤ K`). Let a neighbourhood of
`1` in `W_F` act trivially on `G₂`. Then there is a finite Galois extension `L/F` such that for all
but finitely many finite places `v` of `F` and all places `w` of `L` above `v`, the homomorphism `ρ`
is unramified on the inverse image under `W_F → W_{L/F}` of the image of the inertia subgroup of
`W_{L_w/F_v}`. -/
theorem exists_eventually_isUnramifiedOn_comap_relativeLocalWeilInertia
    (hρ : rightHom.comp ρ = rightHom) (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1)
    (hσ : (σ₂.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∃ L : FiniteGaloisIntermediateField F (SeparableClosure F),
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ (w : HeightOneSpectrum (𝓞 L))
        [w.asIdeal.LiesOver v.asIdeal], IsUnramifiedOn ρ
          (((relativeLocalWeilInertia (v.adicCompletion F) (w.adicCompletion L)).map
            (relativeLocalWeilMap F L v w)).comap
              (L.toIntermediateField.val.globalWeilToRelative :
                GlobalWeilGroup F →* RelativeGlobalWeilGroup F L)) := by
  obtain ⟨N, hN, h⟩ := exists_mem_nhds_one_forall_isUnramifiedOn hρ hc hσ
    (PointTopology.hasNoSmallSubgroups (k := k) (H := H₂) (E := K))
  obtain ⟨L, hL⟩ := exists_eventually_comap_unitIdeleClassesAbove_subset hN
  refine ⟨L, ?_⟩
  filter_upwards [hL, eventually_map_relativeLocalWeilInertia_le F L] with v hv hle w _
  exact (h _ hv).mono (Subgroup.comap_mono (hle w _ (relativeLocalWeilMap_inl F L v w)))

/-- **Homomorphisms of L-groups over `W_F` are unramified on almost all subgroups with images in the
relative local inertia subgroups.** Let `ρ` be as in
`TauCeti.Langlands.LGroup.exists_eventually_isUnramifiedOn_comap_relativeLocalWeilInertia`. Let
`I v`, for the finite places `v` of `F`, be subgroups of `W_F` such that for every finite Galois
extension `L/F` in `Fˢ` and all but finitely many `v`, the image of `I v` in `W_{L/F}` lies in the
image of the inertia subgroup of `W_{L_w/F_v}` for some place `w` of `L` above `v`. Then `ρ` is
unramified on `I v` for all but finitely many `v`. -/
theorem eventually_isUnramifiedOn_of_eventually_map_le_relativeLocalWeilInertia
    (hρ : rightHom.comp ρ = rightHom) (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1)
    (hσ : (σ₂.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1)
    {I : HeightOneSpectrum (𝓞 F) → Subgroup (GlobalWeilGroup F)}
    (hI : ∀ L : FiniteGaloisIntermediateField F (SeparableClosure F), ∀ᶠ v in cofinite,
      ∃ (w : HeightOneSpectrum (𝓞 L)) (_ : w.asIdeal.LiesOver v.asIdeal),
        (I v).map (L.toIntermediateField.val.globalWeilToRelative :
            GlobalWeilGroup F →* RelativeGlobalWeilGroup F L) ≤
          (relativeLocalWeilInertia (v.adicCompletion F) (w.adicCompletion L)).map
            (relativeLocalWeilMap F L v w)) :
    ∀ᶠ v in cofinite, IsUnramifiedOn ρ (I v) :=
  eventually_isUnramifiedOn hρ hc hσ (PointTopology.hasNoSmallSubgroups (k := k) (H := H₂) (E := K))
    (tendsto_smallSets_of_eventually_map_le_relativeLocalWeilInertia hI)

/-- **Homomorphisms of L-groups over `W_F` are unramified on the inertia groups of almost all local
Weil groups.** Let `ρ` be as in
`TauCeti.Langlands.LGroup.exists_eventually_isUnramifiedOn_comap_relativeLocalWeilInertia`. Then for
all but finitely many finite places `v` of `F` and every embedding `j` of `Fˢ` in `(F_v)ˢ`, the
homomorphism `ρ` is unramified on the image of the inertia group of `W_{F_v}` under the local Weil
map of `j`. -/
theorem eventually_isUnramifiedOn_map_range_inertiaToWeil (hρ : rightHom.comp ρ = rightHom)
    (hc : ContinuousAt (fun w ↦ ρ (inr w)) 1) (hσ : (σ₂.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F), IsUnramifiedOn ρ
        ((inertiaToWeil (v.adicCompletion F)).range.map
          (j.localWeilMap : WeilGroup (v.adicCompletion F) →* GlobalWeilGroup F)) := by
  obtain ⟨N, hN, h⟩ := exists_mem_nhds_one_forall_isUnramifiedOn hρ hc hσ
    (PointTopology.hasNoSmallSubgroups (k := k) (H := H₂) (E := K))
  exact (eventually_image_localWeilMap_range_inertiaToWeil_subset hN).mono fun _ hv j ↦ h _ (hv j)

end Global

end TauCeti.Langlands.LGroup
