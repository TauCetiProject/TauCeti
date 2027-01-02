/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.WeilGroup
public import TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic

/-!
# Weak transfer over the Weil group of a number field

Let the global Weil group `W_F` of a number field `F` act on two affine groups `G₁` and `G₂`, for
example on the dual groups of two reductive groups, and let `φ` be an L-homomorphism between the
L-groups. Weak transfer along `φ` at the finite places of `F`, as defined in
`TauCeti.RepresentationTheory.Langlands.LHom.WeakTransfer.Basic`, requires that at almost all places
inertia acts trivially on `G₁` and `G₂` and `φ` is unramified.

This file shows that these conditions hold automatically, if `G₂` is of finite type, a neighbourhood
of `1` in `W_F` acts trivially on `G₁` and `G₂`, and the coefficients are a normed ring `E` such as
`ℂ` (`NormSMulClass ℤ E`). So weak transfer is a condition on the classes only, and every system that
has classes at almost all places has a weak transfer as a system of classes. The assumption on `E`
excludes `ℚ_ℓ`, over which there are continuous representations that are ramified at infinitely many
places.

For the dual groups of two reductive groups the assumption on the actions holds by
`TauCeti.AbsoluteRootData.isOpen_ker_pinnedAction_coordinate`. Automorphic representations do not
occur, and nothing is claimed about the truth of functoriality.

## Main results

* `TauCeti.Langlands.LHom.isWeakTransfer_localWeilMap_iff`: weak transfer over a number field
  without conditions on ramification.
* `TauCeti.Langlands.LHom.exists_isWeakTransfer_localWeilMap_iff`: existence of weak transfers as
  systems of classes.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
* J. Arthur, *The principle of functoriality*, Bull. Amer. Math. Soc. 40 (2003), §4.
-/

public section

open CategoryTheory Filter IsDedekindDomain NumberField TauCeti.ClassFieldTheory Topology

namespace TauCeti.Langlands.LHom

open LGroup (LocalClasses)

universe u

variable {F : Type} [Field F] [NumberField F] {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
  {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {σ : GlobalWeilGroup F →* Aut A}
  {τ : GlobalWeilGroup F →* Aut B} {φ : LHom σ τ}
  {j : ∀ v : HeightOneSpectrum (𝓞 F),
    SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F)}
  {c : ∀ v, LocalClasses σ ((j v).localWeilMap : _ →* GlobalWeilGroup F)
    (weilDegree (v.adicCompletion F)).ker E}
  {d : ∀ v, LocalClasses τ ((j v).localWeilMap : _ →* GlobalWeilGroup F)
    (weilDegree (v.adicCompletion F)).ker E}

variable (j) in
omit [NormSMulClass ℤ E] in
/-- At almost all places inertia, as the kernel of the degree of the local Weil group, acts
trivially, if a neighbourhood of `1` in the global Weil group does. -/
private theorem eventually_ker_weilDegree_le_ker_comp_localWeilMap
    (hσ : (σ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, (weilDegree (v.adicCompletion F)).ker ≤
      (σ.comp ((j v).localWeilMap : _ →* GlobalWeilGroup F)).ker := by
  filter_upwards [σ.eventually_range_inertiaToWeil_le_ker_comp_localWeilMap hσ] with v h
  simpa only [range_inertiaToWeil, ker_weilDegree] using h (j v)

variable (j φ) in
/-- At almost all places the L-homomorphism is trivial on inertia, as the kernel of the degree of
the local Weil group, if a neighbourhood of `1` in the global Weil group acts trivially on the target
and the target is of finite type. -/
private theorem eventually_ker_weilDegree_le_ker_cocycle_comap_localWeilMap
    (hτ : (τ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∀ᶠ v in cofinite, (weilDegree (v.adicCompletion F)).ker ≤
      (φ.comap (j v).localWeilMap).cocycle.ker := by
  filter_upwards [φ.eventually_range_inertiaToWeil_le_ker_cocycle_comap_localWeilMap hτ] with v h
  simpa only [range_inertiaToWeil, ker_weilDegree] using h (j v)

/-- **Weak transfer over a number field is a condition on the classes only**, with coefficients in a
normed ring `E` such as `ℂ` (`NormSMulClass ℤ E`) and with target of finite type. Let a
neighbourhood of `1` in the global Weil group act trivially on the source and on the target, as for
the dual groups of two reductive groups. Then at almost all places inertia acts trivially on both
and the L-homomorphism is unramified, so the conditions on ramification in the definition of weak
transfer hold. The inertia group is given as the kernel of the degree of the local Weil group. -/
theorem isWeakTransfer_localWeilMap_iff (hσ : (σ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1)
    (hτ : (τ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    φ.IsWeakTransfer (fun v ↦ (j v).localWeilMap) (fun v ↦ (weilDegree (v.adicCompletion F)).ker)
        c d ↔
      ∀ᶠ v in cofinite, ∀ h₁ h₂ h, (c v h₁).Nonempty ∧
        Set.MapsTo (φ.atPlace (ι := (j v).localWeilMap) h₁ h₂ h).mapConjClass (c v h₁) (d v h₂) :=
  isWeakTransfer_iff_of_eventually
    (eventually_ker_weilDegree_le_ker_comp_localWeilMap j hσ)
    (eventually_ker_weilDegree_le_ker_comp_localWeilMap j hτ)
    (eventually_ker_weilDegree_le_ker_cocycle_comap_localWeilMap φ j hτ)

/-- **Existence of weak transfers as systems of classes** over a number field, with coefficients in
a normed ring `E` such as `ℂ` (`NormSMulClass ℤ E`) and with target of finite type. Let a
neighbourhood of `1` in the global Weil group act trivially on the target. Then a system for the
source has a weak transfer along `φ` exactly if it has classes at almost all places. So the
conditions on ramification are no obstruction to weak transfer. The transfer is a system of classes,
and it need not come from an automorphic representation. -/
theorem exists_isWeakTransfer_localWeilMap_iff (hτ : (τ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    (∃ d, φ.IsWeakTransfer (fun v ↦ (j v).localWeilMap)
        (fun v ↦ (weilDegree (v.adicCompletion F)).ker) c d) ↔
      ∀ᶠ v in cofinite, ∃ h₁, (c v h₁).Nonempty :=
  exists_isWeakTransfer_iff
    (eventually_ker_weilDegree_le_ker_comp_localWeilMap j hτ)
    (eventually_ker_weilDegree_le_ker_cocycle_comap_localWeilMap φ j hτ)

end TauCeti.Langlands.LHom
