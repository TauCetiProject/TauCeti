/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.WeilGroup
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic
import TauCeti.RepresentationTheory.Langlands.LHom.Unramified.Basic

/-!
# Unramified L-homomorphisms over the global Weil group

Let `(f, a)` be an L-homomorphism over the global Weil group `W_F` of a number field `F`, with
coefficients such as `ℂ`, with target of finite type and admissible or not. Suppose that a
neighbourhood of `1` in `W_F` acts trivially on the target. This file proves that `(f, a)` is
unramified at almost all places, in two forms.

* There is a finite Galois extension `L/F`, depending on `(f, a)`, such that for all but finitely
  many finite places `v` of `F` and all places `w` of `L` above `v` the crossed cocycle `a` is
  trivial on the inverse image under `W_F → W_{L/F}` of the image of the inertia subgroup
  `relativeLocalWeilInertia` of `W_{L_w/F_v}`.
* An embedding `j` of `Fˢ` in `(F_v)ˢ` gives the local Weil map `j.localWeilMap : W_{F_v} → W_F`.
  The pull-back of `(f, a)` along this map is the *restriction* of `(f, a)` to the place `v`. For
  all but finitely many `v` and every `j`, its crossed cocycle is trivial on the inertia group of
  `W_{F_v}`.

If inertia acts trivially on both groups, the restriction then comes from an L-homomorphism over the
quotient of `W_{F_v}` by inertia, which maps classes over Frobenius to classes over Frobenius. This
is how `(f, a)` acts on the Satake parameters at `v`.

## Main results

* `TauCeti.Langlands.LHom.exists_eventually_comap_relativeLocalWeilInertia_le_ker_cocycle`: the
  first statement.
* `TauCeti.Langlands.LHom.eventually_range_inertiaToWeil_le_ker_cocycle_comap_localWeilMap` and
  `TauCeti.Langlands.LHom.eventually_ker_weilDegree_le_ker_cocycle_comap_localWeilMap`: the second
  statement, for the two descriptions of the inertia group.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

open CategoryTheory Filter IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  Topology
open scoped AdicCompletionExtension

namespace TauCeti.Langlands.LHom

universe u

/-- **The crossed cocycle of an L-homomorphism over `W_F` is trivial on the inverse images of the
inertia subgroups of almost all groups `W_{L_w/F_v}`, for some `L`.** Let `(f, a)` be an
L-homomorphism over the global Weil group `W_F` of a number field, with coefficients in a normed
ring `E` such as `ℂ` (`NormSMulClass ℤ E`) and with target of finite type, admissible or not. Let a
neighbourhood of `1` in `W_F` act trivially on the target. Then there is a finite Galois extension
`L/F` such that for all but finitely many finite places `v` of `F` and all places `w` of `L` above
`v`, the crossed cocycle `a` is trivial on the inverse image under `W_F → W_{L/F}` of the image of
the inertia subgroup of `W_{L_w/F_v}`. -/
theorem exists_eventually_comap_relativeLocalWeilInertia_le_ker_cocycle {F : Type} [Field F]
    [NumberField F] {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
    {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {σ : GlobalWeilGroup F →* Aut A}
    {τ : GlobalWeilGroup F →* Aut B} (φ : LHom σ τ)
    (hτ : (τ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∃ L : FiniteGaloisIntermediateField F (SeparableClosure F),
      ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite, ∀ (w : HeightOneSpectrum (𝓞 L))
        [w.asIdeal.LiesOver v.asIdeal],
          ((relativeLocalWeilInertia (v.adicCompletion F) (w.adicCompletion L)).map
            (relativeLocalWeilMap F L v w)).comap
              (L.toIntermediateField.val.globalWeilToRelative :
                GlobalWeilGroup F →* RelativeGlobalWeilGroup F L) ≤ φ.cocycle.ker := by
  simpa only [isUnramifiedOn_pointHom_iff] using
    LGroup.exists_eventually_isUnramifiedOn_comap_relativeLocalWeilInertia φ.rightHom_comp_pointHom
      (φ.pointHom.continuous_toFun.comp SemidirectProduct.continuous_inr).continuousAt hτ

/-- **The restrictions of an L-homomorphism to almost all places are unramified.** Let `(f, a)` be
an L-homomorphism over the global Weil group `W_F` of a number field, with coefficients in a normed
ring `E` such as `ℂ` (`NormSMulClass ℤ E`) and with target of finite type, admissible or not. Let a
neighbourhood of `1` in `W_F` act trivially on the target. Then for all but finitely many finite
places `v` of `F` and every embedding `j` of `Fˢ` in `(F_v)ˢ`, the crossed cocycle of the pull-back
of `(f, a)` along the local Weil map of `j` is trivial on the inertia group of `W_{F_v}`. -/
theorem eventually_range_inertiaToWeil_le_ker_cocycle_comap_localWeilMap {F : Type} [Field F]
    [NumberField F] {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
    {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {σ : GlobalWeilGroup F →* Aut A}
    {τ : GlobalWeilGroup F →* Aut B} (φ : LHom σ τ)
    (hτ : (τ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
        (inertiaToWeil (v.adicCompletion F)).range ≤ (φ.comap j.localWeilMap).cocycle.ker := by
  filter_upwards [LGroup.eventually_isUnramifiedOn_map_range_inertiaToWeil
    φ.rightHom_comp_pointHom
    (φ.pointHom.continuous_toFun.comp SemidirectProduct.continuous_inr).continuousAt hτ]
    with v hv j g hg
  rw [CrossedCocycle.mem_ker, comap_cocycle_apply, ← CrossedCocycle.mem_ker]
  exact (φ.isUnramifiedOn_pointHom_iff.1 (hv j)) ⟨g, hg, rfl⟩

/-- **The restrictions of an L-homomorphism to almost all places are unramified**, with the inertia
group given as the kernel of the degree of the local Weil group. The coefficients are a normed ring
`E` such as `ℂ` (`NormSMulClass ℤ E`), the target is of finite type, and a neighbourhood of `1` in
the global Weil group acts trivially on it. -/
theorem eventually_ker_weilDegree_le_ker_cocycle_comap_localWeilMap {F : Type} [Field F]
    [NumberField F] {E : Type u} [NormedCommRing E] [NormSMulClass ℤ E]
    {A B : _root_.CommHopfAlgCat.{u} E} [Algebra.FiniteType E B] {σ : GlobalWeilGroup F →* Aut A}
    {τ : GlobalWeilGroup F →* Aut B} (φ : LHom σ τ)
    (hτ : (τ.ker : Set (GlobalWeilGroup F)) ∈ 𝓝 1) :
    ∀ᶠ v : HeightOneSpectrum (𝓞 F) in cofinite,
      ∀ j : SeparableClosure F →ₐ[F] SeparableClosure (v.adicCompletion F),
        (weilDegree (v.adicCompletion F)).ker ≤ (φ.comap j.localWeilMap).cocycle.ker := by
  simpa only [range_inertiaToWeil, ker_weilDegree] using
    φ.eventually_range_inertiaToWeil_le_ker_cocycle_comap_localWeilMap hτ

end TauCeti.Langlands.LHom
