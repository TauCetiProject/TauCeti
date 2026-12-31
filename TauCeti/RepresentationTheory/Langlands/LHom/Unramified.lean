/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Unramified.WeilGroup
public import TauCeti.RepresentationTheory.Langlands.LHom.Basic

/-!
# Unramified L-homomorphisms

The point homomorphism of an L-homomorphism `(f, a)` is a homomorphism of L-groups over `W`
(`TauCeti.Langlands.LHom.rightHom_comp_pointHom`), so the results on
`TauCeti.Langlands.LGroup.IsUnramifiedOn` apply to it. This file expresses in terms of the crossed
cocycle `a` that it is unramified on a subgroup of `W`. As an application, the crossed cocycle of an
L-homomorphism over the global Weil group of a number field, with coefficients such as `ℂ`, is
trivial on the inertia groups of all but finitely many places.

## Main results

* `TauCeti.Langlands.LHom.isUnramifiedOn_pointHom_iff`: the point homomorphism of `(f, a)` is
  unramified on `I` exactly when `a` is trivial on `I`.
* `TauCeti.Langlands.LHom.exists_eventually_comap_relativeLocalWeilInertia_le_ker_cocycle`:
  L-homomorphisms over the global Weil group are unramified at almost all places.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §15.
-/

public section

open CategoryTheory Filter IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  Topology
open scoped AdicCompletionExtension

namespace TauCeti.Langlands.LHom

universe u

/-- **Unramified L-homomorphisms.** The point homomorphism of an L-homomorphism `(f, a)` is
unramified on `I` exactly when the crossed cocycle `a` is trivial on `I`. -/
@[simp]
theorem isUnramifiedOn_pointHom_iff {E : Type u} [CommRing E] [TopologicalSpace E]
    [IsTopologicalSemiring E] {A B : _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W]
    [TopologicalSpace W] {σ : W →* Aut A} {τ : W →* Aut B} (φ : LHom σ τ) {I : Subgroup W} :
    LGroup.IsUnramifiedOn (φ.pointHom : LGroup σ E →* LGroup τ E) I ↔ I ≤ φ.cocycle.ker := by
  rw [← LGroup.le_ker_crossedCocycle_iff φ.rightHom_comp_pointHom, crossedCocycle_pointHom]

/-- **L-homomorphisms are unramified almost everywhere.** Let `(f, a)` be an L-homomorphism over the
global Weil group `W_F` of a number field, with coefficients in a normed ring `E` such as `ℂ`
(`NormSMulClass ℤ E`) and with target of finite type, admissible or not. Let a neighbourhood of `1`
in `W_F` act trivially on the target. Then there is a finite Galois extension `L/F` such that for
all but finitely many finite places `v` of `F` and all places `w` of `L` above `v`, the crossed
cocycle `a` is trivial on the inverse image under `W_F → W_{L/F}` of the image of the inertia
subgroup of `W_{L_w/F_v}`. -/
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

end TauCeti.Langlands.LHom
