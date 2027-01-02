/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.Archimedean.Absolute
public import TauCeti.NumberTheory.ClassFieldTheory.Global.WeilGroup.LocalMap.AlgebraicClosure
public import TauCeti.RepresentationTheory.Langlands.LGroup.Reductive.Basic

/-!
# The L-group of a reductive group at a place

Let `G` be a reductive group over a number field `F` with an absolute root datum `D`, and let
`G^∨(A) ⋊ W_F` be the Weil form of its L-group. This file describes its restriction to a place `v`
of `F`, that is, its pull-back along the local Weil map `W_{F_v} → W_F`.

Let `v` be finite, and let `j : Fᵃˡᵍ → (F_v)ᵃˡᵍ` be an embedding over `F`. The Weil group `W_{F_v}`
acts on the based root datum of `G` through the homomorphisms
`W_{F_v} → Gal((F_v)ᵃˡᵍ/F_v) → Gal(Fᵃˡᵍ/F)`, where the second one is restriction along `j`. This is
the action for the group `G_{F_v}` if its characters are identified with those of `G` through `j`.
The homomorphism `(g, w) ↦ (g, ι_j w)` from the L-group for this action to the L-group over `W_F` is
injective, where `ι_j : W_{F_v} → W_F` is the local Weil map, and its image is the inverse image of
`ι_j (W_{F_v})`. For another embedding `j'` there is an element `z` of `W_F` with `j = j' ∘ z` such
that conjugation by `z` in the L-group over `W_F` takes the homomorphism for `j` to the homomorphism
for `j'`, if the dual groups are identified by the action of `z`.

At a real place the Weil group `W_ℝ` acts through `Gal(ℂ/ℝ)`, by the action of the decomposition
group of the place. At a complex place the Weil group `W_ℂ = ℂˣ` acts trivially.

## Main definitions

All in the namespace `TauCeti.AbsoluteRootData`:

* `lGroupMapAtFinitePlace N A j`: the homomorphism from the L-group at a finite place to the L-group
  over `W_F`.
* `lGroupMapAtRealPlace N A hτ`: the homomorphism from the L-group at a real place to the L-group
  over `W_F`.
* `lGroupMapAtComplexPlace N A τ`: the homomorphism from the L-group at a complex place to the
  L-group over `W_F`.

## Main results

In the same namespace:

* `lGroupMapAtFinitePlace_injective`, `lGroupMapAtRealPlace_injective` and
  `lGroupMapAtComplexPlace_injective`: the homomorphisms from the L-groups at the places are
  injective.
* `exists_forall_lGroupMapAtFinitePlace_eq_conj`, `exists_forall_lGroupMapAtRealPlace_eq_conj` and
  `lGroupMapAtComplexPlace_pointsAction_eq_conj`: the dependence on the embedding of the algebraic
  closures or in `ℂ`.

## References

* A. Borel, *Automorphic L-functions*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §2.
* J. Tate, *Number theoretic background*, Proc. Sympos. Pure Math. 33, Part 2 (1979), §1.
-/

public section

noncomputable section

open CategoryTheory IsDedekindDomain NumberField SemidirectProduct TauCeti.ClassFieldTheory
  TauCeti.SplitMaximalTorus.RootModel
open Field.absoluteGaloisGroup (toAlgEquiv)

namespace TauCeti.AbsoluteRootData

universe u

variable {F : Type} [Field F] [NumberField F] {G : FiniteTypeCommHopfAlgCat.{0, 0} F}
  {ι X Y : Type*} [AddCommGroup X] [AddCommGroup Y] (D : AbsoluteRootData G ι X Y)

section LGroup

variable {K : Type u} [Field K] [CharZero K] {H : _root_.CommHopfAlgCat.{u} K}
  [Algebra.Smooth K H] {r : ℕ} {p : Pinning K H r}
  (N : p.torus.RootModel p.borel D.base.flip) (A : Type*) [CommRing A] [Algebra K A]

/-! ### Finite places -/

section FinitePlace

variable {v : HeightOneSpectrum (𝓞 F)}
  (j : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F))

/-- **The homomorphism from the L-group at a finite place to the L-group over `W_F`.** Let
`W_{F_v}` act on the dual group of `G` through its map to `Gal(Fᵃˡᵍ/F)` given by an embedding `j` of
algebraic closures. This is the homomorphism `(g, w) ↦ (g, ι_j w)` from the L-group for this action
to the Weil form of the L-group of `G`, for the local Weil map `ι_j : W_{F_v} → W_F`. By
`TauCeti.AbsoluteRootData.range_lGroupMap` its image is the inverse image of `ι_j (W_{F_v})`. It is
continuous, by `TauCeti.Langlands.LGroup.continuous_map`. -/
abbrev lGroupMapAtFinitePlace : D.LGroup N j.localWeilToAbsoluteGaloisGroup A →*
    D.LGroup N (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _) A :=
  D.lGroupMap N A (j.restrictSeparableClosure.localWeilMap : _ →* GlobalWeilGroup F)
    j.globalWeilToAbsoluteGaloisGroup_comp_localWeilMap_restrictSeparableClosure

/-- **The homomorphism from the L-group at a finite place to the L-group over `W_F` is
injective.** -/
theorem lGroupMapAtFinitePlace_injective : Function.Injective (D.lGroupMapAtFinitePlace N A j) :=
  D.lGroupMap_injective N _ A _ j.restrictSeparableClosure.localWeilMap_injective

/-- **The L-group at a finite place and the embedding of algebraic closures.** For two embeddings
`j` and `j'` of `Fᵃˡᵍ` in `(F_v)ᵃˡᵍ` there is an element `z` of `W_F` with `j = j' ∘ z` such that
the homomorphism for `j'` maps `(z(g), w)` to the conjugate by `z` of the image of `(g, w)` under
the homomorphism for `j`. -/
theorem exists_forall_lGroupMapAtFinitePlace_eq_conj
    (j j' : AlgebraicClosure F →ₐ[F] AlgebraicClosure (v.adicCompletion F)) :
    ∃ z : GlobalWeilGroup F,
      (∀ x, j' (toAlgEquiv (globalWeilToAbsoluteGaloisGroup F z) x) = j x) ∧
        ∀ (g : WithConv (H →ₐ[K] A)) (w : WeilGroup (v.adicCompletion F)),
          D.lGroupMapAtFinitePlace N A j' ⟨CommHopfAlgCat.pointsAction (D.dualGroupAction N
              (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)).coordinate A z g, w⟩ =
            inr z * D.lGroupMapAtFinitePlace N A j ⟨g, w⟩ * (inr z)⁻¹ := by
  obtain ⟨z, hz, h⟩ :=
    AlgHom.exists_forall_localWeilMap_restrictSeparableClosure_eq_conj j j'
  exact ⟨z, hz, D.lGroupMap_pointsAction_eq_conj N A _ _ z h⟩

end FinitePlace

/-! ### Real places -/

section RealPlace

variable {τ : SeparableClosure F →+* ℂ}
  (hτ : ComplexEmbedding.IsReal (τ.comp (algebraMap F (SeparableClosure F))))

/-- **The homomorphism from the L-group at a real place to the L-group over `W_F`.** Let `W_ℝ` act
on the dual group of `G` through its projection to `Gal(ℂ/ℝ)` and the decomposition map
`Gal(ℂ/ℝ) → Gal(Fᵃˡᵍ/F)` of a real place. This is the homomorphism from the L-group for this action
to the Weil form of the L-group of `G` that is given by the local Weil map `W_ℝ → W_F`. -/
abbrev lGroupMapAtRealPlace :
    D.LGroup N (hτ.decompositionMap.comp WeilGroupReal.toGalois : WeilGroupReal →* _) A →*
      D.LGroup N (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _) A :=
  D.lGroupMap N A (globalRealWeilMap hτ : _ →* GlobalWeilGroup F) <| MonoidHom.ext fun x ↦
    globalWeilToAbsoluteGaloisGroup_globalRealWeilMap hτ x

/-- **The homomorphism from the L-group at a real place to the L-group over `W_F` is
injective.** -/
theorem lGroupMapAtRealPlace_injective : Function.Injective (D.lGroupMapAtRealPlace N A hτ) :=
  D.lGroupMap_injective N _ A _ (globalRealWeilMap_injective hτ)

/-- **The L-group at a real place and the complex embedding.** Let `σ` be the image in `Gal(Fˢ/F)`
of an element of `W_F`, and let `τ' = τ ∘ σ⁻¹`. Then there is an element `z` of `W_F` with the same
image `σ` such that the homomorphism for `τ'` maps `(z(g), w)` to the conjugate by `z` of the image
of `(g, w)` under the homomorphism for `τ`. -/
theorem exists_forall_lGroupMapAtRealPlace_eq_conj {τ' : SeparableClosure F →+* ℂ}
    (hτ' : ComplexEmbedding.IsReal (τ'.comp (algebraMap F (SeparableClosure F))))
    (y : GlobalWeilGroup F) (hy : τ.comp ((globalWeilToAbsolute F y).symm :
      SeparableClosure F →+* SeparableClosure F) = τ') :
    ∃ z : GlobalWeilGroup F, globalWeilToAbsolute F z = globalWeilToAbsolute F y ∧
      ∀ (g : WithConv (H →ₐ[K] A)) (w : WeilGroupReal),
        D.lGroupMapAtRealPlace N A hτ' ⟨CommHopfAlgCat.pointsAction (D.dualGroupAction N
            (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)).coordinate A z g, w⟩ =
          inr z * D.lGroupMapAtRealPlace N A hτ ⟨g, w⟩ * (inr z)⁻¹ := by
  obtain ⟨z, hz, h⟩ := exists_globalRealWeilMap_eq_conj hτ hτ' y hy
  exact ⟨z, hz, D.lGroupMap_pointsAction_eq_conj N A _ _ z h⟩

end RealPlace

/-! ### Complex places -/

section ComplexPlace

variable (τ : SeparableClosure F →+* ℂ)

/-- **The homomorphism from the L-group at a complex place to the L-group over `W_F`.** The Weil
group `W_ℂ = ℂˣ` acts trivially on the dual group of `G`. This is the homomorphism from the L-group
for this action to the Weil form of the L-group of `G` that is given by the local Weil map
`W_ℂ → W_F` of a complex embedding `τ`. It is defined for every `τ`, and belongs to the place of `τ`
if this place is complex. -/
abbrev lGroupMapAtComplexPlace :
    D.LGroup N (1 : WeilGroupComplex →* Field.absoluteGaloisGroup F) A →*
      D.LGroup N (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _) A :=
  D.lGroupMap N A (globalComplexWeilMap τ : _ →* GlobalWeilGroup F) <| MonoidHom.ext fun z ↦
    globalWeilToAbsoluteGaloisGroup_globalComplexWeilMap τ z

/-- **The homomorphism from the L-group at a complex place to the L-group over `W_F` is
injective.** -/
theorem lGroupMapAtComplexPlace_injective : Function.Injective (D.lGroupMapAtComplexPlace N A τ) :=
  D.lGroupMap_injective N _ A _ (globalComplexWeilMap_injective τ)

/-- **The L-group at a complex place and the complex embedding.** Let `σ` be the image in
`Gal(Fˢ/F)` of an element `y` of `W_F`. Then the homomorphism for `τ ∘ σ⁻¹` maps `(y(g), z)` to the
conjugate by `y` of the image of `(g, z)` under the homomorphism for `τ`. -/
theorem lGroupMapAtComplexPlace_pointsAction_eq_conj (y : GlobalWeilGroup F)
    (g : WithConv (H →ₐ[K] A)) (z : WeilGroupComplex) :
    D.lGroupMapAtComplexPlace N A (τ.comp ((globalWeilToAbsolute F y).symm :
        SeparableClosure F →+* SeparableClosure F))
      ⟨CommHopfAlgCat.pointsAction (D.dualGroupAction N
        (globalWeilToAbsoluteGaloisGroup F : GlobalWeilGroup F →* _)).coordinate A y g, z⟩ =
      inr y * D.lGroupMapAtComplexPlace N A τ ⟨g, z⟩ * (inr y)⁻¹ :=
  D.lGroupMap_pointsAction_eq_conj N A _ _ y
    (fun z ↦ (mul_globalComplexWeilMap_mul_inv τ y z).symm) g z

end ComplexPlace

end LGroup

end TauCeti.AbsoluteRootData
