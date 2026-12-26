/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.FixedSubmodule.Intertwining
public import TauCeti.RepresentationTheory.Intertwining
public import TauCeti.RepresentationTheory.IsPermutation
public import TauCeti.RepresentationTheory.Smooth.Coinvariants
import TauCeti.RepresentationTheory.OfMulAction.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange

/-!
# Frobenius-fixed vectors in inertia coinvariants

Let `Γ` be a compact group, `I` a compact normal subgroup and `φ : Γ` an element whose class
topologically generates `Γ ⧸ I`. The case of interest is the Galois group of a local field with its
inertia subgroup and a Frobenius element. For a smooth representation `V` of `Γ`, the element `φ`
acts on the coinvariants `V_I`, and its fixed vectors `(V_I)^φ` do not form an exact functor of `V`.

This file proves that a short exact sequence `0 → L → V → W → 0` of integral smooth representations
gives a surjection `(V_I)^φ → (W_I)^φ` if the coinvariants `L_Γ` are torsion-free. This holds if `L`
is a permutation module `ℤ[X]`, such as the cocharacter lattice of an induced torus: then
`L_Γ = ℤ[X/Γ]`. The condition cannot be dropped: for the sequence `0 → ℤ → ℤ[ℤ/2] → ℤ → 0` in which
`ℤ/2` acts on the first term by the sign and `I` is trivial, `L_Γ = ℤ/2` and the map on fixed
vectors is multiplication by `2` on `ℤ`.

## Main results

* `Representation.IntertwiningMap.restrictFixed_coinvariantsMap_surjective`: the surjection
  `(V_I)^φ → (W_I)^φ`, for torsion-free `L_Γ`.
* `Representation.IsPermutation.restrictFixed_coinvariantsMap_surjective`: the surjection for a
  permutation module `L`.

## References

* I. Gleason, D. G. Lim, Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  Lemma 3.16, where the surjection is used for a central extension by an induced torus.
-/

public section

namespace Representation

variable {Γ L V W : Type*} [Group Γ] [AddCommGroup L] [AddCommGroup V] [AddCommGroup W]

/-- **Lifting Frobenius-fixed classes in inertia coinvariants.** Let `0 → L → V → W → 0` be an exact
sequence of integral smooth representations of a compact group `Γ`, let `I` be a compact normal
subgroup and let the class of `φ` topologically generate `Γ ⧸ I`. If the coinvariants `L_Γ` are
torsion-free, then `(V_I)^φ → (W_I)^φ` is surjective. The map is induced by `f₁`, which is the given
map `f : V → W` as an intertwining map for the restrictions `ρ₁` and `ρ₁'` to `I`. -/
theorem IntertwiningMap.restrictFixed_coinvariantsMap_surjective [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {σ : Representation ℤ Γ L}
    {ρ : Representation ℤ Γ V} {ρ' : Representation ℤ Γ W} [IsSmooth ρ] (i : σ.IntertwiningMap ρ)
    (f : ρ.IntertwiningMap ρ') (hi : Function.Injective i) (hif : Function.Exact i f)
    (hf : Function.Surjective f) (I : Subgroup Γ) [I.Normal] [CompactSpace I]
    {ρ₁ : Representation ℤ I V} (h : ρ₁ = ρ.comp I.subtype) {ρ₁' : Representation ℤ I W}
    (h' : ρ₁' = ρ'.comp I.subtype) {f₁ : ρ₁.IntertwiningMap ρ₁'} (hf₁ : ∀ v, f₁ v = f v) {φ : Γ}
    (hφ : Dense (Subgroup.zpowers (φ : Γ ⧸ I) : Set (Γ ⧸ I)))
    [IsAddTorsionFree (Coinvariants σ)] :
    Function.Surjective ((Coinvariants.map ρ₁ ρ₁' f₁).restrictFixed
      (f.coinvariantsMap_comp_toCoinvariantsOfEq I h h' hf₁ φ)) := by
  subst h h'
  have : IsSmooth σ := .of_injective i hi
  -- The cokernel of `φ - 1` on `L_I` is `L_Γ`.
  have : IsAddTorsionFree (Coinvariants (σ.comp I.subtype) ⧸
      LinearMap.range (σ.toCoinvariantsOfEq I rfl φ - LinearMap.id)) := by
    rw [← Coinvariants.ker_compMap_subtype_of_dense_zpowers σ I rfl hφ]
    let e := (Coinvariants.compMap σ I.subtype rfl).quotKerEquivOfSurjective
      (Coinvariants.compMap_surjective σ I.subtype rfl)
    exact e.injective.isAddTorsionFree e.toAddMonoidHom
  have hf₁' : ⇑f₁ = f := funext hf₁
  exact LinearMap.restrictFixed_surjective_of_isAddTorsionFree _ _
    (i.coinvariantsMap_comp_toCoinvariantsOfEq I rfl rfl (f' := i.res I.subtype)
      (congrFun (coe_res ..)) φ)
    (fun _ ↦ (i.res I.subtype).isOfFinAddOrder_of_coinvariantsMap_eq_zero (by rwa [coe_res]))
    (exact_coinvariantsMap (by rwa [coe_res, hf₁']) (by rwa [hf₁']))
    (coinvariantsMap_surjective (by rwa [hf₁'])) (IsSmooth.mem_periodicPts φ)

/-- **Lifting Frobenius-fixed classes along an extension by a permutation module.** This is
`Representation.IntertwiningMap.restrictFixed_coinvariantsMap_surjective` for a kernel `L` with a
basis permuted by `Γ`, such as the cocharacter lattice of an induced torus. -/
theorem IsPermutation.restrictFixed_coinvariantsMap_surjective [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {σ : Representation ℤ Γ L}
    {ρ : Representation ℤ Γ V} {ρ' : Representation ℤ Γ W} [IsSmooth ρ] (hσ : σ.IsPermutation)
    (i : σ.IntertwiningMap ρ) (f : ρ.IntertwiningMap ρ') (hi : Function.Injective i)
    (hif : Function.Exact i f) (hf : Function.Surjective f) (I : Subgroup Γ) [I.Normal]
    [CompactSpace I] {ρ₁ : Representation ℤ I V} (h : ρ₁ = ρ.comp I.subtype)
    {ρ₁' : Representation ℤ I W} (h' : ρ₁' = ρ'.comp I.subtype) {f₁ : ρ₁.IntertwiningMap ρ₁'}
    (hf₁ : ∀ v, f₁ v = f v) {φ : Γ} (hφ : Dense (Subgroup.zpowers (φ : Γ ⧸ I) : Set (Γ ⧸ I))) :
    Function.Surjective ((Coinvariants.map ρ₁ ρ₁' f₁).restrictFixed
      (f.coinvariantsMap_comp_toCoinvariantsOfEq I h h' hf₁ φ)) :=
  have := hσ.isAddTorsionFree_coinvariants
  i.restrictFixed_coinvariantsMap_surjective f hi hif hf I h h' hf₁ hφ

end Representation
