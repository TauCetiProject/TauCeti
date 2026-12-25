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
import TauCeti.RepresentationTheory.Coinvariants.Quotient
import TauCeti.RepresentationTheory.OfMulAction.Coinvariants
import TauCeti.RepresentationTheory.Smooth.Averaging.BaseChange

/-!
# Frobenius-fixed vectors in inertia coinvariants

Let `Γ` be a compact group, `I` a normal subgroup and `φ : Γ` an element whose class topologically
generates `Γ ⧸ I`. The case of interest is the Galois group of a local field with its inertia
subgroup and a Frobenius element. For a smooth representation `V` of `Γ`, the element `φ` acts on
the coinvariants `V_I`, and its fixed vectors `(V_I)^φ` do not form an exact functor of `V`.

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

variable {k Γ L V W : Type*} [CommRing k] [Group Γ] [AddCommGroup L] [AddCommGroup V]
  [AddCommGroup W]

/-- The map on the coinvariants of a normal subgroup commutes with the action of the group. -/
theorem IntertwiningMap.coinvariantsMap_res_comp_toCoinvariants [Module k V] [Module k W]
    {ρ : Representation k Γ V} {ρ' : Representation k Γ W} (f : ρ.IntertwiningMap ρ')
    (I : Subgroup Γ) [I.Normal] (γ : Γ) :
    Coinvariants.map _ _ (f.res I.subtype) ∘ₗ ρ.toCoinvariants I γ =
      ρ'.toCoinvariants I γ ∘ₗ Coinvariants.map _ _ (f.res I.subtype) :=
  Coinvariants.hom_ext <| LinearMap.ext fun v ↦ by simp [f.isIntertwining]

/-- **Lifting Frobenius-fixed classes in inertia coinvariants.** Let `0 → L → V → W → 0` be an exact
sequence of integral smooth representations of a compact group `Γ`, let `I` be a compact normal
subgroup and let the class of `φ` topologically generate `Γ ⧸ I`. If the coinvariants `L_Γ` are
torsion-free, then `(V_I)^φ → (W_I)^φ` is surjective. -/
theorem IntertwiningMap.restrictFixed_coinvariantsMap_surjective [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {σ : Representation ℤ Γ L}
    {ρ : Representation ℤ Γ V} {ρ' : Representation ℤ Γ W} [IsSmooth ρ] (i : σ.IntertwiningMap ρ)
    (f : ρ.IntertwiningMap ρ') (hi : Function.Injective i) (hif : Function.Exact i f)
    (hf : Function.Surjective f) (I : Subgroup Γ) [I.Normal] [CompactSpace I] {φ : Γ}
    (hφ : Dense (Subgroup.zpowers (φ : Γ ⧸ I) : Set (Γ ⧸ I)))
    [IsAddTorsionFree (Coinvariants σ)] :
    Function.Surjective ((Coinvariants.map _ _ (f.res I.subtype)).restrictFixed
      (f.coinvariantsMap_res_comp_toCoinvariants I φ)) := by
  have : IsSmooth σ := .of_injective i hi
  -- The cokernel of `φ - 1` on `L_I` is `L_Γ`.
  have hker := Coinvariants.ker_compMap_subtype_of_dense_zpowers σ I rfl hφ
  rw [Coinvariants.ofNormal_rfl] at hker
  have : IsAddTorsionFree (Coinvariants (σ.comp I.subtype) ⧸
      LinearMap.range (σ.toCoinvariants I φ - LinearMap.id)) := by
    rw [← hker]
    exact (LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot' _ _ rfl)).isAddTorsionFree
      ((LinearMap.ker (Coinvariants.compMap σ I.subtype rfl)).liftQ _ le_rfl).toAddMonoidHom
  exact LinearMap.restrictFixed_surjective_of_isAddTorsionFree _ _
    (i.coinvariantsMap_res_comp_toCoinvariants I φ)
    (fun _ ↦ isOfFinAddOrder_of_coinvariantsMap_eq_zero (i.res I.subtype) (by rwa [coe_res]))
    (exact_coinvariantsMap (by rwa [coe_res, coe_res]) (by rwa [coe_res]))
    (coinvariantsMap_surjective (by rwa [coe_res])) (IsSmooth.mem_periodicPts φ)

/-- **Lifting Frobenius-fixed classes along an extension by a permutation module.** This is
`Representation.IntertwiningMap.restrictFixed_coinvariantsMap_surjective` for a kernel `L` with a
basis permuted by `Γ`, such as the cocharacter lattice of an induced torus. -/
theorem IsPermutation.restrictFixed_coinvariantsMap_surjective [TopologicalSpace Γ]
    [SeparatelyContinuousMul Γ] [CompactSpace Γ] {σ : Representation ℤ Γ L}
    {ρ : Representation ℤ Γ V} {ρ' : Representation ℤ Γ W} [IsSmooth ρ] (hσ : σ.IsPermutation)
    (i : σ.IntertwiningMap ρ) (f : ρ.IntertwiningMap ρ') (hi : Function.Injective i)
    (hif : Function.Exact i f) (hf : Function.Surjective f) (I : Subgroup Γ) [I.Normal]
    [CompactSpace I] {φ : Γ} (hφ : Dense (Subgroup.zpowers (φ : Γ ⧸ I) : Set (Γ ⧸ I))) :
    Function.Surjective ((Coinvariants.map _ _ (f.res I.subtype)).restrictFixed
      (f.coinvariantsMap_res_comp_toCoinvariants I φ)) :=
  have := hσ.isAddTorsionFree_coinvariants
  i.restrictFixed_coinvariantsMap_surjective f hi hif hf I hφ

end Representation
