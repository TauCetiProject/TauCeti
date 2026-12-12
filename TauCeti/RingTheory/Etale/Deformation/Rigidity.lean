/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import TauCeti.RingTheory.Etale.Deformation.Basic
import TauCeti.RingTheory.Henselian.Ideal
import TauCeti.RingTheory.Henselian.Section

/-!
# Rigidity of marked étale deformations over a nil ideal

Let `L` be a marked étale deformation of a `B ⧸ I`-algebra `D`: an étale `B`-algebra `E` with a
marking `(B ⧸ I) ⊗[B] E ≃ D`. For every `B`-algebra `C` such that `(C, I C)` is a henselian pair,
reduction modulo `I`, transported along the marking, identifies `B`-algebra maps `E → C` with
`B ⧸ I`-algebra maps `D → (B ⧸ I) ⊗[B] C` (`TauCeti.EtaleDeformation.homEquiv`).

If every element of `I` is nilpotent, then `(C, I C)` is henselian for every `B`-algebra `C`, with
no finiteness assumption on `I` and no uniform nilpotence exponent. The étale lift itself, not only
its completion, is then determined by `D`: reduction transported along the markings is a bijection
`Hom_B(E, E') ≃ Hom_{B ⧸ I}(D, D')` between the lifts of two marked deformations
(`TauCeti.EtaleDeformation.reduceMapEquiv`). Every map `D → D'` lifts uniquely to a map of lifts
(`TauCeti.EtaleDeformation.map`), functorially, and two marked étale deformations of the same
algebra are isomorphic by a unique isomorphism compatible with the markings
(`TauCeti.EtaleDeformation.congr`). Since every étale `B ⧸ I`-algebra has a marked étale deformation
(`TauCeti.EtaleDeformation.nonempty`), base change along `B → B ⧸ I` identifies étale
`B`-algebras with étale `B ⧸ I`-algebras when `I` is nil.

The hypothesis on `I` cannot be dropped: over `B = ℤ[t]` and `I = (t)`, both `B` and
`B[1 / (1 - t)]` are étale lifts of `ℤ`, but they are not isomorphic as `B`-algebras. Their
completions are (`TauCeti.EtaleDeformation.completionCongr`).

## Main definitions

* `TauCeti.EtaleDeformation.homEquiv`: maps from the lift into an algebra `C` with `(C, I C)`
  henselian are the maps from `D` into the reduction of `C`.
* `TauCeti.EtaleDeformation.reduceMapEquiv`: over a nil ideal, maps between lifts are the maps
  between their marked reductions.
* `TauCeti.EtaleDeformation.map`: over a nil ideal, the map of lifts lifting a map of reductions.
* `TauCeti.EtaleDeformation.congr`: over a nil ideal, the isomorphism of lifts lifting an
  isomorphism of reductions.

## Main results

* `TauCeti.EtaleDeformation.homEquiv_apply`: the bijection `homEquiv` is reduction, transported
  along the marking.
* `TauCeti.EtaleDeformation.reduceMapEquiv_apply`: the bijection `reduceMapEquiv` is
  `AlgEquiv.reduceMap` for the two markings.
* `TauCeti.EtaleDeformation.reduceMap_map` and `TauCeti.EtaleDeformation.map_unique`: `map g` is
  the unique map of lifts reducing to `g`, and `TauCeti.EtaleDeformation.map_id` and
  `TauCeti.EtaleDeformation.map_comp` make it functorial. Conversely `map` recovers every map of
  lifts from its reduction (`TauCeti.EtaleDeformation.map_reduceMap`).
* `TauCeti.EtaleDeformation.congr_unique`: `congr e` is the only isomorphism of lifts reducing to
  `e`; it recovers every isomorphism of lifts from its reduction
  (`TauCeti.EtaleDeformation.congr_reduceEquiv`).

## References

* [Stacks Project, Lemma 15.11.2](https://stacks.math.columbia.edu/tag/0ALI): for a pair `(A, I)`
  with `I` locally nilpotent, `B ↦ B ⧸ I B` is an equivalence from étale `A`-algebras to étale
  `A ⧸ I`-algebras, and the pair is henselian.
* [Stacks Project, Lemma 15.11.6](https://stacks.math.columbia.edu/tag/09XI): sections of étale
  algebras over henselian pairs.
-/

public section

open scoped TensorProduct

namespace TauCeti.EtaleDeformation

variable {B : Type*} [CommRing B] {I : Ideal B} {D D' D'' : Type*} [CommRing D] [CommRing D']
  [CommRing D''] [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D'] [Algebra (B ⧸ I) D'']

variable (L : EtaleDeformation I D) (M : EtaleDeformation I D') (N : EtaleDeformation I D'')

section Henselian

variable (C : Type*) [CommRing C] [Algebra B C] [HenselianRing C (I.map (algebraMap B C))]

/-- For a `B`-algebra `C` such that `(C, I C)` is a henselian pair, the bijection between
`B`-algebra maps from the lift of `L` to `C` and `B ⧸ I`-algebra maps `D → (B ⧸ I) ⊗[B] C`. It
reduces a map modulo `I` and transports it along the marking
(`TauCeti.EtaleDeformation.homEquiv_apply`). -/
noncomputable def homEquiv : (L.carrier →ₐ[B] C) ≃ (D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) :=
  (Equiv.ofBijective _ (HenselianRing.comp_bijective_of_algebra (A := L.carrier)
    (I.map (algebraMap B C)))).trans (L.quotientHomEquiv C)

/-- The bijection `homEquiv` reduces a map modulo `I` and transports it along the marking. -/
@[simp]
theorem homEquiv_apply (h : L.carrier →ₐ[B] C) :
    L.homEquiv C h = L.marking.reduceMap AlgEquiv.refl h :=
  L.quotientHomEquiv_mkₐ_comp C h

/-- The map out of the lift corresponding to `φ : D → (B ⧸ I) ⊗[B] C` reduces to `φ`. -/
@[simp]
theorem reduceMap_homEquiv_symm_apply (φ : D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) :
    L.marking.reduceMap AlgEquiv.refl ((L.homEquiv C).symm φ) = φ := by
  rw [← homEquiv_apply, Equiv.apply_symm_apply]

variable {C} in
/-- `homEquiv` is natural in the target. -/
theorem homEquiv_comp {C' : Type*} [CommRing C'] [Algebra B C']
    [HenselianRing C' (I.map (algebraMap B C'))] (ψ : C →ₐ[B] C') (h : L.carrier →ₐ[B] C) :
    L.homEquiv C' (ψ.comp h) =
      (Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I) ψ).comp (L.homEquiv C h) := by
  ext d
  simp [Algebra.TensorProduct.map_id_comp]

end Henselian

section Nil

variable (hI : I ≤ nilradical B)

/-- Over an ideal `I` of nilpotent elements, the bijection between `B`-algebra maps from the lift
of a marked étale deformation `L` of `D` to the lift of a marked étale deformation `M` of `D'` and
`B ⧸ I`-algebra maps `D → D'`. It reduces a map modulo `I` and transports it along the two
markings (`TauCeti.EtaleDeformation.reduceMapEquiv_apply`). -/
@[stacks 0ALI "full faithfulness of the equivalence, for marked lifts"]
noncomputable def reduceMapEquiv : (L.carrier →ₐ[B] M.carrier) ≃ (D →ₐ[B ⧸ I] D') :=
  have := Ideal.henselianRing_map_of_le_nilradical (algebraMap B M.carrier) hI
  (L.homEquiv M.carrier).trans (AlgEquiv.refl.arrowCongr M.marking)

/-- The bijection `reduceMapEquiv` reduces a map modulo `I` and transports it along the two
markings. -/
@[simp]
theorem reduceMapEquiv_apply (f : L.carrier →ₐ[B] M.carrier) :
    L.reduceMapEquiv M hI f = L.marking.reduceMap M.marking f := by
  have := Ideal.henselianRing_map_of_le_nilradical (algebraMap B M.carrier) hI
  ext d
  simp [reduceMapEquiv]

/-- Over an ideal `I` of nilpotent elements, the map of lifts of marked étale deformations `L` of
`D` and `M` of `D'` lifting a map `g : D → D'`: its reduction, transported along the two markings,
is `g` (`TauCeti.EtaleDeformation.reduceMap_map`), and it is the only such map
(`TauCeti.EtaleDeformation.map_unique`). -/
noncomputable def map (g : D →ₐ[B ⧸ I] D') : L.carrier →ₐ[B] M.carrier :=
  (L.reduceMapEquiv M hI).symm g

/-- The inverse of `reduceMapEquiv` is `map`. -/
@[simp]
theorem reduceMapEquiv_symm_apply (g : D →ₐ[B ⧸ I] D') :
    (L.reduceMapEquiv M hI).symm g = L.map M hI g :=
  (rfl)

/-- The reduction of `map g`, transported along the markings, is `g`. -/
@[simp]
theorem reduceMap_map (g : D →ₐ[B ⧸ I] D') :
    L.marking.reduceMap M.marking (L.map M hI g) = g := by
  rw [← reduceMapEquiv_apply L M hI, map, Equiv.apply_symm_apply]

/-- A map of lifts whose reduction, transported along the markings, is `g` is `map g`. -/
theorem map_unique (g : D →ₐ[B ⧸ I] D') (f : L.carrier →ₐ[B] M.carrier)
    (hf : L.marking.reduceMap M.marking f = g) : f = L.map M hI g := by
  rw [map, Equiv.eq_symm_apply, reduceMapEquiv_apply, hf]

/-- Lifting the reduction of a map of lifts recovers the map. -/
@[simp]
theorem map_reduceMap (f : L.carrier →ₐ[B] M.carrier) :
    L.map M hI (L.marking.reduceMap M.marking f) = f :=
  (L.map_unique M hI _ f rfl).symm

/-- The identity of `D` lifts to the identity of the lift. -/
@[simp]
theorem map_id : L.map L hI (AlgHom.id (B ⧸ I) D) = AlgHom.id B L.carrier :=
  (L.map_unique L hI _ _ (AlgEquiv.reduceMap_id _)).symm

/-- `map` respects composition of maps of reductions. -/
theorem map_comp (g : D →ₐ[B ⧸ I] D') (g' : D' →ₐ[B ⧸ I] D'') :
    L.map N hI (g'.comp g) = (M.map N hI g').comp (L.map M hI g) :=
  (L.map_unique N hI _ _ (by
    rw [AlgEquiv.reduceMap_comp _ M.marking, reduceMap_map, reduceMap_map])).symm

/-- `map` respects composition of maps of reductions, on elements. -/
@[simp]
theorem map_map (g : D →ₐ[B ⧸ I] D') (g' : D' →ₐ[B ⧸ I] D'') (x : L.carrier) :
    M.map N hI g' (L.map M hI g x) = L.map N hI (g'.comp g) x := by
  rw [map_comp L M N, AlgHom.comp_apply]

/-- `homEquiv` is natural in the reduction: precomposing with `map g` corresponds to precomposing
with `g`. -/
theorem homEquiv_comp_map {C : Type*} [CommRing C] [Algebra B C]
    [HenselianRing C (I.map (algebraMap B C))] (g : D →ₐ[B ⧸ I] D') (h : M.carrier →ₐ[B] C) :
    L.homEquiv C (h.comp (L.map M hI g)) = (M.homEquiv C h).comp g := by
  rw [homEquiv_apply, homEquiv_apply, AlgEquiv.reduceMap_comp _ M.marking, reduceMap_map]

/-- Over an ideal `I` of nilpotent elements, the isomorphism of lifts of marked étale deformations
`L` of `D` and `M` of `D'` lifting an isomorphism `e : D ≃ D'`: its underlying map is `map e`, so
its reduction, transported along the markings, is `e`. For `D = D'` and `e = AlgEquiv.refl`, it
identifies the lifts of any two marked étale deformations of `D`, compatibly with their markings,
and it is the only such isomorphism (`TauCeti.EtaleDeformation.congr_unique`). -/
noncomputable def congr (e : D ≃ₐ[B ⧸ I] D') : L.carrier ≃ₐ[B] M.carrier :=
  AlgEquiv.ofAlgHom (L.map M hI e) (M.map L hI e.symm)
    (by rw [← map_comp, AlgEquiv.comp_symm, map_id])
    (by rw [← map_comp, AlgEquiv.symm_comp, map_id])

/-- The underlying map of `congr e` is `map e`. -/
@[simp]
theorem toAlgHom_congr (e : D ≃ₐ[B ⧸ I] D') :
    (L.congr M hI e : L.carrier →ₐ[B] M.carrier) = L.map M hI e :=
  (rfl)

/-- `congr e` acts on elements as `map e`. -/
@[simp]
theorem congr_apply (e : D ≃ₐ[B ⧸ I] D') (x : L.carrier) : L.congr M hI e x = L.map M hI e x :=
  (rfl)

/-- An isomorphism of lifts whose reduction, transported along the markings, is `e` is
`congr e`. -/
theorem congr_unique (e : D ≃ₐ[B ⧸ I] D') (φ : L.carrier ≃ₐ[B] M.carrier)
    (hφ : L.marking.reduceMap M.marking φ = e) : φ = L.congr M hI e :=
  AlgEquiv.coe_toAlgHom_injective (L.map_unique M hI _ _ hφ)

/-- Lifting the reduction of an isomorphism of lifts recovers the isomorphism. -/
@[simp]
theorem congr_reduceEquiv (φ : L.carrier ≃ₐ[B] M.carrier) :
    L.congr M hI (L.marking.reduceEquiv M.marking φ) = φ :=
  (L.congr_unique M hI _ φ (AlgEquiv.toAlgHom_reduceEquiv _ _ _).symm).symm

/-- The identity of `D` lifts to the identity of the lift. -/
@[simp]
theorem congr_refl : L.congr L hI AlgEquiv.refl = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ congr($(L.map_id hI) x)

/-- The inverse of `congr e` lifts the inverse of `e`. -/
@[simp]
theorem congr_symm (e : D ≃ₐ[B ⧸ I] D') : (L.congr M hI e).symm = M.congr L hI e.symm :=
  (rfl)

/-- The lift of a composite of isomorphisms of reductions is the composite of their lifts. For
`D = D' = D''` and `e = e' = AlgEquiv.refl`, the comparison of the lifts of three marked étale
deformations of `D` is transitive. -/
@[simp]
theorem congr_trans (e : D ≃ₐ[B ⧸ I] D') (e' : D' ≃ₐ[B ⧸ I] D'') :
    (L.congr M hI e).trans (M.congr N hI e') = L.congr N hI (e.trans e') :=
  AlgEquiv.ext fun x ↦ congr($(L.map_comp M N hI e e') x).symm

include hI in
/-- Over an ideal of nilpotent elements, a map of lifts whose reduction, transported along the
markings, is an isomorphism is bijective. -/
theorem bijective_of_reduceMap_eq_of_le_nilradical (f : L.carrier →ₐ[B] M.carrier)
    (e : D ≃ₐ[B ⧸ I] D') (hf : L.marking.reduceMap M.marking f = e) : Function.Bijective f := by
  rw [L.map_unique M hI _ f hf, ← toAlgHom_congr]
  exact (L.congr M hI e).bijective

end Nil

end TauCeti.EtaleDeformation
