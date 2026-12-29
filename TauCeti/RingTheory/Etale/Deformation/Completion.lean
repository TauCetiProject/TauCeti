/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.TensorProduct.Quotient
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.Etale.AdicCompletion
public import TauCeti.RingTheory.Etale.Deformation.Basic
import TauCeti.RingTheory.AdicCompletion.Basic
import TauCeti.RingTheory.AdicCompletion.Nilpotent

/-!
# The completion of a marked étale deformation

Let `I` be a finitely generated ideal of `B` and `L` a marked étale deformation of a
`B ⧸ I`-algebra `D`: an étale `B`-algebra `E` with a marking `(B ⧸ I) ⊗[B] E ≃ D`. The completion
`Ê = lim E ⧸ Iⁿ E` of `E` (`TauCeti.EtaleDeformation.completion`) is complete and separated for
`I Ê`. For every ideal `K` of `B` containing a power of `I`, for instance `K = Iⁿ`, the map `E → Ê`
induces an isomorphism `(B ⧸ K) ⊗[B] Ê ≃ (B ⧸ K) ⊗[B] E` of `B ⧸ K`-algebras, compatible with
enlarging `K` (`AdicCompletion.quotientTensorEquiv`, `AdicCompletion.factorₐ_quotientTensorEquiv`).
So `Ê` is étale over `B` modulo every power of `I`, and it inherits a marking `(B ⧸ I) ⊗[B] Ê ≃ D`
(`TauCeti.EtaleDeformation.completionMarking`), restricting to the marking of `E`.

The lift `E` is not determined by `D`, but its completion is. For every `B`-algebra `C` complete and
separated for `I C`, reduction modulo `I`, transported along the marking, identifies `B`-algebra
maps `Ê → C` with `B ⧸ I`-algebra maps `D → (B ⧸ I) ⊗[B] C`
(`TauCeti.EtaleDeformation.completionHomEquiv`). Consequently every map `D → D'` lifts uniquely to
a map of completions compatible with the markings (`TauCeti.EtaleDeformation.completionMap`),
functorially, and two marked étale deformations of the same algebra have canonically isomorphic
completions (`TauCeti.EtaleDeformation.completionCongr`).

## Main definitions

* `TauCeti.EtaleDeformation.completion`: the completion of the lift at the extension of `I`.
* `TauCeti.EtaleDeformation.completionMarking`: the marking of the completion.
* `TauCeti.EtaleDeformation.completionHomEquiv`: maps from the completion into a complete
  algebra `C` are the maps from `D` into the reduction of `C`.
* `TauCeti.EtaleDeformation.completionMap`: the map of completions lifting a map of reductions.
* `TauCeti.EtaleDeformation.completionCongr`: the isomorphism of completions lifting an
  isomorphism of reductions.

## Main results

* `TauCeti.EtaleDeformation.isAdicComplete_completion`: the completion is complete and separated.
* `TauCeti.EtaleDeformation.etale_quotient_tensorProduct_completion` and
  `TauCeti.EtaleDeformation.marking_factorₐ_quotientTensorEquiv`: the reductions of `Ê` modulo
  ideals containing a power of `I` are étale, and their identification with those of `E` is
  compatible with the markings.
* `TauCeti.EtaleDeformation.algebraMap_completion_bijective`: if `I` is nilpotent, `E → Ê` is
  bijective.
* `TauCeti.EtaleDeformation.subsingleton_completion_iff`: `Ê` is zero exactly when `D` is.
* `TauCeti.EtaleDeformation.reduceMap_toAlgHom_completion`: the completion map `E → Ê` reduces to
  the identity of `D`.
* `TauCeti.EtaleDeformation.completionHomEquiv_apply`: the bijection `completionHomEquiv` is
  reduction, transported along the marking of the completion.
* `TauCeti.EtaleDeformation.reduceMap_completionMap` and
  `TauCeti.EtaleDeformation.completionMap_unique`: `completionMap g` is the unique map of
  completions reducing to `g`, and `TauCeti.EtaleDeformation.completionMap_id` and
  `TauCeti.EtaleDeformation.completionMap_comp` make it functorial. For a map of lifts it is the
  induced map of completions (`TauCeti.EtaleDeformation.completionMap_reduceMap`).
* `TauCeti.EtaleDeformation.bijective_of_reduceMap_eq`: a map of completions reducing to an
  isomorphism is bijective.

## References

* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782, Theorem 2.9 and its
  proof, for completed étale lifts along a principal ideal.
-/

public section

open scoped TensorProduct

namespace TauCeti.EtaleDeformation

variable {B : Type*} [CommRing B] {I : Ideal B} {D D' D'' : Type*} [CommRing D] [CommRing D']
  [CommRing D''] [Algebra (B ⧸ I) D] [Algebra (B ⧸ I) D'] [Algebra (B ⧸ I) D'']

/-- The completion `lim E ⧸ Iⁿ E` of the étale lift `E` of a marked étale deformation, that is,
the completion of `E` at the extension of `I`. -/
abbrev completion (L : EtaleDeformation I D) : Type _ :=
  AdicCompletion (I.map (algebraMap B L.carrier)) L.carrier

variable (L : EtaleDeformation I D) (M : EtaleDeformation I D') (N : EtaleDeformation I D'')

/-- For finitely generated `I`, the completion of a marked étale deformation is complete and
separated for the extension of `I`. -/
theorem isAdicComplete_completion (hI : I.FG) :
    IsAdicComplete (I.map (algebraMap B L.completion)) L.completion := by
  rw [IsScalarTower.algebraMap_eq B L.carrier L.completion, ← Ideal.map_map]
  exact AdicCompletion.isAdicComplete_self _ (hI.map _)

/-- For finitely generated `I`, the marking `(B ⧸ I) ⊗[B] Ê ≃ D` of the completion `Ê` of a
marked étale deformation: the reduction of `Ê` modulo `I` is that of the lift, followed by the
marking of the lift. -/
noncomputable def completionMarking (hI : I.FG) : (B ⧸ I) ⊗[B] L.completion ≃ₐ[B ⧸ I] D :=
  (AdicCompletion.quotientTensorEquiv hI ⟨1, (pow_one I).le⟩).trans L.marking

/-- The marking of the completion is the identification of the reductions of `Ê` and `E` modulo
`I`, followed by the marking of the lift. -/
theorem completionMarking_apply (hI : I.FG) (t : (B ⧸ I) ⊗[B] L.completion) :
    L.completionMarking hI t =
      L.marking (AdicCompletion.quotientTensorEquiv hI ⟨1, (pow_one I).le⟩ t) := by
  rw [completionMarking, AlgEquiv.trans_apply]

/-- The marking of the completion restricts to the marking of the lift. -/
@[simp]
theorem completionMarking_tmul_algebraMap (hI : I.FG) (b : B ⧸ I) (x : L.carrier) :
    L.completionMarking hI (b ⊗ₜ algebraMap L.carrier L.completion x) = L.marking (b ⊗ₜ x) := by
  rw [completionMarking_apply, AdicCompletion.quotientTensorEquiv_tmul_algebraMap]

/-- The inverse of the marking of the completion, on the image of the marking of the lift. -/
@[simp]
theorem completionMarking_symm_marking_tmul (hI : I.FG) (b : B ⧸ I) (x : L.carrier) :
    (L.completionMarking hI).symm (L.marking (b ⊗ₜ x)) =
      b ⊗ₜ algebraMap L.carrier L.completion x := by
  rw [AlgEquiv.symm_apply_eq, completionMarking_tmul_algebraMap]

/-- The completion map `E → Ê`, reduced modulo `I` and transported along the markings of the lift
and of its completion, is the identity of `D`. -/
@[simp]
theorem reduceMap_toAlgHom_completion (hI : I.FG) :
    L.marking.reduceMap (L.completionMarking hI)
      (IsScalarTower.toAlgHom B L.carrier L.completion) = AlgHom.id (B ⧸ I) D :=
  AlgEquiv.reduceMap_eq_iff.2 fun b x ↦ by simp

/-- **Levels of the completed lift.** For finitely generated `I` and an ideal `K` containing a power
of `I`, the reduction of the completed lift modulo `K` is étale over `B ⧸ K`, being that of the lift
(`AdicCompletion.quotientTensorEquiv`). -/
theorem etale_quotient_tensorProduct_completion (hI : I.FG) {K : Ideal B}
    (hK : ∃ n : ℕ, I ^ n ≤ K) : Algebra.Etale (B ⧸ K) ((B ⧸ K) ⊗[B] L.completion) :=
  .of_equiv (AdicCompletion.quotientTensorEquiv hI hK).symm

/-- Let `K ≤ I` contain a power of the finitely generated ideal `I`. The identification of the
reductions modulo `K` of the completed lift and of the lift, projected to the reductions modulo `I`,
matches the two markings. -/
theorem marking_factorₐ_quotientTensorEquiv (hI : I.FG) {K : Ideal B} (hK : ∃ n : ℕ, I ^ n ≤ K)
    (h : K ≤ I) (t : (B ⧸ K) ⊗[B] L.completion) :
    L.marking (Algebra.TensorProduct.map (Ideal.Quotient.factorₐ B h) (AlgHom.id B L.carrier)
        (AdicCompletion.quotientTensorEquiv hI hK t)) =
      L.completionMarking hI
        (Algebra.TensorProduct.map (Ideal.Quotient.factorₐ B h) (AlgHom.id B L.completion) t) := by
  rw [AdicCompletion.factorₐ_quotientTensorEquiv, completionMarking_apply]

/-- If `I` is nilpotent, an étale lift is already complete: the completion map `E → Ê` is bijective.
-/
theorem algebraMap_completion_bijective (hI : IsNilpotent I) :
    Function.Bijective (algebraMap L.carrier L.completion) := by
  obtain ⟨k, hk⟩ := hI
  -- The structure map of the completion is the canonical map `AdicCompletion.of`.
  exact AdicCompletion.of_bijective_iff.2 <|
    TauCeti.isAdicComplete_of_pow_smul_eq_bot (k := k) (by simp [← Ideal.map_pow, hk])

/-- The completed lift of `D` is zero exactly when `D` is. -/
theorem subsingleton_completion_iff : Subsingleton L.completion ↔ Subsingleton D := by
  rw [Ideal.subsingleton_adicCompletion_iff, ← Ideal.Quotient.subsingleton_iff,
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor L.carrier I).toEquiv.subsingleton_congr,
    L.marking.toEquiv.subsingleton_congr]

/-- For finitely generated `I` and a `B`-algebra `C` complete and separated for `I C`, the
bijection between `B`-algebra maps `Ê → C` and `B ⧸ I`-algebra maps `D → (B ⧸ I) ⊗[B] C`. It
reduces a map modulo `I` and transports it along the marking of `Ê`
(`TauCeti.EtaleDeformation.completionHomEquiv_apply`). -/
noncomputable def completionHomEquiv (hI : I.FG) (C : Type*) [CommRing C] [Algebra B C]
    [IsAdicComplete (I.map (algebraMap B C)) C] :
    (L.completion →ₐ[B] C) ≃ (D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) :=
  (Algebra.FormallyEtale.adicCompletionHomEquiv I hI).trans (L.quotientHomEquiv C)

/-- The bijection `completionHomEquiv` reduces a map modulo `I` and transports it along the
marking of the completion. -/
@[simp]
theorem completionHomEquiv_apply (hI : I.FG) (C : Type*) [CommRing C] [Algebra B C]
    [IsAdicComplete (I.map (algebraMap B C)) C] (h : L.completion →ₐ[B] C) :
    L.completionHomEquiv hI C h = (L.completionMarking hI).reduceMap AlgEquiv.refl h := by
  rw [completionHomEquiv, Equiv.trans_apply, Algebra.FormallyEtale.adicCompletionHomEquiv_apply,
    quotientHomEquiv_mkₐ_comp, AlgEquiv.reduceMap_comp _ (L.completionMarking hI),
    reduceMap_toAlgHom_completion, AlgHom.comp_id]

/-- The map out of the completion corresponding to `φ : D → (B ⧸ I) ⊗[B] C` reduces to `φ`. -/
@[simp]
theorem reduceMap_completionHomEquiv_symm_apply (hI : I.FG) (C : Type*) [CommRing C]
    [Algebra B C] [IsAdicComplete (I.map (algebraMap B C)) C]
    (φ : D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) :
    (L.completionMarking hI).reduceMap AlgEquiv.refl ((L.completionHomEquiv hI C).symm φ) = φ := by
  rw [← completionHomEquiv_apply, Equiv.apply_symm_apply]

/-- The base change of the lift of `φ` acts by `φ` on elements of the special fibre
identified through the inverse completion marking. -/
@[simp]
theorem lTensor_completionHomEquiv_symm_apply (hI : I.FG) {C : Type*} [CommRing C]
    [Algebra B C] [IsAdicComplete (I.map (algebraMap B C)) C]
    (φ : D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) (d : D) :
    Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I)
      ((L.completionHomEquiv hI C).symm φ) ((L.completionMarking hI).symm d) = φ d := by
  simpa only [AlgEquiv.reduceMap_apply, AlgEquiv.coe_refl, id_eq] using
    DFunLike.congr_fun (L.reduceMap_completionHomEquiv_symm_apply hI C φ) d

/-- On pure tensors, the reduction of the lift of `φ` is the completion marking followed by `φ`. -/
@[simp]
theorem tmul_completionHomEquiv_symm_apply (hI : I.FG) {C : Type*} [CommRing C]
    [Algebra B C] [IsAdicComplete (I.map (algebraMap B C)) C]
    (φ : D →ₐ[B ⧸ I] (B ⧸ I) ⊗[B] C) (b : B ⧸ I) (x : L.completion) :
    b ⊗ₜ[B] (L.completionHomEquiv hI C).symm φ x = φ (L.completionMarking hI (b ⊗ₜ x)) := by
  simpa only [AlgEquiv.symm_apply_apply, Algebra.TensorProduct.lTensor,
    Algebra.TensorProduct.map_tmul, AlgHom.id_apply] using
    L.lTensor_completionHomEquiv_symm_apply hI φ (L.completionMarking hI (b ⊗ₜ x))

/-- `completionHomEquiv` is natural in the complete target. -/
theorem completionHomEquiv_comp (hI : I.FG) {C C' : Type*} [CommRing C] [Algebra B C]
    [IsAdicComplete (I.map (algebraMap B C)) C] [CommRing C'] [Algebra B C']
    [IsAdicComplete (I.map (algebraMap B C')) C'] (ψ : C →ₐ[B] C')
    (h : L.completion →ₐ[B] C) :
    L.completionHomEquiv hI C' (ψ.comp h) =
      (Algebra.TensorProduct.lTensor (S := B ⧸ I) (B ⧸ I) ψ).comp
        (L.completionHomEquiv hI C h) := by
  ext d
  simp [Algebra.TensorProduct.map_id_comp]

/-- For finitely generated `I`, the map of completions of marked étale deformations `L` of `D`
and `M` of `D'` lifting a map `g : D → D'`: its reduction, transported along the two markings, is
`g` (`TauCeti.EtaleDeformation.reduceMap_completionMap`), and it is the only such map
(`TauCeti.EtaleDeformation.completionMap_unique`). -/
noncomputable def completionMap (hI : I.FG) (g : D →ₐ[B ⧸ I] D') :
    L.completion →ₐ[B] M.completion :=
  haveI := M.isAdicComplete_completion hI
  (L.completionHomEquiv hI M.completion).symm ((M.completionMarking hI).symm.toAlgHom.comp g)

/-- With the marking of a completed lift as target marking, the reduced map is
`completionHomEquiv` followed by that marking. -/
private theorem reduceMap_completionMarking (hI : I.FG)
    [IsAdicComplete (I.map (algebraMap B M.completion)) M.completion]
    (f : L.completion →ₐ[B] M.completion) :
    (L.completionMarking hI).reduceMap (M.completionMarking hI) f =
      (M.completionMarking hI).toAlgHom.comp (L.completionHomEquiv hI M.completion f) := by
  have hM : AlgEquiv.refl.trans (M.completionMarking hI) = M.completionMarking hI :=
    AlgEquiv.ext fun _ ↦ rfl
  rw [completionHomEquiv_apply, ← AlgEquiv.reduceMap_trans_right, hM]

/-- The reduction of `completionMap g`, transported along the markings, is `g`. -/
@[simp]
theorem reduceMap_completionMap (hI : I.FG) (g : D →ₐ[B ⧸ I] D') :
    (L.completionMarking hI).reduceMap (M.completionMarking hI) (L.completionMap M hI g) = g := by
  have := M.isAdicComplete_completion hI
  rw [reduceMap_completionMarking, completionMap, Equiv.apply_symm_apply, ← AlgHom.comp_assoc,
    AlgEquiv.comp_symm, AlgHom.id_comp]

/-- A map of completions whose reduction, transported along the markings, is `g` is
`completionMap g`. -/
theorem completionMap_unique (hI : I.FG) (g : D →ₐ[B ⧸ I] D')
    (f : L.completion →ₐ[B] M.completion)
    (hf : (L.completionMarking hI).reduceMap (M.completionMarking hI) f = g) :
    f = L.completionMap M hI g := by
  have := M.isAdicComplete_completion hI
  rw [completionMap, Equiv.eq_symm_apply, ← hf, reduceMap_completionMarking, ← AlgHom.comp_assoc,
    AlgEquiv.symm_comp, AlgHom.id_comp]

/-- For a map of lifts `f : E → E'`, the lift to the completions of the reduction of `f` is the map
of completions induced by `f`. -/
theorem completionMap_reduceMap (hI : I.FG) (f : L.carrier →ₐ[B] M.carrier) :
    L.completionMap M hI (L.marking.reduceMap M.marking f) =
      AdicCompletion.mapₐ f (Ideal.map_le_iff_le_comap.1 (Ideal.map_map_algebraMap f I).le) := by
  refine (L.completionMap_unique M hI _ _ (AlgHom.ext fun d ↦ ?_)).symm
  obtain ⟨t, rfl⟩ := (L.completionMarking hI).surjective d
  rw [AlgEquiv.reduceMap_apply, AlgEquiv.symm_apply_apply, AlgEquiv.reduceMap_apply,
    completionMarking_apply, completionMarking_apply, AlgEquiv.symm_apply_apply,
    AdicCompletion.lTensor_quotientTensorEquiv]

/-- The identity of `D` lifts to the identity of the completion. -/
@[simp]
theorem completionMap_id (hI : I.FG) :
    L.completionMap L hI (AlgHom.id (B ⧸ I) D) = AlgHom.id B L.completion :=
  (L.completionMap_unique L hI _ _ (AlgEquiv.reduceMap_id _)).symm

/-- `completionMap` respects composition of maps of reductions. -/
theorem completionMap_comp (hI : I.FG) (g : D →ₐ[B ⧸ I] D') (g' : D' →ₐ[B ⧸ I] D'') :
    L.completionMap N hI (g'.comp g) = (M.completionMap N hI g').comp (L.completionMap M hI g) :=
  (L.completionMap_unique N hI _ _ (by
    rw [AlgEquiv.reduceMap_comp _ (M.completionMarking hI), reduceMap_completionMap,
      reduceMap_completionMap])).symm

/-- `completionMap` respects composition of maps of reductions, on elements. -/
@[simp]
theorem completionMap_completionMap (hI : I.FG) (g : D →ₐ[B ⧸ I] D') (g' : D' →ₐ[B ⧸ I] D'')
    (x : L.completion) :
    M.completionMap N hI g' (L.completionMap M hI g x) = L.completionMap N hI (g'.comp g) x := by
  rw [completionMap_comp L M N, AlgHom.comp_apply]

/-- `completionHomEquiv` is natural in the reduction: precomposing with `completionMap g`
corresponds to precomposing with `g`. -/
theorem completionHomEquiv_comp_completionMap (hI : I.FG) {C : Type*} [CommRing C] [Algebra B C]
    [IsAdicComplete (I.map (algebraMap B C)) C] (g : D →ₐ[B ⧸ I] D')
    (h : M.completion →ₐ[B] C) :
    L.completionHomEquiv hI C (h.comp (L.completionMap M hI g)) =
      (M.completionHomEquiv hI C h).comp g := by
  rw [completionHomEquiv_apply, completionHomEquiv_apply,
    AlgEquiv.reduceMap_comp _ (M.completionMarking hI), reduceMap_completionMap]

/-- For finitely generated `I`, the isomorphism of completions of marked étale deformations `L`
of `D` and `M` of `D'` lifting an isomorphism `e : D ≃ D'`: its underlying map is
`completionMap e`, so its reduction, transported along the markings, is `e`. For `D = D'` and
`e = AlgEquiv.refl`, it identifies the completions of any two marked étale deformations of `D`,
compatibly with their markings. -/
noncomputable def completionCongr (hI : I.FG) (e : D ≃ₐ[B ⧸ I] D') :
    L.completion ≃ₐ[B] M.completion :=
  AlgEquiv.ofAlgHom (L.completionMap M hI e) (M.completionMap L hI e.symm)
    (by rw [← completionMap_comp, AlgEquiv.comp_symm, completionMap_id])
    (by rw [← completionMap_comp, AlgEquiv.symm_comp, completionMap_id])

/-- The underlying map of `completionCongr e` is `completionMap e`. -/
@[simp]
theorem toAlgHom_completionCongr (hI : I.FG) (e : D ≃ₐ[B ⧸ I] D') :
    (L.completionCongr M hI e : L.completion →ₐ[B] M.completion) = L.completionMap M hI e :=
  (rfl)

/-- `completionCongr e` acts on elements as `completionMap e`. -/
@[simp]
theorem completionCongr_apply (hI : I.FG) (e : D ≃ₐ[B ⧸ I] D') (x : L.completion) :
    L.completionCongr M hI e x = L.completionMap M hI e x :=
  (rfl)

/-- The identity of `D` lifts to the identity of the completion. -/
@[simp]
theorem completionCongr_refl (hI : I.FG) : L.completionCongr L hI AlgEquiv.refl = AlgEquiv.refl :=
  AlgEquiv.ext fun x ↦ congr($(L.completionMap_id hI) x)

/-- The inverse of `completionCongr e` lifts the inverse of `e`. -/
@[simp]
theorem completionCongr_symm (hI : I.FG) (e : D ≃ₐ[B ⧸ I] D') :
    (L.completionCongr M hI e).symm = M.completionCongr L hI e.symm :=
  (rfl)

/-- The lift of a composite of isomorphisms of reductions is the composite of their lifts. For
`D = D' = D''` and `e = e' = AlgEquiv.refl`, the comparison of the completions of three marked
étale deformations of `D` is transitive. -/
@[simp]
theorem completionCongr_trans (hI : I.FG) (e : D ≃ₐ[B ⧸ I] D') (e' : D' ≃ₐ[B ⧸ I] D'') :
    (L.completionCongr M hI e).trans (M.completionCongr N hI e') =
      L.completionCongr N hI (e.trans e') :=
  AlgEquiv.ext fun x ↦ congr($(L.completionMap_comp M N hI e e') x).symm

/-- A map of completions whose reduction, transported along the markings, is an isomorphism is
bijective. This uses that the target is a completed étale lift: the map `ℤ₂ → 𝔽₂` is not
bijective, although its reduction modulo `2` is an isomorphism. -/
theorem bijective_of_reduceMap_eq (hI : I.FG) (f : L.completion →ₐ[B] M.completion)
    (e : D ≃ₐ[B ⧸ I] D')
    (hf : (L.completionMarking hI).reduceMap (M.completionMarking hI) f = e) :
    Function.Bijective f := by
  rw [L.completionMap_unique M hI _ f hf, ← toAlgHom_completionCongr]
  exact (L.completionCongr M hI e).bijective

end TauCeti.EtaleDeformation
