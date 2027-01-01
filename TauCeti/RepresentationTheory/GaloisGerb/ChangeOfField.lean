/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.KernelMap.Lift
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range

/-!
# Change of field for a gerb with diagonalizable band

`GroupExtension.exists_changeOfField` realizes the change of field by a factor set.
For a compatible map of automorphism groups and an injection on units, the pullback of
a gerb inducing the diagonalizable action embeds in the new gerb. Its image and the new
band generate the extension and intersect in the image of the old band.

`GroupExtension.IsChangeOfField` states what it means for a gerb to be obtained from another one
by change of field. Such a gerb exists (`GroupExtension.exists_isChangeOfField`, if the old gerb
induces the diagonalizable action and `φ` is injective on units), and any two are isomorphic by
`GroupExtension.IsChangeOfField.equiv`, the only isomorphism compatible with the maps from the
pullback.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.10, p. 10.
* The map of extensions is `TauCeti.GroupExtension.toFactorSetMapHom`.
-/

public section

open scoped Pointwise
open TauCeti.GroupExtension

namespace GroupExtension

universe u v

variable {F K F' E : Type*} {K' : Type u} {X : Type v} [CommSemiring F] [CommSemiring K]
  [Algebra F K] [CommSemiring F'] [CommSemiring K'] [Algebra F' K'] [AddCommGroup X] [Group E]
  {E' E'' : Type*} [Group E'] [Group E'']

/-- Let the extension induce the action on diagonalizable points for the character
representation `ρ`. Suppose `φ` is injective on units and intertwines the automorphisms
along `q`. Then there is a factor set for the restricted character action and an embedding
of the pullback over the quotient inducing postcomposition by `Units.map φ` on the band.
The target is the product of its band and the image of this embedding. Their intersection
is the image of the original band. -/
theorem exists_changeOfField
    (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    (ρ : Representation ℤ (K ≃ₐ[F] K) X)
    (q : (K' ≃ₐ[F'] K') →* (K ≃ₐ[F] K)) (φ : K →* K')
    (hinj : Function.Injective (Units.map φ))
    (hφ : ∀ σ a, φ (q σ a) = σ (φ a)) :
    letI := MulAut.applyMulDistribMulAction (M := Multiplicative X →* Kˣ)
    letI := MulAut.applyMulDistribMulAction (M := Multiplicative X →* K'ˣ)
    letI := MulDistribMulAction.compHom (Multiplicative X →* Kˣ) ρ.diagonalizablePointsAction
    letI := MulDistribMulAction.compHom (Multiplicative X →* K'ˣ)
      (Representation.diagonalizablePointsAction (ρ.comp q))
    let i : (Multiplicative X →* Kˣ) →* (Multiplicative X →* K'ˣ) :=
      MonoidHom.compHom (Units.map φ)
    S.InducesAction →
    ∃ c : TauCeti.FactorSet (K' ≃ₐ[F'] K') (Multiplicative X →* K'ˣ),
      ∃ j : S.pullbackSubgroup q →* c.Extension,
        c.groupExtension.rightHom.comp j = (S.pullback q).rightHom ∧
        j.comp (S.pullback q).inl = c.groupExtension.inl.comp i ∧
        Function.Injective j ∧
        (c.groupExtension.inl.range : Set c.Extension) * (j.range : Set c.Extension)
          = Set.univ ∧
        c.groupExtension.inl.range ⊓ j.range = i.range.map c.groupExtension.inl := by
  intro i hS
  let := MulAut.applyMulDistribMulAction (M := Multiplicative X →* Kˣ)
  let := MulAut.applyMulDistribMulAction (M := Multiplicative X →* K'ˣ)
  let := MulDistribMulAction.compHom (Multiplicative X →* Kˣ) ρ.diagonalizablePointsAction
  let := MulDistribMulAction.compHom (Multiplicative X →* K'ˣ)
    (Representation.diagonalizablePointsAction (ρ.comp q))
  let := MulDistribMulAction.compHom (Multiplicative X →* Kˣ) q
  let f : (Multiplicative X →* Kˣ) →*[(K' ≃ₐ[F'] K')] (Multiplicative X →* K'ˣ) :=
    { toMonoidHom := i
      map_smul' := fun σ t ↦ Representation.comp_diagonalizablePointsAction ρ (ρ.comp q)
        φ (q σ) σ (hφ σ) (congrArg ρ (map_inv q σ).symm) t }
  let s := normalizeSection (S.pullback q).surjInvRightHom
  have hs : s 1 = 1 := normalizeSection_one _
  have ha : (S.pullback q).InducesAction := hS.pullback q
  let c := (factorSet s hs ha).map f
  let j := toFactorSetMapHom s hs ha f
  have hr : c.groupExtension.rightHom.comp j = (S.pullback q).rightHom := by
    rw [TauCeti.FactorSet.groupExtension_rightHom]
    exact rightHom_comp_toFactorSetMapHom s hs ha f
  have hi : j.comp (S.pullback q).inl = c.groupExtension.inl.comp i := by
    rw [TauCeti.FactorSet.groupExtension_inl]
    exact toFactorSetMapHom_comp_inl s hs ha f
  have hk := (S.pullback q).kernelMap_unique c.groupExtension j hr i hi.symm
  refine ⟨c, j, hr, hi, ?_, ?_, ?_⟩
  · apply ((S.pullback q).kernelMap_injective_iff c.groupExtension j hr).mp
    rw [← hk]
    exact fun a b h ↦ (MonoidHom.cancel_left (f₁ := a) (f₂ := b) hinj).mp h
  · apply c.groupExtension.range_inl_mul_range_eq_univ j
    rw [hr]
    exact (S.pullback q).rightHom_surjective
  · rw [inf_comm, (S.pullback q).range_inf_range_inl c.groupExtension j hr, ← hk]

/-- `S'` is obtained from `S` by change of field along `q` and `φ`: the map `φ` intertwines the
automorphisms along `q`, the map `j` from the pullback of `S` along `q` lies over the quotient and
induces postcomposition with `Units.map φ` on the bands, and `S'` induces on its band the action on
diagonalizable points for the characters `ρ ∘ q`. -/
structure IsChangeOfField (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    (ρ : Representation ℤ (K ≃ₐ[F] K) X)
    (S' : GroupExtension (Multiplicative X →* K'ˣ) E' (K' ≃ₐ[F'] K'))
    (q : (K' ≃ₐ[F'] K') →* (K ≃ₐ[F] K)) (φ : K →* K') (j : S.pullbackSubgroup q →* E') :
    Prop where
  /-- The map `φ` intertwines the automorphisms along `q`. -/
  map_apply : ∀ σ a, φ (q σ a) = σ (φ a)
  /-- The map of extensions lies over the identity of the quotient. -/
  rightHom_comp : S'.rightHom.comp j = (S.pullback q).rightHom
  /-- On the bands the map is postcomposition with `Units.map φ`. -/
  comp_inl : j.comp (S.pullback q).inl = S'.inl.comp (MonoidHom.compHom (Units.map φ))
  /-- The new gerb induces the action on the points of its band. -/
  conjAct_apply : ∀ e d, S'.conjAct e d =
    Representation.diagonalizablePointsAction (ρ.comp q) (S'.rightHom e) d

namespace IsChangeOfField

variable {S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K)}
  {ρ : Representation ℤ (K ≃ₐ[F] K) X}
  {S' : GroupExtension (Multiplicative X →* K'ˣ) E' (K' ≃ₐ[F'] K')}
  {S'' : GroupExtension (Multiplicative X →* K'ˣ) E'' (K' ≃ₐ[F'] K')}
  {q : (K' ≃ₐ[F'] K') →* (K ≃ₐ[F] K)} {φ : K →* K'} {j : S.pullbackSubgroup q →* E'}
  {j' : S.pullbackSubgroup q →* E''}
  (H : IsChangeOfField S ρ S' q φ j) (H' : IsChangeOfField S ρ S'' q φ j')
include H

/-- The map into the new gerb lies over the quotient. -/
theorem rightHom_apply (p : S.pullbackSubgroup q) :
    S'.rightHom (j p) = (S.pullback q).rightHom p :=
  DFunLike.congr_fun H.rightHom_comp p

/-- Each element of the new gerb is a band element times an element from the pullback. -/
theorem exists_inl_mul_eq (e : E') : ∃ d p, S'.inl d * j p = e :=
  S'.exists_inl_mul_eq j (H.rightHom_comp ▸ (S.pullback q).rightHom_surjective) e

include H'

/-- The homomorphism between two changes of field which is the identity on the band and
compatible with the maps from the pullback. -/
private noncomputable def hom : E' →* E'' :=
  liftOfKernelMap H.rightHom_comp H.comp_inl S''.inl j' H'.comp_inl.symm fun p d ↦ by
    have hd : S'.conjAct (j p) d = S''.conjAct (j' p) d := by
      rw [H.conjAct_apply, H.rightHom_apply, ← H'.rightHom_apply, ← H'.conjAct_apply]
    rw [hd, inl_conjAct_comm, inv_mul_cancel_right]

/-- **Uniqueness of the change of field.** Two gerbs obtained from `S` by change of field along
`q` and `φ` are isomorphic, compatibly with the maps from the pullback. -/
noncomputable def equiv : S'.Equiv S'' :=
  .ofMonoidHom (H.hom H') (MonoidHom.ext fun _ ↦ liftOfKernelMap_inl ..) <|
    S'.hom_ext_of_surjective_comp j (H.rightHom_comp ▸ (S.pullback q).rightHom_surjective)
      (MonoidHom.ext fun d ↦ by simp [hom]) (MonoidHom.ext fun p ↦ by
        simp [hom, H.rightHom_apply, H'.rightHom_apply])

/-- The isomorphism of two changes of field respects the maps from the pullback. -/
@[simp]
theorem equiv_apply (p : S.pullbackSubgroup q) : H.equiv H' (j p) = j' p :=
  liftOfKernelMap_apply ..

/-- An equivalence of two changes of field which respects the maps from the pullback is
`IsChangeOfField.equiv`. -/
theorem eq_equiv (f : S'.Equiv S'') (hf : ∀ p, f (j p) = j' p) : f = H.equiv H' := by
  refine DFunLike.ext _ _ fun e ↦ ?_
  obtain ⟨d, p, rfl⟩ := H.exists_inl_mul_eq e
  simp [hf]

end IsChangeOfField

/-- **Existence of a change of field.** Suppose `S` induces the action on diagonalizable points for
the characters `ρ`, and `φ` is injective on units and intertwines the automorphisms along `q`.
Then some gerb over `K'` is obtained from `S` by change of field along `q` and `φ`. -/
theorem exists_isChangeOfField (S : GroupExtension (Multiplicative X →* Kˣ) E (K ≃ₐ[F] K))
    (ρ : Representation ℤ (K ≃ₐ[F] K) X)
    (q : (K' ≃ₐ[F'] K') →* (K ≃ₐ[F] K)) (φ : K →* K')
    (hinj : Function.Injective (Units.map φ))
    (hφ : ∀ σ a, φ (q σ a) = σ (φ a))
    (hS : ∀ e d, S.conjAct e d = ρ.diagonalizablePointsAction (S.rightHom e) d) :
    ∃ (E' : Type (max u v)) (_ : Group E')
      (S' : GroupExtension (Multiplicative X →* K'ˣ) E' (K' ≃ₐ[F'] K'))
      (j : S.pullbackSubgroup q →* E'), IsChangeOfField S ρ S' q φ j := by
  let := MulAut.applyMulDistribMulAction (M := Multiplicative X →* Kˣ)
  let := MulAut.applyMulDistribMulAction (M := Multiplicative X →* K'ˣ)
  let := MulDistribMulAction.compHom (Multiplicative X →* Kˣ) ρ.diagonalizablePointsAction
  let := MulDistribMulAction.compHom (Multiplicative X →* K'ˣ)
    (Representation.diagonalizablePointsAction (ρ.comp q))
  obtain ⟨c, j, hr, hi, -⟩ := exists_changeOfField S ρ q φ hinj hφ (inducesAction_iff.2 hS)
  exact ⟨c.Extension, inferInstance, c.groupExtension, j, hφ, hr, hi,
    inducesAction_iff.1 c.inducesAction_groupExtension⟩

end GroupExtension
