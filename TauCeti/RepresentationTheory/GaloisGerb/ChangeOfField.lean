/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GroupAlgebra.Galois.Descent
public import TauCeti.GroupTheory.GroupExtension.FactorSetOfSection
import TauCeti.GroupTheory.GroupExtension.KernelMap.Range

/-!
# Change of field for a gerb with diagonalizable band

`GroupExtension.exists_changeOfField` realizes the change of field by a factor set.
For a compatible map of automorphism groups and an injection on units, the pullback of
a gerb inducing the diagonalizable action embeds in the new gerb. Its image and the new
band generate the extension and intersect in the image of the old band.

## References

* R. Kottwitz, *B(G) for all local and global fields*, §2.10, p. 10.
* The map of extensions is `TauCeti.GroupExtension.toFactorSetMapHom`.
-/

public section

open scoped Pointwise
open TauCeti.GroupExtension

namespace GroupExtension

variable {F K F' K' X E : Type*} [CommSemiring F] [CommSemiring K] [Algebra F K]
  [CommSemiring F'] [CommSemiring K'] [Algebra F' K'] [AddCommGroup X] [Group E]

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

end GroupExtension
