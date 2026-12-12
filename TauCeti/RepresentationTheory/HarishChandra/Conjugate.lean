/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.Unique
public import TauCeti.RepresentationTheory.HarishChandra.Basic
public import TauCeti.RepresentationTheory.Induction.InnerConjugation

/-!
# Harish-Chandra induction and restriction for conjugate parabolic subgroups

Let `P` be a subgroup of a group `G` and `π : P →* L` a surjective homomorphism, as in
`TauCeti/RepresentationTheory/HarishChandra/Basic.lean`; the motivating case is a parabolic
subgroup `P = L ⋉ U` of a finite reductive group with its projection onto a Levi factor. For
`s : G`, the conjugate subgroup `sPs⁻¹` carries the conjugate projection

`sPs⁻¹ →* L`, `x ↦ π (s⁻¹xs)`,

whose kernel is `sUs⁻¹`. This file shows that Harish-Chandra induction and restriction do not
change when `(P, π)` is replaced by this conjugate datum:

* `R^G_{L⊂sPs⁻¹} ≅ R^G_{L⊂P}`, by `⟦g ⊗ₜ m⟧ ↦ ⟦s⁻¹ * g ⊗ₜ m⟧` in Mathlib's convention for induced
  representations;
* `*R^G_{L⊂sPs⁻¹} ≅ *R^G_{L⊂P}`, sending a vector `v` fixed by `sUs⁻¹` to the vector `s⁻¹ • v`
  fixed by `U`.

The second isomorphism is the one determined by the first through uniqueness of right adjoints,
so the two are compatible with the adjunctions `R^G_{L⊂P} ⊣ *R^G_{L⊂P}` for `P` and for `sPs⁻¹`.

Here the Levi quotient `L` is an abstract group, so conjugation by `s` is absorbed into the
projection and no transport of representations of `L` appears. For a Levi factor realized as a
subgroup `L` of `G`, the usual form `R^G_{L⊂P} ≅ R^G_{sLs⁻¹⊂sPs⁻¹} ∘ ad_s` differs from the first
isomorphism by transport of structure along `sLs⁻¹ ≃* L`; that form is not stated in this file.

## Main definitions

* `Rep.harishChandraIndConjIso k P π s`: the natural isomorphism `R^G_{L⊂sPs⁻¹} ≅ R^G_{L⊂P}`.
* `Rep.harishChandraResConjIso k P π hπ s`: the natural isomorphism
  `*R^G_{L⊂sPs⁻¹} ≅ *R^G_{L⊂P}`.

## Main statements

* `Rep.harishChandraIndConjIso_hom_app_hom_apply_mk`,
  `Rep.harishChandraIndConjIso_inv_app_hom_apply_mk`: the induction isomorphism on generators.
* `Rep.coe_harishChandraResConjIso_hom_app_hom_apply`,
  `Rep.coe_harishChandraResConjIso_inv_app_hom_apply`: the restriction isomorphism on invariant
  vectors.
* `Rep.harishChandraIndResAdjunction_homEquiv_comp_harishChandraResConjIso_hom_app`: the hom-set
  bijections of the two adjunctions correspond under the two isomorphisms.

## References

* O. Dudas and J. Michel, *Lectures on finite reductive groups and their representations*
  (2015), §9.
* F. Digne and J. Michel, *Representations of Finite Groups of Lie Type*, 2nd ed. (2020), §5.1.
-/

public section

open CategoryTheory TauCeti
open scoped Pointwise

universe w u v v'

namespace TauCeti

/-- For a subgroup `P` of a group `G`, a surjective homomorphism `π : P →* L` and `s : G`, the
conjugate projection `sPs⁻¹ →* L`, `x ↦ π (s⁻¹xs)`, is surjective. -/
theorem surjective_comp_conjSubgroupEquiv {G : Type*} [Group G] {P : Subgroup G} {L : Type*}
    [Group L] {π : P →* L} (hπ : Function.Surjective π) (s : G) :
    Function.Surjective (π.comp (conjSubgroupEquiv s P).toMonoidHom) := by
  rw [MonoidHom.coe_comp, MulEquiv.coe_toMonoidHom]
  exact hπ.comp (conjSubgroupEquiv s P).surjective

end TauCeti

namespace Rep

variable (k : Type u) [CommRing k] {G : Type v} [Group G] (P : Subgroup G)
  {L : Type v'} [Group L] (π : P →* L) (hπ : Function.Surjective π) (s : G)

/-- **Harish-Chandra induction for a conjugate parabolic subgroup.** For `s : G`, Harish-Chandra
induction through `sPs⁻¹` with the conjugate projection `x ↦ π (s⁻¹xs)` is naturally isomorphic to
Harish-Chandra induction through `P` with the projection `π`. -/
noncomputable def harishChandraIndConjIso :
    harishChandraInd.{w} k (MulAut.conj s • P) (π.comp (conjSubgroupEquiv s P).toMonoidHom) ≅
      harishChandraInd.{w} k P π :=
  Functor.isoWhiskerLeft (resFunctor π) (indConjRepIso s P)

/-- The isomorphism `Rep.harishChandraIndConjIso` sends `⟦g ⊗ₜ m⟧` to `⟦s⁻¹ * g ⊗ₜ m⟧`. -/
@[simp↓]
theorem harishChandraIndConjIso_hom_app_hom_apply_mk (M : Rep.{max w u v} k L) (g : G) (m : M) :
    ((harishChandraIndConjIso.{w} k P π s).hom.app M).hom
        (Representation.IndV.mk (MulAut.conj s • P : Subgroup G).subtype
          (res (π.comp (conjSubgroupEquiv s P).toMonoidHom) M).ρ g m) =
      Representation.IndV.mk P.subtype (res π M).ρ (s⁻¹ * g) m :=
  indConjRepIso_hom_app_hom_apply_mk s (res π M) g m

/-- The inverse of `Rep.harishChandraIndConjIso` sends `⟦g ⊗ₜ m⟧` to `⟦s * g ⊗ₜ m⟧`. -/
@[simp↓]
theorem harishChandraIndConjIso_inv_app_hom_apply_mk (M : Rep.{max w u v} k L) (g : G) (m : M) :
    ((harishChandraIndConjIso.{w} k P π s).inv.app M).hom
        (Representation.IndV.mk P.subtype (res π M).ρ g m) =
      Representation.IndV.mk (MulAut.conj s • P : Subgroup G).subtype
        (res (π.comp (conjSubgroupEquiv s P).toMonoidHom) M).ρ (s * g) m :=
  indConjRepIso_inv_app_hom_apply_mk s (res π M) g m

/-- **Harish-Chandra restriction for a conjugate parabolic subgroup.** For `s : G`, Harish-Chandra
restriction through `sPs⁻¹` with the conjugate projection `x ↦ π (s⁻¹xs)` is naturally isomorphic
to Harish-Chandra restriction through `P` with the projection `π`. It is the isomorphism of right
adjoints determined by `Rep.harishChandraIndConjIso`. -/
noncomputable def harishChandraResConjIso :
    harishChandraRes.{w} k (MulAut.conj s • P) (π.comp (conjSubgroupEquiv s P).toMonoidHom)
        (surjective_comp_conjSubgroupEquiv hπ s) ≅
      harishChandraRes.{w} k P π hπ :=
  ((harishChandraIndResAdjunction.{w} k (MulAut.conj s • P)
      (π.comp (conjSubgroupEquiv s P).toMonoidHom)
      (surjective_comp_conjSubgroupEquiv hπ s)).ofNatIsoLeft
    (harishChandraIndConjIso.{w} k P π s)).rightAdjointUniq
      (harishChandraIndResAdjunction.{w} k P π hπ)

/-- **The adjunctions for `P` and for `sPs⁻¹` correspond.** A morphism `f : R^G_{L⊂P}(M) ⟶ N`
corresponds under `Rep.harishChandraIndResAdjunction` for `P` to the composite of
`Rep.harishChandraResConjIso` with the morphism corresponding, under the adjunction for `sPs⁻¹`,
to the composite of `Rep.harishChandraIndConjIso` with `f`. -/
theorem harishChandraIndResAdjunction_homEquiv_comp_harishChandraResConjIso_hom_app
    {M : Rep.{max w u v} k L} {N : Rep.{max w u v} k G}
    (f : (harishChandraInd.{w} k P π).obj M ⟶ N) :
    (harishChandraIndResAdjunction.{w} k (MulAut.conj s • P)
        (π.comp (conjSubgroupEquiv s P).toMonoidHom)
        (surjective_comp_conjSubgroupEquiv hπ s)).homEquiv M N
          ((harishChandraIndConjIso.{w} k P π s).hom.app M ≫ f) ≫
        (harishChandraResConjIso.{w} k P π hπ s).hom.app N =
      (harishChandraIndResAdjunction.{w} k P π hπ).homEquiv M N f := by
  rw [← Adjunction.homEquiv_ofNatIsoLeft_apply, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
    Category.assoc, (harishChandraResConjIso.{w} k P π hπ s).hom.naturality, ← Category.assoc]
  exact congrArg (· ≫ _) (Adjunction.unit_rightAdjointUniq_hom_app _ _ M)

/-- The isomorphism `Rep.harishChandraResConjIso` sends a vector `v` fixed by the kernel of the
conjugate projection to `s⁻¹ • v`. -/
theorem coe_harishChandraResConjIso_hom_app_hom_apply (N : Rep.{max w u v} k G)
    (v : Representation.invariants ((res (MulAut.conj s • P : Subgroup G).subtype N).ρ.comp
      (π.comp (conjSubgroupEquiv s P).toMonoidHom).ker.subtype)) :
    Subtype.val (((harishChandraResConjIso.{w} k P π hπ s).hom.app N).hom v) = N.ρ s⁻¹ v := by
  have h := Adjunction.homEquiv_symm_rightAdjointUniq_hom_app
    ((harishChandraIndResAdjunction.{w} k (MulAut.conj s • P)
      (π.comp (conjSubgroupEquiv s P).toMonoidHom)
      (surjective_comp_conjSubgroupEquiv hπ s)).ofNatIsoLeft
        (harishChandraIndConjIso.{w} k P π s))
    (harishChandraIndResAdjunction.{w} k P π hπ) N
  rw [Equiv.symm_apply_eq, ← Adjunction.homEquiv_symm_id,
    Adjunction.homEquiv_ofNatIsoLeft_symm_apply, Adjunction.homEquiv_symm_id] at h
  rw [harishChandraResConjIso, h]
  refine (coe_harishChandraIndResAdjunction_homEquiv_apply_hom_apply k P π hπ _ _).trans ?_
  refine (congrArg _ (harishChandraIndConjIso_inv_app_hom_apply_mk k P π s
    ((harishChandraRes.{w} k (MulAut.conj s • P) (π.comp (conjSubgroupEquiv s P).toMonoidHom)
      (surjective_comp_conjSubgroupEquiv hπ s)).obj N) 1 v)).trans ?_
  refine (harishChandraIndResAdjunction_counit_app_hom_apply_mk k _ _ _ N (s * 1) v).trans ?_
  rw [mul_one]

/-- The inverse of `Rep.harishChandraResConjIso` sends a vector `v` fixed by the kernel of `π` to
`s • v`. -/
theorem coe_harishChandraResConjIso_inv_app_hom_apply (N : Rep.{max w u v} k G)
    (v : Representation.invariants ((res P.subtype N).ρ.comp π.ker.subtype)) :
    Subtype.val (((harishChandraResConjIso.{w} k P π hπ s).inv.app N).hom v) = N.ρ s v := by
  have h := coe_harishChandraResConjIso_hom_app_hom_apply k P π hπ s N
    (((harishChandraResConjIso.{w} k P π hπ s).inv.app N).hom v)
  have hv := congrArg Subtype.val
    (hom_inv_apply _ _ ((harishChandraResConjIso.{w} k P π hπ s).app N) v)
  exact (N.ρ.self_inv_apply s _).symm.trans (congrArg (N.ρ s) (h.symm.trans hv))

end Rep
