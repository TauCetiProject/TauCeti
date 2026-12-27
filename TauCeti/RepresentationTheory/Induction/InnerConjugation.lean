/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.Conjugate

/-!
# Induction along conjugate homomorphisms

Induction along a group homomorphism depends on the homomorphism only up to conjugation in the
target group, and on the source group only up to a surjection that the homomorphism and the
representation factor through. Precisely, let `φ : G →* H` and `ψ : G' →* H` be group
homomorphisms, `e : G' →* G` a surjective homomorphism and `s` an element of `H` with
`ψ x = s * φ (e x) * s⁻¹` for all `x`. Then for every representation `ρ` of `G`, inducing `ρ ∘ e`
along `ψ` and inducing `ρ` along `φ` give equivalent representations of `H`, by

`⟦h ⊗ₜ a⟧ ↦ ⟦s⁻¹ * h ⊗ₜ a⟧`,

in Mathlib's convention that `h' : H` acts on the induced representation by
`⟦h ⊗ₜ a⟧ ↦ ⟦h * h'⁻¹ ⊗ₜ a⟧`.

The case of a subgroup `K` of `H` and its conjugate `sKs⁻¹`, with `e` the isomorphism
`TauCeti.conjSubgroupEquiv s K : sKs⁻¹ ≃* K`, is the classical statement that the conjugate
representation `{}^s A` of `sKs⁻¹` and the representation `A` of `K` induce the same representation
of `H`. Mackey's formula and Clifford theory use it to pass between the representatives of a double
coset, and it makes parabolic induction independent of the choice of a parabolic subgroup within
its conjugacy class.

## Main definitions

* `Representation.indEquivOfConj`: the equivalence of representations
  `Ind_ψ (ρ ∘ e) ≃ Ind_φ ρ` for `ψ x = s * φ (e x) * s⁻¹` and `e` surjective.
* `Representation.indCongr`: the case `s = 1`, `e` bijective: inducing along homomorphisms, and from
  representations, that an isomorphism of the source groups carries to each other gives equivalent
  representations.
* `Representation.indCompMulEquiv`: inducing along `φ.comp e` for an isomorphism `e` is inducing
  `σ.comp e.symm` along `φ`; in particular induction along an injective homomorphism is induction
  from its range.
* `Rep.indFunctorIsoOfConj`: `Representation.indEquivOfConj` as a natural isomorphism of functors
  `Rep k G ⥤ Rep k H`.
* `TauCeti.indConjRepIso`: for a subgroup `K` of `H` and `s : H`, the natural isomorphism
  `Ind_{sKs⁻¹}^H {}^s A ≅ Ind_K^H A`.

## Main statements

* `Rep.indMap_comp_mkIso_indEquivOfConj_hom`, `Rep.indMap_comp_mkIso_indCongr_hom`: the two
  equivalences are natural in the representation.

## Implementation notes

As in `TauCeti/RepresentationTheory/Induction/Basic.lean`, the generator lemmas of
`Representation.indEquivOfConj`, `Representation.indCongr` and `Representation.indCompMulEquiv` are
stated with the reducible abbreviation `Representation.IndV.mk`, which `simp` unfolds, so they are
not `simp` lemmas and are applied by `rw`. The `Rep` forms of the first are tagged `@[simp↓]`, like
`Rep.indMap_hom_mk` there.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, §7.3.
* C. W. Curtis and I. Reiner, *Methods of Representation Theory, Vol. I*, §10.
-/

public section

open CategoryTheory
open scoped Pointwise

universe t u v v' w

namespace Representation

variable {k G G' H A : Type*} [CommRing k] [Group G] [Group G'] [Group H]
  [AddCommGroup A] [Module k A] {φ : G →* H} {ψ : G' →* H} {e : G' →* G}
  (he : Function.Surjective e) (s : H) (hs : ∀ x, ψ x = s * φ (e x) * s⁻¹)
  {ρ : Representation k G A} {σ : Representation k G' A} (hσ : ∀ x, σ x = ρ (e x))

include he hs hσ in
/-- If `ψ x = s * φ (e x) * s⁻¹` and `e` is surjective, the generator map `a ↦ ⟦s ⊗ₜ a⟧` into
`Ind_ψ σ`, for `σ = ρ ∘ e`, carries the action of `g` on `a` to the induced action of `φ g`. -/
private theorem indV_mk_comp_apply_of_conj (g : G) :
    IndV.mk ψ σ s ∘ₗ ρ g = ind ψ σ (φ g) ∘ₗ IndV.mk ψ σ s :=
  LinearMap.ext fun a ↦ by
    obtain ⟨x, rfl⟩ := he g
    have hx : s⁻¹ * ψ x * s = φ (e x) := by
      rw [hs]
      group
    have h := indV_mk_apply_eq_ind ψ σ x s a
    rw [hx, hσ] at h
    exact h

/-- **Induction along conjugate homomorphisms.** Let `φ : G →* H` and `ψ : G' →* H` be group
homomorphisms with `ψ x = s * φ (e x) * s⁻¹` for a surjective homomorphism `e : G' →* G` and an
element `s : H`, and let `ρ` and `σ` be representations of `G` and `G'` with `σ = ρ ∘ e`. Then the
representation induced from `σ` along `ψ` is equivalent to the representation induced from `ρ` along
`φ`, by `⟦h ⊗ₜ a⟧ ↦ ⟦s⁻¹ * h ⊗ₜ a⟧`. -/
noncomputable def indEquivOfConj : (ind ψ σ).Equiv (ind φ ρ) :=
  .mk (LinearEquiv.ofLinearMap
      (indMapOfConj e (MonoidHom.id H) s hs hσ).toLinearMap
      (IndV.lift φ (τ := ind ψ σ) (IndV.mk ψ σ s) (indV_mk_comp_apply_of_conj he s hs hσ))
      (IndV.hom_ext φ ρ fun h ↦ LinearMap.ext fun a ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, IndV.lift_mk, ind_mk, inv_inv,
          IntertwiningMap.toLinearMap_apply, indMapOfConj_mk, MonoidHom.id_apply,
          inv_mul_cancel_left, LinearMap.id_comp])
      (IndV.hom_ext ψ _ fun h ↦ LinearMap.ext fun a ↦ by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, IntertwiningMap.toLinearMap_apply,
          indMapOfConj_mk, MonoidHom.id_apply, IndV.lift_mk, ind_mk, inv_inv,
          mul_inv_cancel_left, LinearMap.id_comp]))
    (indMapOfConj e (MonoidHom.id H) s hs hσ).isIntertwining'

/-- The equivalence `Representation.indEquivOfConj` is the map `Representation.indMapOfConj` of the
square with the identity of `H`. -/
theorem indEquivOfConj_apply (x : IndV ψ σ) :
    indEquivOfConj he s hs hσ x = indMapOfConj e (MonoidHom.id H) s hs hσ x :=
  (rfl)

/-- The equivalence `Representation.indEquivOfConj` sends `⟦h ⊗ₜ a⟧` to `⟦s⁻¹ * h ⊗ₜ a⟧`. -/
theorem indEquivOfConj_mk (h : H) (a : A) :
    indEquivOfConj he s hs hσ (IndV.mk ψ σ h a) = IndV.mk φ ρ (s⁻¹ * h) a :=
  indMapOfConj_mk e (MonoidHom.id H) s hs hσ h a

/-- The inverse of `Representation.indEquivOfConj` sends `⟦h ⊗ₜ a⟧` to `⟦s * h ⊗ₜ a⟧`. -/
theorem indEquivOfConj_symm_mk (h : H) (a : A) :
    (indEquivOfConj he s hs hσ).symm (IndV.mk φ ρ h a) = IndV.mk ψ σ (s * h) a :=
  (IndV.lift_mk φ (IndV.mk ψ σ s) (indV_mk_comp_apply_of_conj he s hs hσ) h a).trans
    (by rw [ind_mk, inv_inv])

/-- **Induced representations along isomorphic homomorphisms.** If an isomorphism `e : G' ≃* G`
carries `ψ` to `φ` and `σ` to `ρ`, then the representations induced from `σ` along `ψ` and from `ρ`
along `φ` are equivalent, by `⟦h ⊗ₜ a⟧ ↦ ⟦h ⊗ₜ a⟧`. This is `Representation.indEquivOfConj` for
`s = 1`. -/
noncomputable def indCongr (e : G' ≃* G) (hψ : ∀ x, φ (e x) = ψ x) (hσ : ∀ x, ρ (e x) = σ x) :
    (ind ψ σ).Equiv (ind φ ρ) :=
  indEquivOfConj (e := e.toMonoidHom) e.surjective 1 (fun x ↦ by simp [hψ]) fun x ↦ (hσ x).symm

/-- `Representation.indCongr` sends the generator `⟦h ⊗ₜ a⟧` to `⟦h ⊗ₜ a⟧`. -/
theorem indCongr_mk (e : G' ≃* G) (hψ : ∀ x, φ (e x) = ψ x) (hσ : ∀ x, ρ (e x) = σ x) (h : H)
    (a : A) : indCongr e hψ hσ (IndV.mk ψ σ h a) = IndV.mk φ ρ h a :=
  (indEquivOfConj_mk ..).trans (by rw [inv_one, one_mul])

/-- The inverse of `Representation.indCongr` sends the generator `⟦h ⊗ₜ a⟧` to `⟦h ⊗ₜ a⟧`. -/
theorem indCongr_symm_mk (e : G' ≃* G) (hψ : ∀ x, φ (e x) = ψ x) (hσ : ∀ x, ρ (e x) = σ x)
    (h : H) (a : A) : (indCongr e hψ hσ).symm (IndV.mk φ ρ h a) = IndV.mk ψ σ h a :=
  (indEquivOfConj_symm_mk ..).trans (by rw [one_mul])

variable (φ) in
/-- **Induction along a homomorphism precomposed with an isomorphism.** For `e : G' ≃* G`,
inducing a representation `σ` of `G'` along `φ.comp e` is inducing `σ.comp e.symm` along `φ`, by
`⟦h ⊗ₜ a⟧ ↦ ⟦h ⊗ₜ a⟧`. In particular, induction along an injective homomorphism is induction from
its range. -/
noncomputable def indCompMulEquiv (e : G' ≃* G) (σ : Representation k G' A) :
    (ind (φ.comp e.toMonoidHom) σ).Equiv (ind φ (σ.comp e.symm.toMonoidHom)) :=
  indCongr e (fun _ ↦ by simp) fun _ ↦ by simp

/-- `Representation.indCompMulEquiv` sends the generator `⟦h ⊗ₜ a⟧` to `⟦h ⊗ₜ a⟧`. -/
theorem indCompMulEquiv_mk (e : G' ≃* G) (σ : Representation k G' A) (h : H) (a : A) :
    indCompMulEquiv φ e σ (IndV.mk (φ.comp e.toMonoidHom) σ h a) =
      IndV.mk φ (σ.comp e.symm.toMonoidHom) h a :=
  indCongr_mk ..

/-- The inverse of `Representation.indCompMulEquiv` sends the generator `⟦h ⊗ₜ a⟧` to
`⟦h ⊗ₜ a⟧`. -/
theorem indCompMulEquiv_symm_mk (e : G' ≃* G) (σ : Representation k G' A) (h : H) (a : A) :
    (indCompMulEquiv φ e σ).symm (IndV.mk φ (σ.comp e.symm.toMonoidHom) h a) =
      IndV.mk (φ.comp e.toMonoidHom) σ h a :=
  indCongr_symm_mk ..

end Representation

namespace Rep

variable {k : Type u} [CommRing k] {G : Type v} {G' : Type v'} {H : Type w} [Group G] [Group G']
  [Group H] {φ : G →* H} {ψ : G' →* H} {e : G' →* G} (he : Function.Surjective e) (s : H)
  (hs : ∀ x, ψ x = s * φ (e x) * s⁻¹)

variable {A B : Type t} [AddCommGroup A] [Module k A] [AddCommGroup B] [Module k B]
  {ρ : Representation k G A} {ρ' : Representation k G B} {σ : Representation k G' A}
  {σ' : Representation k G' B}

/-- As a morphism, `Representation.indEquivOfConj` is `Representation.indMapOfConj` for the square
with the identity of `H`. -/
private theorem mkIso_indEquivOfConj_hom (hσ : ∀ x, σ x = ρ (e x)) :
    (mkIso (Representation.indEquivOfConj he s hs hσ)).hom =
      ofHom (Representation.indMapOfConj e (MonoidHom.id H) s hs hσ) :=
  hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext
    (Representation.indEquivOfConj_apply he s hs hσ)))

/-- `Representation.indEquivOfConj` is natural in the representation: it commutes with the
morphisms induced from `f` and `g` if `f` and `g` have the same underlying function. -/
theorem indMap_comp_mkIso_indEquivOfConj_hom (hσ : ∀ x, σ x = ρ (e x)) (hσ' : ∀ x, σ' x = ρ' (e x))
    (f : of σ ⟶ of σ') (g : of ρ ⟶ of ρ') (hfg : ∀ a, f.hom a = g.hom a) :
    indMap ψ f ≫ (mkIso (Representation.indEquivOfConj he s hs hσ')).hom =
      (mkIso (Representation.indEquivOfConj he s hs hσ)).hom ≫
        indMap (A := of ρ) (B := of ρ') φ g := by
  rw [mkIso_indEquivOfConj_hom, mkIso_indEquivOfConj_hom, ← resMap_id (indMap φ g)]
  exact indMap_comp_ofHom_indMapOfConj e (MonoidHom.id H) s hs hσ hσ' f g hfg

/-- `Representation.indCongr` is natural in the representation: it commutes with the morphisms
induced from `f` and `g` if `f` and `g` have the same underlying function. -/
theorem indMap_comp_mkIso_indCongr_hom (e : G' ≃* G) (hψ : ∀ x, φ (e x) = ψ x)
    (hσ : ∀ x, ρ (e x) = σ x) (hσ' : ∀ x, ρ' (e x) = σ' x) (f : of σ ⟶ of σ') (g : of ρ ⟶ of ρ')
    (hfg : ∀ a, f.hom a = g.hom a) :
    indMap ψ f ≫ (mkIso (Representation.indCongr e hψ hσ')).hom =
      (mkIso (Representation.indCongr e hψ hσ)).hom ≫ indMap (A := of ρ) (B := of ρ') φ g :=
  indMap_comp_mkIso_indEquivOfConj_hom _ _ _ _ _ f g hfg

/-- **Induction along conjugate homomorphisms, functorially.** For group homomorphisms
`φ : G →* H` and `ψ : G' →* H` with `ψ x = s * φ (e x) * s⁻¹` for a surjective homomorphism
`e : G' →* G`, restricting along `e` and then inducing along `ψ` is naturally isomorphic to
inducing along `φ`. -/
noncomputable def indFunctorIsoOfConj : resFunctor e ⋙ indFunctor k ψ ≅ indFunctor.{t} k φ :=
  NatIso.ofComponents
      (fun A ↦ mkIso (Representation.indEquivOfConj he s hs (ρ := A.ρ) fun _ ↦ rfl))
    fun f ↦ indMap_comp_mkIso_indEquivOfConj_hom he s hs _ _ (resMap e f) f (resMap_hom_apply e f)

/-- The isomorphism `Rep.indFunctorIsoOfConj` sends `⟦h ⊗ₜ a⟧` to `⟦s⁻¹ * h ⊗ₜ a⟧`. -/
@[simp↓]
theorem indFunctorIsoOfConj_hom_app_hom_apply_mk (A : Rep.{t} k G) (h : H) (a : A) :
    ((indFunctorIsoOfConj he s hs).hom.app A).hom
        (Representation.IndV.mk ψ (A.ρ.comp e) h a) =
      Representation.IndV.mk φ A.ρ (s⁻¹ * h) a :=
  Representation.indEquivOfConj_mk he s hs (fun _ ↦ rfl) h a

/-- The inverse of `Rep.indFunctorIsoOfConj` sends `⟦h ⊗ₜ a⟧` to `⟦s * h ⊗ₜ a⟧`. -/
@[simp↓]
theorem indFunctorIsoOfConj_inv_app_hom_apply_mk (A : Rep.{t} k G) (h : H) (a : A) :
    ((indFunctorIsoOfConj he s hs).inv.app A).hom (Representation.IndV.mk φ A.ρ h a) =
      Representation.IndV.mk ψ (A.ρ.comp e) (s * h) a :=
  Representation.indEquivOfConj_symm_mk he s hs (fun _ ↦ rfl) h a

end Rep

namespace TauCeti

variable {k : Type u} [CommRing k] {H : Type w} [Group H]

/-- **Induction from a conjugate subgroup.** For a subgroup `K` of `H` and `s : H`, inducing the
conjugate representation `{}^s A` from `sKs⁻¹` to `H` is naturally isomorphic to inducing `A`
from `K` to `H`, by `⟦h ⊗ₜ a⟧ ↦ ⟦s⁻¹ * h ⊗ₜ a⟧`. -/
noncomputable def indConjRepIso (s : H) (K : Subgroup H) :
    conjRepFunctor s K ⋙ Rep.indFunctor k (MulAut.conj s • K : Subgroup H).subtype ≅
      Rep.indFunctor.{t} k K.subtype :=
  Rep.indFunctorIsoOfConj (conjSubgroupEquiv s K).surjective s fun x ↦ by
    rw [MulEquiv.coe_toMonoidHom, Subgroup.subtype_apply, Subgroup.subtype_apply,
      coe_conjSubgroupEquiv_apply]
    group

/-- The isomorphism `TauCeti.indConjRepIso` sends `⟦h ⊗ₜ a⟧` to `⟦s⁻¹ * h ⊗ₜ a⟧`. -/
@[simp↓]
theorem indConjRepIso_hom_app_hom_apply_mk (s : H) {K : Subgroup H} (A : Rep.{t} k K) (h : H)
    (a : A) :
    ((indConjRepIso s K).hom.app A).hom
        (Representation.IndV.mk (MulAut.conj s • K : Subgroup H).subtype (conjRep s A).ρ h a) =
      Representation.IndV.mk K.subtype A.ρ (s⁻¹ * h) a :=
  Rep.indFunctorIsoOfConj_hom_app_hom_apply_mk _ s _ A h a

/-- The inverse of `TauCeti.indConjRepIso` sends `⟦h ⊗ₜ a⟧` to `⟦s * h ⊗ₜ a⟧`. -/
@[simp↓]
theorem indConjRepIso_inv_app_hom_apply_mk (s : H) {K : Subgroup H} (A : Rep.{t} k K) (h : H)
    (a : A) :
    ((indConjRepIso s K).inv.app A).hom (Representation.IndV.mk K.subtype A.ρ h a) =
      Representation.IndV.mk (MulAut.conj s • K : Subgroup H).subtype (conjRep s A).ρ (s * h) a :=
  Rep.indFunctorIsoOfConj_inv_app_hom_apply_mk _ s _ A h a

end TauCeti
