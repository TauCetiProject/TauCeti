/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.Conjugate
public import TauCeti.RepresentationTheory.Rep.DirectSum.Basic
import Mathlib.Tactic.Group
import TauCeti.RepresentationTheory.EquivariantExtension

/-!
# The Mackey decomposition along a homomorphism

Let `H` be a subgroup of `G`, let `A` be a representation of `H` and let `f : L →* G` be a
homomorphism of groups, not necessarily injective. The restriction of `Ind_H^G A` along `f`
decomposes over the double cosets `f(L) \ G / H`: the double coset of `s` contributes

`Ind_{f⁻¹(sHs⁻¹)}^L A_s`, where `l` acts on `A_s = A` through `s⁻¹ f(l) s ∈ H`.

The representatives `s` of the double cosets are arbitrary. No finiteness is assumed. For the
inclusion `f` of a subgroup `K`, the summand at `s` is induced from `K ⊓ sHs⁻¹`
(`MonoidHom.mackeyComap_subtype`), and `Rep.mackeyDecomposition` is deduced from this case.

The summand at each `s : G`, not only at a chosen representative, is a direct summand: the
inclusion `⟦l ⊗ₜ a⟧ ↦ ⟦s⁻¹ f(l) ⊗ₜ a⟧` has the equivariant retraction `⟦h s⁻¹ f(l) ⊗ₜ a⟧ ↦
⟦l ⊗ₜ h⁻¹ a⟧`, which is zero on the generators `⟦g ⊗ₜ a⟧` with `g⁻¹` in another double coset.
The decomposition follows from these two maps.

## Main definitions

* `f.mackeyComap s H`: the subgroup `f⁻¹(sHs⁻¹)` of `L`, with the homomorphism
  `f.mackeyComapToH s H`, `l ↦ s⁻¹ f(l) s`, to `H`.
* `Rep.mackeyComapSummand`: the summand attached to `s`.
* `Rep.mackeyComapInclusion`, `Rep.mackeyComapRetraction`: its inclusion into `Res_f (Ind_H^G A)`
  and the retraction onto it. `Rep.mackeyComapInclusionNatTrans` and
  `Rep.mackeyComapRetractionNatTrans` are the two as natural transformations.
* `Rep.mackeyComapDecomposition`: **the Mackey decomposition along `f`**, and
  `Rep.mackeyComapDecompositionNatIso`: the decomposition as a natural isomorphism.

## Main results

* `Rep.mackeyComapInclusion_mackeyComapRetraction`,
  `Rep.mackeyComapInclusion_mackeyComapRetraction_of_ne`: the composites of inclusions and
  retractions, for one double coset and for two different ones.
* `Rep.mackeyComapDecomposition_inv_hom_apply_lof`,
  `Rep.mackeyComapDecomposition_hom_hom_apply`: the decomposition is given by the inclusions and
  the retractions.

## References

* J.-P. Serre, *Linear Representations of Finite Groups*, Section 7.3, for a subgroup.
* C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, Section 10.
-/

public section

open CategoryTheory DirectSum Representation
open scoped Pointwise

namespace MonoidHom

variable {G L : Type*} [Group G] [Group L]

/-- The preimage `f⁻¹(sHs⁻¹)` of a conjugate of `H` under a homomorphism `f : L →* G`. It is the
subgroup of `L` that carries the summand of `s` in the Mackey decomposition along `f`. -/
def mackeyComap (f : L →* G) (s : G) (H : Subgroup G) : Subgroup L :=
  (MulAut.conj s • H).comap f

variable {f : L →* G} {s : G} {H : Subgroup G}

@[simp]
theorem mem_mackeyComap_iff {l : L} : l ∈ mackeyComap f s H ↔ s⁻¹ * f l * s ∈ H := by
  simp [mackeyComap, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv]

/-- For the inclusion of a subgroup `K`, the preimage of `sHs⁻¹` is the Mackey subgroup
`K ⊓ sHs⁻¹`, read inside `K`. -/
theorem mackeyComap_subtype (s : G) (H K : Subgroup G) :
    mackeyComap K.subtype s H = (TauCeti.mackeySubgroup s H K).subgroupOf K := by
  ext x
  simp [Subgroup.mem_subgroupOf]

variable (f s H) in
/-- The homomorphism `f⁻¹(sHs⁻¹) →* H`, `l ↦ s⁻¹ f(l) s`. -/
def mackeyComapToH : mackeyComap f s H →* H :=
  (TauCeti.conjSubgroupEquiv s H).toMonoidHom.comp (f.subgroupComap (MulAut.conj s • H))

@[simp]
theorem coe_mackeyComapToH_apply (l : mackeyComap f s H) :
    (mackeyComapToH f s H l : G) = s⁻¹ * f l * s :=
  -- `mackeyComap f s H` is `(MulAut.conj s • H).comap f` by definition, so `l` is in the domain of
  -- `f.subgroupComap`, which applies `f`.
  TauCeti.coe_conjSubgroupEquiv_apply s H (f.subgroupComap (MulAut.conj s • H) l)

end MonoidHom

namespace Rep

universe u v w

variable {k : Type u} {G L : Type v} [CommRing k] [Group G] [Group L] {H : Subgroup G}
  (f : L →* G)

/-- **The Mackey summand along `f`** attached to `s : G`: the representation `A` of `H`, pulled back
to `f⁻¹(sHs⁻¹)` along `l ↦ s⁻¹ f(l) s` and induced up to `L`. -/
noncomputable abbrev mackeyComapSummand (s : G) (A : Rep.{w} k H) : Rep.{max u v w} k L :=
  ind (f.mackeyComap s H).subtype (res (f.mackeyComapToH s H) A)

/-- The homomorphisms `f` and `l ↦ s⁻¹ f(l) s` form a square that commutes up to conjugation by `s`,
as `Representation.indMapOfConj` needs. -/
private theorem apply_subtype_eq_conj (s : G) (m : f.mackeyComap s H) :
    f ((f.mackeyComap s H).subtype m) =
      s * H.subtype (f.mackeyComapToH s H m) * s⁻¹ := by
  rw [Subgroup.subtype_apply, Subgroup.subtype_apply, MonoidHom.coe_mackeyComapToH_apply]
  group

/-- The inclusion of the summand of `s` into the restriction of `Ind_H^G A` along `f`,
`⟦l ⊗ₜ a⟧ ↦ ⟦s⁻¹ f(l) ⊗ₜ a⟧` (`Rep.mackeyComapInclusion_hom_apply_mk`). -/
noncomputable def mackeyComapInclusion (s : G) (A : Rep.{w} k H) :
    mackeyComapSummand f s A ⟶ res f (ind H.subtype A) :=
  ofHom (indMapOfConj (f.mackeyComapToH s H) f s (apply_subtype_eq_conj f s) fun _ ↦ rfl)

-- The evaluation lemmas on generators are tagged `simp↓`: `simp` unfolds `IndV.mk`, so it has to
-- apply them before it simplifies the argument.
/-- The inclusion of the summand of `s` on generators: `⟦l ⊗ₜ a⟧ ↦ ⟦s⁻¹ f(l) ⊗ₜ a⟧`. -/
@[simp↓]
theorem mackeyComapInclusion_hom_apply_mk (s : G) (A : Rep.{w} k H) (l : L) (a : A) :
    (mackeyComapInclusion f s A).hom
        (IndV.mk (f.mackeyComap s H).subtype (A.ρ.comp (f.mackeyComapToH s H))
          l a) =
      IndV.mk H.subtype A.ρ (s⁻¹ * f l) a :=
  indMapOfConj_mk ..

/-- The generator maps of the summand of `s` have an extension to `G` that is equivariant for the
action `h • T = T ∘ A.ρ h⁻¹` of `H`, along `l ↦ s⁻¹ f(l)`. -/
private theorem cosetCompatible_mk (s : G) (A : Rep.{w} k H) :
    (linHom A.ρ (Representation.trivial k H (mackeyComapSummand f s A))).CosetCompatible H.subtype
      (fun l ↦ s⁻¹ * f l) ⊥ (IndV.mk _ (A.ρ.comp (f.mackeyComapToH s H))) := by
  refine (cosetCompatible_iff ..).mpr fun h l l' e ↦ LinearMap.ext fun a ↦ ?_
  rw [Subgroup.mem_bot, mul_assoc, inv_mul_eq_one, Subgroup.subtype_apply] at e
  -- The element `l l'⁻¹` of the inducing subgroup is sent to `h`.
  have e' : s⁻¹ * f (l * l'⁻¹) * s = h := by
    rw [map_mul, map_inv, ← mul_assoc, e]
    group
  have hm : l * l'⁻¹ ∈ f.mackeyComap s H :=
    MonoidHom.mem_mackeyComap_iff.mpr (e' ▸ h.property)
  have hh : f.mackeyComapToH s H ⟨_, hm⟩ = h :=
    Subtype.ext ((MonoidHom.coe_mackeyComapToH_apply _).trans e')
  have key := IndV.mk_map_mul (f.mackeyComap s H).subtype
    (A.ρ.comp (f.mackeyComapToH s H)) ⟨_, hm⟩ l' a
  rw [MonoidHom.comp_apply, MonoidHom.map_inv, hh, Subgroup.subtype_apply,
    inv_mul_cancel_right] at key
  simpa using key.symm

/-- The retraction onto the summand of `s` on the generators `⟦g ⊗ₜ a⟧`: it is `a ↦ ⟦l ⊗ₜ h⁻¹ a⟧`
if `g = h s⁻¹ f(l)` (`Rep.retractionFamily_mul`), and `0` if `g` has no such factorization. -/
private noncomputable def retractionFamily (s : G) (A : Rep.{w} k H) :
    G → A →ₗ[k] mackeyComapSummand f s A :=
  (linHom A.ρ (Representation.trivial k H (mackeyComapSummand f s A))).cosetExtension H.subtype
    (fun l ↦ s⁻¹ * f l) ⊥ (IndV.mk _ (A.ρ.comp (f.mackeyComapToH s H)))

private theorem retractionFamily_mul (s : G) (A : Rep.{w} k H) (h : H) (l : L) :
    retractionFamily f s A (h * s⁻¹ * f l) =
      IndV.mk _ (A.ρ.comp (f.mackeyComapToH s H)) l ∘ₗ A.ρ h⁻¹ := by
  rw [mul_assoc]
  exact (cosetExtension_mul_map _ H.subtype _ ⊥ _ (cosetCompatible_mk f s A) h l).trans
    (LinearMap.ext fun a ↦ by simp)

private theorem retractionFamily_of_notMem {s : G} (A : Rep.{w} k H) {g : G}
    (hg : ¬∃ p : H × L, p.1 * s⁻¹ * f p.2 = g) : retractionFamily f s A g = 0 := by
  refine cosetExtension_eq_zero_of_not_exists _ _ _ _ _ fun ⟨h, l, e⟩ ↦ hg ⟨(h, l), ?_⟩
  rwa [QuotientGroup.eq, Subgroup.mem_bot, inv_mul_eq_one, Subgroup.subtype_apply,
    ← mul_assoc] at e

private theorem retractionFamily_compat (s : G) (A : Rep.{w} k H) (h : H) (g : G) :
    retractionFamily f s A (H.subtype h * g) ∘ₗ A.ρ h = retractionFamily f s A g := by
  rw [retractionFamily, cosetExtension_mul_left _ _ _ _ _ (cosetCompatible_mk f s A)]
  exact LinearMap.ext fun a ↦ by simp

/-- The retraction onto the summand of `s`, as a linear map. -/
private noncomputable def retractionLinear (s : G) (A : Rep.{w} k H) :
    IndV H.subtype A.ρ →ₗ[k] mackeyComapSummand f s A :=
  IndV.liftOfFamily H.subtype (retractionFamily f s A) (retractionFamily_compat f s A)

private theorem retractionLinear_comp (s : G) (A : Rep.{w} k H) (l : L) :
    retractionLinear f s A ∘ₗ ((Representation.ind H.subtype A.ρ).comp f) l =
      (mackeyComapSummand f s A).ρ l ∘ₗ retractionLinear f s A := by
  refine IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun a ↦ ?_
  refine (congrArg (retractionLinear f s A) (ind_mk H.subtype A.ρ (f l) g a)).trans
    ((IndV.liftOfFamily_mk _ _ (retractionFamily_compat f s A) _ a).trans
      (Eq.trans ?_ (congrArg ((mackeyComapSummand f s A).ρ l)
        (IndV.liftOfFamily_mk _ _ (retractionFamily_compat f s A) g a)).symm))
  by_cases hg : ∃ p : H × L, p.1 * s⁻¹ * f p.2 = g
  · obtain ⟨⟨h', l'⟩, rfl⟩ := hg
    rw [mul_assoc _ (f l'), ← map_inv, ← map_mul, retractionFamily_mul, retractionFamily_mul]
    exact (ind_mk _ _ l l' _).symm
  · rw [retractionFamily_of_notMem f A hg, retractionFamily_of_notMem f A]
    · simp
    rintro ⟨⟨h', l'⟩, e⟩
    exact hg ⟨(h', l' * l), by rw [map_mul, ← mul_assoc, e, inv_mul_cancel_right]⟩

/-- The retraction of the restriction of `Ind_H^G A` along `f` onto the summand of `s`. It sends
`⟦h s⁻¹ f(l) ⊗ₜ a⟧` to `⟦l ⊗ₜ h⁻¹ a⟧` (`Rep.mackeyComapRetraction_hom_apply_mk`) and the other
generators to `0` (`Rep.mackeyComapRetraction_hom_apply_mk_of_ne`). -/
noncomputable def mackeyComapRetraction (s : G) (A : Rep.{w} k H) :
    res f (ind H.subtype A) ⟶ mackeyComapSummand f s A :=
  ofHom ⟨retractionLinear f s A, retractionLinear_comp f s A⟩

/-- The retraction onto the summand of `s` sends `⟦h s⁻¹ f(l) ⊗ₜ a⟧` to `⟦l ⊗ₜ h⁻¹ a⟧`. -/
@[simp↓]
theorem mackeyComapRetraction_hom_apply_mk (s : G) (A : Rep.{w} k H) (h : H) (l : L) (a : A) :
    (mackeyComapRetraction f s A).hom (IndV.mk H.subtype A.ρ (h * s⁻¹ * f l) a) =
      IndV.mk (f.mackeyComap s H).subtype (A.ρ.comp (f.mackeyComapToH s H)) l
        (A.ρ h⁻¹ a) :=
  (IndV.liftOfFamily_mk _ _ (retractionFamily_compat f s A) _ a).trans
    (LinearMap.congr_fun (retractionFamily_mul f s A h l) a)

/-- The retraction onto the summand of `s` is zero on `⟦g ⊗ₜ a⟧` if `g` has no factorization
`h s⁻¹ f(l)`. -/
private theorem mackeyComapRetraction_hom_apply_mk_of_notMem (s : G) (A : Rep.{w} k H) {g : G}
    (hg : ¬∃ p : H × L, p.1 * s⁻¹ * f p.2 = g) (a : A) :
    (mackeyComapRetraction f s A).hom (IndV.mk H.subtype A.ρ g a) = 0 :=
  (IndV.liftOfFamily_mk _ _ (retractionFamily_compat f s A) _ a).trans
    (by rw [retractionFamily_of_notMem f A hg, LinearMap.zero_apply])

/-- The retraction onto the summand of `s` is zero on `⟦g ⊗ₜ a⟧` if `g⁻¹` and `s` lie in different
double cosets. -/
theorem mackeyComapRetraction_hom_apply_mk_of_ne (s : G) (A : Rep.{w} k H) {g : G}
    (hg : DoubleCoset.mk f.range H g⁻¹ ≠ DoubleCoset.mk f.range H s) (a : A) :
    (mackeyComapRetraction f s A).hom (IndV.mk H.subtype A.ρ g a) = 0 := by
  refine mackeyComapRetraction_hom_apply_mk_of_notMem f s A ?_ a
  rintro ⟨⟨h, l⟩, rfl⟩
  exact hg (DoubleCoset.eq.mpr
    ⟨f l, ⟨l, rfl⟩, h, h.property, by simp [mul_assoc]⟩)

/-- The summand of `s` is a direct summand. -/
@[reassoc (attr := simp)]
theorem mackeyComapInclusion_mackeyComapRetraction (s : G) (A : Rep.{w} k H) :
    mackeyComapInclusion f s A ≫ mackeyComapRetraction f s A = 𝟙 _ := by
  refine ind_hom_ext fun l a ↦ ?_
  have h := mackeyComapRetraction_hom_apply_mk f s A 1 l a
  rw [Subgroup.coe_one, one_mul, inv_one, map_one, one_apply_eq_self] at h
  rw [hom_comp, IntertwiningMap.comp_apply, mackeyComapInclusion_hom_apply_mk, h, hom_id,
    IntertwiningMap.id_apply]

/-- The retraction onto the summand of `t` kills the summand of `s` if `s` and `t` lie in different
double cosets. -/
@[reassoc]
theorem mackeyComapInclusion_mackeyComapRetraction_of_ne {s t : G}
    (hst : DoubleCoset.mk f.range H s ≠ DoubleCoset.mk f.range H t) (A : Rep.{w} k H) :
    mackeyComapInclusion f s A ≫ mackeyComapRetraction f t A = 0 := by
  refine ind_hom_ext fun l a ↦ ?_
  rw [hom_comp, IntertwiningMap.comp_apply, mackeyComapInclusion_hom_apply_mk, zero_hom,
    IntertwiningMap.coe_zero, Pi.zero_apply]
  refine mackeyComapRetraction_hom_apply_mk_of_ne f t A (fun h ↦ hst (Eq.trans ?_ h)) a
  exact DoubleCoset.eq.mpr ⟨(f l)⁻¹, ⟨l⁻¹, map_inv f l⟩, 1, H.one_mem, by simp⟩

/-- The inclusion of the summand of `s` is injective, for every `s`. -/
theorem mackeyComapInclusion_injective (s : G) (A : Rep.{w} k H) :
    Function.Injective (mackeyComapInclusion f s A).hom :=
  Function.LeftInverse.injective (g := (mackeyComapRetraction f s A).hom) fun x ↦ by
    rw [← IntertwiningMap.comp_apply, ← hom_comp, mackeyComapInclusion_mackeyComapRetraction,
      hom_id, IntertwiningMap.id_apply]

variable (k H) in
/-- The Mackey summand of `s` along `f`, as a functor of the representation of `H`. -/
noncomputable abbrev mackeyComapSummandFunctor (s : G) :
    Rep.{w} k H ⥤ Rep.{max u v w} k L :=
  resFunctor (f.mackeyComapToH s H) ⋙ indFunctor k (f.mackeyComap s H).subtype

variable (k H) in
/-- The inclusion of the summand of `s` is natural in the representation of `H`. -/
noncomputable def mackeyComapInclusionNatTrans (s : G) :
    mackeyComapSummandFunctor.{u, v, w} k (H := H) f s ⟶ indFunctor k H.subtype ⋙ resFunctor f where
  app A := mackeyComapInclusion f s A
  naturality _ _ φ :=
    indMap_comp_ofHom_indMapOfConj _ f s (apply_subtype_eq_conj f s) (fun _ ↦ rfl) (fun _ ↦ rfl)
      (resMap _ φ) φ (resMap_hom_apply _ φ)

@[simp]
theorem mackeyComapInclusionNatTrans_app (s : G) (A : Rep.{w} k H) :
    (mackeyComapInclusionNatTrans k H f s).app A = mackeyComapInclusion f s A :=
  (rfl)

variable (k H) in
/-- The retraction onto the summand of `s` is natural in the representation of `H`. -/
noncomputable def mackeyComapRetractionNatTrans (s : G) :
    indFunctor k H.subtype ⋙ resFunctor f ⟶ mackeyComapSummandFunctor.{u, v, w} k (H := H) f s where
  app A := mackeyComapRetraction f s A
  naturality A B φ := by
    refine res_ind_hom_ext fun g a ↦ ?_
    simp only [hom_comp, IntertwiningMap.comp_apply, Functor.comp_map, indFunctor_map]
    rw [resMap_hom_apply, indMap_hom_mk]
    by_cases hg : ∃ p : H × L, p.1 * s⁻¹ * f p.2 = g
    · obtain ⟨⟨h, l⟩, rfl⟩ := hg
      rw [mackeyComapRetraction_hom_apply_mk, mackeyComapRetraction_hom_apply_mk, indMap_hom_mk,
        resMap_hom_apply, hom_comm_apply]
    · rw [mackeyComapRetraction_hom_apply_mk_of_notMem f s A hg,
        mackeyComapRetraction_hom_apply_mk_of_notMem f s B hg, map_zero]

@[simp]
theorem mackeyComapRetractionNatTrans_app (s : G) (A : Rep.{w} k H) :
    (mackeyComapRetractionNatTrans k H f s).app A = mackeyComapRetraction f s A :=
  (rfl)

section Decomposition

variable {ι : Type v} (r : ι → G)

/-- The direct sum of the Mackey summands along `f` of a family of elements `r i : G`. -/
noncomputable abbrev mackeyComapDirectSum (A : Rep.{w} k H) : Rep.{max u v w} k L :=
  of (directSum fun i ↦ (mackeyComapSummand f (r i) A).ρ)

variable [DecidableEq ι]

/-- The sum of the inclusions of the summands. -/
private noncomputable def sumToInd (A : Rep.{w} k H) :
    mackeyComapDirectSum f r A ⟶ res f (ind H.subtype A) :=
  ofHom (IntertwiningMap.directSumToModule fun i ↦ (mackeyComapInclusion f (r i) A).hom)

private theorem sumToInd_lof (A : Rep.{w} k H) (i : ι) (x : mackeyComapSummand f (r i) A) :
    (sumToInd f r A).hom (DirectSum.lof k ι (fun i ↦ mackeyComapSummand f (r i) A) i x) =
      (mackeyComapInclusion f (r i) A).hom x := by
  rw [sumToInd, hom_ofHom]
  exact IntertwiningMap.directSumToModule_lof
    (fun i ↦ (mackeyComapInclusion f (r i) A).hom) i x

variable {r}

private theorem retraction_sumToInd
    (hr : Function.Injective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) (i : ι)
    (x : mackeyComapDirectSum f r A) :
    (mackeyComapRetraction f (r i) A).hom ((sumToInd f r A).hom x) = x i := by
  let M (i : ι) : Type (max u v w) := mackeyComapSummand f (r i) A
  have h : (mackeyComapRetraction f (r i) A).hom.toLinearMap ∘ₗ (sumToInd f r A).hom.toLinearMap =
      DirectSum.component k ι M i := by
    refine DirectSum.linearMap_ext k fun j ↦ LinearMap.ext fun y ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      IntertwiningMap.toLinearMap_apply, IntertwiningMap.toLinearMap_apply, sumToInd_lof,
      ← IntertwiningMap.comp_apply, ← hom_comp]
    by_cases hj : j = i
    · subst hj
      rw [mackeyComapInclusion_mackeyComapRetraction, DirectSum.component.lof_self]
      exact id_apply _ y
    · rw [mackeyComapInclusion_mackeyComapRetraction_of_ne f (hr.ne hj), DirectSum.component.of,
        dite_eq_right hj, zero_hom, IntertwiningMap.coe_zero, Pi.zero_apply]
  exact LinearMap.congr_fun h x

private theorem sumToInd_bijective
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) :
    Function.Bijective (sumToInd f r A).hom := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ DFinsupp.ext fun i ↦ ?_, ?_⟩
  · exact (retraction_sumToInd f hr.injective A i x).symm.trans
      ((congrArg _ hx).trans ((map_zero _).trans
        (DirectSum.zero_apply (β := fun i ↦ mackeyComapSummand f (r i) A) i).symm))
  · refine IndV.surjective_of_forall_exists_eq_mk (sumToInd f r A).hom.toLinearMap fun g a ↦ ?_
    obtain ⟨i, hi⟩ := hr.surjective (DoubleCoset.mk f.range H g⁻¹)
    obtain ⟨_, ⟨l, rfl⟩, h, hh, e⟩ := DoubleCoset.eq.mp hi
    -- Here `g = h⁻¹ (r i)⁻¹ f(l)⁻¹`.
    refine ⟨DirectSum.lof k ι (fun i ↦ mackeyComapSummand f (r i) A) i
      (IndV.mk _ (A.ρ.comp (f.mackeyComapToH (r i) H)) l⁻¹ (A.ρ ⟨h, hh⟩ a)), ?_⟩
    refine (sumToInd_lof f r A i _).trans
      ((mackeyComapInclusion_hom_apply_mk f (r i) A _ _).trans ?_)
    have hg : (r i)⁻¹ * f l⁻¹ = H.subtype ⟨h, hh⟩ * g := by
      rw [← inv_inv g, e, Subgroup.subtype_apply, map_inv]
      group
    rw [hg, IndV.mk_map_mul, inv_self_apply]

/-- **The Mackey decomposition along a homomorphism `f : L →* G`.** Let `A` be a representation of
a subgroup `H` of `G` and let `r i` be representatives of the double cosets `f(L) \ G / H`. The
restriction of `Ind_H^G A` along `f` is the direct sum of the representations
`Ind_{f⁻¹(sHs⁻¹)}^L A_s` for `s = r i`, where `l` acts on `A_s = A` through `s⁻¹ f(l) s`. -/
noncomputable def mackeyComapDecomposition
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) :
    res f (ind H.subtype A) ≅ mackeyComapDirectSum f r A :=
  haveI := (ConcreteCategory.isIso_iff_bijective (sumToInd f r A)).mpr (sumToInd_bijective f hr A)
  (asIso (sumToInd f r A)).symm

private theorem mackeyComapDecomposition_inv
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) :
    (mackeyComapDecomposition f hr A).inv = sumToInd f r A := by
  rw [mackeyComapDecomposition, Iso.symm_inv, asIso_hom]

/-- The inverse of the decomposition is the inclusion on each summand. -/
@[simp]
theorem mackeyComapDecomposition_inv_hom_apply_lof
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) (i : ι)
    (x : mackeyComapSummand f (r i) A) :
    (mackeyComapDecomposition f hr A).inv.hom
        (DirectSum.lof k ι (fun i ↦ mackeyComapSummand f (r i) A) i x) =
      (mackeyComapInclusion f (r i) A).hom x := by
  rw [mackeyComapDecomposition_inv, sumToInd_lof]

/-- The components of the decomposition are the retractions onto the summands. -/
@[simp]
theorem mackeyComapDecomposition_hom_hom_apply
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) (i : ι)
    (x : res f (ind H.subtype A)) :
    (mackeyComapDecomposition f hr A).hom.hom x i = (mackeyComapRetraction f (r i) A).hom x := by
  rw [← retraction_sumToInd f hr.injective, ← mackeyComapDecomposition_inv f hr, inv_hom_apply]

variable (k H r) in
/-- The direct sum of the Mackey summands along `f`, as a functor of the representation of `H`. -/
noncomputable abbrev mackeyComapDirectSumFunctor : Rep.{w} k H ⥤ Rep.{max u v w} k L :=
  directSumFunctor fun i ↦ mackeyComapSummandFunctor k H f (r i)

variable (k) in
/-- **The Mackey decomposition along `f`, naturally in the representation of `H`.** -/
noncomputable def mackeyComapDecompositionNatIso
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) :
    indFunctor.{w} k H.subtype ⋙ resFunctor f ≅ mackeyComapDirectSumFunctor k H f r :=
  NatIso.ofComponents (mackeyComapDecomposition f hr) fun {A B} φ ↦ by
    refine hom_ext (IntertwiningMap.ext (LinearMap.ext fun x ↦ DFinsupp.ext fun i ↦ ?_))
    have h := congr($((mackeyComapRetractionNatTrans k H f (r i)).naturality φ).hom x)
    simp only [hom_comp, IntertwiningMap.comp_apply, mackeyComapRetractionNatTrans_app] at h
    simp only [IntertwiningMap.toLinearMap_apply, hom_comp, IntertwiningMap.comp_apply]
    rw [mackeyComapDecomposition_hom_hom_apply, directSumFunctor_map_hom_apply,
      mackeyComapDecomposition_hom_hom_apply, h]

/-- The components of `Rep.mackeyComapDecompositionNatIso` are the decompositions. -/
@[simp]
theorem mackeyComapDecompositionNatIso_app
    (hr : Function.Bijective fun i ↦ DoubleCoset.mk f.range H (r i)) (A : Rep.{w} k H) :
    (mackeyComapDecompositionNatIso k f hr).app A = mackeyComapDecomposition f hr A :=
  (rfl)

end Decomposition

end Rep
