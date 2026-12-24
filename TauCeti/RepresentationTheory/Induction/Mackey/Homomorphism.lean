/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Induction.Mackey.Subgroup
public import TauCeti.RepresentationTheory.Induction.Basic
import Mathlib.Tactic.Group

/-!
# The Mackey decomposition along a homomorphism

Let `H` be a subgroup of `G`, let `A` be a representation of `H` and let `f : L →* G` be a
homomorphism of groups, not necessarily injective. The restriction of `Ind_H^G A` along `f`
decomposes over the double cosets `f(L) \ G / H`: the double coset of `s` contributes

`Ind_{f⁻¹(sHs⁻¹)}^L A_s`, where `l` acts on `A_s = A` through `s⁻¹ f(l) s ∈ H`.

For the inclusion `f` of a subgroup `K` this is `Rep.mackeyDecomposition`, whose summand at `s` is
induced from `K ⊓ sHs⁻¹` (`TauCeti.mackeyComap_subtype`). No finiteness is assumed.

The summand at each `s : G`, not only at a chosen representative, is a direct summand: the
inclusion `⟦l ⊗ₜ a⟧ ↦ ⟦s⁻¹ f(l) ⊗ₜ a⟧` has the equivariant retraction `⟦h s⁻¹ f(l) ⊗ₜ a⟧ ↦
⟦l ⊗ₜ h⁻¹ a⟧`, which is zero on the generators `⟦g ⊗ₜ a⟧` with `g⁻¹` in another double coset.
The decomposition follows from these two maps.

## Main definitions

* `TauCeti.mackeyComap f s H`: the subgroup `f⁻¹(sHs⁻¹)` of `L`, with the homomorphism
  `TauCeti.mackeyComapToH f s H`, `l ↦ s⁻¹ f(l) s`, to `H`.
* `Rep.mackeyComapSummand`: the summand attached to `s`.
* `Rep.mackeyComapInclusion`, `Rep.mackeyComapRetraction`: its inclusion into `Res_f (Ind_H^G A)`
  and the retraction onto it. `Rep.mackeyComapInclusionNatTrans` is the inclusion as a natural
  transformation.
* `Rep.mackeyComapDecomposition`: **the Mackey decomposition along `f`**.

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

namespace TauCeti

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
    mackeyComap K.subtype s H = (mackeySubgroup s H K).subgroupOf K := by
  ext x
  simp [Subgroup.mem_subgroupOf]

variable (f s H) in
/-- The homomorphism `f⁻¹(sHs⁻¹) →* H`, `l ↦ s⁻¹ f(l) s`. -/
def mackeyComapToH : mackeyComap f s H →* H where
  toFun l := ⟨s⁻¹ * f l * s, mem_mackeyComap_iff.mp l.property⟩
  map_one' := by ext; simp
  map_mul' x y := by ext; simp [mul_assoc]

@[simp]
theorem coe_mackeyComapToH_apply (l : mackeyComap f s H) :
    (mackeyComapToH f s H l : G) = s⁻¹ * f l * s :=
  (rfl)

end TauCeti

namespace Rep

universe u v w

variable {k : Type u} {G L : Type v} [CommRing k] [Group G] [Group L] {H : Subgroup G}
  (f : L →* G)

/-- **The Mackey summand along `f`** attached to `s : G`: the representation `A` of `H`, pulled back
to `f⁻¹(sHs⁻¹)` along `l ↦ s⁻¹ f(l) s` and induced up to `L`. -/
noncomputable abbrev mackeyComapSummand (s : G) (A : Rep.{w} k H) : Rep.{max u v w} k L :=
  ind (TauCeti.mackeyComap f s H).subtype (res (TauCeti.mackeyComapToH f s H) A)

/-- The generator map at `s⁻¹` is equivariant for `f⁻¹(sHs⁻¹)`. -/
private theorem mk_inv_comp (s : G) (A : Rep.{w} k H) (m : TauCeti.mackeyComap f s H) :
    IndV.mk H.subtype A.ρ s⁻¹ ∘ₗ A.ρ (TauCeti.mackeyComapToH f s H m) =
      ((Representation.ind H.subtype A.ρ).comp f) ((TauCeti.mackeyComap f s H).subtype m) ∘ₗ
        IndV.mk H.subtype A.ρ s⁻¹ := by
  refine LinearMap.ext fun a ↦ (indV_mk_apply_eq_ind H.subtype A.ρ _ s⁻¹ a).trans ?_
  have e : s⁻¹⁻¹ * H.subtype (TauCeti.mackeyComapToH f s H m) * s⁻¹ = f m := by
    rw [Subgroup.subtype_apply, TauCeti.coe_mackeyComapToH_apply]
    group
  rw [e]
  rfl

/-- The inclusion of the summand of `s` into the restriction of `Ind_H^G A` along `f`,
`⟦l ⊗ₜ a⟧ ↦ ⟦s⁻¹ f(l) ⊗ₜ a⟧` (`Rep.mackeyComapInclusion_hom_apply_mk`). -/
noncomputable def mackeyComapInclusion (s : G) (A : Rep.{w} k H) :
    mackeyComapSummand f s A ⟶ res f (ind H.subtype A) :=
  ofHom ⟨IndV.lift (TauCeti.mackeyComap f s H).subtype
      (τ := (Representation.ind H.subtype A.ρ).comp f) (IndV.mk H.subtype A.ρ s⁻¹)
      (mk_inv_comp f s A),
    IndV.lift_comp_ind _ _ (mk_inv_comp f s A)⟩

-- The evaluation lemmas on generators are not simp lemmas: `IndV.mk` unfolds under `simp`, so they
-- would violate the `simpNF` linter.
/-- The inclusion of the summand of `s` on generators: `⟦l ⊗ₜ a⟧ ↦ ⟦s⁻¹ f(l) ⊗ₜ a⟧`. -/
theorem mackeyComapInclusion_hom_apply_mk (s : G) (A : Rep.{w} k H) (l : L) (a : A) :
    (mackeyComapInclusion f s A).hom
        (IndV.mk (TauCeti.mackeyComap f s H).subtype (A.ρ.comp (TauCeti.mackeyComapToH f s H))
          l a) =
      IndV.mk H.subtype A.ρ (s⁻¹ * f l) a :=
  (IndV.lift_mk _ _ (mk_inv_comp f s A) l a).trans (by
    rw [MonoidHom.comp_apply, ind_mk, map_inv, inv_inv])

open Classical in
/-- The retraction onto the summand of `s` on the generators `⟦g ⊗ₜ a⟧`: it is `a ↦ ⟦l ⊗ₜ h⁻¹ a⟧`
for a chosen factorization `g = h s⁻¹ f(l)`, and `0` if there is none. -/
private noncomputable def retractionFamily (s : G) (A : Rep.{w} k H) (g : G) :
    A →ₗ[k] mackeyComapSummand f s A :=
  if hg : ∃ p : H × L, g = p.1 * s⁻¹ * f p.2 then
    IndV.mk _ (A.ρ.comp (TauCeti.mackeyComapToH f s H)) hg.choose.2 ∘ₗ A.ρ hg.choose.1⁻¹
  else 0

/-- The retraction does not depend on the factorization `g = h s⁻¹ f(l)`. -/
private theorem retractionFamily_mul (s : G) (A : Rep.{w} k H) (h : H) (l : L) :
    retractionFamily f s A (h * s⁻¹ * f l) =
      IndV.mk _ (A.ρ.comp (TauCeti.mackeyComapToH f s H)) l ∘ₗ A.ρ h⁻¹ := by
  have hg : ∃ p : H × L, (h : G) * s⁻¹ * f l = p.1 * s⁻¹ * f p.2 := ⟨(h, l), rfl⟩
  rw [retractionFamily, dite_eq_left hg]
  have e := hg.choose_spec
  generalize hg.choose = p at e ⊢
  obtain ⟨h', l'⟩ := p
  -- The two factorizations differ by the element `l l'⁻¹` of the inducing subgroup.
  have e' : s⁻¹ * f (l * l'⁻¹) * s = (h : G)⁻¹ * h' := by
    rw [map_mul, map_inv, eq_inv_mul_iff_mul_eq, ← mul_assoc, ← mul_assoc, ← mul_assoc, e]
    group
  have hm : l * l'⁻¹ ∈ TauCeti.mackeyComap f s H :=
    TauCeti.mem_mackeyComap_iff.mpr (e' ▸ H.mul_mem (H.inv_mem h.property) h'.property)
  have hh : TauCeti.mackeyComapToH f s H ⟨_, hm⟩ = h⁻¹ * h' := Subtype.ext e'
  refine LinearMap.ext fun a ↦ ?_
  have key := IndV.mk_map_mul (TauCeti.mackeyComap f s H).subtype
    (A.ρ.comp (TauCeti.mackeyComapToH f s H)) ⟨_, hm⟩ l' (A.ρ h⁻¹ a)
  rw [Subgroup.subtype_apply, inv_mul_cancel_right, MonoidHom.comp_apply, MonoidHom.map_inv, hh,
    ← mul_apply_eq_comp, ← map_mul, mul_inv_rev, inv_inv, mul_assoc, mul_inv_cancel,
    mul_one] at key
  exact key.symm

private theorem retractionFamily_of_notMem {s : G} (A : Rep.{w} k H) {g : G}
    (hg : ¬∃ p : H × L, g = p.1 * s⁻¹ * f p.2) : retractionFamily f s A g = 0 :=
  dite_eq_right hg

private theorem retractionFamily_compat (s : G) (A : Rep.{w} k H) (h : H) (g : G) :
    retractionFamily f s A (H.subtype h * g) ∘ₗ A.ρ h = retractionFamily f s A g := by
  by_cases hg : ∃ p : H × L, g = p.1 * s⁻¹ * f p.2
  · obtain ⟨⟨h', l⟩, rfl⟩ := hg
    rw [← mul_assoc, ← mul_assoc, Subgroup.subtype_apply, ← Subgroup.coe_mul,
      retractionFamily_mul, retractionFamily_mul, LinearMap.comp_assoc, ← Module.End.mul_eq_comp,
      ← map_mul, mul_inv_rev, inv_mul_cancel_right]
  · rw [retractionFamily_of_notMem f A hg, retractionFamily_of_notMem f A, LinearMap.zero_comp]
    rintro ⟨⟨h', l⟩, e⟩
    exact hg ⟨(h⁻¹ * h', l), by
      rw [Subgroup.coe_mul, mul_assoc, mul_assoc, ← mul_assoc (h' : G), ← e]; simp⟩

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
  by_cases hg : ∃ p : H × L, g = p.1 * s⁻¹ * f p.2
  · obtain ⟨⟨h', l'⟩, rfl⟩ := hg
    rw [mul_assoc _ (f l'), ← map_inv, ← map_mul, retractionFamily_mul, retractionFamily_mul]
    exact (ind_mk _ _ l l' _).symm
  · rw [retractionFamily_of_notMem f A hg, retractionFamily_of_notMem f A]
    · simp
    rintro ⟨⟨h', l'⟩, e⟩
    exact hg ⟨(h', l' * l), by rw [map_mul, ← mul_assoc, ← e, inv_mul_cancel_right]⟩

/-- The retraction of the restriction of `Ind_H^G A` along `f` onto the summand of `s`. It sends
`⟦h s⁻¹ f(l) ⊗ₜ a⟧` to `⟦l ⊗ₜ h⁻¹ a⟧` (`Rep.mackeyComapRetraction_hom_apply_mk`) and the other
generators to `0` (`Rep.mackeyComapRetraction_hom_apply_mk_of_ne`). -/
noncomputable def mackeyComapRetraction (s : G) (A : Rep.{w} k H) :
    res f (ind H.subtype A) ⟶ mackeyComapSummand f s A :=
  ofHom ⟨retractionLinear f s A, retractionLinear_comp f s A⟩

/-- The retraction onto the summand of `s` sends `⟦h s⁻¹ f(l) ⊗ₜ a⟧` to `⟦l ⊗ₜ h⁻¹ a⟧`. -/
theorem mackeyComapRetraction_hom_apply_mk (s : G) (A : Rep.{w} k H) (h : H) (l : L) (a : A) :
    (mackeyComapRetraction f s A).hom (IndV.mk H.subtype A.ρ (h * s⁻¹ * f l) a) =
      IndV.mk (TauCeti.mackeyComap f s H).subtype (A.ρ.comp (TauCeti.mackeyComapToH f s H)) l
        (A.ρ h⁻¹ a) :=
  (IndV.liftOfFamily_mk _ _ (retractionFamily_compat f s A) _ a).trans
    (LinearMap.congr_fun (retractionFamily_mul f s A h l) a)

/-- The retraction onto the summand of `s` is zero on `⟦g ⊗ₜ a⟧` if `g⁻¹` and `s` lie in different
double cosets. -/
theorem mackeyComapRetraction_hom_apply_mk_of_ne (s : G) (A : Rep.{w} k H) {g : G}
    (hg : DoubleCoset.mk f.range H g⁻¹ ≠ DoubleCoset.mk f.range H s) (a : A) :
    (mackeyComapRetraction f s A).hom (IndV.mk H.subtype A.ρ g a) = 0 := by
  refine (IndV.liftOfFamily_mk _ _ (retractionFamily_compat f s A) _ a).trans ?_
  rw [retractionFamily_of_notMem f A, LinearMap.zero_apply]
  rintro ⟨⟨h, l⟩, rfl⟩
  exact hg (DoubleCoset.eq.mpr
    ⟨f l, ⟨l, rfl⟩, h, h.property, by simp [mul_assoc]⟩)

/-- The summand of `s` is a direct summand. -/
@[reassoc (attr := simp)]
theorem mackeyComapInclusion_mackeyComapRetraction (s : G) (A : Rep.{w} k H) :
    mackeyComapInclusion f s A ≫ mackeyComapRetraction f s A = 𝟙 _ := by
  refine hom_ext (IntertwiningMap.ext (IndV.hom_ext _ _ fun l ↦ LinearMap.ext fun a ↦ ?_))
  refine (congrArg (mackeyComapRetraction f s A).hom
    (mackeyComapInclusion_hom_apply_mk f s A l a)).trans ?_
  have h := mackeyComapRetraction_hom_apply_mk f s A 1 l a
  rw [Subgroup.coe_one, one_mul, inv_one, map_one] at h
  exact h

/-- The retraction onto the summand of `t` kills the summand of `s` if `s` and `t` lie in different
double cosets. -/
@[reassoc]
theorem mackeyComapInclusion_mackeyComapRetraction_of_ne {s t : G}
    (hst : DoubleCoset.mk f.range H s ≠ DoubleCoset.mk f.range H t) (A : Rep.{w} k H) :
    mackeyComapInclusion f s A ≫ mackeyComapRetraction f t A = 0 := by
  refine hom_ext (IntertwiningMap.ext (IndV.hom_ext _ _ fun l ↦ LinearMap.ext fun a ↦ ?_))
  refine (congrArg (mackeyComapRetraction f t A).hom
    (mackeyComapInclusion_hom_apply_mk f s A l a)).trans ?_
  refine mackeyComapRetraction_hom_apply_mk_of_ne f t A (fun h ↦ hst (Eq.trans ?_ h)) a
  exact DoubleCoset.eq.mpr ⟨(f l)⁻¹, ⟨l⁻¹, map_inv f l⟩, 1, H.one_mem, by simp⟩

/-- The inclusion of the summand of `s` is injective, for every `s`. -/
theorem mackeyComapInclusion_injective (s : G) (A : Rep.{w} k H) :
    Function.Injective (mackeyComapInclusion f s A).hom :=
  Function.LeftInverse.injective (g := (mackeyComapRetraction f s A).hom) fun x ↦
    congr($(mackeyComapInclusion_mackeyComapRetraction f s A).hom x)

variable (k H) in
/-- The Mackey summand of `s` along `f`, as a functor of the representation of `H`. -/
noncomputable abbrev mackeyComapSummandFunctor (s : G) :
    Rep.{w} k H ⥤ Rep.{max u v w} k L :=
  resFunctor (TauCeti.mackeyComapToH f s H) ⋙ indFunctor k (TauCeti.mackeyComap f s H).subtype

variable (k H) in
/-- The inclusion of the summand of `s` is natural in the representation of `H`. -/
noncomputable def mackeyComapInclusionNatTrans (s : G) :
    mackeyComapSummandFunctor.{u, v, w} k (H := H) f s ⟶ indFunctor k H.subtype ⋙ resFunctor f where
  app A := mackeyComapInclusion f s A
  naturality A B φ := by
    refine hom_ext (IntertwiningMap.ext (IndV.hom_ext _ _ fun l ↦ LinearMap.ext fun a ↦ ?_))
    -- Composition in `Rep` is sealed, so both sides are restated on the generator `⟦l ⊗ₜ a⟧`.
    change (mackeyComapInclusion f s B).hom
        ((indMap (TauCeti.mackeyComap f s H).subtype
          ((resFunctor (TauCeti.mackeyComapToH f s H)).map φ)).hom
          (IndV.mk (TauCeti.mackeyComap f s H).subtype
            (A.ρ.comp (TauCeti.mackeyComapToH f s H)) l a)) =
      (indMap H.subtype φ).hom ((mackeyComapInclusion f s A).hom
        (IndV.mk (TauCeti.mackeyComap f s H).subtype
          (A.ρ.comp (TauCeti.mackeyComapToH f s H)) l a))
    have h₁ := indMap_hom_mk (TauCeti.mackeyComap f s H).subtype
      ((resFunctor (TauCeti.mackeyComapToH f s H)).map φ) l a
    have h₂ := mackeyComapInclusion_hom_apply_mk f s B l (φ.hom a)
    have h₃ := indMap_hom_mk H.subtype φ (s⁻¹ * f l) a
    rw [mackeyComapInclusion_hom_apply_mk f s A l a]
    exact ((congrArg _ h₁).trans h₂).trans h₃.symm

@[simp]
theorem mackeyComapInclusionNatTrans_app (s : G) (A : Rep.{w} k H) :
    (mackeyComapInclusionNatTrans k H f s).app A = mackeyComapInclusion f s A :=
  (rfl)

/-- The classical decidable equality on the double cosets, needed by `DirectSum.lof`. -/
noncomputable local instance decidableEqRangeDoubleCosetQuotient :
    DecidableEq (DoubleCoset.Quotient (f.range : Set G) (H : Set G)) := Classical.decEq _

/-- The direct sum of the Mackey summands along `f` over the double cosets `f(L) \ G / H`, each
built from the chosen representative `Quotient.out`. -/
noncomputable abbrev mackeyComapDirectSum (A : Rep.{w} k H) : Rep.{max u v w} k L :=
  of (directSum fun D : DoubleCoset.Quotient (f.range : Set G) (H : Set G) ↦
    (mackeyComapSummand f D.out A).ρ)

/-- The sum of the inclusions of the summands, as a linear map. -/
private noncomputable def sumToInd (A : Rep.{w} k H) :
    mackeyComapDirectSum f A →ₗ[k] IndV H.subtype A.ρ :=
  DirectSum.toModule k _ _ fun D ↦ (mackeyComapInclusion f D.out A).hom.toLinearMap

private theorem sumToInd_lof (A : Rep.{w} k H)
    (D : DoubleCoset.Quotient (f.range : Set G) (H : Set G)) (x : mackeyComapSummand f D.out A) :
    sumToInd f A (DirectSum.lof k (DoubleCoset.Quotient (f.range : Set G) (H : Set G))
        (fun D ↦ (mackeyComapSummand f D.out A : Type (max u v w))) D x) =
      (mackeyComapInclusion f D.out A).hom x := by
  rw [sumToInd, DirectSum.toModule_lof]
  rfl

private theorem sumToInd_comp (A : Rep.{w} k H) (l : L) :
    sumToInd f A ∘ₗ (mackeyComapDirectSum f A).ρ l =
      (res f (ind H.subtype A)).ρ l ∘ₗ sumToInd f A := by
  refine DirectSum.linearMap_ext k fun D ↦ LinearMap.ext fun y ↦ ?_
  simp only [LinearMap.coe_comp, Function.comp_apply, directSum_apply, DirectSum.lmap_lof]
  exact (sumToInd_lof f A D _).trans ((hom_comm_apply (mackeyComapInclusion f D.out A) l y).trans
    (congrArg ((res f (ind H.subtype A)).ρ l) (sumToInd_lof f A D y)).symm)

private theorem retraction_sumToInd (A : Rep.{w} k H)
    (D : DoubleCoset.Quotient (f.range : Set G) (H : Set G)) (x : mackeyComapDirectSum f A) :
    (mackeyComapRetraction f D.out A).hom (sumToInd f A x) = x D := by
  let M (D : DoubleCoset.Quotient (f.range : Set G) (H : Set G)) : Type (max u v w) :=
    mackeyComapSummand f D.out A
  have h : (mackeyComapRetraction f D.out A).hom.toLinearMap ∘ₗ sumToInd f A =
      DirectSum.component k _ M D := by
    refine DirectSum.linearMap_ext k fun E ↦ LinearMap.ext fun y ↦ ?_
    refine (congrArg (mackeyComapRetraction f D.out A).hom (sumToInd_lof f A E y)).trans ?_
    by_cases hE : E = D
    · subst hE
      exact (congr($(mackeyComapInclusion_mackeyComapRetraction f E.out A).hom y)).trans
        (DirectSum.component.lof_self k (M := M) E y).symm
    · refine (congr($(mackeyComapInclusion_mackeyComapRetraction_of_ne f (s := E.out) (t := D.out)
        (by rwa [DoubleCoset.out_eq', DoubleCoset.out_eq']) A).hom y)).trans ?_
      exact ((DirectSum.component.of k (M := M) D E y).trans (dite_eq_right hE)).symm
  exact LinearMap.congr_fun h x

private theorem bijective_sumToInd (A : Rep.{w} k H) : Function.Bijective (sumToInd f A) := by
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx ↦ DFinsupp.ext fun D ↦ ?_, fun y ↦ ?_⟩
  · rw [← retraction_sumToInd, hx, map_zero]
    rfl
  · induction y using IndV.induction_on with
    | add y z hy hz =>
      obtain ⟨y, rfl⟩ := hy
      obtain ⟨z, rfl⟩ := hz
      exact ⟨y + z, map_add _ _ _⟩
    | mk g a =>
      obtain ⟨_, ⟨l, rfl⟩, h, hh, e⟩ :=
        DoubleCoset.eq.mp (DoubleCoset.out_eq' (DoubleCoset.mk f.range H g⁻¹))
      refine ⟨DirectSum.lof k (DoubleCoset.Quotient (f.range : Set G) (H : Set G))
        (fun D ↦ (mackeyComapSummand f D.out A : Type (max u v w))) (DoubleCoset.mk f.range H g⁻¹)
        (IndV.mk _ (A.ρ.comp (TauCeti.mackeyComapToH f _ H)) l⁻¹ (A.ρ ⟨h, hh⟩ a)), ?_⟩
      refine (sumToInd_lof f A _ _).trans ((mackeyComapInclusion_hom_apply_mk f _ A _ _).trans ?_)
      have h' : A.ρ ⟨h, hh⟩ a = A.ρ (⟨h, hh⟩⁻¹ : H)⁻¹ a := by rw [inv_inv]
      rw [h', ← IndV.mk_map_mul]
      generalize (DoubleCoset.mk f.range H g⁻¹).out = s at e ⊢
      rw [← inv_inv g, e]
      congr 2
      simp [mul_assoc]

/-- **The Mackey decomposition along a homomorphism `f : L →* G`.** For a representation `A` of a
subgroup `H` of `G`, the restriction of `Ind_H^G A` along `f` is the direct sum over the double
cosets `f(L) s H` of the representations `Ind_{f⁻¹(sHs⁻¹)}^L A_s`, where `l` acts on `A_s = A`
through `s⁻¹ f(l) s`. -/
noncomputable def mackeyComapDecomposition (A : Rep.{w} k H) :
    res f (ind H.subtype A) ≅ mackeyComapDirectSum f A :=
  (mkIso (Representation.Equiv.mk (LinearEquiv.ofBijective (sumToInd f A) (bijective_sumToInd f A))
    (sumToInd_comp f A))).symm

/-- The inverse of the decomposition is the inclusion on each summand. -/
theorem mackeyComapDecomposition_inv_hom_apply_lof (A : Rep.{w} k H)
    (D : DoubleCoset.Quotient (f.range : Set G) (H : Set G)) (x : mackeyComapSummand f D.out A) :
    (mackeyComapDecomposition f A).inv.hom
        (DirectSum.lof k (DoubleCoset.Quotient (f.range : Set G) (H : Set G))
        (fun D ↦ (mackeyComapSummand f D.out A : Type (max u v w))) D x) =
      (mackeyComapInclusion f D.out A).hom x :=
  sumToInd_lof f A D x

/-- The components of the decomposition are the retractions onto the summands. -/
theorem mackeyComapDecomposition_hom_hom_apply (A : Rep.{w} k H)
    (D : DoubleCoset.Quotient (f.range : Set G) (H : Set G)) (x : res f (ind H.subtype A)) :
    (mackeyComapDecomposition f A).hom.hom x D = (mackeyComapRetraction f D.out A).hom x := by
  obtain ⟨y, rfl⟩ := (bijective_sumToInd f A).surjective x
  exact (congrArg (fun z : mackeyComapDirectSum f A ↦ z D)
    ((LinearEquiv.ofBijective _ (bijective_sumToInd f A)).symm_apply_apply y)).trans
      (retraction_sumToInd f A D y).symm

end Rep
