/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Deformation.Complete.Framed.Problem
public import TauCeti.CategoryTheory.Yoneda.Cofan

/-!
# The local-to-global map for framed deformations

For a global type with determinant `χ`, the local representative at each frame satisfies both
the local condition and the restriction of `χ`. The resulting tuple is natural in coefficients
and compatible with reindexing frames. Taking strict classes recovers ordinary restriction.

Given corepresentations of the local problems and a coproduct in complete coefficient algebras,
`DeformationType.locToGlobal` classifies this tuple for any global framed class, in particular
the universal one. The coproduct is the universal property required of the completed tensor
product. We do not construct the representing objects or prove coproduct existence here.

## References

* T. Gee, *Modularity lifting theorems*, §3.23, arXiv:2202.05818v2.
* C. Khare and J.-P. Wintenberger, *Serre's modularity conjecture (II)*, §4.1.
-/

public section

open CategoryTheory CategoryTheory.Limits Matrix

universe u v w x y

namespace TauCeti.Deformation.DeformationType

variable {Λ : Type u} [CommRing Λ] {k : Type v} [Field k] [Algebra Λ k]
  {n : Type x} [Fintype n] [DecidableEq n]
  {G : Type w} [Monoid G] [TopologicalSpace G] {ρbar : G →* GL n k}
  {S : Type*} {H : S → Type w} [∀ v, Monoid (H v)] [∀ v, TopologicalSpace (H v)]
  {ι : ∀ v, H v →ₜ* G} (𝒮 : DeformationType Λ ρbar ι)
  {A B : CompleteLocalAlg Λ k} {T T' : Type y}

/-- Simultaneous restriction at the places `s t` in the corresponding frames `t`.
For a subset of places, take `s` to be the inclusion. -/
def continuousLocalLifts (s : T → S) :
    (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor ⟶
      FunctorToTypes.pi fun t ↦
        (𝒮.localProblemFixedDet (s t)).continuousLiftSubfunctor.toFunctor where
  -- Only the tuple lives in the universe of the framed functor for arbitrary `y`.
  -- A single component need not, so `FunctorToTypes.pi.lift` does not apply.
  app A := TypeCat.ofHom fun c t ↦ ⟨c.val.localLift (ι (s t)) t,
    𝒮.continuousLocalLift_mem_localProblemFixedDet c.property (s t) t⟩
  naturality A B f := by
    apply ConcreteCategory.hom_ext
    exact fun c ↦ funext fun t ↦ Subtype.ext
      (ContinuousFramedStrictClass.localLift_map (ι (s t)) t f c.val)

@[simp↓]
theorem coe_continuousLocalLifts_app_apply (s : T → S)
    (c : (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) (t : T) :
    ((𝒮.continuousLocalLifts s).app A c t).val = c.val.localLift (ι (s t)) t := (rfl)

/-- After forgetting the local basis the tuple records the restrictions of the unframed
class. Simplify before the subtype projection loses the functor's object type. -/
@[simp↓]
theorem mk_continuousLocalLifts_app_apply (s : T → S)
    (c : (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor.obj A) (t : T) :
    ContinuousStrictClass.mk ((𝒮.continuousLocalLifts s).app A c t).val =
      c.val.forgetFraming.restrict (ι (s t)) := by
  rw [coe_continuousLocalLifts_app_apply]
  exact ContinuousFramedStrictClass.mk_localLift _ _ _

/-- Reindexing along `e` takes the local component at `t` from the frame at `e t`.
For an inclusion, this forgets the frames outside its image. -/
theorem comapContinuousFrame_comp_continuousLocalLifts (s : T → S) (e : T' → T) :
    𝒮.problem.comapContinuousFrame e ≫ 𝒮.continuousLocalLifts (s ∘ e) =
      𝒮.continuousLocalLifts s ≫ FunctorToTypes.piReindex
        (fun t ↦ (𝒮.localProblemFixedDet (s t)).continuousLiftSubfunctor.toFunctor) e := by
  apply NatTrans.ext
  funext A
  apply ConcreteCategory.hom_ext
  intro c
  funext t
  apply Subtype.ext
  simp only [NatTrans.comp_app, ConcreteCategory.comp_apply, FunctorToTypes.piReindex_app_apply,
    coe_continuousLocalLifts_app_apply, DeformationProblem.coe_comapContinuousFrame_app_apply]
  exact ContinuousFramedStrictClass.localLift_comapFrame (ι (s (e t))) e t c.val

section Coproduct

variable (s : T → S) {R : T → CompleteLocalAlg Λ k}
  (r : ∀ t, (𝒮.localProblemFixedDet (s t)).continuousLiftSubfunctor.toFunctor.CorepresentableBy
    (R t)) {P : Cofan R} (hP : IsColimit P)
  (c : (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor.obj A)

/-- The map from the coproduct of the local rings classifying a global framed class's
local representatives. At the universal class this is the local-to-global ring map. -/
def locToGlobal : P.pt ⟶ A :=
  (Functor.CorepresentableBy.cofan r P hP).homEquiv.symm ((𝒮.continuousLocalLifts s).app A c)

/-- The restriction to each local ring classifies exactly the invariant framed lift. -/
@[simp↓]
theorem homEquiv_inj_comp_locToGlobal (t : T) :
    (r t).homEquiv (P.inj t ≫ 𝒮.locToGlobal s r hP c) =
      (𝒮.continuousLocalLifts s).app A c t := by
  have h := (Functor.CorepresentableBy.cofan r P hP).homEquiv.apply_symm_apply
    ((𝒮.continuousLocalLifts s).app A c)
  rw [Functor.CorepresentableBy.cofan_homEquiv_apply] at h
  exact congrFun h t

/-- The framed local representatives determine the map uniquely. -/
theorem eq_locToGlobal_iff (f : P.pt ⟶ A) :
    f = 𝒮.locToGlobal s r hP c ↔
      ∀ t, ((r t).homEquiv (P.inj t ≫ f)).val = c.val.localLift (ι (s t)) t := by
  constructor
  · rintro rfl t
    rw [homEquiv_inj_comp_locToGlobal, coe_continuousLocalLifts_app_apply]
  · intro h
    apply Cofan.IsColimit.hom_ext hP
    intro t
    apply (r t).homEquiv.injective
    rw [homEquiv_inj_comp_locToGlobal]
    exact Subtype.ext (h t)

/-- Specializing a global class composes its classifying map with the specialization. -/
theorem locToGlobal_map (f : A ⟶ B) :
    𝒮.locToGlobal s r hP
      ((𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor.map f c) =
      𝒮.locToGlobal s r hP c ≫ f := by
  rw [locToGlobal, locToGlobal, Functor.CorepresentableBy.homEquiv_symm_comp,
    NatTrans.naturality_apply]

/-- Reindexing frames along `e` precomposes the classifying map with the coproduct map
sending factor `t` to factor `e t`. This allows repeated or permuted frames. -/
theorem locToGlobal_comapFrame (e : T' → T) {Q : Cofan (R ∘ e)} (hQ : IsColimit Q) :
    𝒮.locToGlobal (s ∘ e) (fun t ↦ r (e t)) hQ ((𝒮.problem.comapContinuousFrame e).app A c) =
      Cofan.IsColimit.desc hQ (fun t ↦ P.inj (e t)) ≫ 𝒮.locToGlobal s r hP c := by
  symm
  apply (𝒮.eq_locToGlobal_iff _ _ _ _ _).mpr
  intro t
  rw [← Category.assoc, Cofan.IsColimit.fac, homEquiv_inj_comp_locToGlobal,
    coe_continuousLocalLifts_app_apply, DeformationProblem.coe_comapContinuousFrame_app_apply]
  exact (ContinuousFramedStrictClass.localLift_comapFrame (ι (s (e t))) e t c.val).symm

/-- The square on representing rings for reindexing along `e`. The global arrow classifies
the reindexed universal class. The local arrow sends factor `t` to factor `e t`. -/
theorem locToGlobal_comp_frameChange (e : T' → T) {Q : Cofan (R ∘ e)} (hQ : IsColimit Q)
    (a : (𝒮.problem.continuousFramedStrictClassSubfunctor T).toFunctor.CorepresentableBy A)
    (b : (𝒮.problem.continuousFramedStrictClassSubfunctor T').toFunctor.CorepresentableBy B) :
    𝒮.locToGlobal (s ∘ e) (fun t ↦ r (e t)) hQ (b.homEquiv (𝟙 B)) ≫
        b.homEquiv.symm ((𝒮.problem.comapContinuousFrame e).app A (a.homEquiv (𝟙 A))) =
      Cofan.IsColimit.desc hQ (fun t ↦ P.inj (e t)) ≫
        𝒮.locToGlobal s r hP (a.homEquiv (𝟙 A)) := by
  rw [← locToGlobal_map, ← b.homEquiv_eq, Equiv.apply_symm_apply, locToGlobal_comapFrame]

end Coproduct

end TauCeti.Deformation.DeformationType
