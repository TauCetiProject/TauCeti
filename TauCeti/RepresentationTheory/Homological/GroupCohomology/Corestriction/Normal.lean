/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation

/-!
# Restriction to a normal subgroup of finite index

Let `N` be a normal subgroup of finite index in a group `G` and `A` a representation of `G`.
The group `G` acts on `Hⁿ(N, A)` by conjugation (`TauCeti.groupCohomology.conjNormalMap`), and
this action factors through `G ⧸ N`. This file proves that restriction after corestriction is
the norm of this action, in every degree `n`:

```text
res ∘ cor = ∑_{gN ∈ G ⧸ N} (g)_* : Hⁿ(N, A) ⟶ Hⁿ(N, A),
```

for any choice of representatives `g` of the cosets
(`TauCeti.groupCohomology.corestriction_comp_map_subtype_eq_sum`). This is the case of a normal
subgroup in the double coset formula.

Together with `cor ∘ res = [G : N]` (`TauCeti.groupCohomology.map_subtype_id_comp_corestriction`)
and the invariance of restricted classes under conjugation
(`TauCeti.groupCohomology.map_subtype_comp_conjNormalMap`), it gives the standard description of
cohomology across a finite quotient of invertible order: when multiplication by `[G : N]` is
bijective on `A`, restriction is an isomorphism of `Hⁿ(G, A)` onto the `G`-invariants of
`Hⁿ(N, A)` (`TauCeti.groupCohomology.range_map_subtype_eq_invariants`), which are its
`G ⧸ N`-invariants (`TauCeti.groupCohomology.restrictionInvariantsEquiv`). For instance, the
cohomology of an arithmetic group `Γ` with coefficients in which `2` is invertible is the
invariants of the cohomology of a normal subgroup `Γ¹` with `Γ ⧸ Γ¹` a finite elementary abelian
`2`-group.

## The argument

Corestriction is the map induced by the trace `Coind_N^G Res_N A ⟶ A` under Shapiro's
isomorphism, and restriction is the map induced by the unit `A ⟶ Coind_N^G Res_N A`. Their
composite on `Coind_N^G Res_N A` is the sum of the maps `F ↦ (x ↦ t⁻¹ • F (t * x))` over
representatives `t` of the cosets (`coindConj`), and Shapiro's isomorphism carries each of them
to the conjugation `(t⁻¹)_*`, because inner automorphisms of `G` act trivially on the cohomology
of `G` (`TauCeti.groupCohomology.map_eq_id_of_inner`).

## Main results

* `TauCeti.groupCohomology.corestriction_comp_map_subtype_eq_sum`: `res ∘ cor` is the sum of the
  conjugations over a transversal of `G ⧸ N`.
* `TauCeti.groupCohomology.range_map_subtype_eq_invariants`: when `[G : N]` acts bijectively on
  `A`, the image of restriction is the subspace of `G`-invariants of `Hⁿ(N, A)`.
* `TauCeti.groupCohomology.restrictionInvariantsEquiv`: in that case restriction is a linear
  equivalence of `Hⁿ(G, A)` with the `G ⧸ N`-invariants of `Hⁿ(N, A)`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, Proposition 9.5(ii) and Proposition 10.4.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der mathematischen Wissenschaften 323, Springer (2008), (1.5.6).
* The profinite analogue of the double coset formula is
  `TauCeti.ContinuousCohomology.corestriction_comp_res_eq_sum_conjNormalMap`, whose proof through
  a conjugation of the coinduced module this file follows.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G] (N : Subgroup G) [N.Normal] (A : Rep.{u} k G)

/-- The conjugation `F ↦ (x ↦ t⁻¹ • F (t * x))` of `Coind_N^G Res_N A`, for a normal subgroup
`N`. Shapiro's isomorphism carries the map it induces on cohomology to `(t⁻¹)_*`
(`map_coindConj_comp_coindIso_hom`). -/
private def coindConj (t : G) :
    coind N.subtype (res N.subtype A) ⟶ coind N.subtype (res N.subtype A) :=
  Rep.ofHom
    { toFun F := ⟨fun x ↦ A.ρ t⁻¹ (F.val (t * x)), fun s x ↦ by
        have hs : t * s * t⁻¹ ∈ N := ‹N.Normal›.conj_mem _ s.property t
        have hF := F.property ⟨t * s * t⁻¹, hs⟩ (t * x)
        simp only [Subgroup.coe_subtype, res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply]
          at hF ⊢
        rw [show t * (s * x) = t * s * t⁻¹ * (t * x) by group, hF, ← mul_apply_eq_comp,
          ← mul_apply_eq_comp, ← map_mul, ← map_mul]
        congr 2
        group⟩
      map_add' F F' := by
        ext x
        simp
      map_smul' c F := by
        ext x
        simp
      isIntertwining' g := by
        ext F x
        simp [mul_assoc] }

private theorem coindConj_hom_apply (t : G) (F : coind N.subtype (res N.subtype A)) (x : G) :
    ((coindConj N A t).hom F).val x = A.ρ t⁻¹ (F.val (t * x)) :=
  (rfl)

/-- **Shapiro's isomorphism carries `coindConj t` to the conjugation by `t⁻¹`.** -/
private theorem map_coindConj_comp_coindIso_hom (t : G) (n : ℕ) :
    map (MonoidHom.id G) (coindConj N A t) n ≫ (coindIso (res N.subtype A) n).hom =
      (coindIso (res N.subtype A) n).hom ≫ conjNormalMap N A t⁻¹ n := by
  rw [coindIso_hom, ← map_comp, conjNormalMap_def, ← map_comp]
  -- Insert the trivial action of the inner automorphism `x ↦ t * x * t⁻¹` of `G` on
  -- `Hⁿ(G, Coind_N^G Res_N A)`; it turns the evaluation at `t` into the evaluation at `1`.
  let C := coind N.subtype (res N.subtype A)
  have hinner := map_eq_id_of_inner t⁻¹ (MulAut.conj t).toMonoidHom (fun x ↦ by simp) C
    (innerConjCoeff t⁻¹ (MulAut.conj t).toMonoidHom (fun x ↦ by simp) C)
    (innerConjCoeff_hom_apply _ _ _ C) n
  rw [← Category.id_comp (map ((MonoidHom.id G).comp N.subtype) _ n), ← hinner, ← map_comp]
  refine groupCohomology.map_congr (MonoidHom.ext fun m ↦ by simp) ?_ n
  ext F
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_toLinearMap, LinearMap.coe_comp,
    Representation.IntertwiningMap.coe_toLinearMap, Function.comp_apply, resMap_hom_toLinearMap]
  -- `erw`: `F` lives in the pullback `res _ C`, whose carrier is that of `C` only up to unfolding.
  erw [innerConjCoeff_hom_apply]
  rw [conjNormalCoeff_hom_apply, Rep.resCoindAdjunction_counit_app_hom_apply,
    Rep.resCoindAdjunction_counit_app_hom_apply, coindConj_hom_apply]
  exact congrArg (A.ρ t⁻¹) (congrArg F.val (by group))

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

section FiniteIndex

variable [N.FiniteIndex]

open Classical in
/-- On `Coind_N^G Res_N A`, the trace followed by the unit is the sum of the conjugations
`coindConj q.out` over the right cosets `q = N g`. -/
private theorem counit_comp_unit_eq_sum :
    (coindResAdjunction.{u, u, u} k N).counit.app A ≫
        (resCoindAdjunction k N.subtype).unit.app A =
      ∑ q : Quotient (QuotientGroup.rightRel N), coindConj N A q.out := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun F ↦
    Subtype.ext (funext fun x ↦ ?_)))
  -- The summand `y ↦ (x * y⁻¹) • F y` of the left side depends only on the right coset `N y`.
  have hT (y y' : G) (h : QuotientGroup.rightRel N y y') :
      A.ρ (x * y⁻¹) (F.val y) = A.ρ (x * y'⁻¹) (F.val y') := by
    rw [QuotientGroup.rightRel_apply] at h
    have hF := F.property ⟨y' * y⁻¹, h⟩ y
    simp only [Subgroup.coe_subtype, MonoidHom.coe_comp, Function.comp_apply,
      inv_mul_cancel_right] at hF
    rw [hF, ← mul_apply_eq_comp, ← map_mul]
    congr 2
    group
  -- Right translation by `x` permutes the right cosets.
  let e : Quotient (QuotientGroup.rightRel N) ≃ Quotient (QuotientGroup.rightRel N) :=
    Quotient.congr (Equiv.mulRight x) fun a b ↦ by
      simp [QuotientGroup.rightRel_apply, mul_assoc]
  have he (q : Quotient (QuotientGroup.rightRel N)) :
      QuotientGroup.rightRel N (e q).out (q.out * x) := by
    refine Quotient.exact ((Quotient.out_eq (e q)).trans ?_)
    conv_lhs => rw [← Quotient.out_eq q]
    exact Quotient.congr_mk _ _ _
  -- The unit sends `a` to `y ↦ y • a`, by definition of `resCoindAdjunction`.
  calc _ = A.ρ x (∑ q : Quotient (QuotientGroup.rightRel N), A.ρ (q.out)⁻¹ (F.val q.out)) := by
          rw [← Subgroup.coindResAdjunction_counit_app_hom_apply]
          rfl
    _ = ∑ q : Quotient (QuotientGroup.rightRel N), A.ρ (x * (q.out)⁻¹) (F.val q.out) := by
          simp [map_sum, map_mul]
    _ = ∑ q, A.ρ (x * ((e q).out)⁻¹) (F.val (e q).out) :=
          (e.sum_comp fun q ↦ A.ρ (x * (q.out)⁻¹) (F.val q.out)).symm
    _ = ∑ q, A.ρ (x * (q.out * x)⁻¹) (F.val (q.out * x)) :=
          Finset.sum_congr rfl fun q _ ↦ hT _ _ (he q)
    _ = ∑ q : Quotient (QuotientGroup.rightRel N), A.ρ (q.out)⁻¹ (F.val (q.out * x)) := by
          simp [mul_inv_rev]
    _ = _ := by
          simp only [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum,
            LinearMap.sum_apply, Representation.IntertwiningMap.toLinearMap_apply]
          -- `erw`: the sum lives in the carrier of `coind`, a submodule only up to unfolding.
          erw [Submodule.coe_sum]
          rw [Finset.sum_apply]
          exact Finset.sum_congr rfl fun q _ ↦ (coindConj_hom_apply N A q.out F x).symm

open Classical in
/-- Restriction after corestriction is the sum of the conjugations by the inverses of the
representatives of the right cosets of `N`. -/
private theorem corestriction_comp_map_subtype_eq_sum_rightRel (n : ℕ) :
    corestriction N A n ≫ map N.subtype (𝟙 (res N.subtype A)) n =
      ∑ q : Quotient (QuotientGroup.rightRel N), conjNormalMap N A (q.out)⁻¹ n := by
  have hcor : corestriction N A n = (coindIso (res N.subtype A) n).inv ≫
      map (MonoidHom.id G) ((coindResAdjunction.{u, u, u} k N).counit.app A) n := by
    rw [Iso.eq_inv_comp, coindIso_hom_comp_corestriction]
  rw [hcor, ← map_unit_comp_coindIso_hom, Category.assoc, ← Category.assoc (map _ _ n),
    ← map_id_comp, counit_comp_unit_eq_sum, map_id_sum, Preadditive.sum_comp,
    Preadditive.comp_sum]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [map_coindConj_comp_coindIso_hom, Iso.inv_hom_id_assoc]

/-- **Restriction after corestriction from a normal subgroup is the norm of conjugation.** For a
normal subgroup `N` of finite index and any transversal `t` of `G ⧸ N`, the composite
`Hⁿ(N, A) ⟶ Hⁿ(G, A) ⟶ Hⁿ(N, A)` of corestriction and restriction is the sum of the
conjugations by the `t q`, in every degree `n`. -/
theorem corestriction_comp_map_subtype_eq_sum [Fintype (G ⧸ N)] (t : G ⧸ N → G)
    (ht : ∀ q, (t q : G ⧸ N) = q) (n : ℕ) :
    corestriction N A n ≫ map N.subtype (𝟙 (res N.subtype A)) n =
      ∑ q, conjNormalMap N A (t q) n := by
  classical
  rw [corestriction_comp_map_subtype_eq_sum_rightRel]
  -- The two sides may sum over the right cosets with different `Fintype` instances.
  convert Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel N)
    (fun q ↦ conjNormalMap N A (q.out)⁻¹ n) (fun q ↦ conjNormalMap N A (t q) n) fun q ↦ ?_
  -- `t` of the coset of `q.out⁻¹` lies in that coset, and `conjNormalMap` is constant on cosets.
  have hq : ((q.out)⁻¹ : G ⧸ N) = t (QuotientGroup.quotientRightRelEquivQuotientLeftRel N q) := by
    rw [ht]
    conv_rhs => rw [← Quotient.out_eq q]
    -- The equivalence sends the right coset of `g` to the left coset of `g⁻¹`, by definition.
    rfl
  have h := conjNormalMap_mul_of_mem N A (q.out)⁻¹ (QuotientGroup.eq.1 hq) n
  rw [mul_inv_cancel_left] at h
  exact h.symm

end FiniteIndex

/-- **Restriction onto the invariants.** For a normal subgroup `N` such that multiplication by
the index `[G : N]` is bijective on `A`, the image of restriction
`Hⁿ(G, A) ⟶ Hⁿ(N, A)` is the subspace of classes invariant under the conjugation action of `G`
(equivalently, of `G ⧸ N`), in every degree `n`. -/
theorem range_map_subtype_eq_invariants (hA : Function.Bijective fun a : A ↦ N.index • a)
    (n : ℕ) :
    LinearMap.range (map N.subtype (𝟙 (res N.subtype A)) n).hom =
      (conjNormalRepresentation N A n).invariants := by
  by_cases hN : N.FiniteIndex
  swap
  · -- Then `[G : N] = 0`, and `hA` forces `Hⁿ(N, A)` to vanish.
    have : Subsingleton (groupCohomology (res N.subtype A) n) :=
      ⟨fun x y ↦ (nsmul_bijective (A := res N.subtype A) hA n).1
        (by simp [N.not_finiteIndex_iff.1 hN])⟩
    exact Subsingleton.elim _ _
  ext x
  constructor
  · rintro ⟨y, rfl⟩ g
    rw [conjNormalRepresentation_apply, ← ConcreteCategory.comp_apply,
      map_subtype_comp_conjNormalMap]
  · intro hx
    -- Restriction after corestriction multiplies an invariant class by the index.
    have hres : (map N.subtype (𝟙 (res N.subtype A)) n).hom (corestriction N A n x) =
        N.index • x := by
      have h := congrArg (fun f ↦ f.hom x)
        (corestriction_comp_map_subtype_eq_sum N A (fun q ↦ q.out) Quotient.out_eq' n)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_sum,
        LinearMap.sum_apply] at h
      -- Each summand fixes the invariant class `x`.
      have hq (q : G ⧸ N) : (conjNormalMap N A q.out n).hom x = x := by
        rw [← conjNormalRepresentation_apply]
        exact hx q.out
      simp only [h, hq, Finset.sum_const, Finset.card_univ]
      rw [← Nat.card_eq_fintype_card, ← Subgroup.index]
    obtain ⟨w, hw⟩ := (nsmul_bijective hA n).2 (corestriction N A n x)
    refine ⟨w, (nsmul_bijective (A := res N.subtype A) hA n).1 ?_⟩
    simp only [← map_nsmul, hw, hres]

/-- **Restriction to a normal subgroup of invertible index.** For a normal subgroup `N` such that
multiplication by the index `[G : N]` is bijective on `A`, restriction is a linear
equivalence of `Hⁿ(G, A)` with the `G ⧸ N`-invariants of `Hⁿ(N, A)` under conjugation, in every
degree `n`. These are also the `G`-invariants (`invariants_quotientConjNormalRepresentation`). -/
noncomputable def restrictionInvariantsEquiv (hA : Function.Bijective fun a : A ↦ N.index • a)
    (n : ℕ) :
    groupCohomology A n ≃ₗ[k] (quotientConjNormalRepresentation N A n).invariants :=
  (LinearEquiv.ofInjective _ (map_subtype_injective_of_bijective_nsmul N hA n)).trans
    (LinearEquiv.ofEq _ _ ((range_map_subtype_eq_invariants N A hA n).trans
      (invariants_quotientConjNormalRepresentation N A n).symm))

/-- The equivalence `restrictionInvariantsEquiv` is restriction. -/
@[simp]
theorem coe_restrictionInvariantsEquiv_apply
    (hA : Function.Bijective fun a : A ↦ N.index • a) (n : ℕ) {x : groupCohomology A n} :
    (restrictionInvariantsEquiv N A hA n x : groupCohomology (res N.subtype A) n) =
      map N.subtype (𝟙 (res N.subtype A)) n x :=
  (rfl)

end TauCeti.groupCohomology
