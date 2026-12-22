/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import TauCeti.Algebra.BigOperators.RightInverse
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation

/-!
# The double coset formula in group cohomology

Let `H` be a subgroup of finite index and `K` any subgroup of a group `G`, and `M` a
`G`-representation. The double coset formula computes corestriction from `H` to `G` followed by
restriction to `K`, in every degree `n`:

```text
res^G_K ∘ cor^G_H = ∑_{KsH ∈ K \ G / H} cor^K_{K ∩ sHs⁻¹} ∘ c_s ∘ res^H_{H ∩ s⁻¹Ks}
```

for any choice of representatives `s` of the double cosets
(`TauCeti.groupCohomology.corestriction_comp_map_subtype_eq_finsum`). The composite
`c_s ∘ res^H_{H ∩ s⁻¹Ks}` is the single compatible pair `(y ↦ s⁻¹ys : K ∩ sHs⁻¹ → H, m ↦ s • m)`,
that is `TauCeti.groupCohomology.conjRes` along the inclusion of the Mackey subgroup
`TauCeti.mackeySubgroup s H K = K ⊓ sHs⁻¹`, read inside `K`. Followed by corestriction to `K`
it is the summand `TauCeti.groupCohomology.doubleCosetTerm H K M s n`. Each summand depends only
on the double coset `KsH` (`TauCeti.groupCohomology.doubleCosetTerm_eq_of_mk_eq`). For a normal
subgroup `H = K`, the form of the formula whose summands are the conjugations of `Hⁿ(H, M)` is
`TauCeti.groupCohomology.corestriction_comp_map_subtype_eq_sum`.

## The argument

This proof avoids an explicit cochain formula in arbitrary degree; the formula is read off from
the coinduced
representation `C = Coind_H^G Res_H M`. Through Shapiro's isomorphism `Hⁿ(G, C) ≅ Hⁿ(H, M)`,
corestriction is the map induced by the trace `C ⟶ M`. On the other side, Shapiro's isomorphism
followed by `conjRes` for `s` is the map along the inclusion of the Mackey subgroup induced by
`Ψ ↦ s • Ψ(s⁻¹)`, because the inner automorphism of `G` by `s` acts trivially on `Hⁿ(G, C)`
(`TauCeti.groupCohomology.map_eq_id_of_inner`). Corestriction from the Mackey subgroup to `K` then
turns it into the map induced by its relative trace
(`TauCeti.groupCohomology.map_subtype_comp_corestriction`). Both sides
are now restriction to `K` followed by coefficient maps `Res_K C ⟶ Res_K M`, and these agree: the
right cosets `H \ G` are the disjoint union over the double cosets of the right cosets of the
Mackey subgroups in `K`, through `(KsH, (K ∩ sHs⁻¹) q) ↦ H s⁻¹ q`, which is
`TauCeti.mackeyQuotientEquiv` up to inversion.

As in the profinite case, the independence of each summand from the choice of representative is
deduced from the formula itself, since it holds for every choice.

## Main definitions

* `TauCeti.groupCohomology.doubleCosetTerm`: the summand `cor^K_{K ∩ sHs⁻¹} ∘ c_s ∘ res` attached
  to `s`, in every degree.

## Main results

* `TauCeti.groupCohomology.corestriction_comp_map_subtype_eq_finsum`: **the double coset
  formula** in every degree, for any choice of double coset representatives.
* `TauCeti.groupCohomology.doubleCosetTerm_eq_of_mk_eq`: each summand depends only on the double
  coset of its representative.
* `TauCeti.groupCohomology.doubleCosetTerm_one`: the summand of `1` is restriction to `K ∩ H`
  followed by corestriction to `K`.
* `TauCeti.groupCohomology.coindIso_hom_comp_conjRes`: Shapiro's isomorphism followed by
  `conjRes` is the map induced by `Ψ ↦ s • Ψ(s⁻¹)`.
* `TauCeti.groupCohomology.map_comp_doubleCosetTerm`: each summand is natural in the
  representation.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, Proposition 9.5.
* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., Grundlehren
  der mathematischen Wissenschaften 323, Springer (2008), (1.5.6).
* The profinite analogue is `TauCeti.ContinuousCohomology.corestriction_mackey`, whose reduction
  to coinduced modules this file follows.
-/

public section

open CategoryTheory Rep

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-! ### Shapiro's isomorphism and conjugation -/

section Shapiro

variable {B : Type u} [Group B] (H : Subgroup G) (M : Rep.{u} k G) (β : B →* G) (s : G)

/-- The coefficient map `Ψ ↦ s • Ψ(s⁻¹)`, from `Coind_H^G Res_H M` to `M`, pulled back along a
homomorphism `β` with `s⁻¹ β(B) s ⊆ H`. Shapiro's isomorphism carries the map it induces to
`conjRes` (`coindIso_hom_comp_conjRes`). -/
noncomputable def coindConjResCoeff (h : ∀ b, s⁻¹ * β b * s ∈ H) :
    res β (coind H.subtype (res H.subtype M)) ⟶ res β M :=
  Rep.ofHom
    { toFun Ψ := M.ρ s (Ψ.val s⁻¹)
      map_add' Ψ Ψ' := by simp
      map_smul' c Ψ := by simp
      isIntertwining' b := by
        ext Ψ
        -- `Ψ` is `H`-equivariant, and `s⁻¹ β(b) = (s⁻¹ β(b) s) s⁻¹` with `s⁻¹ β(b) s ∈ H`.
        have hΨ := Ψ.property ⟨s⁻¹ * β b * s, h b⟩ s⁻¹
        simp only [Subgroup.coe_subtype, res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply]
          at hΨ
        simp only [LinearMap.coe_comp, Function.comp_apply, res_obj_ρ, MonoidHom.coe_comp,
          LinearMap.coe_mk, AddHom.coe_mk, Representation.coe_coind_apply]
        rw [show s⁻¹ * β b = s⁻¹ * β b * s * s⁻¹ by group, hΨ, ← mul_apply_eq_comp,
          ← map_mul, ← mul_apply_eq_comp, ← map_mul]
        congr 2
        group }

/-- `coindConjResCoeff` evaluates `Ψ` at `s⁻¹` and acts by `s`. -/
@[simp]
theorem coindConjResCoeff_hom_apply (h : ∀ b, s⁻¹ * β b * s ∈ H)
    (Ψ : coind H.subtype (res H.subtype M)) :
    (coindConjResCoeff H M β s h).hom Ψ = M.ρ s (Ψ.val s⁻¹) :=
  (rfl)

/-- **Shapiro's isomorphism carries conjugation and restriction to a coefficient map.** Shapiro's
isomorphism `Hⁿ(G, Coind_H^G Res_H M) ≅ Hⁿ(H, M)` followed by `conjRes` for `(H, β, s)` is the map
along `β` induced by `Ψ ↦ s • Ψ(s⁻¹)`: the inner automorphism by `s` absorbs the conjugation. -/
@[reassoc]
theorem coindIso_hom_comp_conjRes (h : ∀ b, s⁻¹ * β b * s ∈ H) (n : ℕ) :
    (coindIso (res H.subtype M) n).hom ≫ conjRes M H β s h n =
      map β (coindConjResCoeff H M β s h) n := by
  let C := (coindFunctor k H.subtype).obj (res H.subtype M)
  -- The inner automorphism `x ↦ s x s⁻¹` of `G`, with the action of `s⁻¹`, is trivial on
  -- `Hⁿ(G, C)`.
  have hφ (x : G) : (MulAut.conj s).toMonoidHom x = s⁻¹⁻¹ * x * s⁻¹ := by simp
  have hinner := map_eq_id_of_inner s⁻¹ _ hφ C (innerConjCoeff s⁻¹ _ hφ C)
    (innerConjCoeff_hom_apply _ _ hφ C) n
  rw [coindIso_hom, conjRes_def, ← map_comp, ← Category.id_comp (map _ _ n), ← hinner,
    ← map_comp]
  refine map_congr (MonoidHom.ext fun b ↦ by simp [mul_assoc]) ?_ n
  ext Ψ
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, LinearMap.comp_apply,
    conjResCoeff_hom_toLinearMap, innerConjCoeff_hom_toLinearMap,
    Representation.IntertwiningMap.toLinearMap_apply]
  -- The counit evaluates at `1` and `s⁻¹ • Ψ` is `x ↦ Ψ (x * s⁻¹)`, so the left side is
  -- `s • Ψ (1 * s⁻¹)` by definition.
  exact congrArg (fun x ↦ M.ρ s (Ψ.val x)) (one_mul s⁻¹)

end Shapiro

/-! ### The summands -/

variable (H K : Subgroup G) (M : Rep.{u} k G)

/-- **A summand of the double coset formula**, `cor^K_{K ∩ sHs⁻¹} ∘ c_s ∘ res^H_{H ∩ s⁻¹Ks}`, in
every degree: `conjRes` from `H` along the inclusion of the Mackey subgroup `K ∩ sHs⁻¹`, read as a
subgroup of `K` (the compatible pair `(y ↦ s⁻¹ys, m ↦ s • m)`), followed by corestriction from
that subgroup up to `K`. -/
noncomputable def doubleCosetTerm (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K] (n : ℕ) :
    groupCohomology (res H.subtype M) n ⟶ groupCohomology (res K.subtype M) n :=
  conjRes M H (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) s
      (fun y ↦ by exact (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.property)).2)
      n ≫
    corestriction ((mackeySubgroup s H K).subgroupOf K) (res K.subtype M) n

/-- The defining equation of `doubleCosetTerm`: conjugation and restriction to the Mackey subgroup,
followed by corestriction from the Mackey subgroup up to `K`. -/
theorem doubleCosetTerm_def (s : G) [(mackeySubgroup s H K).IsFiniteRelIndex K] (n : ℕ) :
    doubleCosetTerm H K M s n =
      conjRes M H (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) s
          (fun y ↦ by exact (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.property)).2)
          n ≫
        corestriction ((mackeySubgroup s H K).subgroupOf K) (res K.subtype M) n :=
  (rfl)

/-- **The summand of `1`** is restriction from `H` to `K ∩ H`, the Mackey subgroup of `1` read
inside `K`, followed by corestriction from `K ∩ H` to `K`. -/
theorem doubleCosetTerm_one [(mackeySubgroup 1 H K).IsFiniteRelIndex K] (n : ℕ) :
    doubleCosetTerm H K M 1 n =
      map ((K.subtype.comp ((mackeySubgroup 1 H K).subgroupOf K).subtype).codRestrict H
          fun y ↦ by simpa using (mem_mackeySubgroup_iff.mp
            (Subgroup.mem_subgroupOf.mp y.property)).2)
          (𝟙 (res (K.subtype.comp ((mackeySubgroup 1 H K).subgroupOf K).subtype) M)) n ≫
        corestriction ((mackeySubgroup 1 H K).subgroupOf K) (res K.subtype M) n :=
  (doubleCosetTerm_def H K M 1 n).trans (congrArg (· ≫ _) (conjRes_one M H _ _ n))

/-- **The summands are natural in the representation**: a morphism `φ : A ⟶ B` of
`G`-representations commutes with the summand of `s`. -/
@[reassoc]
theorem map_comp_doubleCosetTerm {A B : Rep.{u} k G} (φ : A ⟶ B) (s : G)
    [(mackeySubgroup s H K).IsFiniteRelIndex K] (n : ℕ) :
    map (MonoidHom.id H) ((resFunctor H.subtype).map φ) n ≫ doubleCosetTerm H K B s n =
      doubleCosetTerm H K A s n ≫ map (MonoidHom.id K) ((resFunctor K.subtype).map φ) n := by
  rw [doubleCosetTerm_def, doubleCosetTerm_def, Category.assoc, ← map_comp_corestriction,
    ← Category.assoc, ← Category.assoc, conjRes_def, conjRes_def, ← map_comp, ← map_comp]
  refine congrArg (· ≫ _) (map_congr rfl ?_ n)
  ext a
  simp only [Rep.hom_comp_toLinearMap, Rep.resMap_hom_toLinearMap, conjResCoeff_hom_toLinearMap,
    LinearMap.comp_apply]
  -- `φ` intertwines the actions of `s` on `A` and on `B`.
  exact (hom_comm_apply φ s a).symm

/-! ### The double coset formula -/

section Formula

/-- An element `y` of the Mackey subgroup `K ∩ sHs⁻¹`, read inside `K`, is conjugated into `H`
by `s⁻¹`: `s⁻¹ y s ∈ H`. -/
private theorem inv_mul_mul_mem_of_mem_mackeySubgroup (s : G)
    (y : (mackeySubgroup s H K).subgroupOf K) :
    s⁻¹ * (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) y * s ∈ H :=
  (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.property)).2

variable [H.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

open scoped Classical in
/-- The relative trace from the Mackey subgroup `K ∩ sHs⁻¹` to `K` of the coefficient map
`Ψ ↦ s • Ψ(s⁻¹)`: its adjunct `Res_K Coind_H^G Res_H M ⟶ Coind_{K ∩ sHs⁻¹}^K Res M`, followed by the
trace to `Res_K M`. -/
private noncomputable def mackeyTrace (s : G) :
    res K.subtype ((coindFunctor k H.subtype).obj (res H.subtype M)) ⟶ res K.subtype M :=
  resCoindToHom ((mackeySubgroup s H K).subgroupOf K).subtype
      (res K.subtype ((coindFunctor k H.subtype).obj (res H.subtype M)))
      (res ((mackeySubgroup s H K).subgroupOf K).subtype (res K.subtype M))
      (coindConjResCoeff H M (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) s
        (inv_mul_mul_mem_of_mem_mackeySubgroup H K s)) ≫
    (coindResAdjunction.{u, u, u} k ((mackeySubgroup s H K).subgroupOf K)).counit.app
      (res K.subtype M)

open scoped Classical in
/-- `mackeyTrace` sends `Ψ` to `∑ q⁻¹ • s • Ψ(s⁻¹ q)`, the sum over the representatives `q` of the
right cosets of the Mackey subgroup in `K`. -/
private theorem mackeyTrace_hom_apply (s : G)
    (Ψ : res K.subtype ((coindFunctor k H.subtype).obj (res H.subtype M))) :
    (mackeyTrace H K M s).hom Ψ =
      ∑ q : Quotient (QuotientGroup.rightRel ((mackeySubgroup s H K).subgroupOf K)),
        M.ρ ((q.out : G)⁻¹ * s) (Ψ.val (s⁻¹ * q.out)) := by
  rw [mackeyTrace, Rep.hom_comp, Representation.IntertwiningMap.comp_apply,
    Subgroup.coindResAdjunction_counit_app_hom_apply]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [Rep.resCoindToHom_hom_apply_coe, coindConjResCoeff_hom_apply]
  simp only [res_obj_ρ, MonoidHom.coe_comp, Function.comp_apply, Subgroup.coe_subtype,
    InvMemClass.coe_inv, map_mul, mul_apply_eq_comp, coindFunctor_obj, Rep.of_ρ,
    Representation.coe_coind_apply]

open scoped Classical in
/-- **The double coset formula on the coinduced representation.** Restricted to `K`, the trace
`Coind_H^G Res_H M ⟶ M` is the sum over the double cosets `KsH` of the relative traces from the
Mackey subgroups `K ∩ sHs⁻¹` to `K` of the coefficient maps `Ψ ↦ s • Ψ(s⁻¹)`. -/
private theorem resMap_counit_eq_sum (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))] :
    (resFunctor K.subtype).map ((coindResAdjunction.{u, u, u} k H).counit.app M) =
      ∑ D, mackeyTrace H K M (r D) := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun Ψ ↦ ?_))
  simp only [Rep.sum_hom, Representation.IntertwiningMap.toLinearMap_sum, LinearMap.sum_apply,
    Representation.IntertwiningMap.toLinearMap_apply, Rep.resMap_hom_apply,
    Subgroup.coindResAdjunction_counit_app_hom_apply]
  -- The summand `F y = y⁻¹ • Ψ y` of the trace depends only on the right coset `H y`.
  let F : G → M := fun y ↦ M.ρ y⁻¹ (Ψ.val y)
  have hF (x : G) (y : G) (hxy : x * y⁻¹ ∈ H) : F y = F x :=
    Subgroup.ρ_inv_coind_val_eq_of_rightRel H Ψ (QuotientGroup.rightRel_apply.mpr hxy)
  -- Sort the right cosets `H y` through the left cosets `y⁻¹ H` and the double cosets `K y⁻¹ H`.
  calc ∑ p : Quotient (QuotientGroup.rightRel H), F p.out
      = ∑ q : G ⧸ H, F (q.out)⁻¹ :=
        Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel H) _ _ fun p ↦ by
          rw [QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply,
            QuotientGroup.apply_out_mk (f := fun y ↦ F y⁻¹)
              (fun y h hh ↦ hF _ _ (by simpa using H.inv_mem hh)), inv_inv]
    _ = ∑ D, ∑ u : K ⧸ (mackeySubgroup (r D) H K).subgroupOf K,
          F ((r D)⁻¹ * (u.out : G)⁻¹) := by
        rw [sum_mackeyQuotientEquiv H K r hr]
        refine Finset.sum_congr rfl fun D _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
        rw [mackeyQuotientEquiv_apply, mackeyCoset_out,
          QuotientGroup.apply_out_mk (f := fun y ↦ F y⁻¹)
            (fun y h hh ↦ hF _ _ (by simpa using H.inv_mem hh)), mul_inv_rev]
    _ = _ := by
        refine Finset.sum_congr rfl fun D _ ↦ ?_
        rw [mackeyTrace_hom_apply]
        refine (Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel _) _ _
            fun q ↦ ?_).symm
        rw [QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply,
          QuotientGroup.apply_out_mk (f := fun x : K ↦ F ((r D)⁻¹ * (x : G)⁻¹))
            (fun x l hl ↦ hF _ _ ?_), InvMemClass.coe_inv, inv_inv]
        · simp only [F, mul_inv_rev, inv_inv]
        · -- `s⁻¹ x⁻¹ (s⁻¹ (x l)⁻¹)⁻¹ = s⁻¹ l s` lies in `H`, as `l` lies in `sHs⁻¹`.
          have hl' := (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp hl)).2
          convert hl' using 1
          push_cast
          group

/-- Read through Shapiro's isomorphism, the summand of `s` is restriction to `K` followed by the
map induced by `mackeyTrace`. -/
private theorem coindIso_hom_comp_doubleCosetTerm (s : G) (n : ℕ) :
    (coindIso (res H.subtype M) n).hom ≫ doubleCosetTerm H K M s n =
      map K.subtype (𝟙 (res K.subtype ((coindFunctor k H.subtype).obj (res H.subtype M)))) n ≫
        map (MonoidHom.id K) (mackeyTrace H K M s) n := by
  classical
  rw [doubleCosetTerm_def, reassoc_of% (coindIso_hom_comp_conjRes H M _ s
    (inv_mul_mul_mem_of_mem_mackeySubgroup H K s) n), mackeyTrace,
    ← map_subtype_comp_corestriction, ← Category.assoc, ← map_comp]
  exact congrArg (· ≫ _) (map_congr rfl (by simp) n)

/-- The double coset formula for a `Fintype` instance on the double cosets. -/
private theorem corestriction_comp_map_subtype_eq_sum_doubleCosetTerm
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D)
    [Fintype (DoubleCoset.Quotient (K : Set G) (H : Set G))] (n : ℕ) :
    corestriction H M n ≫ map K.subtype (𝟙 (res K.subtype M)) n =
      ∑ D, doubleCosetTerm H K M (r D) n := by
  classical
  rw [← cancel_epi (coindIso (res H.subtype M) n).hom,
    reassoc_of% (coindIso_hom_comp_corestriction H M n), Preadditive.comp_sum]
  calc _ = map K.subtype
          (𝟙 (res K.subtype ((coindFunctor k H.subtype).obj (res H.subtype M)))) n ≫
        map (MonoidHom.id K)
          ((resFunctor K.subtype).map ((coindResAdjunction.{u, u, u} k H).counit.app M)) n := by
        exact (_root_.groupCohomology.resNatTrans k K.subtype n).naturality
          ((coindResAdjunction.{u, u, u} k H).counit.app M)
    _ = _ := by
        rw [resMap_counit_eq_sum H K M r hr, map_id_sum, Preadditive.comp_sum]
        exact Finset.sum_congr rfl fun D _ ↦
          (coindIso_hom_comp_doubleCosetTerm H K M (r D) n).symm

/-- **The double coset formula.** For a subgroup `H` of finite index and a subgroup `K` of `G`,
corestriction from `H` to `G` followed by restriction to `K` is the sum over the double cosets
`KsH ∈ K \ G / H` of the summands `cor^K_{K ∩ sHs⁻¹} ∘ c_s ∘ res^H_{H ∩ s⁻¹Ks}`, in every degree
`n`, for any choice `r` of representatives `s = r D` of the double cosets:

`res^G_K ∘ cor^G_H = ∑_{KsH} cor^K_{K ∩ sHs⁻¹} ∘ c_s ∘ res^H_{H ∩ s⁻¹Ks} : Hⁿ(H, M) ⟶ Hⁿ(K, M)`.

The sum is finite, since `K \ G / H` is a quotient of `G ⧸ H`. -/
theorem corestriction_comp_map_subtype_eq_finsum
    (r : DoubleCoset.Quotient (K : Set G) (H : Set G) → G)
    (hr : ∀ D, DoubleCoset.mk K H (r D) = D) (n : ℕ) :
    corestriction H M n ≫ map K.subtype (𝟙 (res K.subtype M)) n =
      ∑ᶠ D, doubleCosetTerm H K M (r D) n := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  rw [finsum_eq_sum_of_fintype]
  exact corestriction_comp_map_subtype_eq_sum_doubleCosetTerm H K M r hr n

/-- **Each summand of the double coset formula depends only on the double coset** `KsH` of its
representative `s`, in every degree. -/
theorem doubleCosetTerm_eq_of_mk_eq {s s' : G} (h : DoubleCoset.mk K H s = DoubleCoset.mk K H s')
    (n : ℕ) : doubleCosetTerm H K M s n = doubleCosetTerm H K M s' n := by
  let := Fintype.ofFinite (DoubleCoset.Quotient (K : Set G) (H : Set G))
  exact Function.RightInverse.eq_of_sum_eq DoubleCoset.out_eq'
    (fun s ↦ doubleCosetTerm H K M s n)
    (fun r hr ↦ (corestriction_comp_map_subtype_eq_sum_doubleCosetTerm H K M r hr n).symm.trans
      (corestriction_comp_map_subtype_eq_sum_doubleCosetTerm H K M Quotient.out
        DoubleCoset.out_eq' n)) h

end Formula

end TauCeti.groupCohomology
