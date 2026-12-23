/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Conjugation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
public import TauCeti.RepresentationTheory.Induction.Mackey.Basic
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction.Conjugation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.InnerConjugation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.ShapiroConjugation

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

The independence of each summand from the choice of representative does not use the formula, and
needs only that the two Mackey subgroups have finite index in `K`. Replacing `s` by `k s h` with
`k ∈ K` and `h ∈ H` conjugates the Mackey subgroup by `k` (`TauCeti.mackeySubgroup_conj`); the
factor `h` is absorbed by an inner automorphism of `H`
(`TauCeti.groupCohomology.conjRes_mul_of_mem`), and the factor `k` by the invariance of
corestriction under conjugation (`Subgroup.groupCohomologyConj_comp_corestriction`).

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
open scoped Pointwise

namespace TauCeti.groupCohomology

open _root_.groupCohomology

universe u

variable {k G : Type u} [CommRing k] [Group G]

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
  -- For the Mackey subgroup `L` in `K`, restriction along the composite `K.subtype.comp L.subtype`
  -- is restriction to `K` followed by restriction to `L`, by definition of `Rep.resMap`. This is
  -- the form in which corestriction from `L` to `K` is natural.
  have hres : resMap (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) φ =
      (resFunctor ((mackeySubgroup s H K).subgroupOf K).subtype).map
        ((resFunctor K.subtype).map φ) :=
    rfl
  rw [doubleCosetTerm_def, doubleCosetTerm_def, map_comp_conjRes_assoc, Category.assoc, hres,
    map_comp_corestriction]

/-- Conjugation and restriction from `H` to a subgroup `L` of `K`, followed by corestriction to
`K`, is unchanged when the conjugating element `s` is replaced by `k * s * a` with `k ∈ K` and
`a ∈ H`, and `L` by its conjugate `kLk⁻¹`. The factor `a` is absorbed by an inner automorphism of
`H` (`conjRes_mul_of_mem`) and the factor `k` by the invariance of corestriction under conjugation
(`Subgroup.groupCohomologyConj_comp_corestriction`). -/
private theorem conjRes_comp_corestriction_of_eq_conj_smul (L L' : Subgroup K) [L.FiniteIndex]
    [L'.FiniteIndex] (k : K) (hL : L' = MulAut.conj k • L) (s : G) (a : H)
    (hs : ∀ y : L, s⁻¹ * (K.subtype.comp L.subtype) y * s ∈ H)
    (hs' : ∀ y : L', (k * s * a)⁻¹ * (K.subtype.comp L'.subtype) y * (k * s * a) ∈ H) (n : ℕ) :
    conjRes M H (K.subtype.comp L'.subtype) (k * s * a) hs' n ≫
        corestriction L' (res K.subtype M) n =
      conjRes M H (K.subtype.comp L.subtype) s hs n ≫ corestriction L (res K.subtype M) n := by
  subst hL
  rw [← Subgroup.groupCohomologyConj_comp_corestriction L (res K.subtype M) k n,
    Subgroup.groupCohomologyConj_eq_conjRes, ← Category.assoc, conjRes_comp_conjRes]
  exact congrArg (· ≫ _) (conjRes_mul_of_mem M H _ (k * s) _ a n)

/-- **Each summand of the double coset formula depends only on the double coset** `KsH` of its
representative `s`, in every degree. No finiteness of the index of `H` is needed beyond that of
the two Mackey subgroups in `K`. -/
theorem doubleCosetTerm_eq_of_mk_eq {s s' : G} [(mackeySubgroup s H K).IsFiniteRelIndex K]
    [(mackeySubgroup s' H K).IsFiniteRelIndex K]
    (h : DoubleCoset.mk K H s = DoubleCoset.mk K H s') (n : ℕ) :
    doubleCosetTerm H K M s n = doubleCosetTerm H K M s' n := by
  obtain ⟨k, hk, a, ha, rfl⟩ := DoubleCoset.eq.mp h
  rw [doubleCosetTerm_def, doubleCosetTerm_def]
  -- The Mackey subgroup of `k * s * a` is the conjugate by `k` of that of `s`.
  exact (conjRes_comp_corestriction_of_eq_conj_smul H K M _ _ ⟨k, hk⟩
    (by rw [mackeySubgroup_conj hk ha, Subgroup.conj_smul_subgroupOf mackeySubgroup_le_right])
    s ⟨a, ha⟩ _ _ n).symm

/-! ### The double coset formula -/

section Formula

/-- An element `y` of the Mackey subgroup `K ∩ sHs⁻¹`, read inside `K`, is conjugated into `H`
by `s⁻¹`: `s⁻¹ y s ∈ H`. -/
private theorem inv_mul_mul_mem_of_mem_mackeySubgroup (s : G)
    (y : (mackeySubgroup s H K).subgroupOf K) :
    s⁻¹ * (K.subtype.comp ((mackeySubgroup s H K).subgroupOf K).subtype) y * s ∈ H :=
  (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp y.property)).2

/-- The sum over the representatives of the right cosets of `S` of a function invariant under
left multiplication by `S` is the sum over the left cosets of its values at the inverses of their
representatives: the right coset `S x` is matched with the left coset `x⁻¹ S`. -/
private theorem sum_rightRel_out_eq_sum_out_inv {Γ X : Type*} [Group Γ] [AddCommMonoid X]
    (S : Subgroup Γ) [Fintype (Quotient (QuotientGroup.rightRel S))] [Fintype (Γ ⧸ S)]
    (f : Γ → X) (hf : ∀ h ∈ S, ∀ x, f (h * x) = f x) :
    ∑ q : Quotient (QuotientGroup.rightRel S), f q.out = ∑ q : Γ ⧸ S, f (q.out)⁻¹ :=
  Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) _ _ fun q ↦ by
    rw [QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply,
      QuotientGroup.apply_out_mk (f := fun y ↦ f y⁻¹)
        (fun y h hh ↦ by rw [mul_inv_rev, hf _ (S.inv_mem hh)]), inv_inv]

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
        sum_rightRel_out_eq_sum_out_inv H F fun h hh x ↦ hF x (h * x) (by simpa using hh)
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
        refine ((sum_rightRel_out_eq_sum_out_inv ((mackeySubgroup (r D) H K).subgroupOf K)
          (fun x : K ↦ F ((r D)⁻¹ * (x : G))) fun l hl x ↦ hF _ _ ?_).trans ?_).symm.trans ?_
        · -- `s⁻¹ x (s⁻¹ l x)⁻¹ = s⁻¹ l⁻¹ s` lies in `H`, as `l` lies in `sHs⁻¹`.
          have hl' := H.inv_mem (mem_mackeySubgroup_iff.mp (Subgroup.mem_subgroupOf.mp hl)).2
          convert hl' using 1
          push_cast
          group
        · simp only [InvMemClass.coe_inv]
        · simp only [F, mul_inv_rev, inv_inv]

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
        -- Restriction to `K` is natural in the coefficients: both sides are `map K.subtype` of
        -- the counit.
        rw [← map_comp, ← map_comp]
        exact map_congr rfl (by ext; simp) n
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

end Formula

end TauCeti.groupCohomology
