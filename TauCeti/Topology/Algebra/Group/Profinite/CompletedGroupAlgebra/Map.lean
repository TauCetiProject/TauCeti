/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Compactness.Compact
public import TauCeti.Algebra.MonoidAlgebra.MapDomain
public import TauCeti.Topology.Algebra.Group.OpenNormalSubgroup
public import TauCeti.Topology.Algebra.Group.Subgroup
public import TauCeti.Topology.Algebra.Group.Profinite.CompletedGroupAlgebra.Basic

/-!
# Functoriality of the completed group algebra

A continuous group homomorphism `f : Γ →* Δ` induces an `R`-algebra homomorphism
`completedGroupAlgebra.map R f hf : R[[Γ]] →ₐ[R] R[[Δ]]` between the completed group algebras.
At the level `V` of `R[[Δ]]` it is the map `R[Γ ⧸ f⁻¹(V)] → R[Δ ⧸ V]` induced by `f` on the
quotients, applied to the level `f⁻¹(V)` of `R[[Γ]]` (`proj_map`); the same description holds
at every level `U ≤ f⁻¹(V)` of `R[[Γ]]` (`proj_map_of_le`), which is how the levels of a
composite are compared. The map sends group elements to group elements (`map_of`) and satisfies
the two functor laws `map_id` and `map_comp`. A topological isomorphism `e : Γ ≃ₜ* Δ` therefore
induces an isomorphism of `R`-algebras `completedGroupAlgebra.domCongr R e : R[[Γ]] ≃ₐ[R] R[[Δ]]`.

When the open normal quotients of `Γ` are finite, `map` is continuous for the inverse-limit
topologies (`continuous_map`). When moreover the coefficient ring is compact Hausdorff and `f`
is surjective, `map` is surjective (`map_surjective`); the compactness is what lets the levelwise
preimages be assembled into one element. For `R = ℤ_[p]` and profinite `Γ`, `Δ` these hypotheses
are all instances, so a continuous surjection of profinite groups induces a surjection of Iwasawa
algebras.

## Main definitions

* `TauCeti.completedGroupAlgebra.map R f hf`: the `R`-algebra homomorphism `R[[Γ]] →ₐ[R] R[[Δ]]`
  induced by a continuous homomorphism `f : Γ →* Δ`.
* `TauCeti.completedGroupAlgebra.algebraOfLeCenter R hc`: the `R[[P]]`-algebra structure of
  `R[[Γ]]` for a commutative subgroup `P` contained in the centre of `Γ`.
* `TauCeti.completedGroupAlgebra.domCongr R e`: the `R`-algebra isomorphism `R[[Γ]] ≃ₐ[R] R[[Δ]]`
  induced by a topological isomorphism `e : Γ ≃ₜ* Δ`.

## Main results

* `TauCeti.completedGroupAlgebra.proj_map`, `TauCeti.completedGroupAlgebra.proj_map_of_le`: the
  levelwise description of `map`; `TauCeti.completedGroupAlgebra.mapDomain_map_proj_of_le` is the
  compatibility between the levels of `R[[Γ]]` behind it.
* `TauCeti.completedGroupAlgebra.proj_map_eq_zero_iff`: the level `V` of `map R f hf x` vanishes
  exactly when the level `f⁻¹(V)` of `x` does.
* `TauCeti.completedGroupAlgebra.map_of`: `map` sends the group element `γ` to the group element
  `f γ`.
* `TauCeti.completedGroupAlgebra.map_id`, `TauCeti.completedGroupAlgebra.map_comp`,
  `TauCeti.completedGroupAlgebra.map_map_of_comp_eq`: the functor laws.
* `TauCeti.completedGroupAlgebra.map_apply_of_forall_eq_one`: a trivial homomorphism induces the
  augmentation followed by the scalars.
* `TauCeti.completedGroupAlgebra.range_map_le_center`: the completed group algebra of a central
  subgroup is central.
* `TauCeti.completedGroupAlgebra.algebraMap_algebraOfLeCenter`: under `algebraOfLeCenter`, an
  element of `R[[P]]` acts through the map induced by the inclusion.
* `TauCeti.completedGroupAlgebra.continuous_map`: `map` is continuous when the open normal
  quotients of `Γ` are finite.
* `TauCeti.completedGroupAlgebra.map_surjective`: `map` is surjective when `f` is, for a compact
  Hausdorff coefficient ring.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 5.3.
* J. P. Labute, *Classification of Demushkin groups*, Canad. J. Math. 19 (1967), Section 1.5.
-/

public section

namespace TauCeti

universe u v w

variable (R : Type u) [CommRing R] {Γ : Type v} [Group Γ] [TopologicalSpace Γ]
  {Δ : Type w} [Group Δ] [TopologicalSpace Δ]

namespace completedGroupAlgebra

variable (f : Γ →* Δ) (hf : Continuous f)

omit [TopologicalSpace Δ] in
/-- The image of the projection of `x` at the level `U'` of `R[[Γ]]` under the map
`R[Γ ⧸ U'] → R[Δ ⧸ V]` induced by `f` can be read from any level `U ≤ U'`: it is the image of the
projection of `x` at `U` under the map `R[Γ ⧸ U] → R[Δ ⧸ V]` induced by `f`. This is the
compatibility between the levels of `R[[Γ]]` that the levelwise description of `map` rests on. -/
theorem mapDomain_map_proj_of_le {U U' : OpenNormalSubgroup Γ} (hUU' : U ≤ U') (V : Subgroup Δ)
    [V.Normal] (h : U'.toSubgroup ≤ V.comap f) (x : completedGroupAlgebra R Γ) :
    MonoidAlgebra.mapDomain (QuotientGroup.map U'.toSubgroup V f h) (proj R Γ U' x) =
      MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V f fun _ hg ↦ h (hUU' hg))
        (proj R Γ U x) := by
  rw [← mapDomain_mapOfLE_proj hUU', MonoidAlgebra.mapDomain_mapDomain, ← MonoidHom.coe_comp,
    QuotientGroup.map_comp_mapOfLE]

/-- The `R`-algebra homomorphism `R[[Γ]] →ₐ[R] R[[Δ]]` induced by a continuous group
homomorphism `f : Γ →* Δ`: at the level `V` of `R[[Δ]]` it applies the map
`R[Γ ⧸ f⁻¹(V)] → R[Δ ⧸ V]` induced by `f` to the level `f⁻¹(V)` of `R[[Γ]]` (`proj_map`). It sends
group elements to group elements (`map_of`) and satisfies the functor laws `map_id` and
`map_comp`. -/
noncomputable def map : completedGroupAlgebra R Γ →ₐ[R] completedGroupAlgebra R Δ :=
  lift R Δ
    (fun V ↦ (MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.map (V.comap f hf).toSubgroup
      V.toSubgroup f (V.toSubgroup_comap f hf).le)).comp (proj R Γ (V.comap f hf)))
    fun V W hVW x ↦ by
      have h : V.comap f hf ≤ W.comap f hf := fun _ hg ↦
        OpenNormalSubgroup.mem_comap.mpr (hVW (OpenNormalSubgroup.mem_comap.mp hg))
      simp only [AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]
      rw [MonoidAlgebra.mapDomain_mapDomain, ← MonoidHom.coe_comp, QuotientGroup.mapOfLE_comp_map,
        mapDomain_map_proj_of_le R f h]

/-- The projection of `map R f hf x` at the level `V` of `R[[Δ]]` is the image of the projection
of `x` at the level `f⁻¹(V)` of `R[[Γ]]` under the map induced by `f` on the quotients. -/
@[simp]
theorem proj_map (V : OpenNormalSubgroup Δ) (x : completedGroupAlgebra R Γ) :
    proj R Δ V (map R f hf x) =
      MonoidAlgebra.mapDomain (QuotientGroup.map (V.comap f hf).toSubgroup V.toSubgroup f
        (V.toSubgroup_comap f hf).le) (proj R Γ (V.comap f hf) x) := by
  rw [map, proj_lift, AlgHom.comp_apply, MonoidAlgebra.mapDomainAlgHom_apply]

/-- The composite of `map R f hf` with the projection at the level `V` of `R[[Δ]]` is the
projection at the level `f⁻¹(V)` of `R[[Γ]]` followed by the map induced by `f` on the
quotients. -/
@[simp]
theorem proj_comp_map (V : OpenNormalSubgroup Δ) :
    (proj R Δ V).comp (map R f hf) =
      (MonoidAlgebra.mapDomainAlgHom R R (QuotientGroup.map (V.comap f hf).toSubgroup V.toSubgroup
        f (V.toSubgroup_comap f hf).le)).comp (proj R Γ (V.comap f hf)) := by
  rw [map, proj_comp_lift]

/-- The projection of `map R f hf x` at the level `V` of `R[[Δ]]` can be read from any level
`U` of `R[[Γ]]` that `f` maps into `V`: it is the image of the projection of `x` at `U` under
the map `R[Γ ⧸ U] → R[Δ ⧸ V]` induced by `f`. -/
theorem proj_map_of_le (U : OpenNormalSubgroup Γ) (V : OpenNormalSubgroup Δ)
    (h : U.toSubgroup ≤ V.toSubgroup.comap f) (x : completedGroupAlgebra R Γ) :
    proj R Δ V (map R f hf x) =
      MonoidAlgebra.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup f h) (proj R Γ U x) := by
  have hU : U ≤ V.comap f hf := fun _ hg ↦ OpenNormalSubgroup.mem_comap.mpr (h hg)
  rw [proj_map, mapDomain_map_proj_of_le R f hU]

/-- The projection of `map R f hf x` at the level `V` of `R[[Δ]]` vanishes exactly when the
projection of `x` at the level `f⁻¹(V)` of `R[[Γ]]` does: the map `R[Γ ⧸ f⁻¹(V)] → R[Δ ⧸ V]`
induced by `f` is injective. -/
theorem proj_map_eq_zero_iff (V : OpenNormalSubgroup Δ) (x : completedGroupAlgebra R Γ) :
    proj R Δ V (map R f hf x) = 0 ↔ proj R Γ (V.comap f hf) x = 0 := by
  rw [proj_map]
  exact (MonoidAlgebra.mapDomain_injective
    ((_root_.QuotientGroup.map_injective_iff _ V.toSubgroup f _).mpr
      (V.toSubgroup_comap f hf).ge)).eq_iff'
      (MonoidAlgebra.mapDomain_zero (R := R) _)

/-- The induced map sends the group element `γ` to the group element `f γ`. -/
@[simp]
theorem map_of (γ : Γ) : map R f hf (of R Γ γ) = of R Δ (f γ) :=
  ext fun V ↦ by
    rw [proj_map, proj_of, proj_of, MonoidAlgebra.mapDomain_single, QuotientGroup.map_mk]

/-- **A trivial homomorphism induces the augmentation.** If `f` sends every element of `Γ` to
`1`, the induced map sends `x` to the scalar `augmentation R Γ x`. -/
theorem map_apply_of_forall_eq_one (h : ∀ γ, f γ = 1) (x : completedGroupAlgebra R Γ) :
    map R f hf x = algebraMap R (completedGroupAlgebra R Δ) (augmentation R Γ x) := by
  refine ext fun V ↦ ?_
  have hle : (⊤ : OpenNormalSubgroup Γ).toSubgroup ≤ V.toSubgroup.comap f := fun γ _ ↦ by
    simp [h γ]
  rw [proj_map_of_le R f hf ⊤ V hle, AlgHom.commutes, ← augmentation_proj ⊤ x]
  -- Every element of `Γ ⧸ Γ` is sent to `1`, so the image is the coefficient sum at `1`.
  induction proj R Γ ⊤ x using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => rw [MonoidAlgebra.mapDomain_add, ha, hb, map_add, map_add]
  | single g r =>
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective g
    simp [h γ]

/-- The map induced by the identity is the identity. -/
@[simp]
theorem map_id : map R (MonoidHom.id Γ) continuous_id = AlgHom.id R (completedGroupAlgebra R Γ) :=
  algHom_ext fun U ↦ AlgHom.ext fun x ↦ by
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.id_apply,
      proj_map_of_le R _ _ U U (Subgroup.comap_id U.toSubgroup).ge]
    simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem map_comp {E : Type*} [Group E] [TopologicalSpace E] (g : Δ →* E) (hg : Continuous g) :
    map R (g.comp f) (hg.comp hf) = (map R g hg).comp (map R f hf) :=
  algHom_ext fun W ↦ AlgHom.ext fun x ↦ by
    have h : ((W.comap g hg).comap f hf).toSubgroup ≤ W.toSubgroup.comap (g.comp f) := by
      rw [OpenNormalSubgroup.toSubgroup_comap, OpenNormalSubgroup.toSubgroup_comap,
        Subgroup.comap_comap]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgHom.comp_apply, proj_map_of_le R _ _ _ W h,
      proj_map, proj_map, MonoidAlgebra.mapDomain_mapDomain, ← MonoidHom.coe_comp]
    congr 2
    exact (QuotientGroup.map_comp_map _ _ _ f g _ _ h).symm

/-- Applying `map R f hf` and then `map R g hg` agrees with applying `map R (g.comp f)`. -/
theorem map_map {E : Type*} [Group E] [TopologicalSpace E] (g : Δ →* E) (hg : Continuous g)
    (x : completedGroupAlgebra R Γ) :
    map R g hg (map R f hf x) = map R (g.comp f) (hg.comp hf) x := by
  rw [← AlgHom.comp_apply, ← map_comp]

omit f hf in
/-- Two continuous homomorphisms that agree pointwise induce the same map on completed group
algebras. -/
theorem map_congr {f₁ f₂ : Γ →* Δ} {hf₁ : Continuous f₁} {hf₂ : Continuous f₂}
    (h : ∀ γ, f₁ γ = f₂ γ) : map R f₁ hf₁ = map R f₂ hf₂ := by
  obtain rfl : f₁ = f₂ := MonoidHom.ext h
  rfl

/-- Applying `map R f hf` and then `map R g hg` agrees with `map R k hk` whenever `g (f γ) = k γ`
for all `γ`. -/
theorem map_map_of_comp_eq {E : Type*} [Group E] [TopologicalSpace E]
    (g : Δ →* E) (hg : Continuous g) (k : Γ →* E) (hk : Continuous k)
    (h : ∀ γ, g (f γ) = k γ) (x : completedGroupAlgebra R Γ) :
    map R g hg (map R f hf x) = map R k hk x := by
  rw [map_map]
  exact AlgHom.congr_fun (map_congr R h) x

/-- **The completed group algebra of a central subgroup is central.** If `f` takes values in the
centre of `Δ`, the image of `R[[Γ]]` lies in the centre of `R[[Δ]]`: at every level `V` the map
`R[Γ ⧸ f⁻¹(V)] → R[Δ ⧸ V]` lands in the group algebra of a central subgroup of `Δ ⧸ V`. -/
theorem range_map_le_center (hc : f.range ≤ Subgroup.center Δ) :
    (map R f hf).range ≤ Subalgebra.center R (completedGroupAlgebra R Δ) := by
  intro z hz
  obtain ⟨x, rfl⟩ := (AlgHom.mem_range _).mp hz
  refine Subalgebra.mem_center_iff.mpr fun y ↦ ext fun V ↦ ?_
  rw [map_mul, map_mul, proj_map]
  refine (MonoidAlgebra.mapDomain_commute (fun q n ↦ ?_) _ _).eq.symm
  obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective n
  rw [QuotientGroup.map_mk]
  have h : Commute (f γ) g := (Subgroup.mem_center_iff.mp (hc ⟨γ, rfl⟩) g).symm
  exact h.map (QuotientGroup.mk' V.toSubgroup)

/-- **The `R[[P]]`-algebra structure of `R[[Γ]]`** for a commutative subgroup `P` contained in the
centre of `Γ`: scalars act through the map `R[[P]] → R[[Γ]]` induced by the inclusion, whose image
is central. It is not an instance, since it depends on the hypothesis `hc`. -/
noncomputable abbrev algebraOfLeCenter {P : Subgroup Γ} [IsMulCommutative P]
    (hc : P ≤ Subgroup.center Γ) :
    Algebra (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) :=
  (map R P.subtype P.continuous_subtype).toRingHom.toAlgebra' fun c x ↦
    (Subalgebra.mem_center_iff.mp (range_map_le_center R P.subtype P.continuous_subtype
      (by rw [Subgroup.range_subtype]; exact hc) ⟨c, rfl⟩) x).symm

variable {R} in
/-- Under `algebraOfLeCenter`, an element of `R[[P]]` acts through the map induced by the
inclusion `P → Γ`. -/
@[simp]
theorem algebraMap_algebraOfLeCenter {P : Subgroup Γ} [IsMulCommutative P]
    (hc : P ≤ Subgroup.center Γ) (c : completedGroupAlgebra R P) :
    letI := algebraOfLeCenter R hc
    algebraMap (completedGroupAlgebra R P) (completedGroupAlgebra R Γ) c =
      map R P.subtype P.continuous_subtype c :=
  rfl

/-- The `R`-algebra isomorphism `R[[Γ]] ≃ₐ[R] R[[Δ]]` induced by a topological isomorphism
`e : Γ ≃ₜ* Δ`; its underlying map is `map R e (map_continuous e)`, and its inverse is
induced by `e.symm`. -/
noncomputable def domCongr (e : Γ ≃ₜ* Δ) :
    completedGroupAlgebra R Γ ≃ₐ[R] completedGroupAlgebra R Δ :=
  AlgEquiv.ofAlgHom (map R (e : Γ →* Δ) (map_continuous e))
    (map R (e.symm : Δ →* Γ) (map_continuous e.symm))
    ((map_comp R (e.symm : Δ →* Γ) (map_continuous e.symm) (e : Γ →* Δ)
      (map_continuous e)).symm.trans <| by
      convert map_id R using 2
      exact MonoidHom.ext fun x ↦ by simp)
    ((map_comp R (e : Γ →* Δ) (map_continuous e) (e.symm : Δ →* Γ)
      (map_continuous e.symm)).symm.trans <| by
      convert map_id R using 2
      exact MonoidHom.ext fun x ↦ by simp)

@[simp]
theorem coe_domCongr (e : Γ ≃ₜ* Δ) :
    ⇑(domCongr R e) = map R (e : Γ →* Δ) (map_continuous e) :=
  (rfl)

@[simp]
theorem domCongr_symm (e : Γ ≃ₜ* Δ) : (domCongr R e).symm = domCongr R e.symm :=
  (rfl)

/-- The isomorphism induced by `e` sends the group element `γ` to the group element `e γ`. -/
@[simp]
theorem domCongr_of (e : Γ ≃ₜ* Δ) (γ : Γ) : domCongr R e (of R Γ γ) = of R Δ (e γ) :=
  map_of R (e : Γ →* Δ) (map_continuous e) γ

/-- Conjugating a group by `u` induces conjugation by `of R Γ u` on its completed group algebra. -/
theorem map_conj (u : Γ) (hu : Continuous (MulAut.conj u : Γ →* Γ))
    (x : completedGroupAlgebra R Γ) :
    map R (MulAut.conj u : Γ →* Γ) hu x = of R Γ u * x * of R Γ u⁻¹ := by
  refine ext fun V ↦ ?_
  have hV : V.toSubgroup ≤ V.toSubgroup.comap (MulAut.conj u : Γ →* Γ) := fun g hg ↦ by
    simpa [MulAut.conj_apply] using V.isNormal'.conj_mem g hg u
  rw [proj_map_of_le R (MulAut.conj u : Γ →* Γ) hu V V hV, map_mul, map_mul, proj_of, proj_of]
  generalize proj R Γ V x = y
  induction y using MonoidAlgebra.induction_on with
  | of m =>
    obtain ⟨γ, rfl⟩ := QuotientGroup.mk_surjective m
    simp only [MonoidAlgebra.of_apply, MonoidAlgebra.mapDomain_single, QuotientGroup.map_mk,
      MonoidHom.coe_ofClass, MulAut.conj_apply, MonoidAlgebra.single_mul_single, mul_one,
      ← QuotientGroup.mk_mul]
  | add a b ha hb => simp only [MonoidAlgebra.mapDomain_add, mul_add, add_mul, ha, hb]
  | smul r a ha =>
    simp only [MonoidAlgebra.mapDomain_smul, mul_smul_comm, smul_mul_assoc, ha]

section TopologicalSpace

variable [TopologicalSpace R] [ContinuousAdd R]
  [∀ U : OpenNormalSubgroup Γ, Finite (Γ ⧸ U.toSubgroup)]

/-- When the open normal quotients of `Γ` are finite, the induced map between the completed
group algebras is continuous for the inverse-limit topologies. -/
theorem continuous_map : Continuous (map R f hf) := by
  classical
  refine continuous_iff.mpr fun V g ↦ ?_
  let _ := Fintype.ofFinite (Γ ⧸ (V.comap f hf).toSubgroup)
  simp only [proj_map, MonoidAlgebra.coeff_mapDomain, Finsupp.mapDomain_fintype,
    sum_apply, Finsupp.single_apply]
  exact continuous_finsetSum _ fun h _ ↦ by
    split_ifs
    · exact continuous_coeff_proj R Γ _ h
    · exact continuous_const

/-- When the open normal quotients of `Γ` are finite and the coefficient ring is compact
Hausdorff, the map induced by a continuous surjection `f : Γ →* Δ` between the completed group
algebras is surjective. For `R = ℤ_[p]` and profinite `Γ` all the hypotheses on `R` and `Γ` are
instances. -/
theorem map_surjective [T2Space R] [CompactSpace R] (hs : Function.Surjective f) :
    Function.Surjective (map R f hf) := by
  refine surjective_of_isClosed_of_exists_proj_eq (fun y V ↦ ?_) (fun y V ↦ ?_)
  · have : {x | proj R Δ V (map R f hf x) = proj R Δ V y} =
        ⋂ g, {x | (proj R Δ V (map R f hf x)).coeff g = (proj R Δ V y).coeff g} := by
      ext x
      simp only [Set.mem_iInter, Set.mem_ofPred_eq, ← MonoidAlgebra.coeff_inj, Finsupp.ext_iff]
    rw [this]
    exact isClosed_iInter fun g ↦
      isClosed_eq ((continuous_coeff_proj R Δ V g).comp (continuous_map R f hf)) continuous_const
  · -- The level `V` is reached from the level `f⁻¹(V)`.
    obtain ⟨z, hz⟩ := MonoidAlgebra.mapDomain_surjective
      (QuotientGroup.map_surjective_of_surjective (V.comap f hf).toSubgroup V.toSubgroup f
        (QuotientGroup.mk_surjective.comp hs) (V.toSubgroup_comap f hf).le) (proj R Δ V y)
    obtain ⟨x, rfl⟩ := proj_surjective R Γ (V.comap f hf) z
    exact ⟨x, by rw [proj_map, hz]⟩

end TopologicalSpace

end completedGroupAlgebra

end TauCeti
