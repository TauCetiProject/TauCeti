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
* `TauCeti.completedGroupAlgebra.map_id`, `TauCeti.completedGroupAlgebra.map_comp`: the functor
  laws.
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
* `TauCeti.completedGroupAlgebra.map_smul_of_forall_of_smul`: a continuous coefficient-linear
  map intertwining the group elements is semilinear for the induced homomorphism of completed
  group algebras when that homomorphism is continuous (see `continuous_map`).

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

/-- An element intertwining two group homomorphisms also intertwines their maps on completed
group algebras. This applies in particular to conjugation by a coset representative. -/
theorem of_mul_map_eq_map_mul_of (g : Γ →* Δ) (hg : Continuous g) (d : Δ)
    (h : ∀ a, d * f a = g a * d) (x : completedGroupAlgebra R Γ) :
    of R Δ d * map R f hf x = map R g hg x * of R Δ d := by
  -- Approximate simultaneously at the two source levels needed for each target level.
  refine ext fun V ↦ ?_
  let U := V.comap f hf ⊓ V.comap g hg
  obtain ⟨y, hy, he⟩ := exists_mem_span_range_of_proj_eq R Γ x U
  have hy' : of R Δ d * map R f hf y = map R g hg y * of R Δ d := by
    refine LinearMap.eqOn_span
      (f := (LinearMap.mulLeft R (of R Δ d)).comp (map R f hf).toLinearMap)
      (g := (LinearMap.mulRight R (of R Δ d)).comp (map R g hg).toLinearMap) ?_ hy
    rintro _ ⟨a, rfl⟩
    simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
      AlgHom.toLinearMap_apply, map_of, ← map_mul, h]
  have hf' : U.toSubgroup ≤ V.toSubgroup.comap f := fun _ ha ↦
    OpenNormalSubgroup.mem_comap.mp ha.1
  have hg' : U.toSubgroup ≤ V.toSubgroup.comap g := fun _ ha ↦
    OpenNormalSubgroup.mem_comap.mp ha.2
  simpa only [map_mul, proj_map_of_le R f hf U V hf', proj_map_of_le R g hg U V hg', he]
    using congrArg (proj R Δ V) hy'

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

namespace TauCeti.completedGroupAlgebra

variable {R Γ Δ M N : Type*} [CommRing R] [TopologicalSpace R]
  [Group Γ] [TopologicalSpace Γ]
  [Group Δ] [TopologicalSpace Δ]
  [AddCommMonoid M] [Module R M] [Module (completedGroupAlgebra R Γ) M]
  [IsScalarTower R (completedGroupAlgebra R Γ) M] [TopologicalSpace M]
  [ContinuousSMul (completedGroupAlgebra R Γ) M]
  [AddCommMonoid N] [Module R N] [Module (completedGroupAlgebra R Δ) N]
  [IsScalarTower R (completedGroupAlgebra R Δ) N] [TopologicalSpace N] [T2Space N]
  [ContinuousSMul (completedGroupAlgebra R Δ) N]

/-- A continuous coefficient-linear map intertwining the group elements is semilinear
for the induced homomorphism of completed group algebras, provided the latter is
continuous. See `continuous_map` for sufficient conditions. -/
theorem map_smul_of_forall_of_smul (φ : Γ →* Δ) (hφ : Continuous φ)
    (hmap : Continuous (map R φ hφ)) (f : M →L[R] N)
    (hf : ∀ γ m, f (of R Γ γ • m) = of R Δ (φ γ) • f m)
    (a : completedGroupAlgebra R Γ) (m : M) :
    f (a • m) = map R φ hφ a • f m := by
  let l : completedGroupAlgebra R Γ →ₗ[R] N :=
    f.toLinearMap.comp ((LinearMap.id (R := R)).smulRight m)
  let r : completedGroupAlgebra R Γ →ₗ[R] N :=
    ((LinearMap.id (R := R)).smulRight (f m)).comp (map R φ hφ).toLinearMap
  have hl : Continuous l := f.continuous.comp (continuous_id.smul continuous_const)
  have hr : Continuous r := hmap.smul continuous_const
  have h := linearMap_ext_of_continuous hl hr fun γ ↦ by
    simpa only [l, r, LinearMap.comp_apply, LinearMap.smulRight_apply, LinearMap.id_apply,
      AlgHom.toLinearMap_apply, map_of, ContinuousLinearMap.coe_coe] using hf γ m
  exact LinearMap.congr_fun h a

end TauCeti.completedGroupAlgebra
