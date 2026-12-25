/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.DimensionShifting.Basic
public import TauCeti.RepresentationTheory.Homological.ContCohomology.Inflation.ConnectingMap
import TauCeti.RepresentationTheory.Homological.ContCohomology.CohomologyComparison
import TauCeti.RepresentationTheory.Homological.ContCohomology.DegreeZero
import TauCeti.Topology.Algebra.Group.Profinite.Section

/-!
# Inflation is an isomorphism for coefficients that are acyclic on the subgroup

Let `N` be a closed normal subgroup of a profinite group `G`, and `M` a discrete `G`-module with
`Hⁱ(N, M) = 0` for every `i > 0`. Then inflation

```text
Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M)
```

is an isomorphism in every degree `n`. This is the degenerate case of the Hochschild-Serre spectral
sequence. It is obtained here without a spectral sequence, by dimension shifting along
`0 → M → Coind_1^G M → Coind_1^G M ⧸ M → 0`: the middle term is acyclic on `N`, and its
`N`-invariants are acyclic for `G ⧸ N`.

## Main results

* `TauCeti.ContCohomology.isIso_infl_of_forall_subsingleton`: inflation is an isomorphism in every
  degree if `M` has no cohomology on `N` in positive degrees.
* `TauCeti.ContCohomology.subsingleton_continuousCohomology_subgroup_discreteCoind_bot`: the
  coinduced module `Coind_1^G M` is acyclic on each closed subgroup of `G`.
* `TauCeti.ContCohomology.subsingleton_continuousCohomology_quotient_discreteCoind_bot`: the
  `N`-invariants of `Coind_1^G M` are acyclic for `G ⧸ N`.
* `TauCeti.ContCohomology.subsingleton_continuousCohomology_subgroup_coindQuotient`: on a closed
  subgroup, the cokernel `Coind_1^G M ⧸ M` has no cohomology in a positive degree if `M` has none
  one degree higher.
* `TauCeti.isIso_ofDiscreteModuleQuotient`: the two descriptions of the invariants `M ^ N` as a
  topological representation of `G ⧸ N` are isomorphic.

## References

* J.-P. Serre, *Galois Cohomology*, Chapter I, §2.6 and §3.3.
* J. Neukirch, A. Schmidt, K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.3.7), (1.6.7)
  and (2.4.1).
-/

public section

open CategoryTheory

namespace TauCeti

universe u

section Dictionary

variable (G : Type*) [Group G] (M : Type*) [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] (N : Subgroup G) [N.Normal]

/-- The dictionary morphism from the discrete `G ⧸ N`-module `M ^ N` to the canonical invariants
of the topological representation of `M` is an isomorphism. -/
instance isIso_ofDiscreteModuleQuotient : IsIso (ofDiscreteModuleQuotient G M N) := by
  let d := (ofDiscreteModuleQuotient G M N).hom
  have hd (m : FixedPoints.addSubgroup N M) : (d m).val = (m : M) :=
    ofDiscreteModuleQuotient_apply G M N m
  have hinj : Function.Injective d := fun a b h ↦
    Subtype.ext ((hd a).symm.trans ((congrArg (fun z ↦ z.val) h).trans (hd b)))
  have hsurj : Function.Surjective d := fun x ↦
    ⟨⟨x.val, (FixedPoints.mem_addSubgroup N M _).2 fun n ↦
      (ContRepresentation.mem_invariants _).1 x.property n⟩, Subtype.ext (hd _)⟩
  let e := LinearEquiv.ofBijective d.toContinuousLinearMap.toLinearMap ⟨hinj, hsurj⟩
  have hs (m : FixedPoints.addSubgroup N M) : e.symm (d m) = m := e.symm_apply_apply m
  have hs' (x) : d (e.symm x) = x := e.apply_symm_apply x
  have : DiscreteTopology (TopRep.quotientToInvariants (ofDiscreteModule ℤ G M) N).V :=
    DiscreteTopology.of_continuous_injective
      (f := fun x ↦ (x.val : M)) continuous_subtypeVal Subtype.val_injective
  refine ⟨TopRep.ofHom
    { toContinuousLinearMap := ⟨e.symm.toLinearMap, continuous_of_discreteTopology⟩
      isIntertwining' := fun q ↦ ?_ }, ?_, ?_⟩
  · ext x
    obtain ⟨m, rfl⟩ := hsurj x
    have h := DFunLike.congr_fun (d.isIntertwining' q) m
    exact congrArg Subtype.val ((congrArg e.symm h.symm).trans ((hs _).trans (congrArg
      ((ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M)).ρ q) (hs m)).symm))
  · ext m
    exact hs m
  · ext x
    exact congrArg Subtype.val (hs' x)

end Dictionary

namespace ContCohomology

section Retract

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

/-- The source of a split monomorphism into a trivial topological module is trivial. -/
private theorem subsingleton_of_comp_eq_id {X Y : TopModuleCat ℤ} (i : X ⟶ Y) (ρ : Y ⟶ X)
    (h : i ≫ ρ = 𝟙 X) [Subsingleton Y] : Subsingleton X := ⟨fun x y ↦ by
  have key (z : X) : ρ.hom (i.hom z) = z := ConcreteCategory.congr_hom h z
  rw [← key x, ← key y, Subsingleton.elim (i.hom x) (i.hom y)]⟩

/-- A discrete `G`-module that is an equivariant retract of the module coinduced from it along the
unit is acyclic. -/
private theorem subsingleton_continuousCohomology_of_retraction {X : Type u} [AddCommGroup X]
    [TopologicalSpace X] [DiscreteTopology X] [DistribMulAction G X] [ContinuousSMul G X]
    (r : DiscreteCoind G ⊥ X →+ X) (hr : ∀ (g : G) (f : DiscreteCoind G ⊥ X), r (g • f) = g • r f)
    (h : ∀ x : X, r (DiscreteCoind.unit G ⊥ X x) = x) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G X)) := by
  let i := ofDiscreteModuleMap (DiscreteCoind.unit G ⊥ X).toAddMonoidHom.toIntLinearMap
    fun g x ↦ map_smul (DiscreteCoind.unit G ⊥ X) g x
  let ρ := ofDiscreteModuleMap r.toIntLinearMap hr
  have hid : i ≫ ρ = 𝟙 _ := by
    ext x
    exact h x
  have hF : (continuousCohomologyFunctor ℤ G (n + 1)).map i ≫
      (continuousCohomologyFunctor ℤ G (n + 1)).map ρ = 𝟙 _ := by
    rw [← CategoryTheory.Functor.map_comp, hid, CategoryTheory.Functor.map_id]
  exact subsingleton_of_comp_eq_id (X := continuousCohomology (n + 1) (ofDiscreteModule ℤ G X))
    (Y := continuousCohomology (n + 1) (ofDiscreteModule ℤ G (DiscreteCoind G ⊥ X))) _ _ hF

end Retract

section Coinduced

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (M : Type u) [AddCommGroup M] [DistribMulAction (⊥ : Subgroup G) M]

/-- A continuous section of `G → G ⧸ U` writes each element of `G` as a product of its
representative and an element of `U`, continuously and compatibly with right translation. -/
private theorem exists_continuous_decomposition [TotallyDisconnectedSpace G] {U : Subgroup G}
    (hU : IsClosed (U : Set G)) :
    ∃ (σ : G → G) (ν : G → U), Continuous σ ∧ Continuous ν ∧ (∀ x (u : U), σ (x * u) = σ x) ∧
      (∀ x (u : U), ν (x * u) = ν x * u) ∧ ∀ x, σ x * ν x = x := by
  obtain ⟨s, hsc, hs, -⟩ := TauCeti.exists_continuous_section U hU
  have hσ : Continuous fun x : G ↦ s (QuotientGroup.mk x) :=
    hsc.comp QuotientGroup.continuous_mk
  have hmk (x : G) (u : U) : (QuotientGroup.mk (x * u) : G ⧸ U) = QuotientGroup.mk x :=
    QuotientGroup.mk_mul_of_mem x u.property
  refine ⟨fun x ↦ s (QuotientGroup.mk x),
    fun x ↦ ⟨(s (QuotientGroup.mk x))⁻¹ * x, QuotientGroup.eq.mp (hs _)⟩, hσ,
    (hσ.inv.mul continuous_id).subtype_mk _, fun x u ↦ congrArg s (hmk x u), fun x u ↦ ?_,
    fun x ↦ mul_inv_cancel_left _ _⟩
  apply Subtype.ext
  simp only [hmk, Subgroup.coe_mul, mul_assoc]

/-- **The coinduced module `Coind_1^G M` is acyclic on each closed subgroup** `U` of a profinite
group `G`. -/
theorem subsingleton_continuousCohomology_subgroup_discreteCoind_bot [TotallyDisconnectedSpace G]
    {U : Subgroup G} (hU : IsClosed (U : Set G)) (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ U (DiscreteCoind G ⊥ M))) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  obtain ⟨σ, ν, hσ, hν, hσu, hνu, hσν⟩ := exists_continuous_decomposition hU
  let r : DiscreteCoind U ⊥ (DiscreteCoind G ⊥ M) →+ DiscreteCoind G ⊥ M :=
    { toFun := fun F ↦ DiscreteCoind.mk G ⊥ M (fun x ↦ F (ν x) (σ x))
        ((IsLocallyConstant.iff_eventually_eq _).2 fun x ↦ by
          filter_upwards [(F.isLocallyConstant.comp_continuous hν).eventually_eq x,
            ((F (ν x)).isLocallyConstant.comp_continuous hσ).eventually_eq x] with y h₁ h₂
          exact (DFunLike.congr_fun h₁ (σ y)).trans h₂)
        (fun v x ↦ by
          obtain rfl : v = 1 := Subsingleton.elim v 1
          rw [Subgroup.coe_one, one_mul, one_smul])
      map_zero' := DiscreteCoind.ext fun _ ↦ rfl
      map_add' := fun _ _ ↦ DiscreteCoind.ext fun _ ↦ rfl }
  have hr (F) (x : G) : r F x = F (ν x) (σ x) := rfl
  refine subsingleton_continuousCohomology_of_retraction r (fun u F ↦ ?_) (fun f ↦ ?_) n
  · ext x
    calc r (u • F) x = (u • F) (ν x) (σ x) := hr _ _
      _ = F (ν (x * u)) (σ (x * u)) := by rw [DiscreteCoind.coe_smul, hνu, hσu]
      _ = (u • r F) x := (DiscreteCoind.coe_smul (u : G) (r F) x).symm
  · ext x
    calc r (DiscreteCoind.unit U ⊥ (DiscreteCoind G ⊥ M) f) x
        = DiscreteCoind.unit U ⊥ (DiscreteCoind G ⊥ M) f (ν x) (σ x) := hr _ _
      _ = (((ν x : U) : G) • f) (σ x) := by rw [DiscreteCoind.unit_apply, Subgroup.smul_def]
      _ = f x := by rw [DiscreteCoind.coe_smul, hσν]

/-- **The `N`-invariants of the coinduced module `Coind_1^G M` are acyclic for `G ⧸ N`**, for a
normal subgroup `N` of a compact group `G`. -/
theorem subsingleton_continuousCohomology_quotient_discreteCoind_bot (N : Subgroup G) [N.Normal]
    (n : ℕ) :
    Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M)))) := by
  let r₀ (F : DiscreteCoind (G ⧸ N) ⊥ (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M))) :
      DiscreteCoind G ⊥ M :=
    DiscreteCoind.mk G ⊥ M (fun x ↦ (F (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1)
      ((F.isLocallyConstant.comp_continuous QuotientGroup.continuous_mk).comp
        fun f ↦ (f : DiscreteCoind G ⊥ M) 1)
      (fun v x ↦ by
        obtain rfl : v = 1 := Subsingleton.elim v 1
        rw [Subgroup.coe_one, one_mul, one_smul])
  have hr₀ (F) (x : G) : r₀ F x = (F (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1 := rfl
  let r : DiscreteCoind (G ⧸ N) ⊥ (FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M)) →+
      FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M) :=
    { toFun := fun F ↦ ⟨r₀ F, (FixedPoints.mem_addSubgroup N _ _).2 fun u ↦ by
        ext x
        calc (u • r₀ F) x = r₀ F (x * u) := DiscreteCoind.coe_smul (u : G) (r₀ F) x
          _ = r₀ F x := by rw [hr₀, hr₀, QuotientGroup.mk_mul_of_mem x u.property]⟩
      map_zero' := Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl)
      map_add' := fun _ _ ↦ Subtype.ext (DiscreteCoind.ext fun _ ↦ rfl) }
  refine subsingleton_continuousCohomology_of_retraction r (fun q F ↦ ?_) (fun f ↦ ?_) n
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    refine Eq.trans ?_ (N.fixedPoints_subtype_quotientMk_smul g (r F)).symm
    ext x
    calc r₀ ((QuotientGroup.mk g : G ⧸ N) • F) x
        = (((QuotientGroup.mk g : G ⧸ N) • F) (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1 :=
          hr₀ _ _
      _ = r₀ F (x * g) := by rw [DiscreteCoind.coe_smul, hr₀, QuotientGroup.mk_mul]
      _ = (g • r₀ F) x := (DiscreteCoind.coe_smul g (r₀ F) x).symm
  · apply Subtype.ext
    ext x
    have hx := N.fixedPoints_subtype_quotientMk_smul x f
    calc r₀ (DiscreteCoind.unit (G ⧸ N) ⊥ _ f) x
        = (DiscreteCoind.unit (G ⧸ N) ⊥ _ f (QuotientGroup.mk x) : DiscreteCoind G ⊥ M) 1 :=
          hr₀ _ _
      _ = (((QuotientGroup.mk x : G ⧸ N) • f : FixedPoints.addSubgroup N (DiscreteCoind G ⊥ M)) :
            DiscreteCoind G ⊥ M) 1 := by rw [DiscreteCoind.unit_apply]
      _ = (x • (f : DiscreteCoind G ⊥ M)) 1 := DFunLike.congr_fun hx 1
      _ = (f : DiscreteCoind G ⊥ M) x := by rw [DiscreteCoind.coe_smul, one_mul]

end Coinduced

section CoindQuotient

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {M : Type u} [AddCommGroup M] [TopologicalSpace M]
  [DiscreteTopology M] [DistribMulAction G M] [ContinuousSMul G M]

/-- **Dimension shifting on a closed subgroup** `U` of a profinite group `G`: if `Hⁿ⁺²(U, M)`
vanishes, then `Hⁿ⁺¹(U, Coind_1^G M ⧸ M)` vanishes. -/
theorem subsingleton_continuousCohomology_subgroup_coindQuotient {U : Subgroup G}
    (hU : IsClosed (U : Set G)) (n : ℕ)
    [Subsingleton (continuousCohomology (n + 1 + 1) (ofDiscreteModule ℤ U M))] :
    Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ U (CoindQuotient G ⊥ M))) := by
  have : CompactSpace U := isCompact_iff_compactSpace.mp hU.isCompact
  have := subsingleton_continuousCohomology_subgroup_discreteCoind_bot M hU n
  exact ((coindShortExact G ⊥ M).restrict U).coeffMap_proj_surjective
    (n := n + 1) |>.subsingleton

end CoindQuotient

section Invariants

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  [ContinuousSMul G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

/-- If `H¹(N, A) = 0`, the `N`-invariants of a short exact sequence `0 → A → B → C → 0` of discrete
`G`-modules form a short exact sequence of discrete `G ⧸ N`-modules. -/
private theorem exists_discreteShortExact_fixedPoints (S : DiscreteShortExact G A B C)
    (N : Subgroup G) [N.Normal]
    [Subsingleton (continuousCohomology 1 (ofDiscreteModule ℤ N A))] :
    ∃ SN : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
        (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C),
      (∀ a, (SN.incl a : B) = S.incl a) ∧ ∀ b, (SN.proj b : C) = S.proj b := by
  let T : DiscreteShortExact N A B C :=
    { incl := S.incl
      proj := S.proj
      incl_equivariant := fun n a ↦ S.incl_equivariant (n : G) a
      proj_equivariant := fun n b ↦ S.proj_equivariant (n : G) b
      incl_injective := S.incl_injective
      proj_surjective := S.proj_surjective
      exact := S.exact }
  have : Subsingleton (H1 N A) := (explicitH1AddEquivContinuousCohomology N A).toEquiv.subsingleton
  have hincl (a : FixedPoints.addSubgroup N A) : S.incl a ∈ FixedPoints.addSubgroup N B :=
    (FixedPoints.mem_addSubgroup N B _).2 fun n ↦
      (S.incl_equivariant (n : G) a).symm.trans (congrArg S.incl (a.property n))
  have hproj (b : FixedPoints.addSubgroup N B) : S.proj b ∈ FixedPoints.addSubgroup N C :=
    (FixedPoints.mem_addSubgroup N C _).2 fun n ↦
      (S.proj_equivariant (n : G) b).symm.trans (congrArg S.proj (b.property n))
  refine ⟨{
    incl := (S.incl.comp (FixedPoints.addSubgroup N A).subtype).codRestrict _ hincl
    proj := (S.proj.comp (FixedPoints.addSubgroup N B).subtype).codRestrict _ hproj
    incl_equivariant := fun q a ↦ ?_
    proj_equivariant := fun q b ↦ ?_
    incl_injective := fun a a' h ↦ Subtype.ext (S.incl_injective (congrArg Subtype.val h))
    proj_surjective := fun c ↦ ?_
    exact := fun b ↦ ⟨fun hb ↦ ?_, ?_⟩ }, fun _ ↦ rfl, fun _ ↦ rfl⟩
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    exact (congrArg S.incl (N.fixedPoints_subtype_quotientMk_smul g a)).trans
      ((S.incl_equivariant g a).trans (N.fixedPoints_subtype_quotientMk_smul g ⟨_, hincl a⟩).symm)
  · obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    apply Subtype.ext
    exact (congrArg S.proj (N.fixedPoints_subtype_quotientMk_smul g b)).trans
      ((S.proj_equivariant g b).trans (N.fixedPoints_subtype_quotientMk_smul g ⟨_, hproj b⟩).symm)
  · have hc : (c : H0 N C) ∈ T.explicitDelta0.ker :=
      AddMonoidHom.mem_ker.2 (Subsingleton.elim _ _)
    rw [← T.explicitLongExact_H0C] at hc
    obtain ⟨b, hb⟩ := hc
    exact ⟨b, Subtype.ext ((T.projDistribMulActionHom_apply _).symm.trans
      ((coe_explicitCoeff0 N B _ b).symm.trans (congrArg Subtype.val hb)))⟩
  · obtain ⟨a, ha⟩ := (S.exact b).1 (congrArg Subtype.val hb)
    refine ⟨⟨a, (FixedPoints.mem_addSubgroup N A a).2 fun n ↦ S.incl_injective ?_⟩, Subtype.ext ha⟩
    exact (S.incl_equivariant (n : G) a).trans
      ((congrArg ((n : G) • ·) ha).trans ((b.property n).trans ha.symm))
  · rintro ⟨a, rfl⟩
    exact Subtype.ext (S.proj_incl a)

end Invariants

section Inflation

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal]

/-- Inflation from the cohomology of the discrete `G ⧸ N`-module `M ^ N`. -/
private noncomputable def fixedPointsInfl (M : Type u) [AddCommGroup M] [TopologicalSpace M]
    [DiscreteTopology M] [DistribMulAction G M] (n : ℕ) :
    continuousCohomology n (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N M)) ⟶
      continuousCohomology n (ofDiscreteModule ℤ G M) :=
  (continuousCohomologyFunctor.{0, u, u} _ _ n).map (ofDiscreteModuleQuotient G M N) ≫
    TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) n

variable [CompactSpace G]
  {A : Type u} [AddCommGroup A] [TopologicalSpace A] [DiscreteTopology A] [DistribMulAction G A]
  {B : Type u} [AddCommGroup B] [TopologicalSpace B] [DiscreteTopology B] [DistribMulAction G B]
  [ContinuousSMul G B]
  {C : Type u} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C] [DistribMulAction G C]

/-- A commutative square of topological modules, on elements. -/
private theorem hom_apply_of_comp_eq {W X Y Z : TopModuleCat ℤ} {f : W ⟶ X} {g : X ⟶ Z}
    {f' : W ⟶ Y} {g' : Y ⟶ Z} (h : f ≫ g = f' ≫ g') (x : W) :
    g.hom (f.hom x) = g'.hom (f'.hom x) := ConcreteCategory.congr_hom h x

omit [CompactSpace G] [ContinuousSMul G B] in
/-- Inflation from the invariants is natural in the projection of a short exact sequence. -/
private theorem coeffMap_proj_comp_fixedPointsInfl (S : DiscreteShortExact G A B C)
    (SN : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
      (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C))
    (hproj : ∀ b, (SN.proj b : C) = S.proj b) (n : ℕ) :
    (continuousCohomologyFunctor ℤ (G ⧸ N) n).map
        (ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant) ≫
      fixedPointsInfl N C n = fixedPointsInfl N B n ≫ (continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) := by
  have hsq : ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant ≫
      ofDiscreteModuleQuotient G C N = ofDiscreteModuleQuotient G B N ≫
        TopRep.quotientToInvariantsMap
          (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant) N := by
    ext b
    exact (ofDiscreteModuleQuotient_apply G C N (SN.proj b)).trans
      ((hproj b).trans (congrArg S.proj (ofDiscreteModuleQuotient_apply G B N b)).symm)
  rw [fixedPointsInfl, fixedPointsInfl, ← Category.assoc, ← CategoryTheory.Functor.map_comp,
    hsq, CategoryTheory.Functor.map_comp, Category.assoc,
    TauCeti.ContinuousCohomology.coeffMap_comp_infl,
    Category.assoc]

/-- The step of the dimension shift: inflation for `A` in degree `n + 1` is bijective if it is
surjective for `B` and bijective for `C` in degree `n`, and `B` is acyclic in degree `n + 1`. -/
private theorem bijective_fixedPointsInfl_succ (S : DiscreteShortExact G A B C)
    (SN : DiscreteShortExact (G ⧸ N) (FixedPoints.addSubgroup N A)
      (FixedPoints.addSubgroup N B) (FixedPoints.addSubgroup N C))
    (hincl : ∀ a, (SN.incl a : B) = S.incl a) (hproj : ∀ b, (SN.proj b : C) = S.proj b) (n : ℕ)
    [Subsingleton (continuousCohomology (n + 1) (ofDiscreteModule ℤ G B))]
    [Subsingleton (continuousCohomology (n + 1)
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B)))]
    (hB : Function.Surjective (fixedPointsInfl N B n).hom)
    (hC : Function.Bijective (fixedPointsInfl N C n).hom) :
    Function.Bijective (fixedPointsInfl N A (n + 1)).hom := by
  have hδ : SN.delta n ≫ fixedPointsInfl N A (n + 1) = fixedPointsInfl N C n ≫ S.delta n := by
    rw [fixedPointsInfl, fixedPointsInfl, Category.assoc]
    exact S.delta_infl N SN hincl hproj n
  have sq₁ (x : continuousCohomology n
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N C))) :
      (fixedPointsInfl N A (n + 1)).hom ((SN.delta n).hom x) =
        (S.delta n).hom ((fixedPointsInfl N C n).hom x) :=
    hom_apply_of_comp_eq hδ x
  have sq₂ (x : continuousCohomology n
      (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) :
      (fixedPointsInfl N C n).hom (((continuousCohomologyFunctor ℤ (G ⧸ N) n).map
        (ofDiscreteModuleMap SN.proj.toIntLinearMap SN.proj_equivariant)).hom x) =
      ((continuousCohomologyFunctor ℤ G n).map
        (ofDiscreteModuleMap S.proj.toIntLinearMap S.proj_equivariant)).hom
          ((fixedPointsInfl N B n).hom x) :=
    hom_apply_of_comp_eq (coeffMap_proj_comp_fixedPointsInfl N S SN hproj n) x
  refine ⟨(injective_iff_map_eq_zero (fixedPointsInfl N A (n + 1)).hom).2 fun x hx ↦ ?_,
    fun x ↦ ?_⟩
  · obtain ⟨y, rfl⟩ := (SN.longExact_exact₁ n x).1 (Subsingleton.elim (α := continuousCohomology
      (n + 1) (ofDiscreteModule ℤ (G ⧸ N) (FixedPoints.addSubgroup N B))) _ 0)
    obtain ⟨z, hz⟩ := (S.longExact_exact₃ n _).1 ((sq₁ y).symm.trans hx)
    obtain ⟨w, rfl⟩ := hB z
    exact (SN.longExact_exact₃ n y).2 ⟨w, hC.1 ((sq₂ w).trans hz)⟩
  · obtain ⟨y, rfl⟩ := (S.longExact_exact₁ n x).1 (Subsingleton.elim (α := continuousCohomology
      (n + 1) (ofDiscreteModule ℤ G B)) _ 0)
    obtain ⟨z, rfl⟩ := hC.2 y
    exact ⟨(SN.delta n).hom z, sq₁ z⟩

variable [TotallyDisconnectedSpace G]

/-- Inflation from the discrete `G ⧸ N`-module `M ^ N` is bijective if `M` is acyclic on `N`. -/
private theorem bijective_fixedPointsInfl (hN : IsClosed (N : Set G)) (n : ℕ) :
    ∀ (M : Type u) [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M]
      [DistribMulAction G M] [ContinuousSMul G M],
      (∀ i : ℕ, Subsingleton (continuousCohomology (i + 1) (ofDiscreteModule ℤ N M))) →
        Function.Bijective (fixedPointsInfl N M n).hom := by
  induction n with
  | zero =>
    intro M _ _ _ _ _ _
    have := TauCeti.ContinuousCohomology.isIso_infl_zero N (ofDiscreteModule ℤ G M)
    have : IsIso (fixedPointsInfl N M 0) := by
      rw [fixedPointsInfl]
      infer_instance
    exact ConcreteCategory.bijective_of_isIso (fixedPointsInfl N M 0)
  | succ n ih =>
    intro M _ _ _ _ _ hM
    have := hM 0
    obtain ⟨SN, hincl, hproj⟩ :=
      exists_discreteShortExact_fixedPoints (coindShortExact G ⊥ M) N
    have := subsingleton_continuousCohomology_quotient_discreteCoind_bot M N n
    refine bijective_fixedPointsInfl_succ N (coindShortExact G ⊥ M) SN hincl hproj n
      (ih _ fun i ↦ subsingleton_continuousCohomology_subgroup_discreteCoind_bot M hN i).2
      (ih _ fun i ↦ ?_)
    have := hM (i + 1)
    exact subsingleton_continuousCohomology_subgroup_coindQuotient hN i

/-- **Inflation is an isomorphism for coefficients that are acyclic on the subgroup.** For a closed
normal subgroup `N` of a profinite group `G` and a discrete `G`-module `M` with `Hⁱ(N, M) = 0` for
every `i > 0`, inflation `Hⁿ(G ⧸ N, M ^ N) → Hⁿ(G, M)` is an isomorphism in every degree `n`. -/
theorem isIso_infl_of_forall_subsingleton (hN : IsClosed (N : Set G)) (M : Type u)
    [AddCommGroup M] [TopologicalSpace M] [DiscreteTopology M] [DistribMulAction G M]
    [ContinuousSMul G M]
    (hM : ∀ i : ℕ, 0 < i → Subsingleton (continuousCohomology i (ofDiscreteModule ℤ N M)))
    (n : ℕ) :
    IsIso (TauCeti.ContinuousCohomology.infl.{0, u, u} N (ofDiscreteModule ℤ G M) n) := by
  have : DiscreteTopology (continuousCohomology n (ofDiscreteModule ℤ G M)) :=
    discreteTopology_continuousCohomology _ n
  have : IsIso (fixedPointsInfl N M n) := TopModuleCat.isIso_of_bijective _
    (bijective_fixedPointsInfl N hN n M fun i ↦ hM (i + 1) i.succ_pos)
  exact IsIso.of_isIso_fac_left (f := (continuousCohomologyFunctor.{0, u, u} _ _ n).map
    (ofDiscreteModuleQuotient G M N)) (h := fixedPointsInfl N M n) rfl

end Inflation

end ContCohomology

end TauCeti
