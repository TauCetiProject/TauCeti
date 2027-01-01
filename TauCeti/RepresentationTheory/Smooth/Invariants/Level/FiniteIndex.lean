/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SerreClass
public import TauCeti.RepresentationTheory.Smooth.Invariants.Level.TwoSteps
import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.Homology
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation.FiniteIndex
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.Topology.Algebra.Group.OpenQuotient

/-!
# Derived invariants of complexes and normal subgroups of finite index

Let `G` be a topological group, let `U' ≤ U` be open subgroups with `U'` normal of finite index in
`U`, and let `φ : U → Q` be an open quotient map whose restriction `φ'` to `U'` is still an open
quotient map onto `Q`. Let `L` be a complex of smooth representations of `G` over a commutative ring
`A`. If `RΓ(ker φ', L)` is bounded below with cohomology in a Serre class `P` of smooth
representations of `Q`, then the cohomology of `RΓ(ker φ, L)` is in `P`.

Unlike in `TauCeti.SmoothRep.homologyIn_rightDerivedFunctor_kerInvariantsFunctor_obj`, neither a
bound on `L` nor the exactness of the invariants under `ker φ'` is assumed. The reason is that
`RΓ(ker φ', L)` has an action of `Γ = U ⧸ ker φ'`: it comes from a complex `X` of smooth
representations of `Γ`, and `RΓ(ker φ, L)` consists of the derived invariants of `X` under the image
of `ker φ` in `Γ` (`TauCeti.SmoothRep.smoothLevelInvariantsRightDerivedFunctorCompIso`). So `U` can
be replaced by `Γ` and `U'` by its image in `Γ`, which meets the kernel of `Γ → Q` trivially, and
the invariants under the trivial group are exact.

## Main results

* `TauCeti.SmoothRep.homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj`: the statement
  above.
* `TauCeti.SmoothRep.prop_rightDerived_smoothLevelInvariantsFunctor_obj`: if the invariants under
  `ker φ'` are exact and `V^{ker φ'}` is in `P`, then so are the derived invariants of `V` under
  `ker φ`.

## References

* J.-P. Serre, *Galois cohomology*, Chapter I, §2.6, for the Hochschild–Serre spectral sequence.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation DerivedCategory

namespace TauCeti.SmoothRep

universe w₁ w₂ u v v'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {Q : Type v'} [Group Q] [TopologicalSpace Q] [SeparatelyContinuousMul Q]
  {U U' : Subgroup G} {φ : U →ₜ* Q} (hφ : IsOpenQuotientMap φ) {φ' : U' →ₜ* Q}
  (hφ' : IsOpenQuotientMap φ') (hU : U' ≤ U) (h : ∀ x : U', φ' x = φ (Subgroup.inclusion hU x))

section Quotient

variable {Γ : Type v} [Group Γ] [TopologicalSpace Γ] [SeparatelyContinuousMul Γ]
  {ρ : Γ →ₜ* Q} (hρ : IsOpenQuotientMap ρ) {H : Subgroup Γ}
  (hρH : IsOpenQuotientMap (ρ.comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Γ)))
  (hker : ∀ x ∈ H, ρ x = 1 → x = 1)

omit [SeparatelyContinuousMul Q] [SeparatelyContinuousMul Γ] in
include hker in
/-- The kernel of `ρ` on `H` is trivial. -/
private theorem coe_ker_comp_subtype_eq_one
    (x : ((ρ.comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Γ) : H →ₜ* Q) : H →* Q).ker) :
    ((x : H) : Γ) = 1 :=
  hker x x.val.property <| by
    simpa [TauCeti.ContinuousMonoidHom.mk_subtype_eq_subgroupSubtype] using
      MonoidHom.mem_ker.1 x.property

omit [SeparatelyContinuousMul Q] [SeparatelyContinuousMul Γ] in
include hker in
/-- The invariants under the trivial kernel of `ρ` on `H` are all vectors, so they detect zero
objects. -/
private theorem isZero_of_isZero_smoothLevelInvariantsFunctor_obj {W : SmoothRep.{max u v} A Γ}
    (hW : IsZero ((smoothLevelInvariantsFunctor A _ hρH).obj W)) : IsZero W := by
  have h0 := (Rep.isZero_iff _).1 ((ι A Q).map_isZero hW)
  have hr (v : W.obj) : v ∈ LinearMap.range (smoothLevelInvariantsSubtype A _ hρH W) :=
    mem_range_smoothLevelInvariantsSubtype_iff.2 fun x hx ↦ by
      rw [coe_ker_comp_subtype_eq_one hker ⟨x, MonoidHom.mem_ker.2 hx⟩, map_one, one_apply_eq_self]
  refine .of_full_of_faithful_of_isZero (ι A Γ) W ((Rep.isZero_iff _).2 ⟨fun v v' ↦ ?_⟩)
  obtain ⟨w, rfl⟩ := hr v
  obtain ⟨w', rfl⟩ := hr v'
  exact congrArg _ (h0.elim w w')

include hφ hφ' hU h hρ hρH hker in
/-- The main theorem of this file, with a quotient `Γ` of `U` over `Q` and the image `H` of `U'`
in `Γ`, such that the kernel of `Γ → Q` meets `H` trivially. -/
private theorem homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj_aux
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A G)]
    [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A Q)]
    (hUo : IsOpen (U : Set G)) {q : U →ₜ* Γ} (hq : IsOpenQuotientMap q) (hρq : ∀ x, ρ (q x) = φ x)
    (hHU : ∀ x : U, q x ∈ H ↔ (x : G) ∈ U') (hHo : IsOpen (H : Set Γ)) [H.Normal] [H.FiniteIndex]
    (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v} A G)} (a : ℤ)
    [((smoothLevelInvariantsFunctor A φ' hφ').rightDerivedFunctor.obj L).IsGE a]
    (hL : homologyIn P ((smoothLevelInvariantsFunctor A φ' hφ').rightDerivedFunctor.obj L)) :
    homologyIn P ((smoothLevelInvariantsFunctor A φ hφ).rightDerivedFunctor.obj L) := by
  let : HasDerivedCategory (SmoothRep.{max u v} A Γ) := HasDerivedCategory.standard _
  -- Let `X` be `RΓ(ker φ', L)` with the action of `Γ`.
  let X := (smoothLevelInvariantsFunctor.{max u v} A q hq).rightDerivedFunctor.obj L
  let E := smoothLevelInvariantsFunctor.{max u v} A _ hρH
  have : Subsingleton ((ρ.comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Γ) : H →ₜ* Q) :
      H →* Q).ker := ⟨fun x y ↦ Subtype.ext <| Subtype.ext <|
        (coe_ker_comp_subtype_eq_one hker x).trans (coe_ker_comp_subtype_eq_one hker y).symm⟩
  have : PreservesFiniteColimits (kerInvariantsFunctor.{max u v} A _ hρH) :=
    have : SeparatelyContinuousMul H := H.toSubmonoid.separatelyContinuousMul
    preservesFiniteColimits_kerInvariantsFunctor hρH hasUnitProOrder_of_subsingleton
  have : PreservesFiniteColimits E :=
    preservesFiniteColimits_smoothLevelInvariantsFunctor hρH hasUnitProOrder_of_subsingleton
  have : PreservesFiniteColimits (indFunctor.{u, v, u} A H) :=
    preservesFiniteColimits_indFunctor_of_isOpen hHo
  -- Then `RΓ(ker φ', L)` and `RΓ(ker φ, L)` are the derived invariants of `X` under the kernels of
  -- `ρ` on `H` and on `Γ`.
  let e' := (smoothLevelInvariantsRightDerivedFunctorCompIso hq hρH hφ' hU
    (fun x hx ↦ (hHU x).1 hx) (fun x ↦ ⟨(hHU _).2 x.property, (h x).trans (hρq _).symm⟩) hUo).app L
  let e := (smoothLevelInvariantsRightDerivedFunctorCompIso hq hρ.comp_subgroupSubtype_top hφ le_rfl
    (fun x _ ↦ x.property) (fun x ↦ ⟨Subgroup.mem_top _, (hρq _).symm⟩) hUo).app L
  let eX (n : ℤ) := (E.rightDerivedFunctorCompHomologyFunctorIso n).app X
  let eE := eqToIso (smoothLevelInvariantsFunctor_def.{max u v} A _ hρH)
  have : X.IsGE a := (X.isGE_iff a).2 fun n hn ↦
    isZero_of_isZero_smoothLevelInvariantsFunctor_obj hρH hker <|
      (isZero_of_isGE _ a n hn).of_iso ((eX n).symm ≪≫ (homologyFunctor _ n).mapIso e'.symm)
  exact (homologyIn P).prop_of_iso
    (e ≪≫ ((NatIso.rightDerivedFunctor
      (smoothLevelInvariantsFunctorTopIso.{max u v} A hρ)).app X).symm).symm <|
      homologyIn_rightDerivedFunctor_kerInvariantsFunctor_obj.{_, w₂, u, v, v'} hρ hρH P a fun n ↦
        P.prop_of_iso ((homologyFunctor _ n).mapIso e' ≪≫ eX n ≪≫ eE.app _)
          ((homologyIn_iff _).1 hL n)

end Quotient

include hU h in
/-- **Derived invariants of a complex modulo a Serre class, from a normal subgroup of finite
index.** Let `U' ≤ U` be open subgroups of `G` with `U'` normal of finite index in `U`, and let
`φ : U → Q` be an open quotient map whose restriction `φ'` to `U'` is an open quotient map onto `Q`.
Let `L` be a complex of smooth representations of `G` for which `RΓ(ker φ', L)` is bounded below. If
the cohomology of `RΓ(ker φ', L)` is in a Serre class `P` of smooth representations of `Q`, then so
is the cohomology of `RΓ(ker φ, L)`. -/
theorem homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A G)]
    [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A Q)]
    (hU'o : IsOpen (U' : Set G)) [(U'.subgroupOf U).Normal] [U'.IsFiniteRelIndex U]
    (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v} A G)} (a : ℤ)
    [((smoothLevelInvariantsFunctor A φ' hφ').rightDerivedFunctor.obj L).IsGE a]
    (hL : homologyIn P ((smoothLevelInvariantsFunctor A φ' hφ').rightDerivedFunctor.obj L)) :
    homologyIn P ((smoothLevelInvariantsFunctor A φ hφ).rightDerivedFunctor.obj L) := by
  -- Let `Γ` be the quotient of `U` by the kernel of `φ'`, and `H` the image of `U'` in `Γ`.
  let N : Subgroup U := U'.subgroupOf U ⊓ (φ : U →* Q).ker
  let q : U →ₜ* U ⧸ N := QuotientTopGroup.mk N
  have hq : IsOpenQuotientMap q := QuotientGroup.isOpenQuotientMap_mk
  have : SeparatelyContinuousMul (U ⧸ N) := hq.isQuotientMap.separatelyContinuousMul
  let ρ : (U ⧸ N) →ₜ* Q := ContinuousMonoidHom.quotientLift φ N inf_le_right
  have hρq (x : U) : ρ (q x) = φ x :=
    ContinuousMonoidHom.quotientLift_mk φ N inf_le_right x
  let H : Subgroup (U ⧸ N) := (U'.subgroupOf U).map q
  have hHU (x : U) : q x ∈ H ↔ (x : G) ∈ U' := by
    refine ⟨?_, fun hx ↦ Subgroup.mem_map_of_mem _ hx⟩
    rintro ⟨y, hy, hyx⟩
    have hz := (QuotientGroup.eq.1 hyx).1
    exact (Subgroup.mul_mem_cancel_left _ (inv_mem hy)).1 hz
  have : H.Normal := Subgroup.Normal.map ‹_› _ hq.surjective
  have : H.FiniteIndex := Subgroup.FiniteIndex.map_of_surjective _ hq.surjective
  have hHo : IsOpen (H : Set (U ⧸ N)) := hq.isOpenMap _ (U.subgroupOf_isOpen U' hU'o)
  have hker (x) (hx : x ∈ H) (hx1 : ρ x = 1) : x = 1 := by
    obtain ⟨y, hy, rfl⟩ := hx
    exact (QuotientGroup.eq_one_iff y).2 ⟨hy, MonoidHom.mem_ker.2 ((hρq y).symm.trans hx1)⟩
  have hρH : IsOpenQuotientMap
      (ρ.comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* U ⧸ N)) := by
    refine .of_comp (f := fun x : U' ↦ ⟨q (Subgroup.inclusion hU x), (hHU _).2 x.property⟩)
      ((hq.continuous.comp (continuous_inclusion hU)).subtype_mk _) ?_
        (ContinuousMonoidHom.continuous_toFun _) ?_
    · rintro ⟨_, y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
    · convert hφ' using 1
      exact funext fun x ↦ (hρq _).trans (h x).symm
  exact homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj_aux hφ hφ' hU h
    (.of_comp hq.continuous hq.surjective ρ.continuous (by
      convert hφ using 1
      exact funext hρq)) hρH hker (Subgroup.isOpen_mono hU hU'o) hq hρq hHU hHo P a hL

include hU h in
/-- **Derived invariants of a smooth representation modulo a Serre class, from a normal subgroup of
finite index.** In the situation of
`homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj`, suppose that the invariants under
`ker φ'` are exact on smooth representations of `G`, for instance because `ker φ'` is compact of
invertible pro-order in `A` (`preservesFiniteColimits_smoothLevelInvariantsFunctor`). If the
invariants of a smooth representation `V` of `G` under `ker φ'` are in a Serre class `P` of smooth
representations of `Q`, then so are all the derived invariants of `V` under `ker φ`. -/
theorem prop_rightDerived_smoothLevelInvariantsFunctor_obj
    (hU'o : IsOpen (U' : Set G)) [(U'.subgroupOf U).Normal] [U'.IsFiniteRelIndex U]
    [PreservesFiniteColimits (smoothLevelInvariantsFunctor.{max u v} A φ' hφ')]
    (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass]
    (V : SmoothRep.{max u v} A G) (hV : P ((smoothLevelInvariantsFunctor A φ' hφ').obj V)) (n : ℕ) :
    P (((smoothLevelInvariantsFunctor A φ hφ).rightDerived n).obj V) := by
  let : HasDerivedCategory (SmoothRep.{max u v} A G) := HasDerivedCategory.standard _
  let : HasDerivedCategory (SmoothRep.{max u v} A Q) := HasDerivedCategory.standard _
  let F := smoothLevelInvariantsFunctor.{max u v} A φ' hφ'
  -- As the invariants under `ker φ'` are exact, `RΓ(ker φ', V)` is `V^{ker φ'}` in degree `0`.
  let e : F.rightDerivedFunctor.obj ((singleFunctor _ 0).obj V) ≅
      (singleFunctor _ 0).obj (F.obj V) :=
    F.rightDerivedFunctorIsoMapDerivedCategory.app _ ≪≫ (F.mapDerivedCategorySingleFunctor 0).app V
  have := TStructure.t.isGE_of_iso e.symm 0
  exact P.prop_of_iso
    (((smoothLevelInvariantsFunctor A φ hφ).rightDerivedFunctorHomologyIso n).app V) <|
      (homologyIn_iff _).1 (homologyIn_rightDerivedFunctor_smoothLevelInvariantsFunctor_obj hφ hφ'
        hU h hU'o P 0 <| (homologyIn P).prop_of_iso e.symm
          ((homologyIn_singleFunctor_obj_iff _ 0).2 hV)) n

end TauCeti.SmoothRep
