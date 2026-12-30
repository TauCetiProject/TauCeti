/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import TauCeti.Algebra.Homology.DerivedCategory.RightDerivedFunctor.SerreClass
public import TauCeti.Algebra.Homology.ModelCategory.KInjective.Resolution
public import TauCeti.CategoryTheory.Abelian.RightDerived.Acyclic
public import TauCeti.RepresentationTheory.Smooth.Grothendieck
public import TauCeti.RepresentationTheory.Smooth.Induction
public import TauCeti.RepresentationTheory.Smooth.Invariants.Inflation
import Mathlib.CategoryTheory.Adjunction.Unique
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
import TauCeti.RepresentationTheory.Smooth.Exact
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# Derived invariants and normal subgroups of finite index

Let `φ : G → Q` be an open quotient map of topological groups and `V` a smooth representation of `G`
over a commutative ring `A`. The invariants `V^{ker φ}` form a smooth representation of `Q`, and the
functor `V ↦ V^{ker φ}` is left exact. Let `H` be an open normal subgroup of finite index in `G`
that `φ` maps onto `Q`, and suppose that the invariants under `H ∩ ker φ` are exact on smooth
representations of `H`, for instance because `H ∩ ker φ` is compact of invertible pro-order in `A`.
Then the derived invariants of `V` under `ker φ` are controlled by `V^{H ∩ ker φ}`: if the latter is
in a Serre class `P` of smooth representations of `Q`, then so are the former.

This is a form of the Hochschild–Serre argument for `ker φ` and its subgroup `H ∩ ker φ` of finite
index. The proof is by dimension shifting. The representation `V` embeds into `Ind_H^G V`.

* The representations `Ind_H^G W` are acyclic, since `Ind_H^G` is exact and preserves injective
  objects, and since `(Ind_H^G W)^{ker φ}` is `W^{H ∩ ker φ}`, which is exact in `W`.
* The invariants of `Ind_H^G W` under `H ∩ ker φ` embed into a finite product of copies of
  `W^{H ∩ ker φ}`, by evaluating functions on `G` at representatives of `G ⧸ H`. These can be chosen
  in `ker φ`, and then the evaluations are equivariant for `Q`.

## Main definitions

* `TauCeti.SmoothRep.indFunctorCompKerInvariantsFunctorIso`: the invariants of a smooth induction.

## Main results

* `TauCeti.SmoothRep.rightAcyclic_kerInvariantsFunctor_indFunctor_obj`: smooth inductions from `H`
  are acyclic for the invariants under `ker φ`.
* `TauCeti.SmoothRep.prop_rightDerived_kerInvariantsFunctor_obj`: if `V^{H ∩ ker φ}` is in a Serre
  class, then so are the derived invariants of `V` under `ker φ`.
* `TauCeti.SmoothRep.homologyIn_rightDerivedFunctor_kerInvariantsFunctor_obj`: the version for
  bounded below complexes.

## References

* J.-P. Serre, *Galois cohomology*, Chapter I, §2.5 and §2.6, for the acyclicity of induced modules
  and the Hochschild–Serre spectral sequence.
-/

public section

open CategoryTheory CategoryTheory.Limits Representation DerivedCategory

namespace TauCeti.SmoothRep

universe w w₁ w₂ u v v'

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G]
  {Q : Type v'} [Group Q] [TopologicalSpace Q] {φ : G →ₜ* Q} (hφ : IsOpenQuotientMap φ)
  {H : Subgroup G}
  (hφH : IsOpenQuotientMap (φ.comp (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)))

/-- **Invariants of a smooth induction.** Let `φ : G → Q` be an open quotient map whose restriction
to the subgroup `H` is still an open quotient map onto `Q`. Then the invariants of `Ind_H^G W` under
`ker φ` are the invariants of `W` under `H ∩ ker φ`, as representations of `Q`: both functors are
right adjoint to the restriction from `Q` to `H`. The isomorphism evaluates an invariant function
at `1` (`coe_indFunctorCompKerInvariantsFunctorIso_hom_app_hom_hom_apply`). -/
noncomputable def indFunctorCompKerInvariantsFunctorIso :
    indFunctor.{u, v, w} A H ⋙ kerInvariantsFunctor A φ hφ ≅ kerInvariantsFunctor A _ hφH :=
  (((resKerInvariantsAdjunction A φ hφ).comp (resIndAdjunction A H)).ofNatIsoLeft
    (resFunctorCompIso A φ _)).rightAdjointUniq (resKerInvariantsAdjunction A _ hφH)

/-- `indFunctorCompKerInvariantsFunctorIso` evaluates an invariant function at `1`. -/
theorem coe_indFunctorCompKerInvariantsFunctorIso_hom_app_hom_hom_apply
    (W : SmoothRep.{max v w} A H)
    (f : ((kerInvariantsFunctor A φ hφ).obj ((indFunctor.{u, v, w} A H).obj W)).obj) :
    Subtype.val (p := (· ∈ invariants (W.obj.ρ.comp
        ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)))
      (((indFunctorCompKerInvariantsFunctorIso hφ hφH).hom.app W).hom.hom f) =
        f.val.val.val 1 := by
  -- Both sides are the values at `f` of the counits of the two adjunctions.
  have h := congr(($(Adjunction.rightAdjointUniq_hom_app_counit
    (((resKerInvariantsAdjunction A φ hφ).comp (resIndAdjunction.{u, v, w} A H)).ofNatIsoLeft
      (resFunctorCompIso A φ _)) (resKerInvariantsAdjunction A _ hφH) W)).hom.hom f)
  refine (resKerInvariantsAdjunction_counit_app_hom_hom_apply A _ hφH W _).symm.trans
    (h.trans ?_)
  let i : H →ₜ* G := ⟨H.subtype, continuous_subtypeVal⟩
  let V := (indFunctor.{u, v, w} A H).obj W
  have hc : (((resKerInvariantsAdjunction A φ hφ).comp
      (resIndAdjunction.{u, v, w} A H)).ofNatIsoLeft (resFunctorCompIso A φ i)).counit.app W =
      (resFunctorCompIso A φ i).inv.app ((kerInvariantsFunctor A φ hφ).obj V) ≫
        (resFunctor A i).map ((resKerInvariantsAdjunction A φ hφ).counit.app V) ≫
          (resIndAdjunction A H).counit.app W :=
    congrArg ((resFunctorCompIso A φ i).inv.app ((kerInvariantsFunctor A φ hφ).obj V) ≫ ·)
      (Adjunction.comp_counit_app (resKerInvariantsAdjunction A φ hφ)
        (resIndAdjunction.{u, v, w} A H) W)
  rw [hc]
  refine (resIndAdjunction_counit_app_hom_hom_apply W
    (((resKerInvariantsAdjunction A φ hφ).counit.app V).hom.hom f)).trans ?_
  exact congr(($(resKerInvariantsAdjunction_counit_app_hom_hom_apply A φ hφ V f)).val.val 1)

/-- Suppose that `H` is open in `G` with `G ⧸ H` compact, that `φ : G → Q` restricts to an open
quotient map on `H`, and that the invariants under `H ∩ ker φ` are exact on smooth representations
of `H`. Then the smooth representations `Ind_H^G W` are acyclic for the invariants under `ker φ`. -/
theorem rightAcyclic_kerInvariantsFunctor_indFunctor_obj [SeparatelyContinuousMul Q]
    [CompactSpace (G ⧸ H)] (hH : IsOpen (H : Set G))
    [PreservesFiniteColimits (kerInvariantsFunctor.{max u v} A _ hφH)]
    (W : SmoothRep.{max u v} A H) :
    (kerInvariantsFunctor A φ hφ).rightAcyclic ((indFunctor.{u, v, u} A H).obj W) := by
  have := preservesFiniteColimits_indFunctor_of_isOpen.{u, v, u} (A := A) hH
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (resIndAdjunction.{u, v, u} A H)
  have := preservesFiniteColimits_of_natIso
    (indFunctorCompKerInvariantsFunctorIso.{u} (A := A) hφ hφH).symm
  exact Functor.rightAcyclic_obj_of_comp _ _
    ((Functor.rightAcyclic_iff _ W).2 (Functor.isZero_rightDerived_succ _ W))
    ((Functor.rightAcyclic_iff _ W).2 (Functor.isZero_rightDerived_succ _ W))

/-- An induced function that is invariant under the elements of `H` in the kernel of `φ` is
invariant under right translation by them. -/
private theorem kerInvariantsFunctor_obj_indFunctor_apply_mul (W : SmoothRep.{max u v} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, u} A H).obj W))).obj) (g : G) {m : H} (hm : φ m = 1) :
    f.val.val.val (g * m) = f.val.val.val g :=
  (indFunctor_obj_ρ_apply_val_val W (m : G) f.val g).symm.trans
    congr(($(f.property ⟨m, hm⟩)).val.val g)

/-- Let `H` be normal, let `f` be an induced function that is invariant under the elements of `H` in
the kernel of `φ`, and let `γ` be in the kernel of `φ`. Then the value at `γ` is equivariant for the
right translations by `H`. -/
private theorem kerInvariantsFunctor_obj_indFunctor_ρ_apply [hHn : H.Normal]
    (W : SmoothRep.{max u v} A H)
    (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, u} A H).obj W))).obj) {γ : G} (hγ : φ γ = 1) (h : H) :
    f.val.val.val (γ * h) = W.obj.ρ h (f.val.val.val γ) := by
  let m : H := ⟨(h : G)⁻¹ * (γ⁻¹ * h * γ), H.mul_mem (H.inv_mem h.property) <| by
    simpa using hHn.conj_mem _ h.property γ⁻¹⟩
  refine (kerInvariantsFunctor_obj_indFunctor_apply_mul hφH W f (γ * h) (m := m)
    (by simp [m, hγ])).symm.trans ?_
  refine Eq.trans ?_ (Representation.mem_coindV.1 f.val.val.property h γ)
  exact congrArg f.val.val.val (by simp [m, mul_assoc])

/-- For `γ` in the kernel of `φ`, evaluation at `γ` is a `Q`-equivariant map from the invariants of
`Ind_H^G W` under `H ∩ ker φ` to those of `W`, when `H` is normal in `G`. -/
private noncomputable def indInvariantsEval [H.Normal] (W : SmoothRep.{max u v} A H)
    (γ : (φ : G →* Q).ker) :
    (kerInvariantsFunctor A _ hφH).obj ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
      ((indFunctor.{u, v, u} A H).obj W)) ⟶ (kerInvariantsFunctor A _ hφH).obj W :=
  ObjectProperty.homMk <| Rep.ofHom
    ⟨{ toFun f := ⟨f.val.val.val γ, fun u ↦
          (kerInvariantsFunctor_obj_indFunctor_ρ_apply hφH W f γ.property u).symm.trans
            (kerInvariantsFunctor_obj_indFunctor_apply_mul hφH W f γ u.property)⟩
       map_add' _ _ := rfl
       map_smul' _ _ := rfl }, fun q ↦ by
      obtain ⟨h, rfl⟩ := hφH.surjective q
      refine LinearMap.ext fun f ↦ Subtype.ext ?_
      refine Eq.trans ?_ (Rep.coe_kerInvariants_ρ_apply _ hφH.surjective W.obj h _).symm
      refine Eq.trans ?_ (kerInvariantsFunctor_obj_indFunctor_ρ_apply hφH W f γ.property h)
      refine Eq.trans ?_ (indFunctor_obj_ρ_apply_val_val W (h : G) f.val γ)
      exact congr(($(Rep.coe_kerInvariants_ρ_apply _ hφH.surjective
        ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
          ((indFunctor.{u, v, u} A H).obj W)).obj h f)).val.val γ)⟩

private theorem coe_indInvariantsEval_hom_hom_apply [H.Normal] (W : SmoothRep.{max u v} A H)
    (γ : (φ : G →* Q).ker) (f : ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
        ((indFunctor.{u, v, u} A H).obj W))).obj) :
    Subtype.val (p := (· ∈ invariants (W.obj.ρ.comp
        ((φ.comp ⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* Q) : H →* Q).ker.subtype)))
      ((indInvariantsEval hφH W γ).hom.hom f) = f.val.val.val γ :=
  (rfl)

/-- Let `H` be a normal subgroup of finite index that `φ` maps onto `Q`. If the invariants of `W`
under `H ∩ ker φ` are in a Serre class, then so are those of `Ind_H^G W`: they embed into a finite
product of copies of the former, by evaluation at representatives of `G ⧸ H` in `ker φ`. -/
private theorem prop_kerInvariantsFunctor_obj_res_ind [SeparatelyContinuousMul Q] [H.Normal]
    [H.FiniteIndex] (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass]
    (W : SmoothRep.{max u v} A H) (hW : P ((kerInvariantsFunctor A _ hφH).obj W)) :
    P ((kerInvariantsFunctor A _ hφH).obj ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj
      ((indFunctor.{u, v, u} A H).obj W))) := by
  -- As `φ` maps `H` onto `Q`, the kernel of `φ` meets every coset of `H`.
  have hγ (c : G ⧸ H) : ∃ γ : (φ : G →* Q).ker, ((γ : G) : G ⧸ H) = c := by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective c
    obtain ⟨h, hh⟩ := hφH.surjective (φ g)
    replace hh : φ (h : G) = φ g := hh
    exact ⟨⟨g * (h : G)⁻¹, by simp [MonoidHom.mem_ker, hh]⟩, by simp⟩
  choose γ hγ using hγ
  let ev (c : G ⧸ H) := indInvariantsEval.{u, v, v'} (φ := φ) hφH W (γ c)
  have : Mono (Pi.lift ev) := by
    refine (mono_iff_injective _).2 fun f f' hff' ↦ Subtype.ext (indFunctor_obj_ext fun g ↦ ?_)
    -- Write `g` as the product of an element `h` of `H` and the representative of its coset.
    have hg : g * (γ g : G)⁻¹ ∈ H :=
      Subgroup.Normal.mem_comm ‹_› (QuotientGroup.eq.1 (hγ g))
    let h : H := ⟨g * (γ g : G)⁻¹, hg⟩
    have hev : (ev g).hom.hom f = (ev g).hom.hom f' := by
      have h : Pi.lift ev ≫ Pi.π _ (g : G ⧸ H) = ev g := Limits.limit.lift_π _ _
      rw [← h]
      exact congrArg (Pi.π (fun _ : G ⧸ H ↦ (kerInvariantsFunctor A _ hφH).obj W) g).hom.hom hff'
    have hval : f.val.val.val (γ g) = f'.val.val.val (γ g) :=
      (coe_indInvariantsEval_hom_hom_apply hφH W (γ g) f).symm.trans <|
        (congrArg Subtype.val hev).trans (coe_indInvariantsEval_hom_hom_apply hφH W (γ g) f')
    have hmul (f : ((indFunctor.{u, v, u} A H).obj W).obj) :
        f.val.val g = W.obj.ρ h (f.val.val (γ g)) :=
      (congrArg f.val.val (by simp [h])).trans (Representation.mem_coindV.1 f.val.property h (γ g))
    exact (hmul f.val).trans (congr(W.obj.ρ h $hval).trans (hmul f'.val).symm)
  exact P.prop_of_mono (Pi.lift ev) (P.prop_product fun _ ↦ hW)

/-- **Derived invariants modulo a Serre class, from a normal subgroup of finite index.** Let
`φ : G → Q` be an open quotient map and `H` an open normal subgroup of finite index in `G` that `φ`
maps onto `Q`, such that the invariants under `H ∩ ker φ` are exact on smooth representations
of `H`. If the invariants of `V` under `H ∩ ker φ`, a smooth representation of `Q`, are in a Serre
class `P`, then so are all derived invariants of `V` under `ker φ`. -/
theorem prop_rightDerived_kerInvariantsFunctor_obj [SeparatelyContinuousMul Q]
    [H.Normal] [H.FiniteIndex] (hH : IsOpen (H : Set G))
    [PreservesFiniteColimits (kerInvariantsFunctor.{max u v} A _ hφH)]
    (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass] (V : SmoothRep.{max u v} A G)
    (hV : P ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj V))) (n : ℕ) :
    P (((kerInvariantsFunctor A φ hφ).rightDerived n).obj V) := by
  let R := resFunctor.{max u v} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙
    kerInvariantsFunctor A _ hφH
  refine (kerInvariantsFunctor A φ hφ).le_inverseImage_rightDerived_of_exists_mono
    (P := P.inverseImage R) (fun V hV ↦ ?_) (fun V hV ↦ ?_) n V hV
  · have h : P ((kerInvariantsFunctor A φ hφ).obj V) :=
      P.prop_of_mono ((kerInvariantsFunctorToRes A φ hφ hφH _ rfl).app V) hV
    exact P.prop_of_iso ((kerInvariantsFunctor A φ hφ).rightDerivedZeroIsoSelf.app V).symm h
  · let W := (resFunctor.{max u v} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G)).obj V
    have hW : P (R.obj ((indFunctor.{u, v, u} A H).obj W)) :=
      prop_kerInvariantsFunctor_obj_res_ind.{u, v, v'} hφH P W hV
    have hW' := (Functor.rightAcyclic_iff _ _).1
      (rightAcyclic_kerInvariantsFunctor_indFunctor_obj.{u, v, v'} hφ hφH hH W)
    exact ⟨(indFunctor.{u, v, u} A H).obj W, (resIndAdjunction.{u, v, u} A H).unit.app V,
      inferInstance, hW, fun n ↦ P.prop_of_isZero (hW' n)⟩

/-- **Derived invariants of complexes modulo a Serre class, from a normal subgroup of finite
index.** This is `prop_rightDerived_kerInvariantsFunctor_obj` for a bounded below complex `L` of
smooth representations of `G`: if the invariants of the cohomology representations of `L` under
`H ∩ ker φ` are in the Serre class `P`, then so is the cohomology of the derived invariants of `L`
under `ker φ`. -/
theorem homologyIn_rightDerivedFunctor_kerInvariantsFunctor_obj [SeparatelyContinuousMul Q]
    [HasDerivedCategory.{w₁} (SmoothRep.{max u v} A G)]
    [HasDerivedCategory.{w₂} (SmoothRep.{max u v} A Q)]
    [H.Normal] [H.FiniteIndex] (hH : IsOpen (H : Set G))
    [PreservesFiniteColimits (kerInvariantsFunctor.{max u v} A _ hφH)]
    (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v} A G)} (a : ℤ) [L.IsGE a]
    (hL : ∀ n, P ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj ((homologyFunctor _ n).obj L)))) :
    homologyIn P ((kerInvariantsFunctor A φ hφ).rightDerivedFunctor.obj L) :=
  Functor.homologyIn_rightDerivedFunctor_obj (P := P.inverseImage
      (resFunctor.{max u v} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙
        kerInvariantsFunctor A _ hφH)) _
    (fun n V hV ↦ prop_rightDerived_kerInvariantsFunctor_obj.{u, v, v'} hφ hφH hH P V hV n) a
    ((homologyIn_iff L).2 hL)

end TauCeti.SmoothRep
