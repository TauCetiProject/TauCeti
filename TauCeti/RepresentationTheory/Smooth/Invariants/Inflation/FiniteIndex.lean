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
import TauCeti.RepresentationTheory.Smooth.Induction.Exact
import TauCeti.RepresentationTheory.Smooth.Induction.Invariants
import TauCeti.Topology.Algebra.ContinuousMonoidHom.Basic
import TauCeti.RepresentationTheory.Smooth.Res.Exact

/-!
# Derived invariants and normal subgroups of finite index

Let `φ : G → Q` be an open quotient map of topological groups and `V` a smooth representation of `G`
over a commutative ring `A`. The invariants `V^{ker φ}` form a smooth representation of `Q`, and the
functor `V ↦ V^{ker φ}` is left exact. Let `H` be a normal subgroup of finite index in `G` that `φ`
maps openly onto `Q`. Suppose that smooth induction from `H` to `G` is exact, for instance because
`H` is open (`TauCeti.SmoothRep.preservesFiniteColimits_indFunctor_of_isOpen`), and that the
invariants under `H ∩ ker φ` are exact on smooth representations of `H`, for instance because
`H ∩ ker φ` is compact of invertible pro-order in `A`. Then the derived invariants of `V` under
`ker φ` are controlled by `V^{H ∩ ker φ}`: if the latter is in a Serre class `P` of smooth
representations of `Q`, then so are the former.

This is a form of the Hochschild–Serre argument for `ker φ` and its subgroup `H ∩ ker φ` of finite
index. The proof is by dimension shifting. The representation `V` embeds into `Ind_H^G V`.

* The representations `Ind_H^G W`, for `W` a smooth representation of `H`, are acyclic. Indeed
  `Ind_H^G` is exact and preserves injective objects, and `(Ind_H^G W)^{ker φ}` is `W^{H ∩ ker φ}`
  (`TauCeti.SmoothRep.indFunctorCompKerInvariantsFunctorIso`), so that the derived invariants of
  `Ind_H^G W` are those of `W`, which vanish in positive degrees.
* The invariants of `Ind_H^G W` under `H ∩ ker φ` embed into a finite product of copies of
  `W^{H ∩ ker φ}`, by evaluating functions on `G` at representatives of `G ⧸ H`. These can be chosen
  in `ker φ`, and then the evaluations are equivariant for `Q`
  (`TauCeti.SmoothRep.indKerInvariantsEval`).

## Main results

* `TauCeti.SmoothRep.rightAcyclic_kerInvariantsFunctor_indFunctor_obj`: smooth induction from `H`
  sends acyclic representations for the invariants under `H ∩ ker φ` to acyclic representations for
  the invariants under `ker φ`.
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

/-- Suppose that smooth induction from `H` to `G` is exact and that `φ : G → Q` restricts to an open
quotient map on `H`. If a smooth representation `W` of `H` is acyclic for the invariants under
`H ∩ ker φ`, then `Ind_H^G W` is acyclic for the invariants under `ker φ`. -/
theorem rightAcyclic_kerInvariantsFunctor_indFunctor_obj [SeparatelyContinuousMul Q]
    [PreservesFiniteColimits (indFunctor.{u, v, u} A H)] {W : SmoothRep.{max u v} A H}
    (hW : (kerInvariantsFunctor A _ hφH).rightAcyclic W) :
    (kerInvariantsFunctor A φ hφ).rightAcyclic ((indFunctor.{u, v, u} A H).obj W) := by
  have := Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (resIndAdjunction.{u, v, u} A H)
  exact (Functor.rightAcyclic_iff _ _).2 fun q ↦ ((Functor.rightAcyclic_iff _ W).1 hW q).of_iso
    ((Functor.rightDerivedPrecompIso _ (indFunctor.{u, v, u} A H) _
      (indFunctorCompKerInvariantsFunctorIso.{u} hφ hφH).symm (q + 1)).app W).symm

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
    have hι : (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) h = h :=
      TauCeti.ContinuousMonoidHom.subgroupSubtype_apply H h
    replace hh : φ (h : G) = φ g := by simpa [hι] using hh
    exact ⟨⟨g * (h : G)⁻¹, by simp [MonoidHom.mem_ker, hh]⟩, by simp⟩
  choose γ hγ using hγ
  have hγH (c : G ⧸ H) : ∀ h ∈ H, (γ c : G)⁻¹ * h * γ c ∈ H :=
    fun h hh ↦ Subgroup.Normal.conj_mem' ‹_› h hh (γ c)
  let ev (c : G ⧸ H) : (kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj ((indFunctor.{u, v, u} A H).obj W)) ⟶
        (kerInvariantsFunctor A _ hφH).obj W :=
    (indKerInvariantsEval.{u, u, v, v'} (A := A) hφH (γ c) (hγH c)).app W
  have : Mono (Pi.lift ev) := by
    refine (mono_iff_injective _).2 fun f f' hff' ↦ Subtype.ext (indFunctor_obj_ext fun g ↦ ?_)
    -- Write `g` as the product of an element `h` of `H` and the representative of its coset.
    have hg : g * (γ g : G)⁻¹ ∈ H :=
      Subgroup.Normal.mem_comm ‹_› (QuotientGroup.eq.1 (hγ g))
    let h : H := ⟨g * (γ g : G)⁻¹, hg⟩
    have hev : (ev g).hom.hom f = (ev g).hom.hom f' := by
      rw [← Pi.lift_comp_π ev g, comp_hom_hom_apply, comp_hom_hom_apply]
      exact congrArg (Pi.π (fun _ : G ⧸ H ↦ (kerInvariantsFunctor A _ hφH).obj W) g).hom.hom hff'
    have hval : f.val.val.val (γ g) = f'.val.val.val (γ g) :=
      (coe_indKerInvariantsEval_app_hom_hom_apply hφH (γ g) (hγH g) W f).symm.trans <|
        (congrArg Subtype.val hev).trans
          (coe_indKerInvariantsEval_app_hom_hom_apply hφH (γ g) (hγH g) W f')
    have hmul (f : ((indFunctor.{u, v, u} A H).obj W).obj) :
        f.val.val g = W.obj.ρ h (f.val.val (γ g)) :=
      (congrArg f.val.val (by simp [h])).trans (Representation.mem_coindV.1 f.val.property h (γ g))
    exact (hmul f.val).trans (congr(W.obj.ρ h $hval).trans (hmul f'.val).symm)
  exact P.prop_of_mono (Pi.lift ev) (P.prop_product fun _ ↦ hW)

/-- **Derived invariants modulo a Serre class, from a normal subgroup of finite index.** Let
`φ : G → Q` be an open quotient map and `H` a normal subgroup of finite index in `G` that `φ` maps
openly onto `Q`, such that smooth induction from `H` to `G` is exact, and so are the invariants
under `H ∩ ker φ` on smooth representations of `H`. Induction is exact for instance if `H` is open
(`preservesFiniteColimits_indFunctor_of_isOpen`). If the invariants of `V` under `H ∩ ker φ`, a
smooth representation of `Q`, are in a Serre class `P`, then so are all derived invariants of `V`
under `ker φ`. -/
theorem prop_rightDerived_kerInvariantsFunctor_obj [SeparatelyContinuousMul Q]
    [H.Normal] [H.FiniteIndex] [PreservesFiniteColimits (indFunctor.{u, v, u} A H)]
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
      (rightAcyclic_kerInvariantsFunctor_indFunctor_obj.{u, v, v'} hφ hφH
        ((Functor.rightAcyclic_iff _ W).2 (Functor.isZero_rightDerived_succ _ W)))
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
    [H.Normal] [H.FiniteIndex] [PreservesFiniteColimits (indFunctor.{u, v, u} A H)]
    [PreservesFiniteColimits (kerInvariantsFunctor.{max u v} A _ hφH)]
    (P : ObjectProperty (SmoothRep.{max u v} A Q)) [P.IsSerreClass]
    {L : DerivedCategory (SmoothRep.{max u v} A G)} (a : ℤ) [L.IsGE a]
    (hL : ∀ n, P ((kerInvariantsFunctor A _ hφH).obj
      ((resFunctor A ⟨H.subtype, continuous_subtypeVal⟩).obj ((homologyFunctor _ n).obj L)))) :
    homologyIn P ((kerInvariantsFunctor A φ hφ).rightDerivedFunctor.obj L) :=
  Functor.homologyIn_rightDerivedFunctor_obj (P := P.inverseImage
      (resFunctor.{max u v} A (⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* G) ⋙
        kerInvariantsFunctor A _ hφH)) _
    (fun n V hV ↦ prop_rightDerived_kerInvariantsFunctor_obj.{u, v, v'} hφ hφH P V hV n) a
    ((homologyIn_iff L).2 hL)

end TauCeti.SmoothRep
