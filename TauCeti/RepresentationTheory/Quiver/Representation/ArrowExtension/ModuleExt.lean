/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Quiver.Representation.ArrowExtension.HomDifferentialExt
public import TauCeti.Algebra.Homology.Ext.Equivalence

/-!
# The Hom cokernel computes `Ext¹` over the path algebra

Let `Q` be a quiver with finitely many vertices over a field `k`, whose path algebra `kQ` is small
in the universe of the vertex spaces, and write `F` for the forward functor of
`TauCeti.quiverRepEquivalence`, from representations to `kQ`-modules. For representations `M`
and `N`, the cokernel of the Hom differential `fᵢ ↦ N(a) fᵢ - fⱼ M(a)` is `k`-linearly isomorphic
to native `Ext¹_{kQ}(F M, F N)`:

```text
(⨁_{a : i ⟶ j} Hom_k(Mᵢ, Nⱼ)) ⧸ range (homDifferential M N) ≃ₗ[k] Ext¹_{kQ}(F M, F N).
```

The class of an arrow family `c` goes to the extension class of the image in `kQ`-modules of the
upper triangular extension `0 ⟶ N ⟶ arrowExtension M N c ⟶ M ⟶ 0` with corner `c`
(`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`). The comparison is natural in both
variables, and for pointwise finite-dimensional representations it turns the Euler form into
`dim Hom(M, N) - dim Ext¹_{kQ}(F M, F N)`.

Neither acyclicity of `Q`, nor finiteness of the arrows, nor finite-dimensionality of the vertex
spaces is needed for the comparison. It is the representation-category comparison
`TauCeti.QuiverRep.homDifferentialCokerEquivExt`, whose enough-projectives hypothesis is supplied
by `TauCeti.QuiverRep.enoughProjectives`, followed by the action of the equivalence on `Ext`
groups, `TauCeti.extLinearEquivOfEquivalence`.

## Main definitions

* `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt`: the comparison of the Hom cokernel with
  `Ext¹` over the path algebra.

## Main results

* `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`: its value on an arrow family.
* `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_apply`: it is the image of the comparison
  in the representation category, for any choice of `Ext` groups there.
* `TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk_comp_mk₀` and
  `TauCeti.QuiverRep.mk₀_comp_homDifferentialCokerEquivModuleExt_mk`: naturality in the second and
  first variable.
* `TauCeti.QuiverRep.nonempty_homDifferential_coker_linearEquiv_ext`: the Hom cokernel and
  `Ext¹` over the path algebra are isomorphic vector spaces.
* `TauCeti.QuiverRep.eulerForm_eq_finrank_hom_sub_finrank_ext`: the Euler form of the dimension
  vectors is `dim Hom - dim Ext¹`.

## References

* W. Crawley-Boevey, *Lectures on Representations of Quivers*, §1, the exact sequence in the proof
  of consequence (3), and consequence (3) itself for the Euler form.
* H. Derksen and J. Weyman, *An Introduction to Quiver Representations*, Chapter 1.
-/

public section

namespace TauCeti.QuiverRep

open CategoryTheory CategoryTheory.Abelian

universe u v w t e e'

variable {k : Type u} {Q : Type v} [Field k] [Quiver.{w} Q]

section Comparison

variable [Finite Q] [Small.{t} (pathAlgebra k Q)]
  [HasExt.{e} (ModuleCat.{t} (pathAlgebra k Q))]

/-- **The Hom cokernel computes `Ext¹` over the path algebra.** For representations `M` and `N`
of a quiver with finitely many vertices, the cokernel of the Hom differential is `k`-linearly
isomorphic to `Ext¹` between the corresponding modules over the path algebra. The class of an
arrow family goes to the class of its upper triangular extension
(`TauCeti.QuiverRep.homDifferentialCokerEquivModuleExt_mk`). -/
noncomputable def homDifferentialCokerEquivModuleExt (M N : QuiverRep.{u, v, w, t} k Q) :
    (HomArrow M N ⧸ (homDifferential M N).range) ≃ₗ[k]
      Ext.{e} ((quiverRepEquivalence k Q).functor.obj M)
        ((quiverRepEquivalence k Q).functor.obj N) 1 :=
  letI := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  (homDifferentialCokerEquivExt M N).trans
    (extLinearEquivOfEquivalence k (quiverRepEquivalence k Q) M N 1)

variable {M N : QuiverRep.{u, v, w, t} k Q}

/-- The comparison sends the class of an arrow family `c` to the extension class of the image in
path-algebra modules of the upper triangular extension with corner `c`. -/
@[simp]
theorem homDifferentialCokerEquivModuleExt_mk (c : HomArrow M N) :
    homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk c) =
      ((arrowExtensionComplex_shortExact M N c).map_of_exact
        (quiverRepEquivalence k Q).functor).extClass := by
  let := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  rw [homDifferentialCokerEquivModuleExt, LinearEquiv.trans_apply,
    homDifferentialCokerEquivExt_mk M N c]
  -- The extension class is typed by the end terms of the arrow extension, which are `M` and `N`
  -- by `arrowExtensionComplex_X₃` and `arrowExtensionComplex_X₁`; naming `M` and `N` lets the
  -- application lemma match it.
  exact (extLinearEquivOfEquivalence_apply (X := M) (Y := N) k _ _).trans
    (Ext.mapExactFunctor_extClass _ (arrowExtensionComplex_shortExact M N c))

/-- The comparison is the image under `TauCeti.quiverRepEquivalence` of the comparison
`TauCeti.QuiverRep.homDifferentialCokerEquivExt` in the representation category, whichever `Ext`
groups are chosen there. -/
theorem homDifferentialCokerEquivModuleExt_apply [HasExt.{e'} (QuiverRep.{u, v, w, t} k Q)]
    (x : HomArrow M N ⧸ (homDifferential M N).range) :
    homDifferentialCokerEquivModuleExt M N x =
      (homDifferentialCokerEquivExt.{u, v, w, t, e'} M N x).mapExactFunctor
        (quiverRepEquivalence k Q).functor := by
  induction x using Submodule.Quotient.induction_on with
  | _ c =>
    rw [homDifferentialCokerEquivModuleExt_mk, homDifferentialCokerEquivExt_mk]
    exact (Ext.mapExactFunctor_extClass _ _).symm

/-- **Naturality in the second variable**: pushing the class of an arrow family forward along a
morphism `g : N ⟶ N'` gives the class of the arrow family postcomposed with `g`. -/
theorem homDifferentialCokerEquivModuleExt_mk_comp_mk₀ {N' : QuiverRep.{u, v, w, t} k Q}
    (c : HomArrow M N) (g : N ⟶ N') :
    (homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk c)).comp
        (Ext.mk₀ ((quiverRepEquivalence k Q).functor.map g)) (add_zero 1) =
      homDifferentialCokerEquivModuleExt M N'
        (Submodule.Quotient.mk fun i j a ↦ (homVertex N N' g j).comp (c i j a)) := by
  let := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  rw [homDifferentialCokerEquivModuleExt_apply, homDifferentialCokerEquivModuleExt_apply,
    ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp]
  congr 1
  rw [homDifferentialCokerEquivExt_mk, homDifferentialCokerEquivExt_mk]
  exact arrowExtension_extClass_comp_mk₀ c _ g fun _ _ _ ↦ rfl

/-- **Naturality in the first variable**: pulling the class of an arrow family back along a
morphism `f : M' ⟶ M` gives the class of the arrow family precomposed with `f`. -/
theorem mk₀_comp_homDifferentialCokerEquivModuleExt_mk {M' : QuiverRep.{u, v, w, t} k Q}
    (f : M' ⟶ M) (c : HomArrow M N) :
    (Ext.mk₀ ((quiverRepEquivalence k Q).functor.map f)).comp
        (homDifferentialCokerEquivModuleExt M N (Submodule.Quotient.mk c)) (zero_add 1) =
      homDifferentialCokerEquivModuleExt M' N
        (Submodule.Quotient.mk fun i j a ↦ (c i j a).comp (homVertex M' M f i)) := by
  let := HasExt.standard (QuiverRep.{u, v, w, t} k Q)
  rw [homDifferentialCokerEquivModuleExt_apply, homDifferentialCokerEquivModuleExt_apply,
    ← Ext.mapExactFunctor_mk₀, ← Ext.mapExactFunctor_comp]
  congr 1
  rw [homDifferentialCokerEquivExt_mk, homDifferentialCokerEquivExt_mk]
  exact (arrowExtension_extClass_naturality _ c f (𝟙 N) fun _ _ _ ↦ by
    rw [homVertex_id, LinearMap.id_comp]).symm.trans (Ext.comp_mk₀_id _)

variable (M N)

/-- **The cokernel of the Hom differential is `Ext¹` over the path algebra**, as vector spaces.
Neither acyclicity of the quiver nor finiteness of its arrows or of the vertex spaces is
needed. -/
theorem nonempty_homDifferential_coker_linearEquiv_ext :
    Nonempty ((HomArrow M N ⧸ (homDifferential M N).range) ≃ₗ[k]
      Ext.{e} ((quiverRepEquivalence k Q).functor.obj M)
        ((quiverRepEquivalence k Q).functor.obj N) 1) :=
  ⟨homDifferentialCokerEquivModuleExt M N⟩

end Comparison

/-- **The Euler form is `dim Hom - dim Ext¹`.** For pointwise finite-dimensional representations
of a quiver with finitely many vertices and arrows, the Euler form of the dimension vectors is the
dimension of the morphism space minus the dimension of `Ext¹` between the corresponding modules over
the path algebra, both cast to `ℤ` before subtracting. -/
theorem eulerForm_eq_finrank_hom_sub_finrank_ext [Fintype Q] [∀ i j : Q, Fintype (i ⟶ j)]
    [Small.{t} (pathAlgebra k Q)] [HasExt.{e} (ModuleCat.{t} (pathAlgebra k Q))]
    (M N : QuiverRep.{u, v, w, t} k Q)
    (hM : ∀ i : Q, FiniteDimensional k (M.obj i)) (hN : ∀ i : Q, FiniteDimensional k (N.obj i)) :
    eulerForm Q (fun i ↦ (dimVector M i : ℤ)) (fun i ↦ (dimVector N i : ℤ)) =
      (Module.finrank k (M ⟶ N) : ℤ) -
        Module.finrank k (Ext.{e} ((quiverRepEquivalence k Q).functor.obj M)
          ((quiverRepEquivalence k Q).functor.obj N) 1) := by
  rw [eulerForm_eq_finrank_hom_sub_finrank_coker M N hM hN,
    (homDifferentialCokerEquivModuleExt M N).finrank_eq]

end TauCeti.QuiverRep
