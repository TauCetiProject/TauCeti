/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction
import TauCeti.Algebra.Module.Submodule.Map
import TauCeti.RepresentationTheory.Coinduced.Precomp

/-!
# Smooth induction and inflation

Let `φ : P →ₜ* M` be a continuous homomorphism that is a topological quotient map, for example the
projection of a topological group onto its quotient by a normal subgroup. Restriction along `φ` is
*inflation* of smooth representations from `M` to `P`.

Let `R` be a subgroup of `M` and `S` its preimage in `P`. Smooth induction from `R` to `M`, followed
by inflation to `P`, is inflation from `R` to `S`, followed by smooth induction from `S` to `P`. The
isomorphism sends a function `f` on `M` to `f ∘ φ`. It exists over every coefficient ring.

`Representation.coindPrecompEquiv` is the corresponding statement for coinduction without topology.

## Main definitions

* `TauCeti.SmoothRep.indCompResIso`: smooth induction followed by restriction along a quotient map
  is restriction followed by smooth induction from the preimage.

## Main results

* `TauCeti.SmoothRep.indCompResIso_hom_app_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.indCompResIso_inv_app_hom_hom_apply_val_val`: the isomorphism sends `f` to
  `p ↦ f (φ p)`, and its inverse sends `f` to the function with value `f p` at `φ p`.
-/

public section

open CategoryTheory Topology

namespace TauCeti.SmoothRep

universe u v v' w

variable (A : Type u) [Ring A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] {S : Subgroup P} {R : Subgroup M}

/-- The isomorphism of coinduced representations without topology that underlies the component of
`indCompResIso` at `W`: composition with `φ`. -/
private noncomputable def coindCompEquiv (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : S →ₜ* R)
    (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S) (W : SmoothRep.{max v v' w} A R) :
    Representation.Equiv ((W.obj.ρ.coind R.subtype).comp (φ : P →* M))
      (Representation.coind S.subtype (W.obj.ρ.comp (π : S →* R))) :=
  Representation.coindPrecompEquiv (MonoidHom.ext hπ) (fun _ ↦ rfl)
    (fun m ↦ (hφ.surjective m).elim fun p hp ↦ ⟨1, p, by simpa using hp⟩)
    fun p r hp ↦ ⟨⟨p, hS p (hp ▸ r.property)⟩, rfl, Subtype.ext ((hπ _).trans hp)⟩

/-- The component of `indCompResIso` at `W`: composition with `φ` on the smooth vectors of the
coinduced representations. -/
private noncomputable def indCompResIsoApp (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : S →ₜ* R)
    (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S) (W : SmoothRep.{max v v' w} A R) :
    (indFunctor.{u, v', max v w} A R ⋙ resFunctor.{max v v' w} A φ).obj W ≅
      (resFunctor.{max v v' w} A π ⋙ indFunctor.{u, v, max v' w} A S).obj W :=
  let e := coindCompEquiv A φ hφ π hπ hS W
  mkIso (e.toLinearEquiv.ofSubmodules (W.obj.ρ.coind R.subtype).smoothVectors.toSubmodule
    (Representation.coind S.subtype (W.obj.ρ.comp (π : S →* R))).smoothVectors.toSubmodule <|
      Submodule.map_equiv_eq_iff.2 fun _ ↦
        (e.toIntertwiningMap.mem_smoothVectors_apply_iff (EquivLike.injective e)).trans
          (Representation.mem_smoothVectors_comp_iff hφ))
    fun p ↦ LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun (e.isIntertwining' p) f.val)

/-- The component `indCompResIsoApp` is composition with `φ`: on underlying functions it is
`coindCompEquiv`. -/
private theorem indCompResIsoApp_hom_apply (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : S →ₜ* R)
    (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S) (W : SmoothRep.{max v v' w} A R)
    (f : ((indFunctor.{u, v', max v w} A R).obj W).obj) (p : P) :
    ((indCompResIsoApp.{u, v, v', w} A φ hφ π hπ hS W).hom.hom.hom f).val.val p =
      f.val.val (φ p) :=
  Representation.coindPrecompEquiv_apply _ _ _ _ f.val p

/-- **Smooth induction commutes with inflation.** Let `φ : P →ₜ* M` be a quotient map, `R` a
subgroup of `M` and `S` its preimage in `P`, with `π : S →ₜ* R` the restriction of `φ`. Then smooth
induction from `R` to `M` followed by restriction along `φ` is restriction along `π` followed by
smooth induction from `S` to `P`. The isomorphism is composition with `φ`. -/
noncomputable def indCompResIso (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : S →ₜ* R)
    (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S) :
    indFunctor.{u, v', max v w} A R ⋙ resFunctor.{max v v' w} A φ ≅
      resFunctor.{max v v' w} A π ⋙ indFunctor.{u, v, max v' w} A S :=
  NatIso.ofComponents (indCompResIsoApp.{u, v, v', w} A φ hφ π hπ hS) fun {W W'} f ↦ by
    apply ObjectProperty.hom_ext
    apply Rep.hom_ext
    ext x
    refine indFunctor_obj_ext.{u, v, max v' w} fun p ↦ ?_
    -- Both sides send `x` to `p ↦ f (x (φ p))`. The composites of morphisms and of
    -- functors, and the restriction of `f` along `π`, are unfolded by definition. The types of the
    -- two sides of a step agree only after this unfolding, so `rw` and `simp` do not find the
    -- evaluation lemmas. The steps are joined with `Eq.trans`.
    let y := (indCompResIsoApp.{u, v, v', w} A φ hφ π hπ hS W).hom.hom.hom x
    -- The left side: the component at `W'` after the induced map of `f`.
    have h₁ := indCompResIsoApp_hom_apply A φ hφ π hπ hS W'
      (((indFunctor.{u, v', max v w} A R).map f).hom.hom x) p
    have h₂ := indFunctor_map_hom_hom_apply_val_val.{u, v', max v w} f x (φ p)
    -- The right side: the map induced by the restriction of `f`, after the component at `W`.
    have h₃ := indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} ((resFunctor A π).map f) y p
    have h₄ := congrArg f.hom.hom (indCompResIsoApp_hom_apply A φ hφ π hπ hS W x p)
    exact (h₁.trans h₂).trans (h₃.trans h₄).symm

-- The evaluation lemmas below are not `@[simp]`, as those for `indFunctor`: `simp` first
-- normalizes the functor objects in the types of their left-hand sides.

/-- The isomorphism `indCompResIso` sends `f` to `p ↦ f (φ p)`. -/
theorem indCompResIso_hom_app_hom_hom_apply_val_val (φ : P →ₜ* M) (hφ : IsQuotientMap φ)
    (π : S →ₜ* R) (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S)
    (W : SmoothRep.{max v v' w} A R) (f : ((indFunctor.{u, v', max v w} A R).obj W).obj) (p : P) :
    (((indCompResIso.{u, v, v', w} A φ hφ π hπ hS).hom.app W).hom.hom f).val.val p =
      f.val.val (φ p) :=
  indCompResIsoApp_hom_apply A φ hφ π hπ hS W f p

/-- The inverse of `indCompResIso` sends `f` to the function with value `f p` at `φ p`. -/
theorem indCompResIso_inv_app_hom_hom_apply_val_val (φ : P →ₜ* M) (hφ : IsQuotientMap φ)
    (π : S →ₜ* R) (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S)
    (W : SmoothRep.{max v v' w} A R)
    (f : ((indFunctor.{u, v, max v' w} A S).obj ((resFunctor A π).obj W)).obj) (p : P) :
    (((indCompResIso.{u, v, v', w} A φ hφ π hπ hS).inv.app W).hom.hom f).val.val (φ p) =
      f.val.val p := by
  let I := indCompResIso.{u, v, v', w} A φ hφ π hπ hS
  -- The type of `f` is that of an element of the target of `I` only after the composite functor is
  -- unfolded, so `rw` does not apply. The two steps are joined with `Eq.trans`.
  have h₁ := indCompResIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} A φ hφ π hπ hS W
    ((I.inv.app W).hom.hom f) p
  have h₂ : (I.hom.app W).hom.hom ((I.inv.app W).hom.hom f) = f :=
    congrArg (fun ξ ↦ ξ.hom.hom f) (I.inv_hom_id_app W)
  exact h₁.symm.trans (congrArg (fun x ↦ x.val.val p) h₂)

end TauCeti.SmoothRep
