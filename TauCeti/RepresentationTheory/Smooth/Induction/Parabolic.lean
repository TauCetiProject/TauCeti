/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.Induction.Exact
public import TauCeti.RepresentationTheory.Smooth.Induction.Inflation
public import TauCeti.RepresentationTheory.Smooth.Induction.Transitivity
public import TauCeti.RepresentationTheory.Smooth.Res.Exact
import TauCeti.Algebra.Homology.ShortComplex.PreservesHomology
import TauCeti.RepresentationTheory.Smooth.CompactInduction.Coproducts

/-!
# Unnormalised smooth parabolic induction

Let `P` be a subgroup of a topological group `G` and `φ : P →ₜ* M` a continuous homomorphism. The
motivating case is a parabolic subgroup `P = M ⋉ N` of a reductive group over a local field, with
`φ` the projection onto the Levi quotient `M`. *Unnormalised parabolic induction* inflates a smooth
representation `σ` of `M` to `P` along `φ` and induces it to `G`. Its vectors are the functions
`f : G → σ`, right invariant under an open subgroup, with `f (p * g) = σ (φ p) (f g)` for `p ∈ P`.
No modulus character enters, so the functor exists over every coefficient ring. No splitting of
`φ` is needed.

Over a commutative coefficient ring, the functor is exact when `G` is locally profinite and `G ⧸ P`
is compact. Over every coefficient ring, it preserves direct sums when `G ⧸ P` is compact and
multiplication on `G` and on `M` is separately continuous. For a parabolic subgroup `P` with
unipotent radical `N`, the unnormalised Jacquet functor goes in the other direction. It is
restriction from `G` to `P`, followed by the coinvariants of `N` as a representation of `P ⧸ N`
(`TauCeti.SmoothRep.quotientToCoinvariantsFunctor`) and by restriction to the Levi factor.

Over a commutative coefficient ring, parabolic induction is also transitive. Let `Q ≤ P` be the
preimage of a subgroup `R` of `M`, and `ψ : R →ₜ* L` a continuous homomorphism. If `φ` is a quotient
map, then induction from `L` to `M` through `R`, followed by induction from `M` to `G` through `P`,
is induction from `L` to `G` through `Q`. For parabolic subgroups `Q ≤ P`, the group `R` is the
image of `Q` in the Levi quotient of `P`, and `L` is the Levi quotient of `R` and of `Q`. The proof
combines transitivity of smooth induction with the fact that inflation along a quotient map commutes
with smooth induction (`TauCeti.SmoothRep.indCompResIso`).

## Main definitions

* `TauCeti.SmoothRep.parabolicInd A P φ`: unnormalised parabolic induction
  `SmoothRep A M ⥤ SmoothRep A G`.
* `TauCeti.SmoothRep.parabolicIndCompIso`: transitivity of unnormalised parabolic induction over a
  commutative coefficient ring.

## Main results

* `TauCeti.SmoothRep.parabolicInd_obj_apply_mul`: the covariance `f (p * g) = σ (φ p) (f g)`.
* `TauCeti.SmoothRep.additive_parabolicInd`, `TauCeti.SmoothRep.linear_parabolicInd`: unnormalised
  parabolic induction is additive, and linear over a commutative coefficient ring.
* `TauCeti.SmoothRep.preservesColimitsOfShape_discrete_parabolicInd`: unnormalised parabolic
  induction preserves direct sums when `G ⧸ P` is compact and multiplication on `G` and on `M` is
  separately continuous.
* `TauCeti.SmoothRep.preservesHomology_parabolicInd`: over a commutative coefficient ring,
  unnormalised parabolic induction is exact when `G` is locally profinite and `G ⧸ P` is compact.
* `TauCeti.SmoothRep.parabolicIndCompIso_hom_app_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.parabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val`: the transitivity
  isomorphism sends `F` to `g ↦ F(g)(1)`, and its inverse sends `f` to `g ↦ (φ p ↦ f(p g))`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §3.1.
-/

public section

open CategoryTheory Limits Topology

namespace TauCeti.SmoothRep

universe u v v' w w'

section Functor

variable (A : Type u) [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (P : Subgroup G) {M : Type v'} [Group M] [TopologicalSpace M]

/-- **Unnormalised parabolic induction**: a smooth representation of `M` is inflated to `P` along
`φ : P →ₜ* M` and smoothly induced from `P` to `G`. For a parabolic subgroup `P = M ⋉ N`, the map
`φ` is the projection onto the Levi quotient. -/
-- An abbreviation, so that the lemmas and instances for `indFunctor` and `resFunctor` apply.
noncomputable abbrev parabolicInd (φ : P →ₜ* M) :
    SmoothRep.{max v w} A M ⥤ SmoothRep.{max v w} A G :=
  resFunctor A φ ⋙ indFunctor.{u, v, w} A P

variable {A P}

/-- Unnormalised parabolic induction preserves addition of morphisms. -/
instance additive_parabolicInd (φ : P →ₜ* M) : (parabolicInd.{u, v, v', w} A P φ).Additive :=
  have := additive_indFunctor.{u, v, w} A P
  inferInstanceAs (resFunctor A φ ⋙ indFunctor.{u, v, w} A P).Additive

/-- Unnormalised parabolic induction is linear over a commutative coefficient ring. -/
instance linear_parabolicInd {A : Type u} [CommRing A] (φ : P →ₜ* M) :
    (parabolicInd.{u, v, v', w} A P φ).Linear A :=
  have := linear_indFunctor.{u, v, w} A P
  inferInstanceAs ((resFunctor A φ ⋙ indFunctor.{u, v, w} A P).Linear A)

/-- **Unnormalised parabolic induction preserves direct sums** if `G ⧸ P` is compact and
multiplication on `G` and on `M` is separately continuous. The index type can be in any universe if
it is small relative to the modules; for example, it can be `ℕ`. -/
instance preservesColimitsOfShape_discrete_parabolicInd [SeparatelyContinuousMul M]
    [CompactSpace (G ⧸ P)] (φ : P →ₜ* M) (α : Type w') [Small.{max v w} α] :
    PreservesColimitsOfShape (Discrete α) (parabolicInd.{u, v, v', w} A P φ) :=
  have := preservesColimitsOfShape_of_equiv
    (Discrete.equivalence (equivShrink.{max v w} α)).symm (resFunctor.{max v w} A φ)
  have := preservesColimitsOfShape_discrete_indFunctor.{w', w, u, v} (A := A) (H := P) α
  inferInstanceAs (PreservesColimitsOfShape (Discrete α)
    (resFunctor A φ ⋙ indFunctor.{u, v, w} A P))

/-- A vector `f` of the parabolic induction of `σ` satisfies `f (p * g) = σ (φ p) (f g)`. -/
theorem parabolicInd_obj_apply_mul (φ : P →ₜ* M) (W : SmoothRep.{max v w} A M)
    (f : ((parabolicInd.{u, v, v', w} A P φ).obj W).obj) (p : P) (g : G) :
    f.val.val (p * g) = W.obj.ρ (φ p) (f.val.val g) :=
  (Representation.mem_coindV.1 f.val.property p g).trans
    (LinearMap.congr_fun (resFunctor_obj_obj_ρ_apply φ W p) _)

end Functor

section Exact

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {P : Subgroup G} [CompactSpace (G ⧸ P)]
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- **Unnormalised parabolic induction is exact**, over every commutative coefficient ring, when
`G` is locally profinite and `G ⧸ P` is compact: it preserves homology. -/
instance preservesHomology_parabolicInd (φ : P →ₜ* M) :
    (parabolicInd.{u, v, v', w} A P φ).PreservesHomology :=
  have := additive_indFunctor.{u, v, w} A P
  Functor.preservesHomology_comp (resFunctor A φ) (indFunctor.{u, v, w} A P)

end Exact

section Transitivity

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P Q : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] {R : Subgroup M} {L : Type*} [Group L] [TopologicalSpace L]

/-- **Transitivity of unnormalised parabolic induction**, over a commutative coefficient ring. Let
`φ : P →ₜ* M` be a quotient map, `R` a subgroup of `M` and `Q ≤ P` its preimage, with `π : Q →ₜ* R`
the restriction of `φ`. For `ψ : R →ₜ* L`, parabolic induction from `L` to `M` through `R`, followed
by parabolic induction from `M` to `G` through `P`, is parabolic induction from `L` to `G` through
`Q`. -/
noncomputable def parabolicIndCompIso (h : Q ≤ P) (φ : P →ₜ* M) (hφ : IsQuotientMap φ)
    (π : Q →ₜ* R) (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion h q))
    (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q) (ψ : R →ₜ* L) :
    parabolicInd.{u, v', _, max v w} A R ψ ⋙ parabolicInd.{u, v, v', max v' w} A P φ ≅
      parabolicInd.{u, v, _, max v' w} A Q (ψ.comp π) :=
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe h
  let θ : Q.subgroupOf P →ₜ* R := π.comp e.toContinuousMonoidHom
  -- Inflation from `M` to `P` commutes with induction from `R` to `M`.
  Functor.isoWhiskerLeft (resFunctor A ψ) (Functor.isoWhiskerRight
      (indCompResIso.{u, v, v', w} A φ hφ θ
        (fun s ↦ hπ (Subgroup.subgroupOfContinuousMulEquivOfLe h s))
        (fun p hp ↦ Subgroup.mem_subgroupOf.2 (hQ p hp)))
      (indFunctor.{u, v, max v' w} A P)) ≪≫
    -- Induction in stages from `Q` to `P` to `G`.
    Functor.isoWhiskerLeft (resFunctor A ψ ⋙ resFunctor A θ)
      (indCompIndIso.{u, v, max v' w} A h) ≪≫
    -- Restriction along `ψ`, `π ∘ e` and `e.symm` is restriction along `ψ ∘ π`.
    Functor.isoWhiskerRight
      (Functor.isoWhiskerLeft (resFunctor A ψ) (resFunctorCompSymmIso A π e) ≪≫
        resFunctorCompIso A ψ π)
      (indFunctor.{u, v, max v' w} A Q)

/-- The transitivity isomorphism `parabolicIndCompIso` sends `F` to `g ↦ F(g)(1)`. -/
theorem parabolicIndCompIso_hom_app_hom_hom_apply_val_val (h : Q ≤ P) (φ : P →ₜ* M)
    (hφ : IsQuotientMap φ) (π : Q →ₜ* R) (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion h q))
    (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q) (ψ : R →ₜ* L) (W : SmoothRep.{max v v' w} A L)
    (F : ((parabolicInd.{u, v, v', max v' w} A P φ).obj
      ((parabolicInd.{u, v', _, max v w} A R ψ).obj W)).obj) (g : G) :
    (((parabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ).hom.app W).hom.hom F).val.val g =
      (F.val.val g).val.val 1 := by
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe h
  let θ : Q.subgroupOf P →ₜ* R := π.comp e.toContinuousMonoidHom
  let X := (resFunctor.{max v v' w} A ψ).obj W
  let α := (indCompResIso.{u, v, v', w} A φ hφ θ
    (fun s ↦ hπ (Subgroup.subgroupOfContinuousMulEquivOfLe h s))
    (fun p hp ↦ Subgroup.mem_subgroupOf.2 (hQ p hp))).hom.app X
  let F' := ((indFunctor.{u, v, max v' w} A P).map α).hom.hom F
  let Y := ((indCompIndIso.{u, v, max v' w} A h).hom.app ((resFunctor A θ).obj X)).hom.hom F'
  -- The last factor of the isomorphism is induced by `γ`, which is the identity on the module `W`.
  let γ := (resFunctorCompSymmIso A π e).hom.app X ≫ (resFunctorCompIso A ψ π).hom.app W
  have hγ (x : W.obj.V) : γ.hom.hom x = x :=
    (resFunctorCompIso_hom_app_hom_hom_apply A ψ π W _).trans
      (resFunctorCompSymmIso_hom_app_hom_hom_apply A π e X x)
  -- This unfolds `parabolicIndCompIso`, a composite of three isomorphisms, at `W` and `F`. The
  -- whiskerings give the maps `α` and `γ` under the induction functors.
  have h₀ : ((parabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ).hom.app W).hom.hom F =
      ((indFunctor.{u, v, max v' w} A Q).map γ).hom.hom Y :=
    rfl
  -- The types of the two sides of each step below agree only after the composite functors and the
  -- restrictions are unfolded, so `rw` does not apply. The steps are joined with `Eq.trans`.
  have hY := (congrArg (fun x ↦ x.val.val g) h₀).trans
    ((indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} γ Y g).trans (hγ (Y.val.val g)))
  -- The value at `g` is the value at `1` of the image of `F(g)` under `indCompResIso`.
  have h₁ := indCompIndIso_hom_app_hom_hom_apply_val_val.{u, v, max v' w} A h
    ((resFunctor A θ).obj X) F' g
  have h₂ := congrArg (fun x ↦ x.val.val 1)
    (indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} α F g)
  have h₃ := indCompResIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} A φ hφ θ
    (fun s ↦ hπ (Subgroup.subgroupOfContinuousMulEquivOfLe h s))
    (fun p hp ↦ Subgroup.mem_subgroupOf.2 (hQ p hp)) X (F.val.val g) 1
  exact ((hY.trans h₁).trans h₂).trans (h₃.trans (congrArg (F.val.val g).val.val (map_one φ)))

/-- The inverse of `parabolicIndCompIso` sends `f` to the function whose value at `g` is
`φ p ↦ f (p * g)`. -/
theorem parabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val (h : Q ≤ P) (φ : P →ₜ* M)
    (hφ : IsQuotientMap φ) (π : Q →ₜ* R) (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion h q))
    (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q) (ψ : R →ₜ* L) (W : SmoothRep.{max v v' w} A L)
    (f : ((parabolicInd.{u, v, _, max v' w} A Q (ψ.comp π)).obj W).obj) (g : G) (p : P) :
    ((((parabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ).inv.app W).hom.hom f).val.val
      g).val.val (φ p) = f.val.val (p * g) := by
  let I := parabolicIndCompIso.{u, v, v', w} A h φ hφ π hπ hQ ψ
  let F : ((parabolicInd.{u, v, v', max v' w} A P φ).obj
    ((parabolicInd.{u, v', _, max v w} A R ψ).obj W)).obj := (I.inv.app W).hom.hom f
  -- The composite functors and the action on a restriction are unfolded in the types of the steps
  -- below, so `rw` does not apply. The steps are joined with `Eq.trans`.
  -- By covariance, the value of `F(g)` at `φ p` is the value of `F(p * g)` at `1`.
  have h₁ : (F.val.val (p * g)).val.val 1 = (F.val.val g).val.val (φ p) := by
    have h₂ := congrArg (fun x ↦ x.val.val 1)
      (parabolicInd_obj_apply_mul.{u, v, v', max v' w} φ _ F p g)
    have h₃ := indFunctor_obj_ρ_apply_val_val.{u, v', max v w} ((resFunctor A ψ).obj W) (φ p)
      (F.val.val g) 1
    exact h₂.trans (h₃.trans (congrArg (F.val.val g).val.val (one_mul (φ p))))
  have h₃ := parabolicIndCompIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} A h φ hφ π hπ hQ ψ W F
    (p * g)
  have h₄ : (I.hom.app W).hom.hom F = f := congrArg (fun ξ ↦ ξ.hom.hom f) (I.inv_hom_id_app W)
  exact h₁.symm.trans (h₃.symm.trans (congrArg (fun x ↦ x.val.val (p * g)) h₄))

end Transitivity

end TauCeti.SmoothRep
