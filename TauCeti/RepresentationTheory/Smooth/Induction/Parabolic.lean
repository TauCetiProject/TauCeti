/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinduced.Surjective
public import TauCeti.RepresentationTheory.Smooth.Exact
public import TauCeti.RepresentationTheory.Smooth.Induction.Exact
public import TauCeti.RepresentationTheory.Smooth.Induction.Transitivity

/-!
# Unnormalized smooth parabolic induction

Let `P` be a subgroup of a topological group `G` and `φ : P →ₜ* M` a continuous homomorphism. The
motivating case is a parabolic subgroup `P = M ⋉ N` of a reductive group over a local field, with
`φ` the projection onto the Levi quotient `M`. *Unnormalized parabolic induction* inflates a smooth
representation `σ` of `M` to `P` along `φ` and induces it to `G`. Its vectors are the functions
`f : G → σ`, right invariant under an open subgroup, with `f (p * g) = σ (φ p) (f g)` for `p ∈ P`.
No modulus character enters, so the functor exists over every coefficient ring. No splitting of
`φ` is needed.

The functor is exact when `G` is locally profinite and `G ⧸ P` is compact.

It is also transitive. Let `Q ≤ P` be the preimage of a subgroup `R` of `M`, and `ψ : R →ₜ* L` a
continuous homomorphism. If `φ` is a quotient map, then induction from `L` to `M` through `R`,
followed by induction from `M` to `G` through `P`, is induction from `L` to `G` through `Q`. For
parabolic subgroups `Q ≤ P`, the group `R` is the image of `Q` in the Levi quotient of `P`, and `L`
is the Levi quotient of `R` and of `Q`. The proof combines transitivity of smooth induction with
the fact that inflation along a quotient map commutes with smooth induction
(`Representation.coindCompEquiv`).

## Main definitions

* `TauCeti.SmoothRep.indCompResIso`: smooth induction followed by restriction along a quotient map
  is restriction followed by smooth induction from the preimage.
* `TauCeti.SmoothRep.parabolicInd A P φ`: unnormalized parabolic induction
  `SmoothRep A M ⥤ SmoothRep A G`.
* `TauCeti.SmoothRep.parabolicIndCompIso`: transitivity of unnormalized parabolic induction.

## Main results

* `TauCeti.SmoothRep.parabolicInd_obj_apply_mul`: the covariance `f (p * g) = σ (φ p) (f g)`.
* `TauCeti.SmoothRep.additive_parabolicInd`, `TauCeti.SmoothRep.linear_parabolicInd`: unnormalized
  parabolic induction is additive, and linear over a commutative coefficient ring.
* `TauCeti.SmoothRep.exact_map_parabolicInd`, `TauCeti.SmoothRep.preservesHomology_parabolicInd`:
  unnormalized parabolic induction is exact when `G ⧸ P` is compact.
* `TauCeti.SmoothRep.parabolicIndCompIso_hom_app_hom_hom_apply_val_val`,
  `TauCeti.SmoothRep.parabolicIndCompIso_inv_app_hom_hom_apply_val_val_val_val`: the transitivity
  isomorphism sends `F` to `g ↦ F(g)(1)`, and its inverse sends `f` to `g ↦ (φ p ↦ f(p g))`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of p-adic reductive
  groups* (unpublished notes, 1995), §3.1.
-/

public section

open CategoryTheory Topology

namespace TauCeti.SmoothRep

universe u v v' w

section Inflation

variable (A : Type u) [Ring A] {P : Type v} [Group P] [TopologicalSpace P]
  [SeparatelyContinuousMul P] {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] {S : Subgroup P} {R : Subgroup M}

/-- The component of `indCompResIso` at `W`: composition with `φ` on the smooth vectors of the
coinduced representations. -/
private noncomputable def indCompResIsoApp (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : S →ₜ* R)
    (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S) (W : SmoothRep.{max v v' w} A R) :
    (indFunctor.{u, v', max v w} A R ⋙ resFunctor.{max v v' w} A φ).obj W ≅
      (resFunctor.{max v v' w} A π ⋙ indFunctor.{u, v, max v' w} A S).obj W :=
  let e := Representation.coindCompEquiv (ι := R.subtype) (j := S.subtype) (φ := (φ : P →* M))
    (π := (π : S →* R)) W.obj.ρ (fun s ↦ (hπ s).symm) hφ.surjective fun p r hp ↦
      ⟨⟨p, hS p (hp ▸ r.property)⟩, rfl, Subtype.ext ((hπ _).trans hp)⟩
  mkIso (e.toLinearEquiv.ofSubmodules (W.obj.ρ.coind R.subtype).smoothVectors.toSubmodule
    (Representation.coind S.subtype (W.obj.ρ.comp (π : S →* R))).smoothVectors.toSubmodule <| by
      ext f
      obtain ⟨f, rfl⟩ := e.toLinearEquiv.surjective f
      rw [Submodule.mem_map_equiv, LinearEquiv.symm_apply_apply]
      exact (Representation.coindCompEquiv_mem_smoothVectors_iff W.obj.ρ _ hφ _).symm)
    fun p ↦ LinearMap.ext fun f ↦ Subtype.ext (LinearMap.congr_fun (e.isIntertwining' p) f.val)

private theorem indCompResIsoApp_hom_apply (φ : P →ₜ* M) (hφ : IsQuotientMap φ) (π : S →ₜ* R)
    (hπ : ∀ s, (π s : M) = φ s) (hS : ∀ p, φ p ∈ R → p ∈ S) (W : SmoothRep.{max v v' w} A R)
    (f : ((indFunctor.{u, v', max v w} A R).obj W).obj) (p : P) :
    ((indCompResIsoApp.{u, v, v', w} A φ hφ π hπ hS W).hom.hom.hom f).val.val p =
      f.val.val (φ p) :=
  Representation.coindCompEquiv_apply_val (ι := R.subtype) (j := S.subtype) (φ := (φ : P →* M))
    (π := (π : S →* R)) W.obj.ρ (fun s ↦ (hπ s).symm) hφ.surjective
    (fun p r hp ↦ ⟨⟨p, hS p (hp ▸ r.property)⟩, rfl, Subtype.ext ((hπ _).trans hp)⟩) f.val p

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
    -- Both sides send `x` to `p ↦ f (x (φ p))`.
    let y := (indCompResIsoApp.{u, v, v', w} A φ hφ π hπ hS W).hom.hom.hom x
    exact (indCompResIsoApp_hom_apply A φ hφ π hπ hS W'
        (((indFunctor.{u, v', max v w} A R).map f).hom.hom x) p).trans <|
      (indFunctor_map_hom_hom_apply_val_val.{u, v', max v w} f x (φ p)).trans <|
      (congrArg f.hom.hom (indCompResIsoApp_hom_apply A φ hφ π hπ hS W x p)).symm.trans
        (indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} ((resFunctor A π).map f) y p).symm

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
      f.val.val p :=
  (indCompResIso_hom_app_hom_hom_apply_val_val A φ hφ π hπ hS W _ p).symm.trans <|
    congrArg (fun x ↦ x.val.val p) <|
      congrArg (fun ξ ↦ ξ.hom.hom f) ((indCompResIso.{u, v, v', w} A φ hφ π hπ hS).inv_hom_id_app W)

end Inflation

section Functor

variable (A : Type u) [Ring A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] (P : Subgroup G) {M : Type v'} [Group M] [TopologicalSpace M]

/-- **Unnormalized parabolic induction**: a smooth representation of `M` is inflated to `P` along
`φ : P →ₜ* M` and smoothly induced from `P` to `G`. For a parabolic subgroup `P = M ⋉ N`, the map
`φ` is the projection onto the Levi quotient. -/
-- An abbreviation, so that the lemmas and instances for `indFunctor` and `resFunctor` apply.
noncomputable abbrev parabolicInd (φ : P →ₜ* M) :
    SmoothRep.{max v w} A M ⥤ SmoothRep.{max v w} A G :=
  resFunctor A φ ⋙ indFunctor.{u, v, w} A P

variable {A P}

/-- Unnormalized parabolic induction preserves addition of morphisms. -/
instance additive_parabolicInd (φ : P →ₜ* M) : (parabolicInd.{u, v, v', w} A P φ).Additive :=
  have := additive_indFunctor.{u, v, w} A P
  inferInstanceAs (resFunctor A φ ⋙ indFunctor.{u, v, w} A P).Additive

/-- Unnormalized parabolic induction is linear over a commutative coefficient ring. -/
instance linear_parabolicInd {A : Type u} [CommRing A] (φ : P →ₜ* M) :
    (parabolicInd.{u, v, v', w} A P φ).Linear A :=
  have := linear_indFunctor.{u, v, w} A P
  inferInstanceAs ((resFunctor A φ ⋙ indFunctor.{u, v, w} A P).Linear A)

/-- A vector `f` of the parabolic induction of `σ` satisfies `f (p * g) = σ (φ p) (f g)`. -/
theorem parabolicInd_obj_apply_mul (φ : P →ₜ* M) (W : SmoothRep.{max v w} A M)
    (f : ((parabolicInd.{u, v, v', w} A P φ).obj W).obj) (p : P) (g : G) :
    f.val.val (p * g) = W.obj.ρ (φ p) (f.val.val g) :=
  f.val.property p g

end Functor

section Exact

variable {A : Type u} [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [NonarchimedeanGroup G] [WeaklyLocallyCompactSpace G] {P : Subgroup G} [CompactSpace (G ⧸ P)]
  {M : Type v'} [Group M] [TopologicalSpace M] [SeparatelyContinuousMul M]

/-- **Unnormalized parabolic induction is exact**, over every commutative coefficient ring, when
`G` is locally profinite and `G ⧸ P` is compact. -/
theorem exact_map_parabolicInd (φ : P →ₜ* M) {S : ShortComplex (SmoothRep.{max v w} A M)}
    (hS : S.Exact) : (S.map (parabolicInd.{u, v, v', w} A P φ)).Exact :=
  exact_map_indFunctor_of_compactSpace (exact_map_resFunctor φ hS)

/-- Unnormalized parabolic induction preserves homology when `G ⧸ P` is compact. -/
instance preservesHomology_parabolicInd (φ : P →ₜ* M) :
    (parabolicInd.{u, v, v', w} A P φ).PreservesHomology :=
  ((Functor.exact_tfae (parabolicInd.{u, v, v', w} A P φ)).out 2 3).1
    fun _ hS ↦ exact_map_parabolicInd φ hS

end Exact

section Transitivity

variable (A : Type u) [CommRing A] {G : Type v} [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] {P Q : Subgroup G} {M : Type v'} [Group M] [TopologicalSpace M]
  [SeparatelyContinuousMul M] {R : Subgroup M} {L : Type*} [Group L] [TopologicalSpace L]

/-- Restriction along `ψ`, then along `π` on `Q.subgroupOf P`, then along the identification of `Q`
with `Q.subgroupOf P`, is restriction along `ψ.comp π`. -/
private noncomputable def resCompResCompResIso (h : Q ≤ P) (π : Q →ₜ* R) (ψ : R →ₜ* L) :
    (resFunctor.{w} A ψ ⋙ resFunctor.{w} A
        (π.comp (Subgroup.subgroupOfContinuousMulEquivOfLe h).toContinuousMonoidHom)) ⋙
      resFunctor.{w} A (Subgroup.subgroupOfContinuousMulEquivOfLe h).symm.toContinuousMonoidHom ≅
        resFunctor.{w} A (ψ.comp π) :=
  -- The composite homomorphism `Q → Q.subgroupOf P → Q → R → L` is `ψ.comp π` by definition, so
  -- both sides act on the same module `W` by the same operators.
  NatIso.ofComponents (fun W ↦ mkIso (LinearEquiv.refl A W.obj.V) fun q ↦ by
    ext v
    rfl) fun _ ↦ rfl

omit [SeparatelyContinuousMul G] [SeparatelyContinuousMul M] in
/-- The isomorphism `resCompResCompResIso` is the identity on the underlying module. -/
private theorem resCompResCompResIso_hom_app_hom_hom_apply (h : Q ≤ P) (π : Q →ₜ* R)
    (ψ : R →ₜ* L) (W : SmoothRep.{w} A L) (v : W.obj.V) :
    ((resCompResCompResIso A h π ψ).hom.app W).hom.hom v = v :=
  rfl

/-- **Transitivity of unnormalized parabolic induction.** Let `φ : P →ₜ* M` be a quotient map, `R` a
subgroup of `M` and `Q ≤ P` its preimage, with `π : Q →ₜ* R` the restriction of `φ`. For
`ψ : R →ₜ* L`, parabolic induction from `L` to `M` through `R`, followed by parabolic induction from
`M` to `G` through `P`, is parabolic induction from `L` to `G` through `Q`. -/
noncomputable def parabolicIndCompIso (h : Q ≤ P) (φ : P →ₜ* M) (hφ : IsQuotientMap φ)
    (π : Q →ₜ* R) (hπ : ∀ q, (π q : M) = φ (Subgroup.inclusion h q))
    (hQ : ∀ p : P, φ p ∈ R → (p : G) ∈ Q) (ψ : R →ₜ* L) :
    parabolicInd.{u, v', _, max v w} A R ψ ⋙ parabolicInd.{u, v, v', max v' w} A P φ ≅
      parabolicInd.{u, v, _, max v' w} A Q (ψ.comp π) :=
  let e := Subgroup.subgroupOfContinuousMulEquivOfLe h
  let θ : Q.subgroupOf P →ₜ* R := π.comp e.toContinuousMonoidHom
  -- Inflation from `M` to `P` commutes with induction from `R` to `M`.
  Functor.isoWhiskerLeft (resFunctor A ψ) (Functor.isoWhiskerRight
      (indCompResIso.{u, v, v', w} A φ hφ θ (fun s ↦ hπ (e s)) hQ)
      (indFunctor.{u, v, max v' w} A P)) ≪≫
    -- Induction in stages from `Q` to `P` to `G`.
    Functor.isoWhiskerLeft (resFunctor A ψ ⋙ resFunctor A θ)
      (indCompIndIso.{u, v, max v' w} A h) ≪≫
    Functor.isoWhiskerRight (resCompResCompResIso A h π ψ) (indFunctor.{u, v, max v' w} A Q)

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
  let α := (indCompResIso.{u, v, v', w} A φ hφ θ (fun s ↦ hπ (e s)) hQ).hom.app X
  let F' := ((indFunctor.{u, v, max v' w} A P).map α).hom.hom F
  -- The last factor of the isomorphism does not change values.
  have h₀ := (indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w}
    ((resCompResCompResIso A h π ψ).hom.app W)
    (((indCompIndIso.{u, v, max v' w} A h).hom.app ((resFunctor A θ).obj X)).hom.hom F') g).trans
      (resCompResCompResIso_hom_app_hom_hom_apply A h π ψ W _)
  -- The value at `g` is the value at `1` of the image of `F(g)` under `indCompResIso`.
  have h₁ := indCompIndIso_hom_app_hom_hom_apply_val_val.{u, v, max v' w} A h
    ((resFunctor A θ).obj X) F' g
  have h₂ := congrArg (fun x ↦ x.val.val 1) 
    (indFunctor_map_hom_hom_apply_val_val.{u, v, max v' w} α F g)
  have h₃ := indCompResIso_hom_app_hom_hom_apply_val_val.{u, v, v', w} A φ hφ θ
    (fun s ↦ hπ (e s)) hQ X (F.val.val g) 1
  exact ((h₀.trans h₁).trans h₂).trans (h₃.trans (congrArg (F.val.val g).val.val (map_one φ)))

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
