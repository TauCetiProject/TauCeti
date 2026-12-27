/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.CrossProduct

/-!
# Čech cohomology of products on rectangular covers

For families of opens `U : ι → Opens X₁` and `V : κ → Opens X₂`, the *rectangles*
`U i × V j` form a family of opens of `X₁ × X₂` indexed by `ι × κ`
(`TauCeti.Topology.rectangleOpens U V`, defined with the other systems of covers), an open cover
when `U` and `V` are (`TauCeti.Topology.isOpenCover_rectangleOpens`). This file computes the
Čech cross product `a × b = pr₁^* a ⌣ pr₂^* b` with constant coefficients
(`TauCeti.Topology.cechCohomologyCross`) on such covers. On a product of compact spaces every
Čech cohomology class of the product comes from such covers
(`TauCeti.Topology.exists_toCechCohomology_rectangleOpens_eq`), as the rectangles of finite covers
are cofinal (`TauCeti.Topology.exists_rectangleOpens_refinement`).

**Pullbacks along the projections are reindexings.** The pullback of Čech cochains along the
first projection, from `U` to the inverse-image family `pr₁⁻¹ U`, followed by the refinement of
`pr₁⁻¹ U` by the rectangles along `(i, j) ↦ i`, is a cochain map
`Č(U; R_{X₁}) ⟶ Č(U × V; R_{X₁ × X₂})` (`TauCeti.Topology.cechRectangleFst`). Its factor at a tuple
`k` of index pairs is the factor of the cochain at the tuple of first indices, composed with the
first projection `z ↦ z.1` (`TauCeti.Topology.cechComponent_cechRectangleFst`); the second
projection is symmetric (`TauCeti.Topology.cechRectangleSnd`). Both come from the description of
the restrictions of a pulled-back and refined cochain along any continuous map
(`TopCat.Hom.cechFace_cechComplexPullbackAlong_comp_cechComplexMap`).

**The cross product is the Alexander–Whitney cochain.** The cochain
`a × b = pr₁^* a ⌣ pr₂^* b` on the rectangles (`TauCeti.Topology.cechCross`) has, at the tuple
`((i₀, j₀), …, (iₙ, jₙ))` with `n = p + q`, the factor

`(z₁, z₂) ↦ a(i₀, …, i_p)(z₁) · b(j_p, …, jₙ)(z₂)`

(`TauCeti.Topology.cechComponent_cechCross`): the front `p`-face of the first indices and the back
`q`-face of the second indices, as in the Alexander–Whitney map of a product of simplicial sets.
It satisfies the Leibniz rule `d (a × b) = d a × b + (-1) ^ p a × d b`
(`TauCeti.Topology.d_cechCross`). On Čech cohomology, the cross product of the classes of cocycles
`a` on `U` and `b` on `V` is the class of `a × b` on the rectangles
(`TauCeti.Topology.cechCohomologyCross_toCechCohomology_homologyπ`), and more generally the cross
product of classes coming from `U` and `V` comes from the rectangles
(`TauCeti.Topology.cechCohomologyCross_toCechCohomology`). No hypothesis on the spaces is needed.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.25 (tag 01FP), for the cup product on
  Čech complexes.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953), 200–204,
  for the front-face/back-face product of a product of simplicial complexes.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, for the cross
  product `a × b = p₁^* a ⌣ p₂^* b`.
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti.CategoryTheory

universe u

namespace TauCeti.Topology

variable {X₁ X₂ : TopCat.{u}} {ι κ : Type u}

section Rectangles

variable {U : ι → Opens X₁} {V : κ → Opens X₂} {J K : Type*}

/-- A point of the intersection of the rectangles indexed by `k` has its first coordinate in the
intersection of the first factors, along any map `σ` of indices. -/
theorem fst_mem_piObj_rectangleOpens {k : J → ι × κ} (σ : K → J)
    {z : X₁ × X₂} (hz : z ∈ (∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens _)) :
    z.1 ∈ (∏ᶜ fun j ↦ U (k (σ j)).1 : Opens X₁) := by
  -- the first projection of the intersection is an open set inside every first factor
  let P : Opens X₁ := ⟨Prod.fst '' (∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens _),
    isOpenMap_fst _ (by exact (∏ᶜ fun j ↦ rectangleOpens U V (k j)).isOpen)⟩
  refine leOfHom (Pi.lift fun i ↦ homOfLE ?_ : P ⟶ _) ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (leOfHom (Pi.π (fun j ↦ rectangleOpens U V (k j)) (σ i)) hw).1

/-- A point of the intersection of the rectangles indexed by `k` has its second coordinate in the
intersection of the second factors, along any map `σ` of indices. -/
theorem snd_mem_piObj_rectangleOpens {k : J → ι × κ} (σ : K → J)
    {z : X₁ × X₂} (hz : z ∈ (∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens _)) :
    z.2 ∈ (∏ᶜ fun j ↦ V (k (σ j)).2 : Opens X₂) := by
  -- the second projection of the intersection is an open set inside every second factor
  let P : Opens X₂ := ⟨Prod.snd '' (∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens _),
    isOpenMap_snd _ (by exact (∏ᶜ fun j ↦ rectangleOpens U V (k j)).isOpen)⟩
  refine leOfHom (Pi.lift fun i ↦ homOfLE ?_ : P ⟶ _) ⟨z, hz, rfl⟩
  rintro _ ⟨w, hw, rfl⟩
  exact (leOfHom (Pi.π (fun j ↦ rectangleOpens U V (k j)) (σ i)) hw).2

/-- The first projection `z ↦ z.1` from the intersection of the rectangles indexed by `k` to the
intersection of the first factors indexed by `k ∘ σ`. -/
def rectangleFstMap (k : J → ι × κ) (σ : K → J) :
    C(↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂))),
      ↥(∏ᶜ fun j ↦ U (k (σ j)).1 : Opens X₁)) :=
  ⟨fun z ↦ ⟨(z : X₁ × X₂).1, fst_mem_piObj_rectangleOpens σ z.property⟩, by fun_prop⟩

/-- The second projection `z ↦ z.2` from the intersection of the rectangles indexed by `k` to the
intersection of the second factors indexed by `k ∘ σ`. -/
def rectangleSndMap (k : J → ι × κ) (σ : K → J) :
    C(↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂))),
      ↥(∏ᶜ fun j ↦ V (k (σ j)).2 : Opens X₂)) :=
  ⟨fun z ↦ ⟨(z : X₁ × X₂).2, snd_mem_piObj_rectangleOpens σ z.property⟩, by fun_prop⟩

@[simp]
theorem coe_rectangleFstMap_apply (k : J → ι × κ) (σ : K → J)
    (z : ↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂)))) :
    (rectangleFstMap k σ z : X₁) = (z : X₁ × X₂).1 :=
  (rfl)

@[simp]
theorem coe_rectangleSndMap_apply (k : J → ι × κ) (σ : K → J)
    (z : ↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂)))) :
    (rectangleSndMap k σ z : X₂) = (z : X₁ × X₂).2 :=
  (rfl)

end Rectangles

section Cochains

variable (U : ι → Opens X₁) (V : κ → Opens X₂) (R : Type u) [CommRing R]

/-- **Pullback along the first projection, on rectangles.** The cochain map
`Č(U; R_{X₁}) ⟶ Č(U × V; R_{X₁ × X₂})` of Čech complexes with constant coefficients that pulls a
cochain back along `pr₁ : X₁ × X₂ ⟶ X₁` and refines `pr₁⁻¹ U` by the rectangles. Its factors are
those of the cochain at the first indices, composed with `pr₁`
(`TauCeti.Topology.cechComponent_cechRectangleFst`). -/
def cechRectangleFst :
    cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R) ⟶
      cechAlgebraComplex (rectangleOpens U V)
        (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) :=
  Functor.cechComplexPullbackAlong (Opens.map TopCat.prodFst) U _
      (TopCat.Hom.isIso_piComparison_opens_map _ U)
      (Functor.whiskerRight (TopCat.prodFst.locallyConstantAlgCatComap R)
        (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) ≫
    cechComplexMap _ (rectangleOpensFst U V)

/-- **Pullback along the second projection, on rectangles.** The cochain map
`Č(V; R_{X₂}) ⟶ Č(U × V; R_{X₁ × X₂})` of Čech complexes with constant coefficients that pulls a
cochain back along `pr₂ : X₁ × X₂ ⟶ X₂` and refines `pr₂⁻¹ V` by the rectangles. Its factors are
those of the cochain at the second indices, composed with `pr₂`
(`TauCeti.Topology.cechComponent_cechRectangleSnd`). -/
def cechRectangleSnd :
    cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R) ⟶
      cechAlgebraComplex (rectangleOpens U V)
        (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) :=
  Functor.cechComplexPullbackAlong (Opens.map TopCat.prodSnd) V _
      (TopCat.Hom.isIso_piComparison_opens_map _ V)
      (Functor.whiskerRight (TopCat.prodSnd.locallyConstantAlgCatComap R)
        (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) ≫
    cechComplexMap _ (rectangleOpensSnd U V)

variable {U V} {n m : ℕ}

/-- The restriction along `σ`, at a tuple `k` of index pairs, of the pullback of a cochain `a`
along the first projection is the factor of `a` at the first indices of `k ∘ σ`, composed with
`pr₁`. -/
@[simp]
theorem cechFace_cechRectangleFst (k : Fin (n + 1) → ι × κ) (σ : Fin (m + 1) → Fin (n + 1))
    (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X m) :
    cechFace k σ (((cechRectangleFst U V R).f m).hom a) =
      (cechComponent (fun j ↦ (k (σ j)).1) a).comap (rectangleFstMap k σ) :=
  TopCat.Hom.cechFace_cechComplexPullbackAlong_comp_cechComplexMap _ R _ k σ a _ fun _ ↦ rfl

/-- The restriction along `σ`, at a tuple `k` of index pairs, of the pullback of a cochain `b`
along the second projection is the factor of `b` at the second indices of `k ∘ σ`, composed with
`pr₂`. -/
@[simp]
theorem cechFace_cechRectangleSnd (k : Fin (n + 1) → ι × κ) (σ : Fin (m + 1) → Fin (n + 1))
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X m) :
    cechFace k σ (((cechRectangleSnd U V R).f m).hom b) =
      (cechComponent (fun j ↦ (k (σ j)).2) b).comap (rectangleSndMap k σ) :=
  TopCat.Hom.cechFace_cechComplexPullbackAlong_comp_cechComplexMap _ R _ k σ b _ fun _ ↦ rfl

/-- **Pullback along the first projection is reindexing.** The factor at a tuple `k` of index
pairs of the pullback of a cochain `a` along `pr₁` is the factor of `a` at the first indices of
`k`, composed with `pr₁`. -/
@[simp]
theorem cechComponent_cechRectangleFst (k : Fin (m + 1) → ι × κ)
    (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X m) :
    cechComponent k (((cechRectangleFst U V R).f m).hom a) =
      (cechComponent (fun j ↦ (k j).1) a).comap (rectangleFstMap k id) := by
  rw [← cechFace_id, cechFace_cechRectangleFst]
  -- the tuples `k ∘ id` and `k` are equal by definition
  rfl

/-- **Pullback along the second projection is reindexing.** The factor at a tuple `k` of index
pairs of the pullback of a cochain `b` along `pr₂` is the factor of `b` at the second indices of
`k`, composed with `pr₂`. -/
@[simp]
theorem cechComponent_cechRectangleSnd (k : Fin (m + 1) → ι × κ)
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X m) :
    cechComponent k (((cechRectangleSnd U V R).f m).hom b) =
      (cechComponent (fun j ↦ (k j).2) b).comap (rectangleSndMap k id) := by
  rw [← cechFace_id, cechFace_cechRectangleSnd]
  -- the tuples `k ∘ id` and `k` are equal by definition
  rfl

variable (U V) (p q : ℕ) (h : p + q = n)

/-- The **cross product of Čech cochains** with constant coefficients on the rectangles:
`a × b = pr₁^* a ⌣ pr₂^* b ∈ Čⁿ(U × V; R_{X₁ × X₂})` for `a ∈ Čᵖ(U; R_{X₁})`, `b ∈ Č^q(V; R_{X₂})`
and `p + q = n`. Its factor at `((i₀, j₀), …, (iₙ, jₙ))` is
`a(i₀, …, i_p) ∘ pr₁ · b(j_p, …, jₙ) ∘ pr₂` (`TauCeti.Topology.cechComponent_cechCross`), the
Alexander–Whitney formula. -/
def cechCross :
    (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X p →ₗ[R]
      (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X q →ₗ[R]
        (cechAlgebraComplex (rectangleOpens U V)
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R)).X n :=
  (cechCup p q n h).compl₁₂ ((cechRectangleFst U V R).f p).hom ((cechRectangleSnd U V R).f q).hom

variable {U V p q}

/-- The cross product of cochains is the cup product of their pullbacks along the projections. -/
theorem cechCross_apply
    (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X p)
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X q) :
    cechCross U V R p q h a b =
      cechCup p q n h (((cechRectangleFst U V R).f p).hom a)
        (((cechRectangleSnd U V R).f q).hom b) :=
  (rfl)

/-- **The cross product of cochains is the Alexander–Whitney cochain.** The factor of `a × b` at a
tuple `k = ((i₀, j₀), …, (iₙ, jₙ))` of index pairs is
`(a(i₀, …, i_p) ∘ pr₁) · (b(j_p, …, jₙ) ∘ pr₂)`: the factor of `a` on the front `p`-face of the
first indices times the factor of `b` on the back `q`-face of the second indices. -/
@[simp]
theorem cechComponent_cechCross (k : Fin (n + 1) → ι × κ)
    (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X p)
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X q) :
    cechComponent k (cechCross U V R p q h a b) =
      (cechComponent (fun j ↦ (k (Fin.castLE (by omega) j)).1) a).comap
          (rectangleFstMap k (Fin.castLE (by omega))) *
        (cechComponent (fun j ↦ (k (Fin.cast (by omega) (Fin.natAdd p j))).2) b).comap
          (rectangleSndMap k fun j ↦ Fin.cast (by omega) (Fin.natAdd p j)) := by
  rw [cechCross_apply, cechComponent_cechCup, cechFace_cechRectangleFst,
    cechFace_cechRectangleSnd]
  -- the product of the algebra of sections is the product of locally constant functions
  rfl

/-- The **Leibniz rule** for the cross product of cochains:
`d (a × b) = d a × b + (-1) ^ p a × d b` for a cochain `a` of degree `p`. -/
theorem d_cechCross (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X p)
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X q) :
    ((cechAlgebraComplex (rectangleOpens U V)
        (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R)).d n (n + 1)).hom
        (cechCross U V R p q h a b) =
      cechCross U V R (p + 1) q (by omega)
          (((cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).d p
            (p + 1)).hom a) b +
        (-1 : ℤ) ^ p • cechCross U V R p (q + 1) (by omega) a
          (((cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).d q
            (q + 1)).hom b) := by
  rw [cechCross_apply, d_cechCup, cechCross_apply, cechCross_apply,
    HomologicalComplex.Hom.comm_apply, HomologicalComplex.Hom.comm_apply]

/-- The cross product of two cocycles is a cocycle. -/
theorem d_cechCross_eq_zero
    {a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X p}
    {b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X q}
    (ha : ((cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).d p
      (p + 1)).hom a = 0)
    (hb : ((cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).d q
      (q + 1)).hom b = 0) :
    ((cechAlgebraComplex (rectangleOpens U V)
        (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R)).d n (n + 1)).hom
        (cechCross U V R p q h a b) = 0 := by
  rw [d_cechCross, ha, hb, map_zero, LinearMap.zero_apply, map_zero, smul_zero, add_zero]

end Cochains

section Cohomology

variable {U : ι → Opens X₁} {V : κ → Opens X₂} (R : Type u) [CommRing R] {n : ℕ}

/-- **Pullback along the first projection on Čech cohomology, on rectangles.** The pullback along
`pr₁` of the class on `X₁` of a class `a` of the open cover `U` is the class on `X₁ × X₂` of the
image of `a` under the reindexing `TauCeti.Topology.cechRectangleFst`. -/
theorem constCechPullback_prodFst_toCechCohomology (hU : IsOpenCover U) (hV : IsOpenCover V)
    {p : ℕ} (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).homology p) :
    (TopCat.prodFst.constCechPullback R p).hom
        (((toCechCohomology (ModuleCat.{u} R) p U hU).app
          (TopCat.locallyConstantAlgCatPresheaf X₁ R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom a) =
      ((toCechCohomology (ModuleCat.{u} R) p (rectangleOpens U V)
          (isOpenCover_rectangleOpens hU hV)).app
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom
        ((HomologicalComplex.homologyMap (cechRectangleFst U V R) p).hom a) :=
  TopCat.prodFst.constCechPullback_toCechCohomology R hU (isOpenCover_rectangleOpens hU hV)
    (rectangleOpensFst U V) a

/-- **Pullback along the second projection on Čech cohomology, on rectangles.** The pullback along
`pr₂` of the class on `X₂` of a class `b` of the open cover `V` is the class on `X₁ × X₂` of the
image of `b` under the reindexing `TauCeti.Topology.cechRectangleSnd`. -/
theorem constCechPullback_prodSnd_toCechCohomology (hU : IsOpenCover U) (hV : IsOpenCover V)
    {q : ℕ} (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).homology q) :
    (TopCat.prodSnd.constCechPullback R q).hom
        (((toCechCohomology (ModuleCat.{u} R) q V hV).app
          (TopCat.locallyConstantAlgCatPresheaf X₂ R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom b) =
      ((toCechCohomology (ModuleCat.{u} R) q (rectangleOpens U V)
          (isOpenCover_rectangleOpens hU hV)).app
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom
        ((HomologicalComplex.homologyMap (cechRectangleSnd U V R) q).hom b) :=
  TopCat.prodSnd.constCechPullback_toCechCohomology R hV (isOpenCover_rectangleOpens hU hV)
    (rectangleOpensSnd U V) b

/-- **The cross product on the cohomology of covers.** For classes `a` of the open cover `U` of
`X₁` and `b` of the open cover `V` of `X₂`, the cross product of their classes on `X₁` and `X₂` is
the class on `X₁ × X₂` of the cup product, on the rectangles, of their pullbacks
along the projections. -/
theorem cechCohomologyCross_toCechCohomology (hU : IsOpenCover U) (hV : IsOpenCover V)
    {p q : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).homology p)
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).homology q) :
    cechCohomologyCross R p q n h
        (((toCechCohomology (ModuleCat.{u} R) p U hU).app
          (TopCat.locallyConstantAlgCatPresheaf X₁ R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom a)
        (((toCechCohomology (ModuleCat.{u} R) q V hV).app
          (TopCat.locallyConstantAlgCatPresheaf X₂ R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom b) =
      ((toCechCohomology (ModuleCat.{u} R) n (rectangleOpens U V)
          (isOpenCover_rectangleOpens hU hV)).app
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom
        (cechCupHomology (rectangleOpens U V)
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) p q n h
          ((HomologicalComplex.homologyMap (cechRectangleFst U V R) p).hom a)
          ((HomologicalComplex.homologyMap (cechRectangleSnd U V R) q).hom b)) := by
  rw [cechCohomologyCross_apply, constCechPullback_prodFst_toCechCohomology R hU hV,
    constCechPullback_prodSnd_toCechCohomology R hU hV]
  exact (toCechCohomology_app_cechCupHomology (R := R)
    (Q := TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R) (rectangleOpens U V)
    (isOpenCover_rectangleOpens hU hV) h _ _).symm

/-- **The cross product is represented by the Alexander–Whitney cochain.** For cocycles `a` of
degree `p` on the open cover `U` of `X₁` and `b` of degree `q` on the open cover `V` of `X₂`, the
cross product of their classes is the class of the cocycle `a × b` on the rectangles, whose factor
at `((i₀, j₀), …, (iₙ, jₙ))` is `a(i₀, …, i_p) ∘ pr₁ · b(j_p, …, jₙ) ∘ pr₂`
(`TauCeti.Topology.cechComponent_cechCross`). -/
theorem cechCohomologyCross_toCechCohomology_homologyπ (hU : IsOpenCover U)
    (hV : IsOpenCover V) {p q : ℕ} (h : p + q = n)
    (a : (cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).X p)
    (ha : ((cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).d p
      (p + 1)).hom a = 0)
    (b : (cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).X q)
    (hb : ((cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).d q
      (q + 1)).hom b = 0) :
    cechCohomologyCross R p q n h
        (((toCechCohomology (ModuleCat.{u} R) p U hU).app
          (TopCat.locallyConstantAlgCatPresheaf X₁ R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom
          (((cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).homologyπ p).hom
            ((cechAlgebraComplex U (TopCat.locallyConstantAlgCatPresheaf X₁ R)).moduleCatCyclesMk
              a (p + 1) (by simp) ha)))
        (((toCechCohomology (ModuleCat.{u} R) q V hV).app
          (TopCat.locallyConstantAlgCatPresheaf X₂ R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom
          (((cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).homologyπ q).hom
            ((cechAlgebraComplex V (TopCat.locallyConstantAlgCatPresheaf X₂ R)).moduleCatCyclesMk
              b (q + 1) (by simp) hb))) =
      ((toCechCohomology (ModuleCat.{u} R) n (rectangleOpens U V)
          (isOpenCover_rectangleOpens hU hV)).app
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R ⋙
            forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))).hom
        (((cechAlgebraComplex (rectangleOpens U V)
          (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R)).homologyπ n).hom
          ((cechAlgebraComplex (rectangleOpens U V)
            (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R)).moduleCatCyclesMk
            (cechCross U V R p q h a b) (n + 1) (by simp) (d_cechCross_eq_zero R h ha hb))) := by
  rw [cechCohomologyCross_toCechCohomology,
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    HomologicalComplex.homologyMap_homologyπ_moduleCatCyclesMk,
    cechCupHomology_homologyπ_moduleCatCyclesMk]
  -- `cechCross` is by definition the cup product of the pullbacks
  rfl

end Cohomology

end TauCeti.Topology
