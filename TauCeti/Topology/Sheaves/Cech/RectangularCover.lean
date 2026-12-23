/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Sheaves.Cech.CrossProduct
public import TauCeti.Topology.Sets.OpenCover
public import TauCeti.Topology.Sets.Opens

/-!
# Čech cohomology of products on rectangular covers

For families of opens `U : ι → Opens X₁` and `V : κ → Opens X₂`, the *rectangles*
`U i × V j` form a family of opens of `X₁ × X₂` indexed by `ι × κ`
(`TauCeti.Topology.rectangleOpens U V`), an open cover when `U` and `V` are
(`TauCeti.Topology.isOpenCover_rectangleOpens`). This file computes the Čech cross product
`a × b = pr₁^* a ⌣ pr₂^* b` with constant coefficients (`TauCeti.Topology.cechCohomologyCross`) on
such covers, and shows that on a product of compact spaces they suffice to compute the Čech
cohomology of the product.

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

**Rectangles are cofinal on compact factors.** If `X₁` and `X₂` are compact, every open cover of
`X₁ × X₂` is refined by the rectangles of two finite open covers of the factors
(`TauCeti.Topology.exists_rectangleOpens_refinement`, from the tube-lemma argument
`TopologicalSpace.IsOpenCover.exists_finset_prod_subset`). Consequently every Čech cohomology
class of a presheaf of modules on `X₁ × X₂` comes from the rectangles of finite covers
(`TauCeti.Topology.exists_toCechCohomology_rectangleOpens_eq`). Without compactness this fails:
the cover of `ℕ × ℕ` by its points is refined by no rectangles of finite covers.

## References

* The Stacks Project, Cohomology of Sheaves, Section 20.25 (tag 01FP), for the cup product on
  Čech complexes.
* S. Eilenberg and J. A. Zilber, *On products of complexes*, Amer. J. Math. 75 (1953), 200–204,
  for the front-face/back-face product of a product of simplicial complexes.
* A. Hatcher, *Algebraic Topology*, Cambridge University Press, 2002, Section 3.2, for the cross
  product `a × b = p₁^* a ⌣ p₂^* b`.
* J. Munkres, *Topology*, 2nd ed., Prentice Hall, 2000, Lemma 26.8 (the tube lemma).
-/

public section

noncomputable section

open CategoryTheory Limits TopologicalSpace
open TauCeti.CategoryTheory

universe u

namespace TopCat.Hom

/-- **Restrictions of pulled-back cochains with constant coefficients.** Let `f : X ⟶ Y` be
continuous, `U` a family of opens of `Y`, and `φ` a refinement of the inverse-image family
`f⁻¹ U` by a family `W` of opens of `X`. Pull a Čech cochain `a` with coefficients in the locally
constant functions back along `f` and refine it along `φ`. Its restriction along `σ` at a tuple
`k` is the factor of `a` at the tuple `φ.f ∘ k ∘ σ`, composed with any continuous map `g` that
agrees with `f` on the intersection of the `W (k j)`. -/
theorem cechFace_cechComplexPullbackAlong_comp_cechComplexMap {X Y : TopCat.{u}} (f : X ⟶ Y)
    (R : Type u) [CommRing R] {ι ν : Type u} {U : ι → Opens Y} {W : ν → Opens X}
    (φ : FormalCoproduct.mk ν W ⟶ FormalCoproduct.mk ι fun i ↦ (Opens.map f).obj (U i))
    {m l : ℕ} (k : Fin (l + 1) → ν) (σ : Fin (m + 1) → Fin (l + 1))
    (a : (cechAlgebraComplex U (locallyConstantAlgCatPresheaf Y R)).X m)
    (g : C(↥(∏ᶜ fun j ↦ W (k j) : Opens X), ↥(∏ᶜ fun j ↦ U (φ.f (k (σ j))) : Opens Y)))
    (hg : ∀ z, (g z : Y) = f z) :
    cechFace k σ (((Functor.cechComplexPullbackAlong (Opens.map f) U
      (locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (isIso_piComparison_opens_map f U) (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
        (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))) ≫ cechComplexMap _ φ).f m).hom a) =
      (cechComponent (fun j ↦ φ.f (k (σ j))) a).comap g := by
  -- the pulled-back cochain on `f⁻¹ U`, and its image under the product comparison
  set c := ((Functor.cechComplexPullbackAlong (Opens.map f) U
    (locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
    (isIso_piComparison_opens_map f U) (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
      (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f m).hom a with hc_def
  have hc : ((Functor.cechComplexCompIso (Opens.map f) U
      (locallyConstantAlgCatPresheaf X R ⋙ forget₂ (AlgCat.{u} R) (ModuleCat.{u} R))
      (isIso_piComparison_opens_map f U)).hom.f m).hom c =
      (((cechComplexFunctor U).map (Functor.whiskerRight (f.locallyConstantAlgCatComap R)
        (forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)))).f m).hom a := by
    rw [hc_def, Functor.cechComplexPullbackAlong_def, HomologicalComplex.comp_f,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    exact (HomologicalComplex.Hom.isoApp _ m).inv_hom_id_apply _
  have e := cechFace_cechComplexCompIso_hom (Opens.map f) (isIso_piComparison_opens_map f U)
    (φ.f ∘ k) σ c
  rw [hc, cechFace_cechComplexFunctor_map] at e
  rw [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    cechFace_cechComplexMap]
  refine LocallyConstant.ext fun z ↦ ?_
  have h2 : (z : X) ∈ (Opens.map f).obj (∏ᶜ fun j ↦ U (φ.f (k j))) :=
    leOfHom (inv (piComparison (Opens.map f) fun j ↦ U (φ.f (k j))))
      (leOfHom (Limits.Pi.map fun j ↦ φ.φ (k j)) z.property)
  refine (Eq.trans ?_ (LocallyConstant.congr_fun e ⟨z, h2⟩).symm).trans ?_
  · rfl
  · refine (LocallyConstant.congr_fun (Hom.locallyConstantAlgCatComap_app_apply (f := f) (R := R)
      _ (cechFace (φ.f ∘ k) σ a)) ⟨z, h2⟩).trans ?_
    rw [cechFace_apply]
    refine congrArg (LocallyConstant.toFun (cechComponent (fun j ↦ φ.f (k (σ j))) a))
      (Subtype.ext ?_)
    exact (hg z).symm

end TopCat.Hom

namespace TauCeti.Topology

variable {X₁ X₂ : TopCat.{u}} {ι κ : Type u}

section Rectangles

/-- The **rectangles** `U i × V j` of families of opens `U` of `X₁` and `V` of `X₂`, as a family
of opens of `X₁ × X₂` indexed by `ι × κ`. -/
def rectangleOpens (U : ι → Opens X₁) (V : κ → Opens X₂) (ij : ι × κ) :
    Opens (TopCat.of (X₁ × X₂)) :=
  (Opens.map TopCat.prodFst).obj (U ij.1) ⊓ (Opens.map TopCat.prodSnd).obj (V ij.2)

variable {U : ι → Opens X₁} {V : κ → Opens X₂}

@[simp]
theorem mem_rectangleOpens {ij : ι × κ} {z : X₁ × X₂} :
    z ∈ rectangleOpens U V ij ↔ z.1 ∈ U ij.1 ∧ z.2 ∈ V ij.2 :=
  Iff.rfl

theorem coe_rectangleOpens (ij : ι × κ) :
    (rectangleOpens U V ij : Set (X₁ × X₂)) = (U ij.1 : Set X₁) ×ˢ (V ij.2 : Set X₂) :=
  (rfl)

/-- The rectangles of two open covers form an open cover of the product. -/
theorem isOpenCover_rectangleOpens (hU : IsOpenCover U) (hV : IsOpenCover V) :
    IsOpenCover (rectangleOpens U V) :=
  IsOpenCover.of_forall_exists_mem fun z ↦
    have ⟨i, hi⟩ := hU.exists_mem z.1
    have ⟨j, hj⟩ := hV.exists_mem z.2
    ⟨(i, j), hi, hj⟩

variable {n m : ℕ}

/-- A point of the intersection of the rectangles indexed by `k` has its first coordinate in the
intersection of the first factors, along any map `σ` of vertices. -/
theorem fst_mem_piObj_rectangleOpens {k : Fin (n + 1) → ι × κ} (σ : Fin (m + 1) → Fin (n + 1))
    {z : X₁ × X₂} (hz : z ∈ (∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens _)) :
    z.1 ∈ (∏ᶜ fun j ↦ U (k (σ j)).1 : Opens X₁) := by
  rw [← SetLike.mem_coe, Opens.coe_piObj, Set.mem_iInter] at hz ⊢
  exact fun j ↦ (hz (σ j)).1

/-- A point of the intersection of the rectangles indexed by `k` has its second coordinate in the
intersection of the second factors, along any map `σ` of vertices. -/
theorem snd_mem_piObj_rectangleOpens {k : Fin (n + 1) → ι × κ} (σ : Fin (m + 1) → Fin (n + 1))
    {z : X₁ × X₂} (hz : z ∈ (∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens _)) :
    z.2 ∈ (∏ᶜ fun j ↦ V (k (σ j)).2 : Opens X₂) := by
  rw [← SetLike.mem_coe, Opens.coe_piObj, Set.mem_iInter] at hz ⊢
  exact fun j ↦ (hz (σ j)).2

/-- The first projection `z ↦ z.1` from the intersection of the rectangles indexed by `k` to the
intersection of the first factors indexed by `k ∘ σ`. -/
def rectangleFstMap (k : Fin (n + 1) → ι × κ) (σ : Fin (m + 1) → Fin (n + 1)) :
    C(↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂))),
      ↥(∏ᶜ fun j ↦ U (k (σ j)).1 : Opens X₁)) :=
  ⟨fun z ↦ ⟨(z : X₁ × X₂).1, fst_mem_piObj_rectangleOpens σ z.property⟩, by fun_prop⟩

/-- The second projection `z ↦ z.2` from the intersection of the rectangles indexed by `k` to the
intersection of the second factors indexed by `k ∘ σ`. -/
def rectangleSndMap (k : Fin (n + 1) → ι × κ) (σ : Fin (m + 1) → Fin (n + 1)) :
    C(↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂))),
      ↥(∏ᶜ fun j ↦ V (k (σ j)).2 : Opens X₂)) :=
  ⟨fun z ↦ ⟨(z : X₁ × X₂).2, snd_mem_piObj_rectangleOpens σ z.property⟩, by fun_prop⟩

@[simp]
theorem coe_rectangleFstMap_apply (k : Fin (n + 1) → ι × κ) (σ : Fin (m + 1) → Fin (n + 1))
    (z : ↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂)))) :
    (rectangleFstMap k σ z : X₁) = (z : X₁ × X₂).1 :=
  (rfl)

@[simp]
theorem coe_rectangleSndMap_apply (k : Fin (n + 1) → ι × κ) (σ : Fin (m + 1) → Fin (n + 1))
    (z : ↥(∏ᶜ fun j ↦ rectangleOpens U V (k j) : Opens (TopCat.of (X₁ × X₂)))) :
    (rectangleSndMap k σ z : X₂) = (z : X₁ × X₂).2 :=
  (rfl)

variable (U V)

/-- The rectangles refine the inverse image `pr₁⁻¹ U` of `U` along the first projection, through
the reindexing `(i, j) ↦ i`. -/
def rectangleOpensFst : FormalCoproduct.mk (ι × κ) (rectangleOpens U V) ⟶
    FormalCoproduct.mk ι fun i ↦ (Opens.map TopCat.prodFst).obj (U i) :=
  ⟨Prod.fst, fun _ ↦ homOfLE inf_le_left⟩

/-- The rectangles refine the inverse image `pr₂⁻¹ V` of `V` along the second projection, through
the reindexing `(i, j) ↦ j`. -/
def rectangleOpensSnd : FormalCoproduct.mk (ι × κ) (rectangleOpens U V) ⟶
    FormalCoproduct.mk κ fun j ↦ (Opens.map TopCat.prodSnd).obj (V j) :=
  ⟨Prod.snd, fun _ ↦ homOfLE inf_le_right⟩

@[simp]
theorem rectangleOpensFst_f : (rectangleOpensFst U V).f = Prod.fst :=
  (rfl)

@[simp]
theorem rectangleOpensSnd_f : (rectangleOpensSnd U V).f = Prod.snd :=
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
        ((HomologicalComplex.homologyMap (cechRectangleFst U V R) p).hom a) := by
  have key : (toCechCohomology (ModuleCat.{u} R) p U hU).app
        (TopCat.locallyConstantAlgCatPresheaf X₁ R ⋙
          forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) ≫
          TopCat.prodFst.constCechPullback R p =
        HomologicalComplex.homologyMap (cechRectangleFst U V R) p ≫
          (toCechCohomology (ModuleCat.{u} R) p (rectangleOpens U V)
            (isOpenCover_rectangleOpens hU hV)).app
            (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R ⋙
              forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) := by
    rw [TopCat.Hom.constCechPullback_eq,
      TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback, cechRectangleFst,
      HomologicalComplex.homologyMap_comp, Category.assoc,
      homologyMap_cechComplexMap_comp_toCechCohomology_app]
    exact hU.comap TopCat.prodFst.hom
  exact ConcreteCategory.congr_hom key a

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
        ((HomologicalComplex.homologyMap (cechRectangleSnd U V R) q).hom b) := by
  have key : (toCechCohomology (ModuleCat.{u} R) q V hV).app
        (TopCat.locallyConstantAlgCatPresheaf X₂ R ⋙
          forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) ≫
          TopCat.prodSnd.constCechPullback R q =
        HomologicalComplex.homologyMap (cechRectangleSnd U V R) q ≫
          (toCechCohomology (ModuleCat.{u} R) q (rectangleOpens U V)
            (isOpenCover_rectangleOpens hU hV)).app
            (TopCat.locallyConstantAlgCatPresheaf (TopCat.of (X₁ × X₂)) R ⋙
              forget₂ (AlgCat.{u} R) (ModuleCat.{u} R)) := by
    rw [TopCat.Hom.constCechPullback_eq,
      TopCat.Hom.toCechCohomology_app_comp_cechCohomologyPullback, cechRectangleSnd,
      HomologicalComplex.homologyMap_comp, Category.assoc,
      homologyMap_cechComplexMap_comp_toCechCohomology_app]
    exact hV.comap TopCat.prodSnd.hom
  exact ConcreteCategory.congr_hom key b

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

section Cofinal

/-- **Rectangles of finite covers are cofinal on a product of compact spaces.** For compact `X₁`
and `X₂`, every open cover `W` of `X₁ × X₂` is refined by the rectangles of a finite open cover
of `X₁` and a finite open cover of `X₂`. -/
theorem exists_rectangleOpens_refinement [CompactSpace X₁] [CompactSpace X₂] {ν : Type u}
    {W : ν → Opens (TopCat.of (X₁ × X₂))} (hW : IsOpenCover W) :
    ∃ (U : FiniteOpenCover X₁) (V : FiniteOpenCover X₂),
      Nonempty (FormalCoproduct.mk _ (rectangleOpens U.opens V.opens) ⟶
        FormalCoproduct.mk ν W) := by
  obtain ⟨U, V, hU, hV, hUV⟩ := hW.exists_finset_prod_subset
  obtain ⟨T₁, ⟨e₁⟩⟩ := FiniteOpenCover.exists_iso ((↑) : U → Opens X₁) hU
  obtain ⟨T₂, ⟨e₂⟩⟩ := FiniteOpenCover.exists_iso ((↑) : V → Opens X₂) hV
  choose k hk using fun (u : U) (v : V) ↦ hUV u u.property v v.property
  refine ⟨T₁, T₂, ⟨⟨fun ij ↦ k (e₁.hom.f ij.1) (e₂.hom.f ij.2), fun ij ↦ homOfLE ?_⟩⟩⟩
  -- the members of `T₁` and `T₂` are the members of `U` and `V` named by `e₁` and `e₂`
  intro z hz
  refine hk _ _ ⟨?_, ?_⟩
  · rw [← FiniteOpenCover.opens_eq_of_iso e₁]
    exact hz.1
  · rw [← FiniteOpenCover.opens_eq_of_iso e₂]
    exact hz.2

/-- **Čech cohomology of a product of compact spaces is computed on rectangles.** For compact
`X₁` and `X₂`, every Čech cohomology class of a presheaf of modules `P` on `X₁ × X₂` is the image
of a class of the Čech complex of `P` for the rectangles of a finite open cover of `X₁` and a
finite open cover of `X₂`. -/
theorem exists_toCechCohomology_rectangleOpens_eq [CompactSpace X₁] [CompactSpace X₂]
    {R : Type u} [Ring R] {n : ℕ} (P : (Opens (TopCat.of (X₁ × X₂)))ᵒᵖ ⥤ ModuleCat.{u} R)
    (x : (cechCohomology (TopCat.of (X₁ × X₂)) (ModuleCat.{u} R) n).obj P) :
    ∃ (U : FiniteOpenCover X₁) (V : FiniteOpenCover X₂)
      (c : ((cechComplexFunctor (rectangleOpens U.opens V.opens)).obj P).homology n),
      ((toCechCohomology (ModuleCat.{u} R) n (rectangleOpens U.opens V.opens)
        (isOpenCover_rectangleOpens U.isOpenCover V.isOpenCover)).app P).hom c = x := by
  obtain ⟨W, a, rfl⟩ := exists_cechCohomologyι_app_eq_pointOpenCover n P x
  obtain ⟨U, V, ⟨φ⟩⟩ := exists_rectangleOpens_refinement W.isOpenCover
  refine ⟨U, V, (HomologicalComplex.homologyMap (cechComplexMap P φ) n).hom a, ?_⟩
  rw [← ConcreteCategory.comp_apply,
    homologyMap_cechComplexMap_comp_toCechCohomology_app _ _ φ W.isOpenCover,
    toCechCohomology_opens]
  rfl

end Cofinal

end TauCeti.Topology
