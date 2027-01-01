/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Product
public import TauCeti.RepresentationTheory.Langlands.LHom.Admissible
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.IteratedTensorProduct.Topology

/-!
# L-homomorphisms to the L-group of a product

Let `G i`, for `i` in a finite type, be affine groups over a topological ring `E` on which a group
`W` acts through `τ i`. The L-group of `∏ i, G i` is the fibre product over `W` of the L-groups of
the `G i`, so L-homomorphisms `φ i` from one L-group to the L-groups of the factors have a product
`(φ i)ᵢ`, an L-homomorphism to the L-group of `∏ i, G i`. This is the universal property of the
product in the category of L-groups over `W`: the composites of `(φ i)ᵢ` with the projections are
the `φ i`, and an L-homomorphism to the L-group of the product is determined by its composites with
the projections. Over a field of characteristic zero the product is admissible exactly when all
`φ i` are.

## Main definitions

* `TauCeti.Langlands.LHom.piProj`: the projection to the L-group of a factor.
* `TauCeti.Langlands.LHom.pi`: the product of a family of L-homomorphisms.

## Main results

* `TauCeti.Langlands.LHom.piProj_comp_pi`, `TauCeti.Langlands.LHom.hom_ext_piProj`: the universal
  property.
* `TauCeti.Langlands.LHom.piProj_pointHom_pi`: the product on points.
* `TauCeti.Langlands.LHom.isAdmissible_pi_iff`: the product is admissible exactly when all factors
  are.

## References

* A. Borel, *Automorphic L-functions*, §§2 and 15.1.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat _root_.CommHopfAlgCat

namespace TauCeti.Langlands.LHom

universe u

section CommRing

variable {E : Type u} [CommRing E] [TopologicalSpace E] {ι : Type*} [Finite ι]
  {A A' : _root_.CommHopfAlgCat.{u} E} {B : ι → _root_.CommHopfAlgCat.{u} E}
  {W : Type*} [Group W] [TopologicalSpace W]
  {ρ : W →* Aut A'} {σ : W →* Aut A} (τ : ∀ i, W →* Aut (B i))

/-- **The projection from the L-group of a product to the L-group of a factor**, as an
L-homomorphism. -/
def piProj (i : ι) : LHom (piAction.{u, u} τ) (τ i) :=
  ofEquivariant (includeFactor.{u, u} E B i) fun w ↦ (includeFactor_piAction.{u, u} τ w i).symm

@[simp]
theorem piProj_hom (i : ι) : (piProj τ i).hom = includeFactor.{u, u} E B i :=
  ofEquivariant_hom ..

@[simp]
theorem piProj_cocycle (i : ι) : (piProj τ i).cocycle = 1 :=
  ofEquivariant_cocycle ..

variable [IsTopologicalSemiring E]

/-- The point homomorphism of the projection is the projection of L-groups. -/
@[simp]
theorem pointHom_piProj_apply (i : ι) (x : LGroup (piAction.{u, u} τ) E) :
    (piProj τ i).pointHom x = LGroup.piProj τ E i x := by
  rw [piProj, pointHom_ofEquivariant_apply, LGroup.piProj_def]

variable {τ}

/-- The crossed cocycle with components the cocycles of the `φ i`. -/
private def piCocycle (φ : ∀ i, LHom σ (τ i)) :
    CrossedCocycle (pointsAction (piAction.{u, u} τ) E) :=
  LGroup.crossedCocycle
    (LGroup.piLift rightHom (fun i ↦ ((φ i).pointHom : LGroup σ E →* LGroup (τ i) E))
      fun i ↦ (φ i).rightHom_comp_pointHom) (LGroup.rightHom_comp_piLift ..)

private theorem mapDomain_includeFactor_piCocycle (φ : ∀ i, LHom σ (τ i)) (w : W) (i : ι) :
    BialgHom.mapDomain (includeFactor.{u, u} E B i).hom (piCocycle φ w) = (φ i).cocycle w := by
  rw [piCocycle, LGroup.crossedCocycle_apply, LGroup.mapDomain_includeFactor_piLift_left]
  simp

/-- **The product of L-homomorphisms** `φ i` from the same L-group: the L-homomorphism to the
L-group of `∏ i, G i` with components `φ i`. -/
def pi (φ : ∀ i, LHom σ (τ i)) : LHom σ (piAction.{u, u} τ) where
  hom := iteratedTensorProductDesc.{u, u} E B fun i ↦ (φ i).hom
  cocycle := piCocycle φ
  continuous_cocycle := continuous_points_iteratedTensorProduct_iff.{u, u, u}.2 fun i ↦ by
    simpa only [mapDomain_includeFactor_piCocycle] using (φ i).continuous_cocycle
  cocycle_smul w := iteratedTensorProduct_hom_ext.{u, u} E B fun i ↦ by
    have h := (φ i).cocycle_smul w
    rw [← map_inv] at h ⊢
    rw [CommHopfAlgCat.Hom.comp_smul, includeFactor_piAction_assoc.{u, u},
      includeFactor_iteratedTensorProductDesc, includeFactor_iteratedTensorProductDesc_assoc, ← h,
      mapDomain_includeFactor_piCocycle]

/-- The homomorphism of affine groups of a product of L-homomorphisms is the homomorphism to the
product of affine groups. -/
@[simp]
theorem pi_hom (φ : ∀ i, LHom σ (τ i)) :
    (pi φ).hom = iteratedTensorProductDesc.{u, u} E B fun i ↦ (φ i).hom :=
  (rfl)

/-- The cocycle of a product of L-homomorphisms has the cocycles of the factors as its
components. -/
@[simp↓]
theorem mapDomain_includeFactor_pi_cocycle (φ : ∀ i, LHom σ (τ i)) (w : W) (i : ι) :
    BialgHom.mapDomain (includeFactor.{u, u} E B i).hom ((pi φ).cocycle w) = (φ i).cocycle w :=
  mapDomain_includeFactor_piCocycle φ w i

/-- **The product of L-homomorphisms on points**: its component at `i` is the point homomorphism of
`φ i`. -/
@[simp]
theorem piProj_pointHom_pi (φ : ∀ i, LHom σ (τ i)) (x : LGroup σ E) (i : ι) :
    LGroup.piProj τ E i ((pi φ).pointHom x) = (φ i).pointHom x := by
  refine SemidirectProduct.ext ?_ (by simp)
  rw [LGroup.piProj_left, pointHom_left, map_mul, mapDomain_includeFactor_pi_cocycle, pi_hom,
    ← MonoidHom.comp_apply, ← BialgHom.mapDomain_comp, ← _root_.CommHopfAlgCat.hom_comp,
    includeFactor_iteratedTensorProductDesc, pointHom_left]

/-- An L-homomorphism to the L-group of a product is determined by its composites with the
projections. -/
theorem hom_ext_piProj {φ ψ : LHom σ (piAction.{u, u} τ)}
    (h : ∀ i, (piProj τ i).comp φ = (piProj τ i).comp ψ) : φ = ψ := by
  refine ext_of_pointHom (iteratedTensorProduct_hom_ext.{u, u} E B fun i ↦ ?_) ?_
  · simpa using congrArg hom (h i)
  · refine ContinuousMonoidHom.ext fun x ↦ LGroup.pi_ext (fun i ↦ ?_) (by simp)
    simpa using congr(($(h i)).pointHom x)

/-- The composite of a product of L-homomorphisms with a projection. -/
@[simp]
theorem piProj_comp_pi (φ : ∀ i, LHom σ (τ i)) (i : ι) : (piProj τ i).comp (pi φ) = φ i :=
  ext_of_pointHom (by simp) (ContinuousMonoidHom.ext fun x ↦ by simp)

/-- Every L-homomorphism to the L-group of a product is the product of its composites with the
projections. -/
@[simp]
theorem pi_piProj_comp (φ : LHom σ (piAction.{u, u} τ)) : pi (fun i ↦ (piProj τ i).comp φ) = φ :=
  hom_ext_piProj fun i ↦ piProj_comp_pi _ i

/-- Composition of a product with an L-homomorphism to the source is componentwise. -/
@[simp]
theorem pi_comp (φ : ∀ i, LHom σ (τ i)) (χ : LHom ρ σ) :
    (pi φ).comp χ = pi fun i ↦ (φ i).comp χ :=
  hom_ext_piProj fun i ↦ by rw [← comp_assoc, piProj_comp_pi, piProj_comp_pi]

/-- **Pull-back of a composite with a product.** Let `β` be an L-homomorphism from the L-group of
`∏ i, G i`, and let `β'` be given by the same homomorphism of affine groups and the restricted
cocycle. The pull-back of `β ∘ (φ i)ᵢ` along `κ : W' → W` is the composite of `β'` with the product
of the pull-backs of the `φ i`. The action of `W'` on `∏ i, G i` is the restriction of that of `W`
by `CommHopfAlgCat.piAction_comp`, but not by definition, so `β'` cannot be replaced by
`β.comap κ`. -/
theorem comp_pi_comap {W' : Type*} [Group W'] [TopologicalSpace W']
    {C : _root_.CommHopfAlgCat.{u} E} {υ : W →* Aut C} {β : LHom (piAction.{u, u} τ) υ}
    (φ : ∀ i, LHom σ (τ i)) (κ : W' →ₜ* W)
    {β' : LHom (piAction.{u, u} fun i ↦ (τ i).comp (κ : W' →* W)) (υ.comp (κ : W' →* W))}
    (hhom : β'.hom = β.hom) (hcocycle : ∀ w, β'.cocycle w = β.cocycle (κ w)) :
    (β.comp (pi φ)).comap κ = β'.comp (pi fun i ↦ (φ i).comap κ) := by
  refine LHom.ext (by simp [hhom]) (CrossedCocycle.ext fun w ↦ ?_)
  have h : (pi fun i ↦ (φ i).comap κ).cocycle w = (pi φ).cocycle (κ w) :=
    (iteratedTensorProductPointsMulEquiv.{u, u, u} E (CommAlgCat.of E E) B).injective <|
      funext fun i ↦ by
        rw [iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain,
          iteratedTensorProductPointsMulEquiv_apply_eq_mapDomain]
        exact (mapDomain_includeFactor_pi_cocycle _ w i).trans <|
          ((φ i).comap_cocycle_apply κ w).trans (mapDomain_includeFactor_pi_cocycle φ (κ w) i).symm
  rw [comap_cocycle_apply, comp_cocycle_apply, comp_cocycle_apply, hhom, hcocycle, h]

/-- **Conjugating a product** by a point of `∏ i, G i` conjugates its components by the components
of the point. -/
theorem smul_pi [SeparatelyContinuousMul (LGroup (piAction.{u, u} τ) E)]
    [∀ i, SeparatelyContinuousMul (LGroup (τ i) E)]
    (g : WithConv (iteratedTensorProduct.{u, u} E B →ₐ[E] E)) (φ : ∀ i, LHom σ (τ i)) :
    g • pi φ = pi fun i ↦ BialgHom.mapDomain (includeFactor.{u, u} E B i).hom g • φ i :=
  hom_ext_piProj fun i ↦ by
    rw [comp_smul, piProj_comp_pi, piProj_comp_pi, piProj_hom]

end CommRing

section Admissible

variable {E : Type u} [Field E] [TopologicalSpace E] [IsTopologicalSemiring E] [CharZero E]
  {ι : Type*} [Finite ι] {A : _root_.CommHopfAlgCat.{u} E}
  {B : ι → _root_.CommHopfAlgCat.{u} E} {W : Type*} [Group W] [TopologicalSpace W]
  {σ : W →* Aut A} {τ : ∀ i, W →* Aut (B i)} [∀ i, Finite (τ i).range]

/-- **A product of L-homomorphisms is admissible** exactly when all its components are. -/
@[simp]
theorem isAdmissible_pi_iff {φ : ∀ i, LHom σ (τ i)} :
    (pi φ).IsAdmissible ↔ ∀ i, (φ i).IsAdmissible := by
  simp only [isAdmissible_iff, LGroup.isSemisimple_iff_forall_piProj, piProj_pointHom_pi]
  exact forall_comm

end Admissible

end TauCeti.Langlands.LHom
