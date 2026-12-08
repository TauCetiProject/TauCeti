/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.BaseChange
public import TauCeti.RepresentationTheory.OfMulAction.Hecke.Map
public import TauCeti.RepresentationTheory.Smooth.Center.Level
public import TauCeti.RepresentationTheory.Smooth.CoefficientChange

/-!
# Change of coefficients for the smooth centre

Let `A → B` be a homomorphism of commutative rings and `G` a topological group. A smooth
representation `W` of `G` over `B`, read over `A` (`TauCeti.SmoothRep.restrictScalars`), is a smooth
representation over `A`, and for `b : B` multiplication by `b` is an endomorphism of it. An element
`z` of the smooth centre `Z(G, A)` (`TauCeti.SmoothCenter`) acts on it by an endomorphism commuting
with every endomorphism, in particular with multiplication by every `b : B`, so `z` acts on `W` by
an intertwining map over `B`. These maps commute with all morphisms over `B`, which gives the ring
homomorphism

`TauCeti.SmoothCenter.extendScalars B : Z(G, A) →+* Z(G, B)`.

It sends the scalar `a` to the scalar `algebraMap A B a`
(`TauCeti.SmoothCenter.extendScalars_algebraMap`), and on a base change `B ⊗_A V` of a smooth
representation over `A` the image of `z` acts as `id ⊗ z`
(`TauCeti.SmoothCenter.extendScalars_app_extendScalars_obj_tmul`). On the permutation
representations `B[G ⧸ K]`, the image of `z` sends the coset `x` to the coefficientwise image of
`z(x) ∈ A[G ⧸ K]` (`TauCeti.SmoothCenter.extendScalars_app_ofMulAction_single`). Through the
identification of `End_G(A[G ⧸ K])` with the Hecke algebra `Fun_G(G ⧸ K × G ⧸ K, A)`
(`TauCeti.PermutationHecke.toIntertwiningMapAlgEquiv`), this says that the component of
`extendScalars B z` at the level `K` is the coefficient change
(`TauCeti.PermutationHecke.map`) of the component of `z`
(`TauCeti.SmoothCenter.levelCenter_extendScalars`): under the identification
`Z(G, A) ≅ lim_K Z(H(G, K; A))` (`TauCeti.SmoothCenter.levelCenterEquiv`) the coefficient change
of the smooth centre is the levelwise coefficient change `Z(H(G, K; A)) → Z(H(G, K; B))` of Hecke
algebras. In particular the scalar by which the image of `z` acts on trivial representations is the
image of that of `z` (`TauCeti.SmoothCenter.scalar_extendScalars`). The construction is functorial:
it is the identity along `A → A` (`TauCeti.SmoothCenter.extendScalars_self_apply`) and compatible
with composition along `A → B → C` (`TauCeti.SmoothCenter.extendScalars_extendScalars`).

Along a ring isomorphism, such as a field isomorphism from an algebraic closure of `ℚ_ℓ` to `ℂ`,
this transports the centre of the category of smooth representations over one coefficient field
to the other; along the reductions `ℤ_ℓ → ℤ/ℓⁿ` it maps the centre with integral coefficients to
the centres with torsion coefficients.

## Main definitions

* `TauCeti.SmoothCenter.extendScalars B`: the ring homomorphism `Z(G, A) →+* Z(G, B)`.

## Main results

* `TauCeti.SmoothCenter.extendScalars_algebraMap`: scalars map by `A → B`.
* `TauCeti.SmoothCenter.extendScalars_app_extendScalars_obj_tmul`: on `B ⊗_A V` the image of `z`
  acts as `id ⊗ z`.
* `TauCeti.SmoothCenter.extendScalars_app_ofMulAction_single`,
  `TauCeti.SmoothCenter.levelCenter_extendScalars`: on `B[G ⧸ K]` the image of `z` is the
  coefficient change of the action of `z` on `A[G ⧸ K]`.
* `TauCeti.SmoothCenter.scalar_extendScalars`: the scalar of the image is the image of the scalar.
* `TauCeti.SmoothCenter.extendScalars_self_apply`,
  `TauCeti.SmoothCenter.extendScalars_extendScalars`: functoriality in the coefficient ring.

## References

* L. Fargues and P. Scholze, *Geometrization of the local Langlands correspondence*,
  arXiv:2102.13459, Definition I.9.2(i), p. 34 (the centre of the category of smooth
  representations with coefficients in a `ℤ_ℓ[√q]`-algebra `Λ`).
-/

public section
noncomputable section

open CategoryTheory Representation

open scoped TensorProduct

universe w u v

namespace TauCeti.SmoothCenter

section ExtendScalars

variable {A : Type u} [CommRing A] (B : Type v) [CommRing B] [Algebra A B]
  {G : Type*} [Group G] [TopologicalSpace G]

/-- The action of `z ∈ Z(G, A)` on a smooth representation `W` over `B`, read over `A`, as an
endomorphism of `W` over `B`. The underlying map of `(extendScalars B z).app W`. -/
private def extendScalarsApp (z : SmoothCenter.{w} A G) (W : SmoothRep.{w} B G) : W ⟶ W :=
  ObjectProperty.homMk <| Rep.ofHom
    { toLinearMap :=
        { toFun x := (z.app ((SmoothRep.restrictScalars A).obj W)).hom.hom x
          map_add' := map_add _
          -- Multiplication by `b : B` is an endomorphism of `W` read over `A`, so `z` commutes
          -- with it.
          map_smul' b x := congr($(z.naturality ((SmoothRep.restrictScalars A).map
            ((algebraMap B (SmoothCenter.{w} B G) b).app W))).hom.hom x) }
      isIntertwining' g := LinearMap.ext fun x ↦
        -- Restriction of scalars keeps the operators.
        (congrArg (z.app ((SmoothRep.restrictScalars A).obj W)).hom.hom
          (Rep.restrictScalars_obj_ρ_apply (A := A) W.obj g x).symm).trans <|
            (IntertwiningMap.isIntertwining _ _
              (z.app ((SmoothRep.restrictScalars A).obj W)).hom.hom g x).trans
                (Rep.restrictScalars_obj_ρ_apply (A := A) W.obj g _) }

/-- The element of `Z(G, B)` given by `z ∈ Z(G, A)`, acting on every smooth representation over
`B` as `z` acts on it read over `A`. The underlying function of `extendScalars`. -/
private def extendScalarsFun (z : SmoothCenter.{w} A G) : SmoothCenter.{w} B G :=
  .of
    { app := extendScalarsApp B z
      naturality W W' f := by
        ext x
        exact congr($(z.naturality ((SmoothRep.restrictScalars A).map f)).hom.hom x) }

private lemma extendScalarsFun_app_hom_hom_apply (z : SmoothCenter.{w} A G)
    (W : SmoothRep.{w} B G) (x : W.obj) :
    ((extendScalarsFun B z).app W).hom.hom x =
      (z.app ((SmoothRep.restrictScalars A).obj W)).hom.hom x :=
  (rfl)

/-- **Coefficient change for the smooth centre** along `A → B`: an element `z` of `Z(G, A)` acts
on every smooth representation `W` over `B` as it acts on `W` read over `A`, which is linear over
`B` and commutes with every morphism over `B`. This is a ring homomorphism `Z(G, A) →+* Z(G, B)`. -/
def extendScalars : SmoothCenter.{w} A G →+* SmoothCenter.{w} B G where
  toFun := extendScalarsFun B
  map_one' := by ext; rfl
  map_mul' z z' := by
    ext W x
    rw [CatCenter.mul_app]
    simp only [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp, IntertwiningMap.comp_apply]
    exact congr($(CatCenter.mul_app z z' ((SmoothRep.restrictScalars A).obj W)).hom.hom x)
  map_zero' := by ext; rfl
  map_add' z z' := by
    ext W x
    -- The full subcategory `SmoothRep B G` has no lemma for the `hom` of a sum, so the sum is
    -- moved through the additive inclusion functor `ι`, as in `SmoothCenter.scalar`.
    rw [CatCenter.app_add]
    simp only [← ObjectProperty.ι_map, Functor.map_add, Rep.add_hom, IntertwiningMap.coe_add,
      Pi.add_apply]
    simp only [ObjectProperty.ι_map, extendScalarsFun_app_hom_hom_apply, CatCenter.app_add]
    simp only [← ObjectProperty.ι_map, Functor.map_add, Rep.add_hom, IntertwiningMap.coe_add]
    -- The two sums are taken in the carrier of `W` and of `W` read over `A`, which agree.
    exact Pi.add_apply _ _ x

variable {B}

/-- `extendScalars B z` acts on a smooth representation `W` over `B` as `z` acts on `W` read over
`A`. -/
@[simp]
theorem extendScalars_app_hom_hom_apply (z : SmoothCenter.{w} A G) (W : SmoothRep.{w} B G)
    (x : W.obj) :
    ((extendScalars B z).app W).hom.hom x =
      (z.app ((SmoothRep.restrictScalars A).obj W)).hom.hom x :=
  (rfl)

/-- **Scalars map by the coefficient homomorphism**: the scalar `a ∈ A` of `Z(G, A)` is sent to
the scalar `algebraMap A B a` of `Z(G, B)`. -/
@[simp]
theorem extendScalars_algebraMap (a : A) :
    extendScalars B (algebraMap A (SmoothCenter.{w} A G) a) =
      algebraMap B (SmoothCenter.{w} B G) (algebraMap A B a) := by
  ext W x
  simp only [extendScalars_app_hom_hom_apply, algebraMap_app_hom_hom_apply]
  exact Rep.restrictScalars_obj_smul W.obj a x

/-- **Coefficient changes compose**: changing coefficients along `A → B` and then `B → C` is
changing them along `A → C`. -/
@[simp]
theorem extendScalars_extendScalars (C : Type*) [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] (z : SmoothCenter.{w} A G) :
    extendScalars C (extendScalars B z) = extendScalars C z := by
  ext W x
  rw [extendScalars_app_hom_hom_apply, extendScalars_app_hom_hom_apply]
  -- The inverse component of `restrictScalarsComp` at `W`, read over `A`, is the identity.
  have h (y : ((SmoothRep.restrictScalars A).obj W).obj) :
      (z.app ((SmoothRep.restrictScalars B ⋙ SmoothRep.restrictScalars A).obj W)).hom.hom y =
        (z.app ((SmoothRep.restrictScalars A).obj W)).hom.hom y := by
    have h := congr($(z.naturality ((SmoothRep.restrictScalarsComp A B C).inv.app W)).hom.hom y)
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      Rep.hom_comp, Rep.hom_comp, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
      SmoothRep.restrictScalarsComp_inv_app_hom, Rep.restrictScalarsComp_inv_app_hom_apply,
      Rep.restrictScalarsComp_inv_app_hom_apply] at h
    exact h
  exact (extendScalars_app_hom_hom_apply z ((SmoothRep.restrictScalars B).obj W) x).trans (h x)

/-- `extendScalars_extendScalars` as an equality of ring homomorphisms. -/
theorem extendScalars_comp (C : Type*) [CommRing C] [Algebra A C] [Algebra B C]
    [IsScalarTower A B C] :
    (extendScalars C).comp (extendScalars B) =
      (extendScalars C : SmoothCenter.{w} A G →+* SmoothCenter.{w} C G) :=
  RingHom.ext (extendScalars_extendScalars C)

/-- **Coefficient change along the identity is the identity.** -/
@[simp]
theorem extendScalars_self_apply (z : SmoothCenter.{w} A G) : extendScalars A z = z := by
  ext W x
  -- The inverse component `W ⟶ W` of `restrictScalarsId` is the identity.
  have h := congr($(z.naturality ((SmoothRep.restrictScalarsId A).inv.app W)).hom.hom x)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
    Rep.hom_comp, Rep.hom_comp, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
    SmoothRep.restrictScalarsId_inv_app_hom, Rep.restrictScalarsId_inv_app_hom_apply,
    Rep.restrictScalarsId_inv_app_hom_apply] at h
  rw [extendScalars_app_hom_hom_apply]
  exact h

variable (A) in
/-- `extendScalars_self_apply` as an equality of ring homomorphisms. -/
theorem extendScalars_self : extendScalars A = RingHom.id (SmoothCenter.{w} A G) :=
  RingHom.ext extendScalars_self_apply

variable [SeparatelyContinuousMul G]

/-- **The image of `z` acts on a base change as `id ⊗ z`**: on `B ⊗_A V`, for a smooth
representation `V` over `A`, `extendScalars B z` sends `b ⊗ v` to `b ⊗ z(v)`. -/
theorem extendScalars_app_extendScalars_obj_tmul (z : SmoothCenter.{max v w} A G)
    (V : SmoothRep.{max v w} A G) (b : B) (x : V.obj) :
    ((extendScalars B z).app ((SmoothRep.extendScalars B).obj V)).hom.hom (b ⊗ₜ[A] x) =
      b ⊗ₜ[A] (z.app V).hom.hom x := by
  have hb : b ⊗ₜ[A] x = b • ((1 : B) ⊗ₜ[A] x) := by
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  -- The unit `v ↦ 1 ⊗ v` of base change is a morphism `V → B ⊗_A V` over `A`.
  have hunit : ((extendScalars B z).app ((SmoothRep.extendScalars B).obj V)).hom.hom
      ((1 : B) ⊗ₜ[A] x) = (1 : B) ⊗ₜ[A] (z.app V).hom.hom x := by
    have h := congr($(z.naturality ((SmoothRep.extendRestrictScalarsAdj A B).unit.app V)).hom.hom x)
    rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom,
      Rep.hom_comp, Rep.hom_comp, IntertwiningMap.comp_apply, IntertwiningMap.comp_apply,
      SmoothRep.extendRestrictScalarsAdj_unit_app_hom,
      Rep.extendRestrictScalarsAdj_unit_app_hom_apply,
      Rep.extendRestrictScalarsAdj_unit_app_hom_apply] at h
    rw [extendScalars_app_hom_hom_apply]
    exact h
  rw [hb, map_smul, hunit, TensorProduct.smul_tmul', smul_eq_mul, mul_one]

end ExtendScalars

section Level

/-! ### Coefficient change at a level

On the permutation representation `B[G ⧸ K]`, the image of `z` is determined by the action of `z`
on `A[G ⧸ K]`: it is the coefficient change of the corresponding element of the Hecke algebra. -/

variable {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
  {G : Type v} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- **The image of `z` on a permutation representation**: on `B[G ⧸ K]`, `extendScalars B z` sends
`b` times the coset `x` to `b` times the coefficientwise image of `z(x) ∈ A[G ⧸ K]`. -/
theorem extendScalars_app_ofMulAction_single (z : SmoothCenter.{max u v} A G) (K : OpenSubgroup G)
    (x : G ⧸ (K : Subgroup G)) (b : B) :
    ((extendScalars B z).app (SmoothRep.of (ofMulAction B G (G ⧸ (K : Subgroup G))))).hom.hom
        (MonoidAlgebra.single x b) =
      b • MonoidAlgebra.map (algebraMap A B).toAddMonoidHom
        ((z.app (SmoothRep.of (ofMulAction A G (G ⧸ (K : Subgroup G))))).hom.hom
          (MonoidAlgebra.single x 1)) := by
  set e :=
    SmoothRep.extendScalarsOfMulActionIso (A := A) (B := B) (G := G) (G ⧸ (K : Subgroup G))
  have hx : (MonoidAlgebra.single x b : MonoidAlgebra B (G ⧸ (K : Subgroup G))) =
      b • e.hom.hom.hom ((1 : B) ⊗ₜ[A] MonoidAlgebra.single x 1) := by
    rw [SmoothRep.extendScalarsOfMulActionIso_hom_hom_hom_apply]
    simp
  have hmap (y : MonoidAlgebra A (G ⧸ (K : Subgroup G))) :
      e.hom.hom.hom ((1 : B) ⊗ₜ[A] y) = MonoidAlgebra.map (algebraMap A B).toAddMonoidHom y :=
    MonoidAlgebra.coeff_injective <| Finsupp.ext fun t ↦ by
      rw [SmoothRep.extendScalarsOfMulActionIso_hom_hom_hom_apply,
        coeff_baseChangeOfMulActionEquiv_one_tmul]
      simp
  -- `extendScalars B z` commutes with the isomorphism `B ⊗_A A[G ⧸ K] ≅ B[G ⧸ K]` and acts on
  -- `B ⊗_A A[G ⧸ K]` as `id ⊗ z`.
  have h := congr($((extendScalars B z).naturality e.hom).hom.hom
    ((1 : B) ⊗ₜ[A] MonoidAlgebra.single x 1))
  simp only [ObjectProperty.FullSubcategory.comp_hom, Rep.hom_comp,
    IntertwiningMap.comp_apply] at h
  rw [hx, map_smul, h, extendScalars_app_extendScalars_obj_tmul, hmap]

/-- **Coefficient change at a level**: the component at `K` of `extendScalars B z`, as an element
of the Hecke algebra `Fun_G(G ⧸ K × G ⧸ K, B)`, is the coefficient change
`TauCeti.PermutationHecke.map` of the component of `z`. Through `levelCenterEquiv`, the coefficient
change of the smooth centre is thus the levelwise coefficient change of the Hecke algebras. -/
theorem levelCenter_extendScalars (z : SmoothCenter.{max u v} A G) (K : OpenSubgroup G)
    [FiniteStabilizerOrbits G (G ⧸ (K : Subgroup G))]
    [Finite (MulAction.orbitRel.Quotient G (G ⧸ (K : Subgroup G)))] :
    (PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ (K : Subgroup G)) B).symm
        (levelCenter K (extendScalars B z)) =
      PermutationHecke.map (algebraMap A B)
        ((PermutationHecke.toIntertwiningMapAlgEquiv G (G ⧸ (K : Subgroup G)) A).symm
          (levelCenter K z)) := by
  refine Subtype.ext (funext fun ⟨t, s⟩ ↦ ?_)
  rw [PermutationHecke.toIntertwiningMapAlgEquiv_symm_apply, PermutationHecke.coe_map,
    Function.comp_apply, PermutationHecke.toIntertwiningMapAlgEquiv_symm_apply, coe_levelCenter,
    coe_levelCenter, extendScalars_app_ofMulAction_single, one_smul]
  simp

/-- **The scalar of the image is the image of the scalar**: `extendScalars B z` acts on every
trivial representation over `B` by `algebraMap A B (scalar z)`. -/
@[simp]
theorem scalar_extendScalars (z : SmoothCenter.{max u v} A G) :
    scalar (extendScalars B z) = algebraMap A B (scalar z) := by
  have h := extendScalars_app_ofMulAction_single (B := B) z ⊤
    ((1 : G) : G ⧸ ((⊤ : OpenSubgroup G) : Subgroup G)) 1
  rw [app_single_one_top, app_single_one_top, one_smul, MonoidAlgebra.map_single] at h
  exact MonoidAlgebra.single_right_inj.1 h

end Level

end TauCeti.SmoothCenter
