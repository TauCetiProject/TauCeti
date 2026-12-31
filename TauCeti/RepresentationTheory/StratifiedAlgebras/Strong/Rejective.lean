/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Category.ModuleCat.Projective.Rejective
public import TauCeti.CategoryTheory.ObjectProperty.Rejective.Chain
public import TauCeti.RingTheory.TwoSidedIdeal.Heredity.Chain.Strong
import TauCeti.CategoryTheory.ObjectProperty.FiniteLimits
import TauCeti.CategoryTheory.Preadditive.MorphismIdeal.Opposite
import TauCeti.CategoryTheory.Preadditive.Radical.Functor
import TauCeti.CategoryTheory.Preadditive.Radical.Nilpotent
import TauCeti.RingTheory.Jacobson.Basic

/-!
# Strong heredity chains and total rejective chains

This file proves Tsukamoto's characterization of rings admitting strong heredity chains in terms
of total rejective chains in the category `proj A` of finitely generated projective left
`A`-modules.

* **Chain-level idempotent correspondence**
  (`TauCeti.isTotalRightRejectiveChain_additiveClosure_iff` and
  `TauCeti.isTotalLeftRejectiveChain_additiveClosure_iff`): over an arbitrary ring `A`, for a
  family of idempotents `e : Fin (n + 1) → A`, `i ↦ add(A e_i)` is a total right (resp. left)
  rejective chain in `proj A` if and only if the ideals `A e_i A` descend strictly from `⊤` to
  `⊥`, are finitely generated and projective as left (resp. right) `A`-modules, and satisfy the
  radical vanishing condition at each layer.
* **Total rejective chains imply strong heredity chains over arbitrary rings**
  (`TauCeti.hasLeftStrongHeredityChain_of_exists_isTotalRightRejectiveChain` and
  `TauCeti.hasLeftStrongHeredityChain_mulOpposite_of_exists_isTotalLeftRejectiveChain`): any
  total right (resp. left) rejective chain in `proj A` yields a left strong heredity chain of `A`
  (resp. `Aᵐᵒᵖ`), with no finiteness or semiperfectness hypothesis on `A`.
* **Tsukamoto's Theorem 3.22**
  (`TauCeti.hasLeftStrongHeredityChain_iff_exists_isTotalRightRejectiveChain` and
  `TauCeti.hasLeftStrongHeredityChain_mulOpposite_iff_exists_isTotalLeftRejectiveChain`, together
  with their `FGModuleCat` formulations): over any left Noetherian ring `A` (in particular, any
  left Artinian ring), `A` admits a left strong heredity chain if and only if `proj A` admits a
  total right rejective chain; dually, over any right Noetherian ring `A`, `Aᵐᵒᵖ` admits a left
  strong heredity chain if and only if `proj A` admits a total left rejective chain.

## References

* M. Tsukamoto, *Strongly quasi-hereditary algebras and rejective subcategories*,
  Nagoya Mathematical Journal 237 (2020), 10–38, Theorem 3.22.
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty

universe u

namespace TauCeti

variable {A : Type u} [Ring A]

/-! ### Chain-level idempotent correspondence -/

/-- **Chain-level Tsukamoto Theorem 3.22 (right-rejective half, general ring)**: for any family of
idempotents `e : Fin (n + 1) → A`, `i ↦ add(A e_i)` is a total right rejective chain in `proj A`
if and only if the two-sided ideals `A e_i A` descend strictly from `⊤` to `⊥`, are finitely
generated and projective as left `A`-modules, and satisfy the radical vanishing condition at each
layer. -/
theorem isTotalRightRejectiveChain_additiveClosure_iff {n : ℕ} {e : Fin (n + 1) → A}
    (he : ∀ i, IsIdempotentElem (e i)) :
    IsTotalRightRejectiveChain (fun i ↦ additiveClosure (he i).finiteProjectiveSpan) ↔
      TwoSidedIdeal.span {e 0} = ⊤ ∧
      TwoSidedIdeal.span {e (Fin.last n)} = ⊥ ∧
      StrictAnti (fun i ↦ TwoSidedIdeal.span {e i}) ∧
      (∀ i, Module.Finite A (TwoSidedIdeal.span {e i}) ∧
        Module.Projective A (TwoSidedIdeal.span {e i})) ∧
      ∀ i : Fin n,
        ((TwoSidedIdeal.span {e i.castSucc}).map
            (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {e i.succ}))).asIdeal *
          Ring.jacobson (A ⧸ TwoSidedIdeal.span {e i.succ}) *
          ((TwoSidedIdeal.span {e i.castSucc}).map
            (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {e i.succ}))).asIdeal = ⊥ := by
  have hanti : StrictAnti (fun i ↦ additiveClosure (he i).finiteProjectiveSpan) ↔
      StrictAnti (fun i ↦ TwoSidedIdeal.span {e i}) := by
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    simp only [lt_iff_le_not_ge, (he _).additiveClosure_finiteProjectiveSpan_le_iff (he _)]
  constructor
  · intro h
    have hanti' : StrictAnti (fun i ↦ TwoSidedIdeal.span {e i}) := hanti.mp h.strictAnti
    refine ⟨((he 0).additiveClosure_finiteProjectiveSpan_eq_top_iff).mp h.first,
      ((he (Fin.last n)).additiveClosure_finiteProjectiveSpan_eq_isZero_iff).mp h.last,
      hanti',
      fun i ↦ ((he i).isRightRejective_additiveClosure_iff).mp (h.rightRejective i),
      fun i ↦ ((he i.castSucc).isCosemisimple_additiveClosure_iff_mul_jacobson_mul_eq_bot
        (he i.succ) (hanti' Fin.castSucc_lt_succ).le).mp (h.cosemisimple i)⟩
  · rintro ⟨h0, hlast, hanti', hproj, hrad⟩
    refine ⟨⟨((he 0).additiveClosure_finiteProjectiveSpan_eq_top_iff).mpr h0,
      ((he (Fin.last n)).additiveClosure_finiteProjectiveSpan_eq_isZero_iff).mpr hlast,
      hanti.mpr hanti',
      fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun i ↦ ((he i.castSucc).isCosemisimple_additiveClosure_iff_mul_jacobson_mul_eq_bot
        (he i.succ) (hanti' Fin.castSucc_lt_succ).le).mpr (hrad i)⟩,
      fun i ↦ ((he i).isRightRejective_additiveClosure_iff).mpr (hproj i)⟩

/-- **Chain-level Tsukamoto Theorem 3.22 (left-rejective half, general ring)**: for any family of
idempotents `e : Fin (n + 1) → A`, `i ↦ add(A e_i)` is a total left rejective chain in `proj A`
if and only if the two-sided ideals `A e_i A` descend strictly from `⊤` to `⊥`, are finitely
generated and projective as right `A`-modules, and satisfy the radical vanishing condition at each
layer. -/
theorem isTotalLeftRejectiveChain_additiveClosure_iff {n : ℕ} {e : Fin (n + 1) → A}
    (he : ∀ i, IsIdempotentElem (e i)) :
    IsTotalLeftRejectiveChain (fun i ↦ additiveClosure (he i).finiteProjectiveSpan) ↔
      TwoSidedIdeal.span {e 0} = ⊤ ∧
      TwoSidedIdeal.span {e (Fin.last n)} = ⊥ ∧
      StrictAnti (fun i ↦ TwoSidedIdeal.span {e i}) ∧
      (∀ i, Module.Finite Aᵐᵒᵖ (TwoSidedIdeal.span {MulOpposite.op (e i)}) ∧
        Module.Projective Aᵐᵒᵖ (TwoSidedIdeal.span {MulOpposite.op (e i)})) ∧
      ∀ i : Fin n,
        ((TwoSidedIdeal.span {e i.castSucc}).map
            (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {e i.succ}))).asIdeal *
          Ring.jacobson (A ⧸ TwoSidedIdeal.span {e i.succ}) *
          ((TwoSidedIdeal.span {e i.castSucc}).map
            (TwoSidedIdeal.Quotient.mk (TwoSidedIdeal.span {e i.succ}))).asIdeal = ⊥ := by
  have hanti : StrictAnti (fun i ↦ additiveClosure (he i).finiteProjectiveSpan) ↔
      StrictAnti (fun i ↦ TwoSidedIdeal.span {e i}) := by
    refine forall_congr' fun i ↦ forall_congr' fun j ↦ imp_congr_right fun _ ↦ ?_
    simp only [lt_iff_le_not_ge, (he _).additiveClosure_finiteProjectiveSpan_le_iff (he _)]
  constructor
  · intro h
    have hanti' : StrictAnti (fun i ↦ TwoSidedIdeal.span {e i}) := hanti.mp h.strictAnti
    refine ⟨((he 0).additiveClosure_finiteProjectiveSpan_eq_top_iff).mp h.first,
      ((he (Fin.last n)).additiveClosure_finiteProjectiveSpan_eq_isZero_iff).mp h.last,
      hanti',
      fun i ↦ ((he i).isLeftRejective_additiveClosure_iff).mp (h.leftRejective i),
      fun i ↦ ((he i.castSucc).isCosemisimple_additiveClosure_iff_mul_jacobson_mul_eq_bot
        (he i.succ) (hanti' Fin.castSucc_lt_succ).le).mp (h.cosemisimple i)⟩
  · rintro ⟨h0, hlast, hanti', hproj, hrad⟩
    refine ⟨⟨((he 0).additiveClosure_finiteProjectiveSpan_eq_top_iff).mpr h0,
      ((he (Fin.last n)).additiveClosure_finiteProjectiveSpan_eq_isZero_iff).mpr hlast,
      hanti.mpr hanti',
      fun _ ↦ inferInstance, fun _ ↦ inferInstance,
      fun i ↦ ((he i.castSucc).isCosemisimple_additiveClosure_iff_mul_jacobson_mul_eq_bot
        (he i.succ) (hanti' Fin.castSucc_lt_succ).le).mpr (hrad i)⟩,
      fun i ↦ ((he i).isLeftRejective_additiveClosure_iff).mpr (hproj i)⟩

/-! ### Opposite duality for total rejective chains -/

private theorem factorIdeal_op {C : Type*} [Category* C] [Preadditive C] (P : ObjectProperty C) :
    P.op.factorIdeal = P.factorIdeal.op := by
  refine le_antisymm ?_ ?_
  · rw [ObjectProperty.factorIdeal_le_iff]
    intro X Y Z hZ i p
    rw [MorphismIdeal.mem_op_hom, unop_comp]
    exact ObjectProperty.comp_mem_factorIdeal (Z := Z.unop) hZ p.unop i.unop
  · rw [← MorphismIdeal.op_unop P.op.factorIdeal, MorphismIdeal.op_le_op_iff,
      ObjectProperty.factorIdeal_le_iff]
    intro X Y Z hZ i p
    rw [MorphismIdeal.mem_unop_hom, op_comp]
    exact ObjectProperty.comp_mem_factorIdeal (P := P.op) (Z := Opposite.op Z) hZ p.op i.op

private theorem isCosemisimple_op_iff {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) : P.op.IsCosemisimple ↔ P.IsCosemisimple := by
  rw [ObjectProperty.isCosemisimple_iff, ObjectProperty.isCosemisimple_iff, factorIdeal_op]
  let e := P.factorIdeal.opQuotientEquivalence
  have : e.inverse.Additive := e.inverse_additive
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hop := e.inverse.jacobsonRadicalIdeal_eq_bot h
    rw [jacobsonRadicalIdeal_op, ← MorphismIdeal.op_bot] at hop
    exact MorphismIdeal.op_injective hop
  · refine e.functor.jacobsonRadicalIdeal_eq_bot ?_
    rw [jacobsonRadicalIdeal_op, h, MorphismIdeal.op_bot]

private theorem isClosedUnderFiniteProducts_of_op {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) [P.op.IsClosedUnderFiniteProducts] : P.IsClosedUnderFiniteProducts := by
  have : P.IsClosedUnderFiniteCoproducts := ⟨fun J _ ↦ ⟨by
    rintro N ⟨h⟩
    have hlim := IsLimit.whiskerEquivalence h.isColimit.op (Discrete.opposite J).symm
    exact P.op.prop_of_isLimit hlim fun j ↦ h.prop_diag_obj j⟩⟩
  exact ObjectProperty.isClosedUnderFiniteProducts_of_isClosedUnderFiniteCoproducts P

private theorem isClosedUnderFiniteProducts_op_iff {C : Type*} [Category* C] [Preadditive C]
    (P : ObjectProperty C) : P.op.IsClosedUnderFiniteProducts ↔ P.IsClosedUnderFiniteProducts := by
  refine ⟨fun _ ↦ isClosedUnderFiniteProducts_of_op P, fun _ ↦ ?_⟩
  have hpop : P.op.op.IsClosedUnderFiniteProducts := by
    have heq : P.op.op = P.inverseImage (CategoryTheory.opOpEquivalence C).functor := by
      ext X; rfl
    rw [heq]
    infer_instance
  exact isClosedUnderFiniteProducts_of_op P.op

private theorem isTotalRightRejectiveChain_op_iff {C : Type*} [Category* C] [Preadditive C]
    {n : ℕ} (P : Fin (n + 1) → ObjectProperty C) :
    IsTotalRightRejectiveChain (fun i ↦ (P i).op) ↔ IsTotalLeftRejectiveChain P := by
  have hret (i) : (P i).op.IsStableUnderRetracts ↔ (P i).IsStableUnderRetracts :=
    ⟨fun _ ↦ ⟨fun r h ↦ (P i).op.prop_of_retract r.op h⟩,
      fun _ ↦ ⟨fun r h ↦ (P i).prop_of_retract
        ⟨r.r.unop, r.i.unop, by rw [← unop_comp, r.retract, unop_id]⟩ h⟩⟩
  have hcos (i : Fin n) :
      ((P i.succ).op.inverseImage (P i.castSucc).op.ι).IsCosemisimple ↔
        ((P i.succ).inverseImage (P i.castSucc).ι).IsCosemisimple := by
    have : (P i.castSucc).opEquivalence.functor.Additive := ⟨by intros; rfl⟩
    exact (ObjectProperty.isCosemisimple_iff_of_equivalence (P i.castSucc).opEquivalence
        (Q := ((P i.succ).inverseImage (P i.castSucc).ι).op) (fun _ h ↦ h) (fun _ h ↦ h)).trans
      (isCosemisimple_op_iff _)
  have hfirst : (P 0).op = ⊤ ↔ P 0 = ⊤ :=
    ⟨fun h ↦ by ext X; simpa [h] using (show (P 0).op (Opposite.op X) from by rw [h]; trivial),
      fun h ↦ by ext X; simp [h]⟩
  have hlast : (P (Fin.last n)).op = IsZero ↔ P (Fin.last n) = IsZero :=
    ⟨fun h ↦ by ext X; exact (show (P _).op (Opposite.op X) ↔ IsZero (Opposite.op X) by
        rw [h]).trans ⟨IsZero.unop, IsZero.op⟩,
      fun h ↦ by ext X; exact (show P _ X.unop ↔ IsZero X.unop by
        rw [h]).trans ⟨fun hz ↦ by simpa using hz.op, IsZero.unop⟩⟩
  have hanti : StrictAnti (fun i ↦ (P i).op) ↔ StrictAnti P :=
    forall_congr' fun _ ↦ forall_congr' fun _ ↦ imp_congr_right fun _ ↦ by
      have hle (a b) : (P a).op ≤ (P b).op ↔ P a ≤ P b :=
        ⟨fun h X hX ↦ h (Opposite.op X) hX, fun h X hX ↦ h X.unop hX⟩
      simp only [lt_iff_le_not_ge, hle]
  exact ⟨fun h ↦ ⟨⟨hfirst.mp h.first, hlast.mp h.last, hanti.mp h.strictAnti,
      fun i ↦ (hret i).mp (h.retracts i),
      fun i ↦ (isClosedUnderFiniteProducts_op_iff (P i)).mp (h.finiteProducts i),
      fun i ↦ (hcos i).mp (h.cosemisimple i)⟩,
      fun i ↦ (ObjectProperty.isRightRejective_op_iff (P i)).mp (h.rightRejective i)⟩,
    fun h ↦ ⟨⟨hfirst.mpr h.first, hlast.mpr h.last, hanti.mpr h.strictAnti,
      fun i ↦ (hret i).mpr (h.retracts i),
      fun i ↦ (isClosedUnderFiniteProducts_op_iff (P i)).mpr (h.finiteProducts i),
      fun i ↦ (hcos i).mpr (h.cosemisimple i)⟩,
      fun i ↦ (ObjectProperty.isRightRejective_op_iff (P i)).mpr (h.leftRejective i)⟩⟩

/-! ### Common `proj A` helpers -/

private theorem fullSubcategory_sub_hom {C : Type*} [Category* C] [Preadditive C]
    {P : ObjectProperty C} {X Y : P.FullSubcategory} (f g : X ⟶ Y) :
    (f - g).hom = f.hom - g.hom := by
  simpa only [ObjectProperty.ι_map] using P.ι.map_sub (f := f) (g := g)

private theorem fullSubcategory_add_hom {C : Type*} [Category* C] [Preadditive C]
    {P : ObjectProperty C} {X Y : P.FullSubcategory} (f g : X ⟶ Y) :
    (f + g).hom = f.hom + g.hom := by
  simpa only [ObjectProperty.ι_map] using P.ι.map_add (f := f) (g := g)

/-- The canonical inclusion `I →ₗ[A] A` of a two-sided ideal as a left `A`-module. -/
private def twoSidedValHom (I : TwoSidedIdeal A) : I →ₗ[A] A where
  toFun x := x.val
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- If `X` is a linear retract of a finite product `Fin r → M`, then `X ∈ add(M)` in `proj A`. -/
private theorem mem_additiveClosure_of_split_pi {r : ℕ}
    {M X : (finiteProjectiveModules.{u} A).FullSubcategory}
    (p : (Fin r → M.obj) →ₗ[A] X.obj) (s : X.obj →ₗ[A] (Fin r → M.obj))
    (hps : p.comp s = LinearMap.id) : (additiveClosure M) X := by
  let bM := ⨁ fun _ : Fin r ↦ M
  have hbM : (additiveClosure M) bM :=
    (additiveClosure M).prop_of_isLimit (biproduct.isLimit _) fun _ ↦ additiveClosure_self M
  let liftF : Fin r → (X ⟶ M) := fun j ↦
    ObjectProperty.homMk (ModuleCat.ofHom ((LinearMap.proj j).comp s))
  let iX : X ⟶ bM := biproduct.lift liftF
  let pX : bM ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom
    (p.comp (LinearMap.pi fun j ↦ (biproduct.π (fun _ : Fin r ↦ M) j).hom.hom)))
  refine (additiveClosure M).prop_of_retract ⟨iX, pX, ?_⟩ hbM
  refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun x ↦ ?_))
  have hcoord (j : Fin r) :
      (biproduct.π (fun _ : Fin r ↦ M) j).hom.hom (iX.hom.hom x) = s x j := by
    have h1 := congrArg (fun φ : X ⟶ M ↦ φ.hom.hom x) (biproduct.lift_π liftF j)
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      liftF, ObjectProperty.homMk_hom, ModuleCat.hom_ofHom, LinearMap.proj_apply] using h1
  have hfun : (fun j : Fin r ↦ (biproduct.π (fun _ : Fin r ↦ M) j).hom.hom (iX.hom.hom x)) =
      s x := funext hcoord
  have heval : (iX ≫ pX).hom.hom x = p (fun j ↦ (biproduct.π (fun _ : Fin r ↦ M) j).hom.hom
      (iX.hom.hom x)) := rfl
  rw [heval, hfun]
  exact LinearMap.congr_fun hps x

/-- Every left `A`-linear map from an idempotent two-sided ideal `I` to `A` lands in `I`. -/
private theorem map_idempotent_twoSidedIdeal_mem {I : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) (f : I →ₗ[A] A) (x : I) :
    f x ∈ I.asIdeal := by
  have hmem : ∀ z ∈ I.asIdeal * I.asIdeal, ∃ hz : z ∈ I, f ⟨z, hz⟩ ∈ I.asIdeal := fun z hz ↦
    Submodule.mul_induction_on hz
      (fun a ha b hb ↦ ⟨TwoSidedIdeal.mem_asIdeal.mp (Ideal.mul_mem_left _ a hb), by
        have h : f (a • (⟨b, TwoSidedIdeal.mem_asIdeal.mp hb⟩ : I)) = a * f ⟨b, _⟩ := map_smul f a _
        exact h ▸ Ideal.mul_mem_right _ _ ha⟩)
      (fun _ _ ⟨haI, ha⟩ ⟨hbI, hb⟩ ↦ ⟨I.add_mem haI hbI, by
        rw [show (⟨_ + _, I.add_mem haI hbI⟩ : I) = ⟨_, haI⟩ + ⟨_, hbI⟩ from rfl, map_add]
        exact add_mem ha hb⟩)
  exact (hmem x.val (hI.symm ▸ TwoSidedIdeal.mem_asIdeal.mpr x.property)).2

/-- Every left `A`-linear map from an object of `add(I)` to `A` lands in `I`, for any finitely
generated projective idempotent two-sided ideal `I`. -/
private theorem apply_mem_of_mem_additiveClosure {I : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) [Module.Finite A I] [Module.Projective A I]
    {Y : (finiteProjectiveModules.{u} A).FullSubcategory}
    (hY : (additiveClosure (FiniteProjectiveModules.of A I)) Y)
    (φ : Y.obj →ₗ[A] A) (y : Y.obj) : φ y ∈ I.asIdeal := by
  obtain ⟨m, a, b, hab⟩ := additiveClosure_iff_exists_sum_comp_eq_id.mp hY
  have hy_eq : y = ∑ k : Fin m, (b k).hom.hom ((a k).hom.hom y) := by
    have hmap := congrArg (fun f : Y.obj ⟶ Y.obj ↦ f.hom y)
      ((finiteProjectiveModules A).ι.map_sum (fun k ↦ a k ≫ b k) Finset.univ)
    rw [ObjectProperty.ι_map, hab] at hmap
    simpa only [ObjectProperty.ι_map, ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id,
      LinearMap.id_apply, ModuleCat.hom_sum, LinearMap.sum_apply,
      ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
      using hmap
  rw [hy_eq, map_sum]
  exact sum_mem fun k _ ↦ map_idempotent_twoSidedIdeal_mem hI (φ.comp (b k).hom.hom) _

/-! ### Reverse direction of Tsukamoto's Theorem 3.22 (arbitrary ring) -/

/-- A retract- and finite-product-closed subcategory `Q` of `proj A` with a right approximation
`ι : M ⟶ A` is generated by `M` under finite biproducts and retracts. -/
private theorem eq_additiveClosure_of_isRightApproximation
    {Q : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteProducts]
    {M : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι : M ⟶ FiniteProjectiveModules.of A A} (hι : Q.IsRightApproximation ι) :
    Q = additiveClosure M := by
  let Robj := FiniteProjectiveModules.of A A
  refine le_antisymm (fun X hX ↦ ?_) (additiveClosure_le_iff.mpr hι.prop)
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A X.obj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  choose g hg using fun j : Fin r ↦
    hι.factors hX (ObjectProperty.homMk (ModuleCat.ofHom ((LinearMap.proj j).comp s)))
  refine mem_additiveClosure_of_split_pi
    (p.comp (LinearMap.pi fun j ↦ ι.hom.hom.comp (LinearMap.proj j)))
    (LinearMap.pi fun j ↦ (g j).hom.hom) (LinearMap.ext fun x ↦ ?_)
  have hcoord : (fun j : Fin r ↦ ι.hom.hom ((g j).hom.hom x)) = s x := funext fun j ↦ by
    have h1 := congrArg (fun φ : X ⟶ Robj ↦ φ.hom.hom x) (hg j)
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      ObjectProperty.homMk_hom, ModuleCat.hom_ofHom, LinearMap.proj_apply] using h1
  have heval : (p.comp (LinearMap.pi fun j ↦ ι.hom.hom.comp (LinearMap.proj j)))
      ((LinearMap.pi fun j ↦ (g j).hom.hom) x) = p (fun j ↦ ι.hom.hom ((g j).hom.hom x)) := rfl
  rw [LinearMap.comp_apply, heval, hcoord]
  exact LinearMap.congr_fun hs x

/-- The image of a right `Q`-approximation `ι : M ⟶ A` is an idempotent ideal. -/
private theorem isIdempotent_range_of_isRightApproximation
    {Q : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I : TwoSidedIdeal A} {M : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι : M ⟶ FiniteProjectiveModules.of A A} (hι : Q.IsRightApproximation ι)
    (hrange : LinearMap.range ι.hom.hom = I.asIdeal) :
    I.asIdeal * I.asIdeal = I.asIdeal := by
  refine le_antisymm Ideal.mul_le_right fun z hz ↦ ?_
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A M.obj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  obtain ⟨m, hm⟩ := hrange.ge hz
  have hm_sum : m = ∑ j : Fin k, (s m j) • p (Pi.single j 1) := by
    have h2 : s m = ∑ j : Fin k, (s m j) • Pi.single j (1 : A) :=
      funext fun j ↦ by simp [Finset.sum_apply, Pi.single_apply]
    simpa [map_sum, map_smul] using (LinearMap.congr_fun hs m).symm.trans (congrArg p h2)
  have hcoeff (j : Fin k) : s m j ∈ I.asIdeal := by
    obtain ⟨g, hg⟩ := hι.factors hι.prop
      (ObjectProperty.homMk (ModuleCat.ofHom ((LinearMap.proj j).comp s)))
    exact hrange ▸ ⟨g.hom.hom m,
      congrArg (fun ψ : M ⟶ FiniteProjectiveModules.of A A ↦ ψ.hom.hom m) hg⟩
  have hz_eq : z = ∑ j : Fin k, (s m j) * ι.hom.hom (p (Pi.single j 1)) := by
    simpa [map_sum, map_smul, smul_eq_mul] using hm.symm.trans (congrArg ι.hom.hom hm_sum)
  rw [hz_eq]
  exact sum_mem fun j _ ↦ Ideal.mul_mem_mul (hcoeff j) (hrange.le ⟨p (Pi.single j 1), rfl⟩)

/-- A right rejective subcategory `Q` of `proj A` produces an idempotent projective two-sided
ideal `I` of `A` via a monomorphic right `Q`-approximation `M ↪ A`. -/
private theorem exists_twoSidedIdeal_of_isRightRejective
    {Q : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    [Q.IsStableUnderRetracts] [Q.IsClosedUnderFiniteProducts] (hQ : Q.IsRightRejective) :
    ∃ (I : TwoSidedIdeal A) (M : (finiteProjectiveModules.{u} A).FullSubcategory)
      (ι : M ⟶ FiniteProjectiveModules.of A A),
      Q.IsRightApproximation ι ∧ Mono ι ∧
      LinearMap.range ι.hom.hom = I.asIdeal ∧
      I.asIdeal * I.asIdeal = I.asIdeal ∧
      Module.Projective A I ∧ Q = additiveClosure M := by
  let Robj := FiniteProjectiveModules.of A A
  obtain ⟨M, ι, hι, hmono⟩ :=
    (ObjectProperty.isRightRejective_iff_forall_exists_isRightApproximation_and_mono Q).mp hQ Robj
  have hinj : Function.Injective ι.hom.hom :=
    (FiniteProjectiveModules.mono_iff_injective ι).mp hmono
  let R := LinearMap.range ι.hom.hom
  have hmulR : ∀ {x y : A}, x ∈ R → x * y ∈ R := by
    rintro _ r ⟨m, rfl⟩
    obtain ⟨g, hg⟩ := hι.factors hι.prop
      (ObjectProperty.homMk (ModuleCat.ofHom ((LinearMap.mulRight A r).comp ι.hom.hom)))
    exact ⟨g.hom.hom m, congrArg (fun φ : M ⟶ Robj ↦ φ.hom.hom m) hg⟩
  let I : TwoSidedIdeal A := TwoSidedIdeal.mk' (R : Set A) R.zero_mem
    (fun hx hy ↦ R.add_mem hx hy) (fun hx ↦ R.neg_mem hx)
    (fun hy ↦ R.smul_mem _ hy) (fun hx ↦ hmulR hx)
  have hrange : LinearMap.range ι.hom.hom = I.asIdeal := by
    ext x; simp [I, R, TwoSidedIdeal.mem_asIdeal]
  let eMI : M.obj ≃ₗ[A] I :=
    (LinearEquiv.ofInjective ι.hom.hom hinj).trans
      ((LinearEquiv.ofEq _ _ hrange).trans (TwoSidedIdeal.asIdealLinearEquiv I).symm)
  exact ⟨I, M, ι, hι, hmono, hrange, isIdempotent_range_of_isRightApproximation hι hrange,
    Module.Projective.of_equiv eMI, eq_additiveClosure_of_isRightApproximation hι⟩

/-- Any endomorphism of `M₁` whose image in `A` lands inside `J` vanishes in `Q₁ / Q₂`. -/
private theorem quotientFunctor_map_eq_zero_of_image_le
    {Q₁ Q₂ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I J : TwoSidedIdeal A}
    {M₁ M₂ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A} {ι₂ : M₂ ⟶ FiniteProjectiveModules.of A A}
    (hQle : Q₂ ≤ Q₁) (hι₁ : Q₁.IsRightApproximation ι₁) (hι₂ : Q₂.IsRightApproximation ι₂)
    (hinj₁ : Function.Injective ι₁.hom.hom) (hinj₂ : Function.Injective ι₂.hom.hom)
    (hr₁ : LinearMap.range ι₁.hom.hom = I.asIdeal) (hr₂ : LinearMap.range ι₂.hom.hom = J.asIdeal)
    (hJI : J ≤ I) {φ : (⟨M₁, hι₁.prop⟩ : Q₁.FullSubcategory) ⟶ ⟨M₁, hι₁.prop⟩}
    (hφ : ∀ m : M₁.obj, ι₁.hom.hom (φ.hom.hom.hom m) ∈ J.asIdeal) :
    (Q₂.inverseImage Q₁.ι).factorIdeal.quotientFunctor.map φ = 0 := by
  let e₁ : M₁.obj ≃ₗ[A] I.asIdeal :=
    (LinearEquiv.ofInjective ι₁.hom.hom hinj₁).trans (LinearEquiv.ofEq _ _ hr₁)
  let e₂ : M₂.obj ≃ₗ[A] J.asIdeal :=
    (LinearEquiv.ofInjective ι₂.hom.hom hinj₂).trans (LinearEquiv.ofEq _ _ hr₂)
  rw [MorphismIdeal.quotientFunctor_map_eq_zero_iff]
  let M₁' : Q₁.FullSubcategory := ⟨M₁, hι₁.prop⟩
  let M₂' : Q₁.FullSubcategory := ⟨M₂, hQle M₂ hι₂.prop⟩
  let i : M₁' ⟶ M₂' := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    (e₂.symm.toLinearMap.comp (LinearMap.codRestrict J.asIdeal
      (ι₁.hom.hom.comp φ.hom.hom.hom) hφ))))
  let p : M₂' ⟶ M₁' := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    (e₁.symm.toLinearMap.comp ((Submodule.inclusion
      (TwoSidedIdeal.asIdeal_le_asIdeal.mpr hJI)).comp e₂.toLinearMap))))
  have hcomp : i ≫ p = φ := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ModuleCat.hom_ext (LinearMap.ext fun m ↦ hinj₁ <| by
      have h2 := congrArg Subtype.val (LinearEquiv.apply_symm_apply e₂
        ⟨ι₁.hom.hom (φ.hom.hom.hom m), hφ m⟩)
      have h1 := congrArg Subtype.val (LinearEquiv.apply_symm_apply e₁
        ⟨(e₂ (i.hom.hom.hom m)).val,
          TwoSidedIdeal.asIdeal_le_asIdeal.mpr hJI (e₂ (i.hom.hom.hom m)).property⟩)
      exact h1.trans h2)))
  rw [← hcomp]
  exact ObjectProperty.comp_mem_factorIdeal (P := Q₂.inverseImage Q₁.ι) (Z := M₂') hι₂.prop i p

/-- An endomorphism of `M₁` acting as right multiplication by an element congruent to `1` modulo
`J` maps to the identity in `Q₁ / Q₂`. -/
private theorem quotientFunctor_map_eq_id_of_mul_sub_one_mem
    {Q₁ Q₂ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I J : TwoSidedIdeal A}
    {M₁ M₂ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A} {ι₂ : M₂ ⟶ FiniteProjectiveModules.of A A}
    (hQle : Q₂ ≤ Q₁) (hι₁ : Q₁.IsRightApproximation ι₁) (hι₂ : Q₂.IsRightApproximation ι₂)
    (hinj₁ : Function.Injective ι₁.hom.hom) (hinj₂ : Function.Injective ι₂.hom.hom)
    (hr₁ : LinearMap.range ι₁.hom.hom = I.asIdeal) (hr₂ : LinearMap.range ι₂.hom.hom = J.asIdeal)
    (hJI : J ≤ I) {r : A} (hr : TwoSidedIdeal.Quotient.mk J (r - 1) = 0)
    {ψ : (⟨M₁, hι₁.prop⟩ : Q₁.FullSubcategory) ⟶ ⟨M₁, hι₁.prop⟩}
    (hψ : ∀ m : M₁.obj, ι₁.hom.hom (ψ.hom.hom.hom m) = ι₁.hom.hom m * r) :
    (Q₂.inverseImage Q₁.ι).factorIdeal.quotientFunctor.map ψ =
      𝟙 ((Q₂.inverseImage Q₁.ι).factorIdeal.quotientFunctor.obj ⟨M₁, hι₁.prop⟩) := by
  let F := (Q₂.inverseImage Q₁.ι).factorIdeal.quotientFunctor
  rw [← sub_eq_zero, ← F.map_id, ← F.map_sub]
  refine quotientFunctor_map_eq_zero_of_image_le hQle hι₁ hι₂ hinj₁ hinj₂ hr₁ hr₂ hJI fun m ↦ ?_
  have hmemJ := TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hr)
  have hev : ι₁.hom.hom ((ψ - 𝟙 (⟨M₁, hι₁.prop⟩ : Q₁.FullSubcategory)).hom.hom.hom m) =
      ι₁.hom.hom m * (r - 1) := by
    rw [fullSubcategory_sub_hom, fullSubcategory_sub_hom, ModuleCat.hom_sub,
      LinearMap.sub_apply, map_sub, hψ, ObjectProperty.FullSubcategory.id_hom,
      ObjectProperty.FullSubcategory.id_hom, ModuleCat.hom_id, LinearMap.id_apply, mul_sub, mul_one]
  rw [hev]
  exact Ideal.mul_mem_left _ _ hmemJ

/-- Endomorphism of `M₁` in `Q₁` given by right multiplication by `r : A` under `ι₁ : M₁ ≃ I`. -/
private noncomputable def mulRightEnd
    {Q₁ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I : TwoSidedIdeal A} {M₁ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A}
    (hι₁ : Q₁.IsRightApproximation ι₁) (hinj₁ : Function.Injective ι₁.hom.hom)
    (hr₁ : LinearMap.range ι₁.hom.hom = I.asIdeal) (r : A) :
    (⟨M₁, hι₁.prop⟩ : Q₁.FullSubcategory) ⟶ ⟨M₁, hι₁.prop⟩ :=
  let e₁ : M₁.obj ≃ₗ[A] I.asIdeal :=
    (LinearEquiv.ofInjective ι₁.hom.hom hinj₁).trans (LinearEquiv.ofEq _ _ hr₁)
  ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    (e₁.symm.toLinearMap.comp (LinearMap.codRestrict I.asIdeal
      ((LinearMap.mulRight A r).comp ι₁.hom.hom) fun m ↦
      Ideal.mul_mem_right r _ (hr₁.le ⟨m, rfl⟩)))))

private theorem mulRightEnd_apply
    {Q₁ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I : TwoSidedIdeal A} {M₁ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A}
    (hι₁ : Q₁.IsRightApproximation ι₁) (hinj₁ : Function.Injective ι₁.hom.hom)
    (hr₁ : LinearMap.range ι₁.hom.hom = I.asIdeal) (r : A) (m : M₁.obj) :
    ι₁.hom.hom ((mulRightEnd hι₁ hinj₁ hr₁ r).hom.hom.hom m) = ι₁.hom.hom m * r :=
  congrArg Subtype.val (LinearEquiv.apply_symm_apply
    ((LinearEquiv.ofInjective ι₁.hom.hom hinj₁).trans (LinearEquiv.ofEq _ _ hr₁))
    ⟨ι₁.hom.hom m * r, Ideal.mul_mem_right r _ (hr₁.le ⟨m, rfl⟩)⟩)

/-- Right multiplication by `y * z` (with `y ∈ J(A / J)` and `z ∈ I`) lies in the categorical
Jacobson radical of `M₁` inside `Q₁ / Q₂`. -/
private theorem mem_jacobsonRadical_mulRight_of_mem_jacobson
    {Q₁ Q₂ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I J : TwoSidedIdeal A}
    {M₁ M₂ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A} {ι₂ : M₂ ⟶ FiniteProjectiveModules.of A A}
    (hQle : Q₂ ≤ Q₁) (hι₁ : Q₁.IsRightApproximation ι₁) (hι₂ : Q₂.IsRightApproximation ι₂)
    (hinj₁ : Function.Injective ι₁.hom.hom) (hinj₂ : Function.Injective ι₂.hom.hom)
    (hr₁ : LinearMap.range ι₁.hom.hom = I.asIdeal) (hr₂ : LinearMap.range ι₂.hom.hom = J.asIdeal)
    (hJI : J ≤ I) {y : A} (hb : TwoSidedIdeal.Quotient.mk J y ∈ Ring.jacobson (A ⧸ J))
    {mz : M₁.obj} (f : (⟨M₁, hι₁.prop⟩ : Q₁.FullSubcategory) ⟶ ⟨M₁, hι₁.prop⟩)
    (hf : ∀ m : M₁.obj, ι₁.hom.hom (f.hom.hom.hom m) = ι₁.hom.hom m * (y * ι₁.hom.hom mz)) :
    let F := (Q₂.inverseImage Q₁.ι).factorIdeal.quotientFunctor
    F.map f ∈ jacobsonRadical (F.obj ⟨M₁, hι₁.prop⟩) (F.obj ⟨M₁, hι₁.prop⟩) := by
  intro F
  let M₁' : Q₁.FullSubcategory := ⟨M₁, hι₁.prop⟩
  rw [mem_jacobsonRadical_iff_isIso_id_sub_comp_right]
  intro g'
  obtain ⟨g, rfl⟩ := F.map_surjective g'
  have hunit : IsUnit (1 - TwoSidedIdeal.Quotient.mk J (y * ι₁.hom.hom (g.hom.hom.hom mz))) :=
    Ring.isUnit_one_sub_of_mem_jacobson (by rw [map_mul]; exact Ideal.mul_mem_right _ _ hb)
  obtain ⟨u, hu⟩ := TwoSidedIdeal.Quotient.mk_surjective J (hunit.unit⁻¹ : (A ⧸ J)ˣ).val
  have hfg (m : M₁.obj) : ι₁.hom.hom (g.hom.hom.hom (f.hom.hom.hom m)) =
      ι₁.hom.hom m * (y * ι₁.hom.hom (g.hom.hom.hom mz)) := by
    have h1 : f.hom.hom.hom m = (ι₁.hom.hom m * y) • mz :=
      hinj₁ <| by rw [hf, map_smul, smul_eq_mul, mul_assoc]
    rw [h1, map_smul, map_smul, smul_eq_mul, mul_assoc]
  have hleft : F.map ((𝟙 M₁' - f ≫ g) ≫ mulRightEnd hι₁ hinj₁ hr₁ u) = 𝟙 (F.obj M₁') := by
    refine quotientFunctor_map_eq_id_of_mul_sub_one_mem hQle hι₁ hι₂ hinj₁ hinj₂ hr₁ hr₂ hJI
      (r := (1 - y * ι₁.hom.hom (g.hom.hom.hom mz)) * u) ?_ fun m ↦ ?_
    · rw [map_sub, map_mul, map_sub, TwoSidedIdeal.Quotient.mk_one, hu, hunit.mul_val_inv, sub_self]
    · simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
        fullSubcategory_sub_hom, ModuleCat.hom_sub, LinearMap.sub_apply,
        ObjectProperty.FullSubcategory.id_hom]
      rw [mulRightEnd_apply, map_sub, ModuleCat.hom_id, LinearMap.id_apply, hfg]; noncomm_ring
  have hright : F.map (mulRightEnd hι₁ hinj₁ hr₁ u ≫ (𝟙 M₁' - f ≫ g)) = 𝟙 (F.obj M₁') := by
    refine quotientFunctor_map_eq_id_of_mul_sub_one_mem hQle hι₁ hι₂ hinj₁ hinj₂ hr₁ hr₂ hJI
      (r := u * (1 - y * ι₁.hom.hom (g.hom.hom.hom mz))) ?_ fun m ↦ ?_
    · rw [map_sub, map_mul, map_sub, TwoSidedIdeal.Quotient.mk_one, hu, hunit.val_inv_mul, sub_self]
    · simp only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
        fullSubcategory_sub_hom, ModuleCat.hom_sub, LinearMap.sub_apply,
        ObjectProperty.FullSubcategory.id_hom, map_sub]
      rw [ModuleCat.hom_id, LinearMap.id_apply, hfg, mulRightEnd_apply]; noncomm_ring
  rw [← F.map_comp, ← F.map_id, ← F.map_sub]
  exact ⟨⟨F.map (mulRightEnd hι₁ hinj₁ hr₁ u),
    by rw [← F.map_comp, hleft], by rw [← F.map_comp, hright]⟩⟩

/-- Any endomorphism of `M₁` in the factorization ideal of `Q₂` maps every element into `J`. -/
private theorem apply_mem_ideal_of_mem_factorIdeal
    {Q₁ Q₂ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {J : TwoSidedIdeal A}
    {M₁ M₂ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A} {ι₂ : M₂ ⟶ FiniteProjectiveModules.of A A}
    (hι₁ : Q₁.IsRightApproximation ι₁) (hι₂ : Q₂.IsRightApproximation ι₂)
    (hr₂ : LinearMap.range ι₂.hom.hom = J.asIdeal)
    {f : (⟨M₁, hι₁.prop⟩ : Q₁.FullSubcategory) ⟶ ⟨M₁, hι₁.prop⟩}
    (hf : f ∈ (Q₂.inverseImage Q₁.ι).factorIdeal.hom _ _) (mx : M₁.obj) :
    ι₁.hom.hom (f.hom.hom.hom mx) ∈ J.asIdeal := by
  let M₁' : Q₁.FullSubcategory := ⟨M₁, hι₁.prop⟩
  let ev : (M₁' ⟶ M₁') →+ A :=
    { toFun φ := ι₁.hom.hom (φ.hom.hom.hom mx)
      map_zero' := by simp
      map_add' _ _ := by
        rw [fullSubcategory_add_hom, fullSubcategory_add_hom, ModuleCat.hom_add,
          LinearMap.add_apply, map_add] }
  have hle : (Q₂.inverseImage Q₁.ι).factorIdeal.hom M₁' M₁' ≤ J.asIdeal.toAddSubgroup.comap ev := by
    rw [ObjectProperty.factorIdeal_hom_le_iff]
    intro Z hZ p q
    obtain ⟨k, hk⟩ := hι₂.factors hZ (q.hom ≫ ι₁)
    change ι₁.hom.hom ((p ≫ q).hom.hom.hom mx) ∈ J.asIdeal
    rw [← hr₂]
    refine ⟨k.hom.hom (p.hom.hom.hom mx), ?_⟩
    have h1 := congrArg (fun ψ : Z.obj ⟶ FiniteProjectiveModules.of A A ↦
      ψ.hom.hom (p.hom.hom.hom mx)) hk
    simpa only [ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply]
      using h1
  exact hle hf

/-- Cosemisimplicity of a step in a total right rejective chain implies the radical vanishing
condition on the corresponding quotient layer `I / J` in `A / J`. -/
private theorem mul_jacobson_mul_eq_bot_of_isCosemisimple
    {Q₁ Q₂ : ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I J : TwoSidedIdeal A}
    {M₁ M₂ : (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι₁ : M₁ ⟶ FiniteProjectiveModules.of A A} {ι₂ : M₂ ⟶ FiniteProjectiveModules.of A A}
    (hQle : Q₂ ≤ Q₁) (hι₁ : Q₁.IsRightApproximation ι₁) (hι₂ : Q₂.IsRightApproximation ι₂)
    (hmono₁ : Mono ι₁) (hmono₂ : Mono ι₂)
    (hr₁ : LinearMap.range ι₁.hom.hom = I.asIdeal) (hr₂ : LinearMap.range ι₂.hom.hom = J.asIdeal)
    (hJI : J ≤ I) (hcos : (Q₂.inverseImage Q₁.ι).IsCosemisimple) :
    (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal * Ring.jacobson (A ⧸ J) *
      (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal = ⊥ := by
  have hinj₁ : Function.Injective ι₁.hom.hom :=
    (FiniteProjectiveModules.mono_iff_injective ι₁).mp hmono₁
  have hinj₂ : Function.Injective ι₂.hom.hom :=
    (FiniteProjectiveModules.mono_iff_injective ι₂).mp hmono₂
  let M₁' : Q₁.FullSubcategory := ⟨M₁, hι₁.prop⟩
  let Q := Q₂.inverseImage Q₁.ι
  let F := Q.factorIdeal.quotientFunctor
  refine le_bot_iff.mp fun t ht ↦ Ideal.mem_bot.mpr ?_
  refine Submodule.mul_induction_on ht ?_ (fun _ _ h₁ h₂ ↦ by rw [h₁, h₂, add_zero])
  intro ab hab c hc
  refine Submodule.mul_induction_on hab ?_ (fun _ _ h₁ h₂ ↦ by rw [add_mul, h₁, h₂, add_zero])
  intro a ha b hb
  obtain ⟨x, hx, rfl⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective
    (TwoSidedIdeal.Quotient.mk_surjective J)).mp (TwoSidedIdeal.mem_asIdeal.mp ha)
  obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J b
  obtain ⟨z, hz, rfl⟩ := (TwoSidedIdeal.mem_map_iff_of_surjective
    (TwoSidedIdeal.Quotient.mk_surjective J)).mp (TwoSidedIdeal.mem_asIdeal.mp hc)
  obtain ⟨mx, hmx⟩ := hr₁.ge (TwoSidedIdeal.mem_asIdeal.mpr hx)
  obtain ⟨mz, hmz⟩ := hr₁.ge (TwoSidedIdeal.mem_asIdeal.mpr hz)
  let f : M₁' ⟶ M₁' := mulRightEnd hι₁ hinj₁ hr₁ (y * z)
  have hf_rad := mem_jacobsonRadical_mulRight_of_mem_jacobson hQle hι₁ hι₂ hinj₁ hinj₂ hr₁ hr₂
    hJI hb f (fun m ↦ by rw [mulRightEnd_apply, hmz])
  have hf_zero : f ∈ Q.factorIdeal.hom M₁' M₁' := by
    rw [← MorphismIdeal.quotientFunctor_map_eq_zero_iff]
    have hmem : F.map f ∈ (jacobsonRadicalIdeal Q.factorIdeal.Quotient).hom (F.obj M₁')
        (F.obj M₁') := by rw [jacobsonRadicalIdeal_hom]; exact hf_rad
    rw [ObjectProperty.isCosemisimple_iff] at hcos
    rw [hcos, MorphismIdeal.mem_bot] at hmem
    exact hmem
  have hxyz : x * y * z ∈ J.asIdeal := by
    have h1 := apply_mem_ideal_of_mem_factorIdeal hι₁ hι₂ hr₂ hf_zero mx
    rwa [mulRightEnd_apply, hmx, ← mul_assoc] at h1
  rw [← map_mul, ← map_mul]
  exact TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mp hxyz)

/-- Strictly descending right rejective subcategories yield strictly descending two-sided ideals. -/
private theorem strictAnti_twoSidedIdeal_of_strictAnti {n : ℕ}
    {P : Fin (n + 1) → ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    {I : Fin (n + 1) → TwoSidedIdeal A}
    {M : Fin (n + 1) → (finiteProjectiveModules.{u} A).FullSubcategory}
    {ι : ∀ i, M i ⟶ FiniteProjectiveModules.of A A}
    (hantiP : StrictAnti P) (hι : ∀ i, (P i).IsRightApproximation (ι i))
    (hmono : ∀ i, Mono (ι i)) (hrange : ∀ i, LinearMap.range (ι i).hom.hom = (I i).asIdeal)
    (hPeq : ∀ i, P i = additiveClosure (M i)) : StrictAnti I := by
  have hle {i j : Fin (n + 1)} (hij : P j ≤ P i) : I j ≤ I i := by
    rw [← TwoSidedIdeal.asIdeal_le_asIdeal, ← hrange j, ← hrange i]
    rintro _ ⟨m, rfl⟩
    obtain ⟨g, hg⟩ := (hι i).factors (hij (M j) (hι j).prop) (ι j)
    exact ⟨g.hom.hom m, congrArg (fun φ : M j ⟶ FiniteProjectiveModules.of A A ↦ φ.hom.hom m) hg⟩
  intro i j hij
  have hPji : P j < P i := hantiP hij
  refine lt_of_le_of_ne (hle hPji.le) fun heq ↦ hPji.ne ?_
  have hinj_i := (FiniteProjectiveModules.mono_iff_injective (ι i)).mp (hmono i)
  have hinj_j := (FiniteProjectiveModules.mono_iff_injective (ι j)).mp (hmono j)
  let eji : (M j).obj ≃ₗ[A] (M i).obj :=
    ((LinearEquiv.ofInjective (ι j).hom.hom hinj_j).trans
      (LinearEquiv.ofEq _ _ ((hrange j).trans (congrArg TwoSidedIdeal.asIdeal heq)))).trans
      ((LinearEquiv.ofInjective (ι i).hom.hom hinj_i).trans (LinearEquiv.ofEq _ _ (hrange i))).symm
  have hiso : M j ≅ M i := (finiteProjectiveModules A).isoMk eji.toModuleIso
  rw [hPeq j, hPeq i]
  exact le_antisymm (additiveClosure_le_iff.mpr ((additiveClosure (M i)).prop_of_iso
      hiso.symm (additiveClosure_self _)))
    (additiveClosure_le_iff.mpr ((additiveClosure (M j)).prop_of_iso
      hiso (additiveClosure_self _)))

/-- **Tsukamoto's Theorem 3.22 (reverse direction, arbitrary ring)**: if `proj A` admits a total
right rejective chain, then `A` admits a left strong heredity chain. -/
theorem hasLeftStrongHeredityChain_of_exists_isTotalRightRejectiveChain {n : ℕ}
    {P : Fin (n + 1) → ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    (hP : IsTotalRightRejectiveChain P) :
    HasLeftStrongHeredityChain A := by
  have := hP.retracts
  have := hP.finiteProducts
  choose I M ι hι hmono hrange hidem hproj hPeq using fun i ↦
    exists_twoSidedIdeal_of_isRightRejective (hP.rightRejective i)
  have hanti : StrictAnti I :=
    strictAnti_twoSidedIdeal_of_strictAnti hP.strictAnti hι hmono hrange hPeq
  have h0 : I 0 = ⊤ := by
    rw [← TwoSidedIdeal.asIdeal_eq_top, ← hrange 0, eq_top_iff]
    intro a _
    have htop : P 0 (FiniteProjectiveModules.of A A) := by rw [hP.first]; trivial
    obtain ⟨g, hg⟩ := (hι 0).factors htop (𝟙 (FiniteProjectiveModules.of A A))
    exact ⟨g.hom.hom a, congrArg (fun φ : FiniteProjectiveModules.of A A ⟶ _ ↦ φ.hom.hom a) hg⟩
  have hlast : I (Fin.last n) = ⊥ := by
    rw [← TwoSidedIdeal.asIdeal_eq_bot, ← hrange (Fin.last n), eq_bot_iff]
    rintro _ ⟨m, rfl⟩
    have hz : IsZero (M (Fin.last n)) := by rw [← hP.last]; exact (hι (Fin.last n)).prop
    have h0m : ι (Fin.last n) = 0 := hz.eq_of_src _ _
    simp [h0m]
  let sLT : LTSeries (TwoSidedIdeal A) :=
    { length := n
      toFun i := I (Fin.rev i)
      step i := hanti (Fin.rev_strictAnti i.castSucc_lt_succ) }
  have hrad (i : Fin n) :
      ((sLT i.succ).map (TwoSidedIdeal.Quotient.mk (sLT i.castSucc))).asIdeal *
        Ring.jacobson (A ⧸ sLT i.castSucc) *
        ((sLT i.succ).map (TwoSidedIdeal.Quotient.mk (sLT i.castSucc))).asIdeal = ⊥ := by
    have hstep : ∀ {a b : Fin (n + 1)}, a = (Fin.rev i).succ → b = (Fin.rev i).castSucc →
        ((I b).map (TwoSidedIdeal.Quotient.mk (I a))).asIdeal * Ring.jacobson (A ⧸ I a) *
          ((I b).map (TwoSidedIdeal.Quotient.mk (I a))).asIdeal = ⊥ := by
      rintro _ _ rfl rfl
      exact mul_jacobson_mul_eq_bot_of_isCosemisimple
        (hP.strictAnti Fin.castSucc_lt_succ).le (hι _) (hι _) (hmono _) (hmono _)
        (hrange _) (hrange _) (hanti Fin.castSucc_lt_succ).le (hP.cosemisimple (Fin.rev i))
    exact hstep (Fin.rev_castSucc i) (Fin.rev_succ i)
  exact hasLeftStrongHeredityChain_iff.mpr
    ⟨TwoSidedIdeal.HereditySeries.ofProjectiveOfRadical sLT
      (fun i ↦ hidem (Fin.rev i)) (fun i ↦ hproj (Fin.rev i)) hrad,
      by rw [TwoSidedIdeal.HereditySeries.ofProjectiveOfRadical_head]
         simpa [RelSeries.head, sLT] using hlast,
      by rw [TwoSidedIdeal.HereditySeries.ofProjectiveOfRadical_last]
         simpa [RelSeries.last, sLT] using h0,
      TwoSidedIdeal.HereditySeries.isLeftStrong_ofProjectiveOfRadical _ _ _ _⟩

/-- **Tsukamoto's Theorem 3.22 (opposite reverse direction, arbitrary ring)**: if `proj A` admits
a total left rejective chain, then `Aᵐᵒᵖ` admits a left strong heredity chain. -/
theorem hasLeftStrongHeredityChain_mulOpposite_of_exists_isTotalLeftRejectiveChain {n : ℕ}
    {P : Fin (n + 1) → ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory}
    (hP : IsTotalLeftRejectiveChain P) :
    HasLeftStrongHeredityChain Aᵐᵒᵖ := by
  let e := finiteProjectiveModulesDualEquiv A
  have : e.symm.functor.Additive := e.inverse_additive
  have hPop : IsTotalRightRejectiveChain (fun i ↦ (P i).op) :=
    (isTotalRightRejectiveChain_op_iff P).mpr hP
  exact hasLeftStrongHeredityChain_of_exists_isTotalRightRejectiveChain (hPop.inverseImage e.symm)

/-! ### Forward direction of Tsukamoto's Theorem 3.22 (left Noetherian ring) -/

/-- Every finitely generated projective idempotent two-sided ideal `I` generates a right rejective
subcategory `add(I)` of `proj A`. -/
private theorem isRightRejective_additiveClosure_ideal {I : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) [Module.Finite A I] [Module.Projective A I] :
    (additiveClosure (FiniteProjectiveModules.of A I)).IsRightRejective := by
  rw [ObjectProperty.isRightRejective_iff_forall_exists_isRightApproximation_and_mono]
  intro X
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A X.obj
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let bI : Submodule A (Fin r → A) := Submodule.pi Set.univ fun _ ↦ I.asIdeal
  let K : Submodule A X.obj := bI.map p
  have hs_maps (v : Fin r → A) (hv : v ∈ bI) : s (p v) ∈ bI := fun j _ ↦ by
    have hcomp (k : Fin r) : (s (p (Pi.single k (v k)))) j ∈ I.asIdeal := by
      let φ : I →ₗ[A] A :=
        { toFun x := (s (p (Pi.single k x.val))) j
          map_add' x y := by simp [Pi.single_add]
          map_smul' a x := by
            have h1 : Pi.single k (a • x).val = a • Pi.single k x.val := by
              ext l; simp [Pi.single_apply, smul_eq_mul]
            rw [h1, map_smul, map_smul]; rfl }
      exact map_idempotent_twoSidedIdeal_mem hI φ ⟨v k, TwoSidedIdeal.mem_asIdeal.mp (hv k trivial)⟩
    rw [(Finset.univ_sum_single v).symm, map_sum, map_sum, Finset.sum_apply]
    exact sum_mem fun k _ ↦ hcomp k
  let e_bI : bI ≃ₗ[A] (Fin r → I) :=
    { toFun v k := ⟨v.val k, TwoSidedIdeal.mem_asIdeal.mp (v.property k trivial)⟩
      invFun w := ⟨fun k ↦ (w k).val, fun k _ ↦ TwoSidedIdeal.mem_asIdeal.mpr (w k).property⟩
      map_add' _ _ := rfl, map_smul' _ _ := rfl, left_inv _ := rfl, right_inv _ := rfl }
  let pK : (Fin r → I) →ₗ[A] K :=
    LinearMap.codRestrict K (p.comp (Submodule.subtype bI |>.comp e_bI.symm.toLinearMap))
      fun w ↦ ⟨_, (e_bI.symm w).property, rfl⟩
  let sK : K →ₗ[A] (Fin r → I) :=
    e_bI.toLinearMap.comp (LinearMap.codRestrict bI (s.comp K.subtype) fun ⟨x, v, hv, hxv⟩ ↦ by
      simpa only [LinearMap.comp_apply, Submodule.coe_subtype, ← hxv] using hs_maps v hv)
  have hpsK : pK.comp sK = LinearMap.id :=
    LinearMap.ext fun ⟨x, _, _, _⟩ ↦ Subtype.ext (LinearMap.congr_fun hs x)
  have : Module.Finite A K := Module.Finite.of_surjective pK
    (Function.LeftInverse.surjective (LinearMap.congr_fun hpsK))
  have : Module.Projective A K := Module.Projective.of_split sK pK hpsK
  let MK : (finiteProjectiveModules.{u} A).FullSubcategory := FiniteProjectiveModules.of A K
  let ιK : MK ⟶ X := ObjectProperty.homMk (ModuleCat.ofHom K.subtype)
  refine ⟨MK, ιK, ObjectProperty.IsRightApproximation.mk
      (mem_additiveClosure_of_split_pi pK sK hpsK) fun Y hY g ↦ ?_,
    (FiniteProjectiveModules.mono_iff_injective ιK).mpr Subtype.val_injective⟩
  have hg_mem (y : Y.obj) : g.hom.hom y ∈ K :=
    ⟨s (g.hom.hom y), fun j _ ↦ apply_mem_of_mem_additiveClosure hI hY
      ((LinearMap.proj j).comp (s.comp g.hom.hom)) y, LinearMap.congr_fun hs (g.hom.hom y)⟩
  exact ⟨ObjectProperty.homMk (ModuleCat.ofHom (LinearMap.codRestrict K g.hom.hom hg_mem)),
    ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ rfl))⟩

/-- Order dictionary for subcategories `add(I)` generated by finitely generated projective
idempotent two-sided ideals. -/
private theorem additiveClosure_ideal_le_iff {I J : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [Module.Finite A I] [Module.Projective A I] [Module.Finite A J] [Module.Projective A J] :
    additiveClosure (FiniteProjectiveModules.of A I) ≤
      additiveClosure (FiniteProjectiveModules.of A J) ↔ I ≤ J := by
  let MI := FiniteProjectiveModules.of A I
  constructor
  · intro hle
    rw [← TwoSidedIdeal.asIdeal_le_asIdeal]
    intro x hx
    exact apply_mem_of_mem_additiveClosure hJ (hle MI (additiveClosure_self MI))
      (twoSidedValHom I) ⟨x, TwoSidedIdeal.mem_asIdeal.mp hx⟩
  · intro hIJ
    rw [additiveClosure_le_iff]
    obtain ⟨r, f, hf⟩ := Module.Finite.exists_fin' A I
    let x : Fin r → I := fun k ↦ f (Pi.single k 1)
    let p : (Fin r → J) →ₗ[A] I :=
      { toFun v := ⟨∑ k, (v k).val * (x k).val,
          TwoSidedIdeal.mem_asIdeal.mp (sum_mem fun k _ ↦
            Ideal.mul_mem_left _ _ (TwoSidedIdeal.mem_asIdeal.mpr (x k).property))⟩
        map_add' u v := Subtype.ext <| by simp [add_mul, Finset.sum_add_distrib]
        map_smul' a v := Subtype.ext <| by simp [Finset.mul_sum, mul_assoc] }
    have hp : Function.Surjective p := by
      intro z
      have hz : z.val ∈ I.asIdeal * I.asIdeal := hI.symm ▸ TwoSidedIdeal.mem_asIdeal.mpr z.property
      have hmem (w : A) (hw : w ∈ I.asIdeal * I.asIdeal) :
          ∃ v : Fin r → J, (p v).val = w := by
        refine Submodule.mul_induction_on hw ?_ fun a b ⟨v₁, hv₁⟩ ⟨v₂, hv₂⟩ ↦
          ⟨v₁ + v₂, by simpa [map_add] using congrArg₂ (· + ·) hv₁ hv₂⟩
        intro a ha b hb
        obtain ⟨c, hc⟩ := hf ⟨b, TwoSidedIdeal.mem_asIdeal.mp hb⟩
        have hb_eq : b = ∑ k, c k * (x k).val := by
          have hc' := congrArg Subtype.val hc
          rw [← Finset.univ_sum_single c, map_sum] at hc'
          have h1 (k : Fin r) : (f (Pi.single k (c k))).val = c k * (x k).val := by
            have : Pi.single k (c k) = c k • Pi.single k (1 : A) := by
              ext j; simp [Pi.single_apply]
            rw [this, map_smul]; rfl
          simpa [h1] using hc'.symm
        refine ⟨fun k ↦ ⟨a * c k, hIJ (TwoSidedIdeal.mem_asIdeal.mp (Ideal.mul_mem_right _ _ ha))⟩,
          ?_⟩
        simp only [p, LinearMap.coe_mk, AddHom.coe_mk, hb_eq, Finset.mul_sum, mul_assoc]
      obtain ⟨v, hv⟩ := hmem z.val hz
      exact ⟨v, Subtype.ext hv⟩
    obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
    exact mem_additiveClosure_of_split_pi p s hs

/-- A ring element `x` such that `1 + x * r` has a right inverse for all `r` lies in the Jacobson
radical. -/
private theorem mem_jacobson_of_forall_exists_one_add_mul_right {R : Type*} [Ring R] {x : R}
    (h : ∀ r : R, ∃ u : R, (1 + x * r) * u = 1) : x ∈ Ring.jacobson R := by
  rw [Ring.mem_jacobson_iff_isUnit_one_add_mul_right]
  intro r
  obtain ⟨u, hu⟩ := h r
  have hu_eq : u = 1 + x * (-(r * u)) :=
    (eq_sub_iff_add_eq.mpr (by simpa [add_mul, mul_assoc] using hu)).trans
      (by rw [sub_eq_add_neg, mul_neg])
  obtain ⟨v, hv⟩ := h (-(r * u))
  rw [← hu_eq] at hv
  have hrv : 1 + x * r = v := by
    calc 1 + x * r = (1 + x * r) * (u * v) := by rw [hv, mul_one]
      _ = v := by rw [← mul_assoc, hu, one_mul]
  exact ⟨⟨1 + x * r, u, hu, by rwa [hrv]⟩, rfl⟩

/-- Any endomorphism of `I` in the factorization ideal of `add(J)` maps every element into `J`. -/
private theorem apply_mem_of_mem_factorIdeal_ideal {I J : TwoSidedIdeal A}
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal) [Module.Finite A I] [Module.Projective A I]
    [Module.Finite A J] [Module.Projective A J]
    {φ : (⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩ :
      (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory) ⟶
      ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩}
    (hφ : φ ∈ ((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
      (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.hom _ _) (w : I) :
    (φ.hom.hom.hom w).val ∈ J.asIdeal := by
  let G : (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory :=
    ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩
  let ev : (G ⟶ G) →+ A :=
    { toFun ψ := (ψ.hom.hom.hom w).val
      map_zero' := rfl
      map_add' _ _ := by
        rw [fullSubcategory_add_hom, fullSubcategory_add_hom, ModuleCat.hom_add,
          LinearMap.add_apply]; rfl }
  have hle : ((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
      (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.hom G G ≤
      J.asIdeal.toAddSubgroup.comap ev := by
    rw [ObjectProperty.factorIdeal_hom_le_iff]
    intro Z hZ a b
    exact apply_mem_of_mem_additiveClosure hJ hZ
      ((twoSidedValHom I).comp b.hom.hom.hom) (a.hom.hom.hom w)
  exact hle hφ

/-- Right-multiplication endomorphism `w ↦ (w * r) • x` of `I` in `add(I)`. -/
private def idealMulRightEnd {I : TwoSidedIdeal A} [Module.Finite A I] [Module.Projective A I]
    (r : A) (x : I) :
    (⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩ :
      (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory) ⟶
      ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩ :=
  ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    { toFun w := (w.val * r) • x
      map_add' a b := Subtype.ext <| by
        change (a.val + b.val) * r * x.val = a.val * r * x.val + b.val * r * x.val; noncomm_ring
      map_smul' a w := Subtype.ext <| by
        change (a * w.val) * r * x.val = a * (w.val * r * x.val); noncomm_ring }))

/-- If an endomorphism `f` of `I` lies in the Jacobson radical of `End(I) / [add(J)]`, then
every value `f(x)` maps into `Ring.jacobson (A ⧸ J)`. -/
private theorem mk_mem_jacobson_of_mem_jacobson_end {I J : TwoSidedIdeal A}
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal) [Module.Finite A I] [Module.Projective A I]
    [Module.Finite A J] [Module.Projective A J]
    {f : (⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩ :
      (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory) ⟶
      ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩}
    (hf : End.of (((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
        (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor.map f) ∈
      Ring.jacobson (End (((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
        (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor.obj
        ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩)))
    (x : I) :
    TwoSidedIdeal.Quotient.mk J (f.hom.hom.hom x).val ∈ Ring.jacobson (A ⧸ J) := by
  let G : (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory :=
    ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩
  let Q := (additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
    (additiveClosure (FiniteProjectiveModules.of A I)).ι
  let F := Q.factorIdeal.quotientFunctor
  refine mem_jacobson_of_forall_exists_one_add_mul_right fun rbar ↦ ?_
  obtain ⟨r, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective J rbar
  let g : G ⟶ G := idealMulRightEnd r x
  have hunit := (Ring.mem_jacobson_iff_isUnit_one_add_mul_right.mp hf) (End.of (F.map g))
  obtain ⟨h, hh⟩ := F.map_surjective (hunit.unit⁻¹ : (End (F.obj G))ˣ).val.asHom
  have hfac : 𝟙 G - (𝟙 G + g ≫ f) ≫ h ∈ Q.factorIdeal.hom G G := by
    rw [← MorphismIdeal.quotientFunctor_map_eq_zero_iff, F.map_sub, F.map_comp, F.map_add,
      F.map_comp, F.map_id, hh, sub_eq_zero]
    simpa only [End.mul_asHom, End.one_asHom, End.add_asHom] using
      (congrArg End.asHom hunit.val_inv_mul).symm
  have hsmul : (𝟙 G + g ≫ f).hom.hom.hom (f.hom.hom.hom x) =
      (1 + (f.hom.hom.hom x).val * r) • (f.hom.hom.hom x) := Subtype.ext <| by
    simp only [fullSubcategory_add_hom, ModuleCat.hom_add, LinearMap.add_apply,
      ObjectProperty.FullSubcategory.id_hom, ObjectProperty.FullSubcategory.comp_hom,
      ModuleCat.hom_comp, LinearMap.comp_apply]
    rw [ModuleCat.hom_id, LinearMap.id_apply]
    change (f.hom.hom.hom x).val + (f.hom.hom.hom (((f.hom.hom.hom x).val * r) • x)).val =
      (1 + (f.hom.hom.hom x).val * r) * (f.hom.hom.hom x).val
    rw [map_smul]; change _ + (f.hom.hom.hom x).val * r * (f.hom.hom.hom x).val = _; noncomm_ring
  have hrel : (f.hom.hom.hom x).val -
      (1 + (f.hom.hom.hom x).val * r) * (h.hom.hom.hom (f.hom.hom.hom x)).val ∈ J.asIdeal := by
    have h1 := apply_mem_of_mem_factorIdeal_ideal hJ hfac (f.hom.hom.hom x)
    simp only [fullSubcategory_sub_hom, ModuleCat.hom_sub, LinearMap.sub_apply,
      ObjectProperty.FullSubcategory.comp_hom, ModuleCat.hom_comp, LinearMap.comp_apply,
      ObjectProperty.FullSubcategory.id_hom, hsmul, map_smul] at h1
    rw [ModuleCat.hom_id, LinearMap.id_apply] at h1
    exact h1
  refine ⟨1 - TwoSidedIdeal.Quotient.mk J ((h.hom.hom.hom (f.hom.hom.hom x)).val * r), ?_⟩
  have hq := TwoSidedIdeal.Quotient.eq_zero_iff_mem.mpr (TwoSidedIdeal.mem_asIdeal.mp hrel)
  rw [map_sub, map_mul, map_add, TwoSidedIdeal.Quotient.mk_one, map_mul, sub_eq_zero] at hq
  rw [mul_sub, mul_one, map_mul, ← mul_assoc, ← hq]; noncomm_ring

/-- Product-element step for `apply_mem_ideal_of_mem_jacobson_end`. -/
private theorem mul_apply_mem_ideal_of_mem_jacobson_end {I J : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [Module.Finite A I] [Module.Projective A I] [Module.Finite A J] [Module.Projective A J]
    (hrad : (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal * Ring.jacobson (A ⧸ J) *
      (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal = ⊥)
    {f : (⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩ :
      (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory) ⟶
      ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩}
    (hf_rad : End.of (((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
        (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor.map f) ∈
      Ring.jacobson (End (((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
        (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor.obj
        ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩)))
    {a b : A} (ha : a ∈ I.asIdeal) (hb : b ∈ I.asIdeal) :
    (f.hom.hom.hom (a • (⟨b, TwoSidedIdeal.mem_asIdeal.mp hb⟩ : I))).val ∈ J.asIdeal := by
  let G : (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory :=
    ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩
  let F := ((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
    (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor
  obtain ⟨k, p, hp⟩ := Module.Finite.exists_fin' A I
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  let Φ (t : Fin k) : G ⟶ G := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    { toFun z := ⟨s z t, TwoSidedIdeal.mem_asIdeal.mp
        (map_idempotent_twoSidedIdeal_mem hI ((LinearMap.proj t).comp s) z)⟩
      map_add' _ _ := Subtype.ext (by simp), map_smul' _ _ := Subtype.ext (by simp) }))
  let bI : I := ⟨b, TwoSidedIdeal.mem_asIdeal.mp hb⟩
  have hdecomp : f.hom.hom.hom bI = ∑ t : Fin k, (s (f.hom.hom.hom bI) t) • p (Pi.single t 1) := by
    have h2 : s (f.hom.hom.hom bI) = ∑ t : Fin k, (s (f.hom.hom.hom bI) t) • Pi.single t (1 : A) :=
      funext fun t ↦ by simp [Finset.sum_apply, Pi.single_apply]
    simpa [map_sum, map_smul] using
      (LinearMap.congr_fun hs (f.hom.hom.hom bI)).symm.trans (congrArg p h2)
  have hsum_val : (f.hom.hom.hom (a • bI)).val =
      ∑ t : Fin k, a * ((f ≫ Φ t).hom.hom.hom bI).val * (p (Pi.single t 1)).val := by
    rw [map_smul, hdecomp, Finset.smul_sum]
    exact (map_sum (twoSidedValHom I) _ Finset.univ).trans
      (Finset.sum_congr rfl fun t _ ↦ (mul_assoc a (s (f.hom.hom.hom bI) t) _).symm)
  rw [hsum_val]
  refine sum_mem fun t _ ↦ ?_
  have hrad_t : End.of (F.map (f ≫ Φ t)) ∈ Ring.jacobson (End (F.obj G)) := by
    rw [F.map_comp, End.of_comp]; exact Ideal.mul_mem_left _ _ hf_rad
  have hmk {c : A} (hc : c ∈ I) := TwoSidedIdeal.mem_asIdeal.mpr
    ((TwoSidedIdeal.mem_map_iff_of_surjective (TwoSidedIdeal.Quotient.mk_surjective J)).mpr
      ⟨c, hc, rfl⟩)
  have hprod := Ideal.mul_mem_mul (Ideal.mul_mem_mul (hmk (TwoSidedIdeal.mem_asIdeal.mp ha))
    (mk_mem_jacobson_of_mem_jacobson_end hJ hrad_t bI)) (hmk (p (Pi.single t 1)).property)
  rw [hrad, Ideal.mem_bot, ← map_mul, ← map_mul] at hprod
  exact TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.Quotient.eq_zero_iff_mem.mp hprod)

/-- Under the radical vanishing condition `(I/J) · J(A/J) · (I/J) = 0`, any endomorphism of `I`
lying in the Jacobson radical of `End(I) / [add(J)]` maps `I` into `J`. -/
private theorem apply_mem_ideal_of_mem_jacobson_end {I J : TwoSidedIdeal A}
    (hI : I.asIdeal * I.asIdeal = I.asIdeal) (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [Module.Finite A I] [Module.Projective A I] [Module.Finite A J] [Module.Projective A J]
    (hrad : (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal * Ring.jacobson (A ⧸ J) *
      (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal = ⊥)
    {f : (⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩ :
      (additiveClosure (FiniteProjectiveModules.of A I)).FullSubcategory) ⟶
      ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩}
    (hf_rad : End.of (((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
        (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor.map f) ∈
      Ring.jacobson (End (((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
        (additiveClosure (FiniteProjectiveModules.of A I)).ι).factorIdeal.quotientFunctor.obj
        ⟨FiniteProjectiveModules.of A I, additiveClosure_self _⟩)))
    (w : I) : (f.hom.hom.hom w).val ∈ J.asIdeal := by
  have hstep : ∀ u : A, u ∈ I.asIdeal * I.asIdeal →
      ∃ hu : u ∈ I, (f.hom.hom.hom ⟨u, hu⟩).val ∈ J.asIdeal := fun u hu ↦
    Submodule.mul_induction_on hu
      (fun a ha b hb ↦ ⟨TwoSidedIdeal.mem_asIdeal.mp (Ideal.mul_mem_left _ a hb),
        mul_apply_mem_ideal_of_mem_jacobson_end hI hJ hrad hf_rad ha hb⟩)
      (fun _ _ ⟨haI, ha⟩ ⟨hbI, hb⟩ ↦ ⟨I.add_mem haI hbI, by
        rw [show (⟨_ + _, I.add_mem haI hbI⟩ : I) = ⟨_, haI⟩ + ⟨_, hbI⟩ from rfl, map_add]
        exact add_mem ha hb⟩)
  exact (hstep w.val (hI.symm ▸ TwoSidedIdeal.mem_asIdeal.mpr w.property)).2

/-- For finitely generated projective idempotent two-sided ideals `J ≤ I`, the radical vanishing
condition `(I/J) · J(A/J) · (I/J) = 0` implies that `add(J)` is cosemisimple in `add(I)`. -/
private theorem isCosemisimple_additiveClosure_ideal_of_radical {I J : TwoSidedIdeal A}
    (hJI : J ≤ I) (hI : I.asIdeal * I.asIdeal = I.asIdeal)
    (hJ : J.asIdeal * J.asIdeal = J.asIdeal)
    [Module.Finite A I] [Module.Projective A I] [Module.Finite A J] [Module.Projective A J]
    (hrad : (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal * Ring.jacobson (A ⧸ J) *
      (I.map (TwoSidedIdeal.Quotient.mk J)).asIdeal = ⊥) :
    ((additiveClosure (FiniteProjectiveModules.of A J)).inverseImage
      (additiveClosure (FiniteProjectiveModules.of A I)).ι).IsCosemisimple := by
  let MI := FiniteProjectiveModules.of A I
  let MJ := FiniteProjectiveModules.of A J
  let X := additiveClosure MI
  let Q := (additiveClosure MJ).inverseImage X.ι
  let G : X.FullSubcategory := ⟨MI, additiveClosure_self MI⟩
  let F := Q.factorIdeal.quotientFunctor
  have hMJ_in_X : X MJ := (additiveClosure_ideal_le_iff hJ hI).mpr hJI MJ (additiveClosure_self MJ)
  rw [ObjectProperty.isCosemisimple_iff]
  suffices hrad_end : Ring.jacobson (End (F.obj G)) = ⊥ by
    simpa only [pow_one] using jacobsonRadicalIdeal_pow_eq_bot_of_jacobson_pow_eq_bot (F.obj G)
      (exists_sum_comp_eq_id_quotient MI MJ) (N := 1)
      (by rw [Submodule.pow_one]; exact hrad_end)
  refine le_bot_iff.mp fun fbar hfbar ↦ Ideal.mem_bot.mpr (End.ext ?_)
  obtain ⟨f, hf_eq⟩ := F.map_surjective fbar.asHom
  rw [← hf_eq, End.zero_asHom, MorphismIdeal.quotientFunctor_map_eq_zero_iff]
  have hf_rad : End.of (F.map f) ∈ Ring.jacobson (End (F.obj G)) := by simpa [hf_eq] using hfbar
  have hfw_mem (w : I) : (f.hom.hom.hom w).val ∈ J.asIdeal :=
    apply_mem_ideal_of_mem_jacobson_end hI hJ hrad hf_rad w
  let G_J : X.FullSubcategory := ⟨MJ, hMJ_in_X⟩
  let i : G ⟶ G_J := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    { toFun w := ⟨(f.hom.hom.hom w).val, TwoSidedIdeal.mem_asIdeal.mp (hfw_mem w)⟩
      map_add' _ _ := Subtype.ext (by dsimp only; rw [map_add]; rfl)
      map_smul' _ _ := Subtype.ext (by dsimp only; rw [map_smul]; rfl) }))
  let q : G_J ⟶ G := ObjectProperty.homMk (ObjectProperty.homMk (ModuleCat.ofHom
    { toFun z := ⟨z.val, hJI z.property⟩, map_add' _ _ := rfl, map_smul' _ _ := rfl }))
  have hcomp : i ≫ q = f := ObjectProperty.hom_ext _ (ObjectProperty.hom_ext _
    (ModuleCat.hom_ext (LinearMap.ext fun _ ↦ Subtype.ext rfl)))
  rw [← hcomp]
  exact ObjectProperty.comp_mem_factorIdeal (P := Q) (Z := G_J) (additiveClosure_self MJ) i q

private theorem additiveClosure_ideal_eq_top {I : TwoSidedIdeal A}
    [Module.Finite A I] [Module.Projective A I] (htop : I = ⊤) :
    additiveClosure (FiniteProjectiveModules.of A I) = ⊤ := by
  let e0 : I ≃ₗ[A] A :=
    ((TwoSidedIdeal.asIdealLinearEquiv I).trans
      (LinearEquiv.ofEq _ _ (by rw [htop]; rfl))).trans Submodule.topEquiv
  rw [eq_top_iff]
  intro X _
  obtain ⟨r, p, hp⟩ := Module.Finite.exists_fin' A X.obj
  obtain ⟨s', hs'⟩ := Module.projective_lifting_property p LinearMap.id hp
  exact mem_additiveClosure_of_split_pi
    (p.comp (LinearMap.pi fun j ↦ e0.toLinearMap.comp (LinearMap.proj j)))
    (LinearMap.pi fun j ↦ e0.symm.toLinearMap.comp ((LinearMap.proj j).comp s'))
    (LinearMap.ext fun x ↦ by
      have hfun : (fun j : Fin r ↦ e0 (e0.symm (s' x j))) = s' x :=
        funext fun j ↦ e0.apply_symm_apply _
      have heval : (p.comp (LinearMap.pi fun j ↦ e0.toLinearMap.comp (LinearMap.proj j)))
          ((LinearMap.pi fun j ↦ e0.symm.toLinearMap.comp ((LinearMap.proj j).comp s')) x) =
          p (fun j ↦ e0 (e0.symm (s' x j))) := rfl
      rw [LinearMap.comp_apply, heval, hfun]
      exact LinearMap.congr_fun hs' x)

private theorem additiveClosure_ideal_eq_isZero {I : TwoSidedIdeal A}
    [Module.Finite A I] [Module.Projective A I] (hbot : I = ⊥) :
    additiveClosure (FiniteProjectiveModules.of A I) = IsZero := by
  have : Subsingleton ((finiteProjectiveModules A).ι.obj (FiniteProjectiveModules.of A I)) :=
    ⟨fun a b ↦ Subtype.ext <| by
      have ha : a.val ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ a.property
      have hb : b.val ∈ (⊥ : TwoSidedIdeal A) := hbot ▸ b.property
      rw [Ideal.mem_bot.mp (TwoSidedIdeal.mem_asIdeal.mpr ha),
        Ideal.mem_bot.mp (TwoSidedIdeal.mem_asIdeal.mpr hb)]⟩
  have hz : IsZero (FiniteProjectiveModules.of A I) :=
    IsZero.of_full_of_faithful_of_isZero (finiteProjectiveModules A).ι _
      (ModuleCat.isZero_of_subsingleton _)
  refine le_antisymm (additiveClosure_le_iff.mpr hz) fun X hX ↦ ?_
  exact (additiveClosure (FiniteProjectiveModules.of A I)).prop_of_iso
    (IsZero.iso hz hX) (additiveClosure_self _)

private theorem exists_isTotalRightRejectiveChain_of_hasLeftStrongHeredityChain
    [IsNoetherianRing A] (h : HasLeftStrongHeredityChain A) :
    ∃ (n : ℕ) (P : Fin (n + 1) → ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory),
      IsTotalRightRejectiveChain P := by
  obtain ⟨s, h0, h1, hstr⟩ := hasLeftStrongHeredityChain_iff.mp h
  let I (i : Fin (s.length + 1)) : TwoSidedIdeal A := s (Fin.rev i)
  have hidem (i) : (I i).asIdeal * (I i).asIdeal = (I i).asIdeal :=
    s.asIdeal_mul_self_of_mem (by simp [h0]) ⟨Fin.rev i, rfl⟩
  have hfin (i) : Module.Finite A (I i) :=
    Module.Finite.equiv (TwoSidedIdeal.asIdealLinearEquiv (I i)).symm
  have hproj (i) : Module.Projective A (I i) :=
    (TwoSidedIdeal.HereditySeries.isLeftStrong_iff s).mp hstr (Fin.rev i)
  have hsLT : StrictMono s := Fin.strictMono_iff_lt_succ.mpr fun i ↦ (s.step i).lt
  have hantiI : StrictAnti I := fun i j hij ↦ hsLT (Fin.rev_strictAnti hij)
  refine ⟨s.length, fun i ↦ additiveClosure (FiniteProjectiveModules.of A (I i)),
    ⟨⟨?_, ?_, ?_, fun _ ↦ inferInstance, fun _ ↦ inferInstance, fun i ↦ ?_⟩,
      fun i ↦ isRightRejective_additiveClosure_ideal (hidem i)⟩⟩
  · exact additiveClosure_ideal_eq_top ((by simp [I, RelSeries.last, Fin.rev_zero] :
      I 0 = s.last).trans h1)
  · exact additiveClosure_ideal_eq_isZero ((by simp [I, RelSeries.head, Fin.rev_last] :
      I (Fin.last s.length) = s.head).trans h0)
  · intro i j hij
    dsimp only
    rw [lt_iff_le_not_ge, additiveClosure_ideal_le_iff (hidem j) (hidem i),
      additiveClosure_ideal_le_iff (hidem i) (hidem j), ← lt_iff_le_not_ge]
    exact hantiI hij
  · refine isCosemisimple_additiveClosure_ideal_of_radical
      (hantiI Fin.castSucc_lt_succ).le (hidem i.castSucc) (hidem i.succ) ?_
    have hstep : ∀ {K L : TwoSidedIdeal A}, K = s (Fin.rev i).castSucc → L = s (Fin.rev i).succ →
        (L.map (TwoSidedIdeal.Quotient.mk K)).asIdeal * Ring.jacobson (A ⧸ K) *
          (L.map (TwoSidedIdeal.Quotient.mk K)).asIdeal = ⊥ := by
      rintro _ _ rfl rfl
      exact (TwoSidedIdeal.IsHeredityStep.isLeftHeredity_map_mk (s.step (Fin.rev i))).radical
    exact hstep (by dsimp only [I]; rw [Fin.rev_succ]) (by dsimp only [I]; rw [Fin.rev_castSucc])

/-! ### Tsukamoto's Theorem 3.22 -/

/-- **Tsukamoto's Theorem 3.22 (left-strong / right-rejective correspondence)**: over a left
Noetherian ring `A` (in particular, any left Artinian ring), `A` admits a left strong heredity
chain if and only if `proj A` admits a total right rejective chain. -/
theorem hasLeftStrongHeredityChain_iff_exists_isTotalRightRejectiveChain [IsNoetherianRing A] :
    HasLeftStrongHeredityChain A ↔
      ∃ (n : ℕ) (P : Fin (n + 1) → ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory),
        IsTotalRightRejectiveChain P :=
  ⟨exists_isTotalRightRejectiveChain_of_hasLeftStrongHeredityChain,
    fun ⟨_, _, hP⟩ ↦ hasLeftStrongHeredityChain_of_exists_isTotalRightRejectiveChain hP⟩

/-- **Tsukamoto's Theorem 3.22 (right-strong / left-rejective correspondence)**: over a right
Noetherian ring `A` (in particular, any right Artinian ring), `Aᵐᵒᵖ` admits a left strong
heredity chain if and only if `proj A` admits a total left rejective chain. -/
theorem hasLeftStrongHeredityChain_mulOpposite_iff_exists_isTotalLeftRejectiveChain
    [IsNoetherianRing Aᵐᵒᵖ] :
    HasLeftStrongHeredityChain Aᵐᵒᵖ ↔
      ∃ (n : ℕ) (P : Fin (n + 1) → ObjectProperty (finiteProjectiveModules.{u} A).FullSubcategory),
        IsTotalLeftRejectiveChain P := by
  rw [hasLeftStrongHeredityChain_iff_exists_isTotalRightRejectiveChain]
  let e := finiteProjectiveModulesDualEquiv A
  have : e.symm.functor.Additive := e.inverse_additive
  constructor
  · rintro ⟨n, Q, hQ⟩
    refine ⟨n, fun i ↦ ((Q i).inverseImage e.functor).unop, ?_⟩
    rw [← isTotalRightRejectiveChain_op_iff]
    simpa only [ObjectProperty.op_unop] using hQ.inverseImage e
  · rintro ⟨n, P, hP⟩
    exact ⟨n, fun i ↦ (P i).op.inverseImage e.symm.functor,
      ((isTotalRightRejectiveChain_op_iff P).mpr hP).inverseImage e.symm⟩

/-- **Tsukamoto's Theorem 3.22 in `FGModuleCat A` (right-rejective half)**: over a left Noetherian
ring `A`, `A` admits a left strong heredity chain if and only if the full subcategory of projective
objects of `FGModuleCat A` admits a total right rejective chain. -/
theorem hasLeftStrongHeredityChain_iff_exists_isTotalRightRejectiveChain_fgModuleCat
    [IsNoetherianRing A] :
    HasLeftStrongHeredityChain A ↔
      ∃ (n : ℕ)
        (P : Fin (n + 1) →
          ObjectProperty (CategoryTheory.isProjective (FGModuleCat.{u} A)).FullSubcategory),
        IsTotalRightRejectiveChain P := by
  rw [hasLeftStrongHeredityChain_iff_exists_isTotalRightRejectiveChain]
  let e := finiteProjectiveModulesEquivIsProjectiveFGModuleCat A
  have : e.symm.functor.Additive := e.inverse_additive
  refine ⟨fun ⟨n, P, hP⟩ ↦ ⟨n, fun i ↦ (P i).inverseImage e.symm.functor, hP.inverseImage e.symm⟩,
    fun ⟨n, P, hP⟩ ↦ ⟨n, fun i ↦ (P i).inverseImage e.functor, hP.inverseImage e⟩⟩

/-- **Tsukamoto's Theorem 3.22 in `FGModuleCat A` (left-rejective half)**: over a right Noetherian
ring `A`, `Aᵐᵒᵖ` admits a left strong heredity chain if and only if the full subcategory of
projective objects of `FGModuleCat A` admits a total left rejective chain. -/
theorem hasLeftStrongHeredityChain_mulOpposite_iff_exists_isTotalLeftRejectiveChain_fgModuleCat
    [IsNoetherianRing Aᵐᵒᵖ] :
    HasLeftStrongHeredityChain Aᵐᵒᵖ ↔
      ∃ (n : ℕ)
        (P : Fin (n + 1) →
          ObjectProperty (CategoryTheory.isProjective (FGModuleCat.{u} A)).FullSubcategory),
        IsTotalLeftRejectiveChain P := by
  rw [hasLeftStrongHeredityChain_mulOpposite_iff_exists_isTotalLeftRejectiveChain]
  let e := finiteProjectiveModulesEquivIsProjectiveFGModuleCat A
  have : e.symm.functor.Additive := e.inverse_additive
  refine ⟨fun ⟨n, P, hP⟩ ↦ ⟨n, fun i ↦ (P i).inverseImage e.symm.functor, hP.inverseImage e.symm⟩,
    fun ⟨n, P, hP⟩ ↦ ⟨n, fun i ↦ (P i).inverseImage e.functor, hP.inverseImage e⟩⟩

end TauCeti
