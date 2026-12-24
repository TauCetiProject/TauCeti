/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.RepresentationTheory.Coinduced.Permutation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro.Basic
import TauCeti.RepresentationTheory.Rep.Ihom

/-!
# Cohomology of permutation representations and of the maps out of them

Let a group `G` act transitively on a set `X`, let `x` be a point of `X`, and let `M` be a
representation of `G`. The representation `Hom(k[X], M)` is coinduced from the restriction of `M` to
the stabilizer of `x` (`TauCeti.ihomOfMulActionIsoCoind`). So Shapiro's lemma identifies
`Hⁿ(G, Hom(k[X], M))` with `Hⁿ(Stab x, M)`. This file makes the identification explicit: it is the
map induced by the inclusion of the stabilizer and by the evaluation `F ↦ F [x]`
(`TauCeti.stabilizerEvalHom`). In this form it is natural in the permutation representation.

This is the cohomological form of `TauCeti.groupHomology.ofMulActionTensorStabilizerIso`.

For a finite group `G` and a coefficient ring `k` without additive torsion, the first cohomology of
every permutation representation `k[X]` vanishes.

## Main definitions

* `TauCeti.groupCohomology.ihomOfMulActionStabilizerIso`: for a transitive action,
  `Hⁿ(G, Hom(k[X], M)) ≅ Hⁿ(Stab x, M)`.

## Main results

* `TauCeti.groupCohomology.isIso_map_stabilizerEvalHom`: for a transitive action, the map induced by
  the inclusion of the stabilizer and by the evaluation is an isomorphism.
* `TauCeti.groupCohomology.map_pre_toRepRes_comp_map_stabilizerEvalHom`: precomposition with the
  linear extension of an equivariant map induces restriction between stabilizers.
* `TauCeti.groupCohomology.isZero_H1_ofMulAction`: `H¹(G, k[X]) = 0` for a finite group `G`, any
  `G`-set `X`, and `k` without additive torsion.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer, 1982,
  Chapter III, §§5–6.
-/

public section

noncomputable section

open CategoryTheory MulAction Rep

namespace TauCeti

universe u

variable {k G : Type u} [CommRing k] [Group G] {X : Type u} [MulAction G X]

namespace groupCohomology

open _root_.groupCohomology

/-- **Shapiro's lemma for the maps out of a transitive permutation representation.** If `G` acts
transitively on `X`, then for every point `x` and every representation `M`, the map
`Hⁿ(G, Hom(k[X], M)) ⟶ Hⁿ(Stab x, M)` induced by the inclusion of the stabilizer and by `F ↦ F [x]`
is an isomorphism. -/
instance isIso_map_stabilizerEvalHom [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    IsIso (map (stabilizer G x).subtype (stabilizerEvalHom x M) n) := by
  have := isIso_resCoindToHom_stabilizerEvalHom x M
  rw [← map_resCoindToHom_comp_coindIso_hom]
  exact IsIso.comp_isIso' ((functor k G n).map_isIso _) inferInstance

/-- **Shapiro's lemma for the maps out of a transitive permutation representation**, as an
isomorphism `Hⁿ(G, Hom(k[X], M)) ≅ Hⁿ(Stab x, M)`. It is the map induced by the inclusion of the
stabilizer and by `F ↦ F [x]` (`TauCeti.groupCohomology.ihomOfMulActionStabilizerIso_hom`). -/
def ihomOfMulActionStabilizerIso [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    groupCohomology ((Rep.ihom (Rep.ofMulAction k G X)).obj M) n ≅
      groupCohomology (res (stabilizer G x).subtype M) n :=
  asIso (map (stabilizer G x).subtype (stabilizerEvalHom x M) n)

/-- The isomorphism is the map induced by the inclusion of the stabilizer and by `F ↦ F [x]`. -/
@[simp]
theorem ihomOfMulActionStabilizerIso_hom [IsPretransitive G X] (x : X) (M : Rep.{u} k G) (n : ℕ) :
    (ihomOfMulActionStabilizerIso x M n).hom =
      map (stabilizer G x).subtype (stabilizerEvalHom x M) n :=
  asIso_hom _

/-- **Naturality in the coefficients.** For a morphism `f : M ⟶ N`, the maps
`Hⁿ(G, Hom(k[X], M)) ⟶ Hⁿ(Stab x, M)` and `Hⁿ(G, Hom(k[X], N)) ⟶ Hⁿ(Stab x, N)` commute with the
maps that `f` induces. -/
@[reassoc]
theorem map_ihom_map_comp_map_stabilizerEvalHom (x : X) {M N : Rep.{u} k G} (f : M ⟶ N) (n : ℕ) :
    map (MonoidHom.id G) ((Rep.ihom (Rep.ofMulAction k G X)).map f) n ≫
        map (stabilizer G x).subtype (stabilizerEvalHom x N) n =
      map (stabilizer G x).subtype (stabilizerEvalHom x M) n ≫
        map (MonoidHom.id (stabilizer G x)) (resMap (stabilizer G x).subtype f) n := by
  rw [← map_comp, ← map_comp]
  exact map_congr rfl (LinearMap.ext fun (ℓ : MonoidAlgebra k X →ₗ[k] M) ↦
    (congrArg (stabilizerEvalHom x N).hom (Rep.ihom_map_hom_apply _ f ℓ)).trans <|
      (stabilizerEvalHom_hom_apply x N _).trans
        (congrArg f.hom (stabilizerEvalHom_hom_apply x M ℓ)).symm) n

/-- **Naturality in the permutation representation.** Let `x : X` and `y : Y` be points such that
the stabilizer of `x` lies in that of `y`, and let the morphism
`F : Hom(k[Y], M) ⟶ Hom(k[X], M)` satisfy `(F ℓ) [x] = ℓ [y]`, for instance the precomposition with
a morphism `k[X] ⟶ k[Y]` that sends `[x]` to `[y]`. Then the map induced by `F` followed by
`Hⁿ(G, Hom(k[X], M)) ⟶ Hⁿ(Stab x, M)` is `Hⁿ(G, Hom(k[Y], M)) ⟶ Hⁿ(Stab y, M)` followed by the
restriction to `Stab x`. -/
@[reassoc]
theorem map_comp_map_stabilizerEvalHom {Y : Type u} [MulAction G Y] {M : Rep.{u} k G}
    (F : (Rep.ihom (Rep.ofMulAction k G Y)).obj M ⟶ (Rep.ihom (Rep.ofMulAction k G X)).obj M)
    {x : X} {y : Y}
    (hF : ∀ ℓ : MonoidAlgebra k Y →ₗ[k] M,
      DFunLike.coe (F := MonoidAlgebra k X →ₗ[k] M) (F.hom ℓ) (MonoidAlgebra.single x 1) =
        ℓ (MonoidAlgebra.single y 1))
    (h : stabilizer G x ≤ stabilizer G y) (n : ℕ) :
    map (MonoidHom.id G) F n ≫ map (stabilizer G x).subtype (stabilizerEvalHom x M) n =
      map (stabilizer G y).subtype (stabilizerEvalHom y M) n ≫
        map (Subgroup.inclusion h) (𝟙 (res (stabilizer G x).subtype M)) n := by
  refine (map_comp _ _ _ _ _).symm.trans (Eq.trans ?_ (map_comp _ _ _ _ _))
  exact map_congr (MonoidHom.ext fun _ ↦ rfl) (LinearMap.ext
    fun (ℓ : MonoidAlgebra k Y →ₗ[k] M) ↦ (stabilizerEvalHom_hom_apply x M (F.hom ℓ)).trans
      ((hF ℓ).trans (stabilizerEvalHom_hom_apply y M ℓ).symm)) n

/-- For an equivariant map `f : X →[G] Y` with `f a = b`, precomposition with the linear extension
`k[X] ⟶ k[Y]` of `f` followed by the evaluation at `a` induces the evaluation at `b` followed by
the restriction from the stabilizer of `b` to the stabilizer of `a`. -/
@[reassoc]
theorem map_pre_toRepRes_comp_map_stabilizerEvalHom (M : Rep.{u} k G) (n : ℕ) {Y : Type u}
    [MulAction G Y] (f : X →[G] Y) {a : X} {b : Y} (h : f a = b) :
    map (MonoidHom.id G) ((MonoidalClosed.pre (f.toRepRes (φ := MonoidHom.id G) :
          Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y)).app M) n ≫
        map (stabilizer G a).subtype (stabilizerEvalHom a M) n =
      map (stabilizer G b).subtype (stabilizerEvalHom b M) n ≫
        map (Subgroup.inclusion (f.stabilizer_le_of_apply_eq h))
          (𝟙 (res (stabilizer G a).subtype M)) n := by
  let φ : Rep.ofMulAction k G X ⟶ Rep.ofMulAction k G Y := f.toRepRes (φ := MonoidHom.id G)
  have hφ : φ.hom (MonoidAlgebra.single a 1) = MonoidAlgebra.single b 1 :=
    (f.toRepRes_hom_single (φ := MonoidHom.id G) a 1).trans
      (congrArg (MonoidAlgebra.single · 1) h)
  exact map_comp_map_stabilizerEvalHom ((MonoidalClosed.pre φ).app M)
    (fun ℓ ↦ (Rep.pre_app_hom_apply φ M ℓ (MonoidAlgebra.single a 1)).trans (congrArg ℓ hφ))
    (f.stabilizer_le_of_apply_eq h) n

/-- `H¹(G, k[X]) = 0` for a finite group `G`, any `G`-set `X`, and a coefficient ring `k` without
additive torsion. -/
theorem isZero_H1_ofMulAction [Finite G] [IsAddTorsionFree k] :
    Limits.IsZero (groupCohomology (Rep.ofMulAction k G X) 1) := by
  have : Subsingleton (H1 (Rep.ofMulAction k G X)) := subsingleton_of_forall_eq 0 fun z ↦ by
    induction z using H1_induction_on with | @h f => ?_
    rw [H1π_eq_zero_iff]
    let c (g : G) (x : X) : k := (f g).coeff x
    have hc (g h : G) (x : X) : c (g * h) x = c h (g⁻¹ • x) + c g x := by
      simp only [c, (mem_cocycles₁_iff (f : G → Rep.ofMulAction k G X)).1 f.property g h,
        MonoidAlgebra.coeff_add, add_apply, Representation.coeff_ofMulAction]
    -- On the stabilizer of `x`, the coefficient at `x` is a homomorphism to `k`, hence zero.
    have hstab (x : X) (s : stabilizer G x) : c s x = 0 := by
      let φ : Additive (stabilizer G x) →+ k := AddMonoidHom.mk' (fun t ↦ c t.toMul x) fun a b ↦ by
        rw [toMul_add, Subgroup.coe_mul, hc, inv_smul_eq_iff.2 a.toMul.property.symm, add_comm]
      exact (φ.isOfFinAddOrder (isOfFinAddOrder_of_finite (Additive.ofMul s))).eq_zero'
    -- So `c g x` depends only on the point `g⁻¹ • x`.
    have hwd (x : X) (g g' : G) (h : g⁻¹ • x = g'⁻¹ • x) : c g x = c g' x := by
      have hs : g' * g⁻¹ ∈ stabilizer G x := by
        rw [mem_stabilizer_iff, mul_smul, h, smul_inv_smul]
      have := hc (g' * g⁻¹) g x
      rw [inv_mul_cancel_right, inv_smul_eq_iff.2 (mem_stabilizer_iff.1 hs).symm,
        hstab x ⟨_, hs⟩, add_zero] at this
      exact this.symm
    let r (y : X) : X := (Quotient.mk'' y : orbitRel.Quotient G X).out
    have hr (y : X) : ∃ g : G, g⁻¹ • r y = y := by
      obtain ⟨g, hg⟩ := orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G X) y)
      exact ⟨g, inv_smul_eq_iff.2 hg.symm⟩
    choose γ hγ using hr
    let m (y : X) : k := c (γ y) (r y)
    have hm : (Function.support m).Finite := by
      refine (Set.finite_iUnion fun p : G × G ↦
        (f p.1).coeff.support.finite_toSet.image (p.2⁻¹ • ·)).subset fun y hy ↦ ?_
      exact Set.mem_iUnion.2 ⟨(γ y, γ y), r y, Finsupp.mem_support_iff.2 hy, hγ y⟩
    refine ⟨MonoidAlgebra.ofCoeff (Finsupp.ofSupportFinite m hm), funext fun h ↦ ?_⟩
    refine MonoidAlgebra.ext (Finsupp.ext fun y ↦ ?_)
    have hrh : r (h⁻¹ • y) = r y :=
      congrArg Quotient.out (Quotient.sound (orbitRel_apply.2 (mem_orbit y h⁻¹)))
    have hmh : m (h⁻¹ • y) = c (γ y * h) (r y) := by
      simp only [m, hrh]
      refine hwd _ _ _ ?_
      have h₁ := hγ (h⁻¹ • y)
      rw [hrh] at h₁
      have h₂ : (γ y * h)⁻¹ • r y = h⁻¹ • y := by
        rw [mul_inv_rev, mul_smul, hγ]
      exact h₁.trans h₂.symm
    have key : m (h⁻¹ • y) - m y = c h y := by
      rw [hmh, hc, hγ, add_sub_cancel_right]
    rw [d₀₁_hom_apply, MonoidAlgebra.coeff_sub, sub_apply]
    rw [Representation.coeff_ofMulAction, MonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]
    exact key
  exact ModuleCat.isZero_of_subsingleton _

end groupCohomology

end TauCeti
