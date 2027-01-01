/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupAction.Hom
public import TauCeti.RepresentationTheory.Coinduced.Permutation
public import TauCeti.RepresentationTheory.Homological.GroupCohomology.Shapiro.Basic
import TauCeti.GroupTheory.OrderOfElement.Basic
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

Over a coefficient ring `k` without additive torsion, every `1`-cocycle with values in a permutation
representation `k[X]` that takes finitely many values is a coboundary. So the first cohomology of
`k[X]` vanishes for a finite group `G`.

## Main definitions

* `TauCeti.groupCohomology.ihomOfMulActionStabilizerIso`: for a transitive action,
  `Hⁿ(G, Hom(k[X], M)) ≅ Hⁿ(Stab x, M)`.

## Main results

* `TauCeti.groupCohomology.isIso_map_stabilizerEvalHom`: for a transitive action, the map induced by
  the inclusion of the stabilizer and by the evaluation is an isomorphism.
* `TauCeti.groupCohomology.exists_smul_sub_eq_of_forall_apply_eq_zero` and
  `TauCeti.groupCohomology.exists_ofMulAction_sub_eq_of_forall_coeff_eq_zero`: a `1`-cocycle with
  values in the functions `X → A`, or with finite range in `k[X]`, is a coboundary if its value at
  `s` vanishes at each point that `s` fixes.
* `TauCeti.groupCohomology.apply_eq_zero_of_finite_range_of_smul_eq` and
  `TauCeti.groupCohomology.coeff_eq_zero_of_finite_range_of_smul_eq`: this condition holds for a
  cocycle that takes finitely many values, for `A` without torsion.
* `TauCeti.groupCohomology.exists_ofMulAction_sub_eq_of_finite_range`: a `1`-cocycle of any group
  with values in `k[X]` that takes finitely many values is a coboundary, for `k` without additive
  torsion.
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

/-- A `1`-cocycle `c` with values in the functions `X → A` is the coboundary of a function `m` if
`c s` vanishes at each point `x` that `s` fixes. The function `m` can be chosen to vanish at every
point where all the `c h` vanish. This is the injectivity in Shapiro's lemma, for all orbits
together. -/
theorem exists_smul_sub_eq_of_forall_apply_eq_zero {A G X : Type*} [AddCommGroup A] [Group G]
    [MulAction G X] {c : G → X → A} (hc : ∀ g h x, c (g * h) x = c h (g⁻¹ • x) + c g x)
    (hstab : ∀ (x : X) (s : G), s • x = x → c s x = 0) :
    ∃ m : X → A, (∀ h y, m (h⁻¹ • y) - m y = c h y) ∧ ∀ y, (∀ h, c h y = 0) → m y = 0 := by
  -- `c g x` depends only on the point `g⁻¹ • x`.
  have hwd (x : X) (g g' : G) (h : g⁻¹ • x = g'⁻¹ • x) : c g x = c g' x := by
    have hs : (g' * g⁻¹) • x = x := by rw [mul_smul, h, smul_inv_smul]
    have := hc (g' * g⁻¹) g x
    rwa [inv_mul_cancel_right, inv_smul_eq_iff.2 hs.symm, hstab x _ hs, add_zero, eq_comm] at this
  let r (y : X) : X := (Quotient.mk'' y : orbitRel.Quotient G X).out
  have hr (y : X) : ∃ g : G, g • y = r y :=
    orbitRel_apply.1 (Quotient.mk_out (s := orbitRel G X) y)
  choose γ hγ using hr
  have hrh (h : G) (y : X) : r (h • y) = r y :=
    congrArg Quotient.out (Quotient.sound (orbitRel_apply.2 (mem_orbit y h)))
  -- The value of `m` at `y` is `c g (r y)` for any `g` with `g • y = r y`.
  have key (h : G) (y : X) : c (γ (h⁻¹ • y)) (r (h⁻¹ • y)) - c (γ y) (r y) = c h y := by
    have hmh : c (γ (h⁻¹ • y)) (r (h⁻¹ • y)) = c (γ y * h) (r y) := by
      rw [hrh]
      refine hwd _ _ _ ?_
      rw [inv_smul_eq_iff.2 ((hγ (h⁻¹ • y)).trans (hrh _ _)).symm, mul_inv_rev, mul_smul,
        inv_smul_eq_iff.2 (hγ y).symm]
    rw [hmh, hc, inv_smul_eq_iff.2 (hγ y).symm, add_sub_cancel_right]
  refine ⟨fun y ↦ c (γ y) (r y), key, fun y hy ↦ ?_⟩
  -- If all the `c h` vanish at `y`, then `m y = m (r y) = 0`.
  have h₁ := (key (γ y)⁻¹ y).trans (hy _)
  have hrr : r (r y) = r y := (congrArg r (hγ y)).symm.trans (hrh _ y)
  rw [inv_inv, hγ, sub_eq_zero, hrr] at h₁
  exact h₁.symm.trans (hstab _ _ ((hγ (r y)).trans hrr))

/-- Let `c` be a `1`-cocycle with values in the functions `X → A`, where `A` has no torsion, and let
`c · x` take finitely many values at each `x`. Then `c s` vanishes at each point that `s` fixes. -/
theorem apply_eq_zero_of_finite_range_of_smul_eq {A G X : Type*} [AddCommGroup A]
    [IsAddTorsionFree A] [Group G] [MulAction G X] {c : G → X → A}
    (hc : ∀ g h x, c (g * h) x = c h (g⁻¹ • x) + c g x)
    (hfin : ∀ x, (Set.range fun g ↦ c g x).Finite) (x : X) (s : G) (hs : s • x = x) :
    c s x = 0 := by
  -- On the stabilizer of `x`, the value at `x` is a homomorphism to `A` with finite range.
  let φ : Additive (stabilizer G x) →+ A := AddMonoidHom.mk' (fun t ↦ c t.toMul x) fun a b ↦ by
    rw [toMul_add, Subgroup.coe_mul, hc, inv_smul_eq_iff.2 a.toMul.property.symm, add_comm]
  exact (φ.isOfFinAddOrder_of_finite_range ((hfin x).subset
    (Set.range_subset_iff.2 fun t ↦ ⟨t.toMul, rfl⟩)) (.ofMul ⟨s, hs⟩)).eq_zero'

/-- Let `k` be a ring without additive torsion, and let `f` be a `1`-cocycle with values in the
permutation representation `k[X]` that takes finitely many values. Then the coefficient of `f s`
is zero at each point that `s` fixes. -/
theorem coeff_eq_zero_of_finite_range_of_smul_eq {k G X : Type*} [Ring k] [IsAddTorsionFree k]
    [Group G] [MulAction G X] {f : G → MonoidAlgebra k X}
    (hf : ∀ g h, f (g * h) = Representation.ofMulAction k G X g (f h) + f g)
    (hfin : (Set.range f).Finite) (x : X) (s : G) (hs : s • x = x) : (f s).coeff x = 0 :=
  apply_eq_zero_of_finite_range_of_smul_eq (c := fun g x ↦ (f g).coeff x)
    (fun g h x ↦ by simp [hf]) (fun x ↦ (hfin.image fun v ↦ v.coeff x).subset
      (Set.range_comp (fun v : MonoidAlgebra k X ↦ v.coeff x) f).le) x s hs

/-- A `1`-cocycle `f` of a group `G` with values in a permutation representation `k[X]` that takes
only finitely many values is a coboundary if, for each `s : G` and each point `x` that `s` fixes,
the coefficient of `f s` at `x` is zero. -/
theorem exists_ofMulAction_sub_eq_of_forall_coeff_eq_zero {k G X : Type*} [Ring k]
    [Group G] [MulAction G X] {f : G → MonoidAlgebra k X}
    (hf : ∀ g h, f (g * h) = Representation.ofMulAction k G X g (f h) + f g)
    (hfin : (Set.range f).Finite) (hstab : ∀ (x : X) (s : G), s • x = x → (f s).coeff x = 0) :
    ∃ m, ∀ g, Representation.ofMulAction k G X g m - m = f g := by
  obtain ⟨m, hm, hm₀⟩ := exists_smul_sub_eq_of_forall_apply_eq_zero (c := fun g x ↦ (f g).coeff x)
    (fun g h x ↦ by simp [hf]) hstab
  -- The support of `m` lies in the union of the supports of the values of `f`.
  have hsupp : (Function.support m).Finite := by
    refine (hfin.biUnion fun v _ ↦ v.coeff.support.finite_toSet).subset fun y hy ↦ ?_
    by_contra hy'
    simp only [Set.mem_iUnion, not_exists, SetLike.mem_coe, Finsupp.notMem_support_iff] at hy'
    exact hy (hm₀ y fun h ↦ hy' (f h) ⟨h, rfl⟩)
  refine ⟨.ofCoeff (Finsupp.ofSupportFinite m hsupp), fun h ↦ ?_⟩
  refine MonoidAlgebra.ext (Finsupp.ext fun y ↦ ?_)
  rw [MonoidAlgebra.coeff_sub, sub_apply, Representation.coeff_ofMulAction,
    MonoidAlgebra.coeff_ofCoeff, Finsupp.ofSupportFinite_coe]
  exact hm h y

/-- Let `k` be a ring without additive torsion. A `1`-cocycle of a group `G` with values in a
permutation representation `k[X]` that takes only finitely many values is a coboundary.

The group is arbitrary: every `1`-cocycle has finite range if `G` is finite, and so does every
continuous `1`-cocycle for the discrete topology on `k[X]` if `G` is compact. -/
theorem exists_ofMulAction_sub_eq_of_finite_range {k G X : Type*} [Ring k] [IsAddTorsionFree k]
    [Group G] [MulAction G X] {f : G → MonoidAlgebra k X}
    (hf : ∀ g h, f (g * h) = Representation.ofMulAction k G X g (f h) + f g)
    (hfin : (Set.range f).Finite) :
    ∃ m, ∀ g, Representation.ofMulAction k G X g m - m = f g :=
  exists_ofMulAction_sub_eq_of_forall_coeff_eq_zero hf hfin
    (coeff_eq_zero_of_finite_range_of_smul_eq hf hfin)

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
    obtain ⟨m, hm⟩ := exists_ofMulAction_sub_eq_of_finite_range
      ((mem_cocycles₁_iff (f : G → Rep.ofMulAction k G X)).1 f.property) (Set.finite_range _)
    exact ⟨m, funext hm⟩
  exact ModuleCat.isZero_of_subsingleton _

end groupCohomology

end TauCeti
