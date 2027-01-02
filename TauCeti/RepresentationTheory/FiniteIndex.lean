/-
Copyright (c) 2026 Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Claude
-/
module

public import Mathlib.RepresentationTheory.FiniteIndex
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.RelativeNorm
import TauCeti.GroupTheory.Coset.Basic
import TauCeti.RepresentationTheory.Coinduced

/-!
# Restricting to a finite-index subgroup and coming back

Let `S` be a subgroup of finite index in a group `G`. Coinduction from `S` to `G` is right adjoint
to restriction (`Rep.resCoindAdjunction`), and, because the index is finite, also left adjoint to
it (`Rep.coindResAdjunction`). For a `G`-representation `A` this gives two maps

`A ⟶ Coind_S^G(Res_S A) ⟶ A`,

the unit of the first adjunction, `a ↦ (g ↦ g • a)`, and the counit of the second, the *trace*
`f ↦ ∑ g⁻¹ • f g` over representatives `g` of the right cosets of `S`. Their composite is
multiplication by the index `[G : S]`. This is the identity behind the normalization
`cor ∘ res = [G : S]` of group-cohomological corestriction.

Because the index is finite, induction `Ind_S^G` is identified with coinduction
(`Rep.indCoindIso`), and the same identity holds for the unit `A ⟶ Ind_S^G(Res_S A)` of
restriction–induction followed by the counit `Ind_S^G(Res_S A) ⟶ A` of induction–restriction. That
form is behind the normalization of the transfer in group homology.

## Main results

* `Subgroup.coindResAdjunction_counit_app_hom_apply`: the trace sums `g⁻¹ • f g` over the
  chosen representatives `g` of the right cosets of `S`; each summand depends only on the right
  coset of `g` (`Subgroup.ρ_inv_coind_val_eq_of_rightRel`).
* `Subgroup.coindResAdjunction_counit_app_hom_apply_of_forall_eq`: the trace of a constant function
  is the relative norm of its value.
* `Subgroup.resCoindToHom_comp_coindResAdjunction_counit_app_hom_apply`: the adjunct
  `B ⟶ Coind_S^G(Res_S A)` of an `S`-map `f : B ⟶ A`, followed by the trace, sends a `G`-invariant
  vector `b` to the relative norm of `f b`.
* `Subgroup.resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app`: the composite of
  the unit and the trace is `[G : S] • 𝟙 A`.
* `Subgroup.resIndAdjunction_unit_app_comp_indResAdjunction_counit_app`: the same identity
  with coinduction replaced by induction, through Mathlib's identification `Rep.indCoindIso`.
* `Rep.coinvariantsMk_coindToInd_unit`: in the `G`-coinvariants of `Ind_S^G(Res_S A)`, the
  unit `A ⟶ Ind_S^G(Res_S A)` sends `a` to the class of `1 ⊗ ∑_{q ∈ G ⧸ S} q⁻¹ • a`, the relative
  transfer `Representation.relTransfer`.
* `Rep.coe_indToCoind_apply_one`: the value at `1` of the function attached by `Rep.indToCoind` to
  a vector of the induced representation is its image under `Representation.IndV.retract`.
  Consequently the adjunction `Rep.resIndAdjunction` turns a morphism into an induced representation
  into its composite with this retraction (`Rep.resIndAdjunction_homEquiv_symm_apply_hom_apply`).
* `Representation.indCoindEquiv`: for a finite-index subgroup, `Rep.indToCoind` as an equivalence
  of representations `ind S.subtype ρ ≃ coind S.subtype ρ`, with no universe constraint.
  `Representation.indCoindEquiv_mk_apply_of_mem` and
  `Representation.indCoindEquiv_mk_apply_of_notMem` give the function on `G` that is the image of a
  generator `⟦g ⊗ v⟧`: it is supported on the right coset `S g`.

## References

* K. S. Brown, *Cohomology of Groups*, Graduate Texts in Mathematics 87, Springer (1982),
  Chapter III, §9.
-/

public section

open CategoryTheory

namespace Subgroup

open Rep

universe u v w

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

omit [S.FiniteIndex] in
/-- The summand `y ↦ y⁻¹ • F y` of the trace depends only on the right coset `S y`: for `F` in
`Coind_S^G(Res_S A)` and `y, y'` in the same right coset of `S`, `y⁻¹ • F y = y'⁻¹ • F y'`. -/
theorem ρ_inv_coind_val_eq_of_rightRel {A : Rep.{w} k G} (F : coind S.subtype (res S.subtype A))
    {y y' : G} (h : QuotientGroup.rightRel S y y') :
    A.ρ y⁻¹ (F.val y) = A.ρ y'⁻¹ (F.val y') := by
  rw [QuotientGroup.rightRel_apply] at h
  have hF := F.property ⟨y' * y⁻¹, h⟩ y
  simp only [Subgroup.coe_subtype, res_obj_ρ, inv_mul_cancel_right] at hF
  rw [hF, ← mul_apply_eq_comp, MonoidHom.comp_apply, Subgroup.coe_subtype, ← map_mul]
  congr 2
  group

open Classical in
/-- **The trace as a sum over right cosets.** For a finite-index subgroup `S ≤ G`, the counit
`Coind_S^G(Res_S A) ⟶ A` of coinduction–restriction sends `f` to `∑ g⁻¹ • f g`, the sum over the
representatives `g = q.out` of the right cosets `q = S g`. -/
theorem coindResAdjunction_counit_app_hom_apply (A : Rep.{max w u v} k G)
    (f : coind S.subtype (res S.subtype A)) :
    ((coindResAdjunction.{w, u, v} k S).counit.app A).hom f =
      ∑ q : Quotient (QuotientGroup.rightRel S), A.ρ (q.out)⁻¹ (f.val q.out) := by
  -- The trace evaluated on a class `⟦g ⊗ b⟧` is `g⁻¹ • b`.
  have hcounit (g : G) (b : A) : ((indResAdjunction k S.subtype).counit.app A).hom
      (Representation.IndV.mk S.subtype (res S.subtype A).ρ g b) = A.ρ g⁻¹ b := by
    simp [indResAdjunction, indResHomEquiv]
  have h : (indCoindIso.{max w u v} (res S.subtype A)).inv.hom f =
      coindToInd (res S.subtype A) f :=
    LinearMap.congr_fun (indCoindIso_inv_hom_toLinearMap.{max w u v} (res S.subtype A)) _
  rw [coindResAdjunction_counit_app, Rep.hom_comp, Representation.IntertwiningMap.comp_apply, h,
    coindToInd_apply, map_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  conv_lhs => rw [← Quotient.out_eq q]
  rw [Quotient.liftOn_mk, hcounit]

open Classical in
/-- **The trace of a constant function.** If `F` in `Coind_S^G(Res_S A)` is the constant function
with value `a`, then the trace of `F` is the relative norm `∑_{g ∈ G ⧸ S} g • a`. Such an `a` is
automatically fixed by `S`, so the sum does not depend on the representatives. -/
theorem coindResAdjunction_counit_app_hom_apply_of_forall_eq [Fintype (G ⧸ S)]
    {A : Rep.{max w u v} k G} {F : coind S.subtype (res S.subtype A)} {a : A}
    (hF : ∀ g, F.val g = a) :
    ((coindResAdjunction.{w, u, v} k S).counit.app A).hom F = Representation.relNorm A.ρ S a := by
  have ha (s : S) : A.ρ s a = a := by
    rw [← hF 1]
    exact (F.property s 1).symm.trans ((hF _).trans (hF 1).symm)
  rw [Representation.relNorm_apply_eq_sum_of_bijective (H := S) (ρ := A.ρ)
    (fun q : Quotient (QuotientGroup.rightRel S) ↦ q.out⁻¹) ?_ ha]
  · exact (coindResAdjunction_counit_app_hom_apply S A F).trans
      (Finset.sum_congr (by ext; simp) fun q _ ↦ congrArg (A.ρ q.out⁻¹) (hF _))
  · convert (QuotientGroup.quotientRightRelEquivQuotientLeftRel S).bijective with q
    exact (QuotientGroup.quotientRightRelEquivQuotientLeftRel_apply q).symm

open Classical in
/-- **Adjunct followed by trace on an invariant vector.** Let `f : Res_S B ⟶ Res_S A` be a map of
`S`-representations and `b` a `G`-invariant vector of `B`. The adjunct `B ⟶ Coind_S^G(Res_S A)` of
`f`, followed by the trace, sends `b` to the relative norm `∑_{g ∈ G ⧸ S} g • f b`. -/
theorem resCoindToHom_comp_coindResAdjunction_counit_app_hom_apply [Fintype (G ⧸ S)]
    {A B : Rep.{max w u v} k G} (f : res S.subtype B ⟶ res S.subtype A) {b : B}
    (hb : ∀ g, B.ρ g b = b) :
    (resCoindToHom.{u, v, v, max u w} S.subtype B (res S.subtype A) f ≫
      (coindResAdjunction.{w, u, v} k S).counit.app A).hom b =
        Representation.relNorm A.ρ S (f.hom b) := by
  rw [Rep.hom_comp, Representation.IntertwiningMap.comp_apply]
  -- The adjunct of `f` sends `b` to the function `g ↦ f (g • b)`, which is constant.
  exact coindResAdjunction_counit_app_hom_apply_of_forall_eq S fun g ↦
    (resCoindToHom_hom_apply_coe.{u, v, v, max u w} _ _ _ f b g).trans (congrArg f.hom (hb g))

end Subgroup

namespace Rep

universe u v t

/-- The finite-index induction–coinduction comparison is the native map on each vector. -/
theorem indCoindIso_hom_hom_apply {k : Type u} {G : Type v} [CommRing k] [Group G]
    {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex]
    (A : Rep.{max t u} k S) (a : ind S.subtype A) :
    (indCoindIso A).hom.hom a = indToCoind A a :=
  LinearMap.congr_fun (indCoindIso_hom_hom_toLinearMap A) a

end Rep

namespace TauCeti

open _root_.Rep

universe u

section Generators

universe v w

/-- Mathlib's induction-to-coinduction map sends a tensor generator to the function supported
on its right coset, with value `a` at `g`. -/
-- Keep the auxiliary-function equation for explicit rewriting: it exposes a decidability instance.
theorem indToCoind_mk {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G}
    [DecidableRel (QuotientGroup.rightRel S)] {A : _root_.Rep.{w} k S} (g : G) (a : A) :
    (indToCoind A (Representation.IndV.mk S.subtype A.ρ g a)).val = indToCoindAux A g a := by
  simpa [indToCoind, Representation.IndV.mk] using
    (LinearMap.codRestrict_apply (Representation.coindV S.subtype A.ρ)
      (indToCoindAux A g) (h := fun _ _ _ ↦ by simp) a)

end Generators

end TauCeti

namespace Rep

universe u v w

/-- Evaluating at `1` the function that Mathlib's induction-to-coinduction map attaches to a vector
of the induced representation is the retraction `Representation.IndV.retract` onto the summand of
the trivial coset. -/
@[simp]
theorem coe_indToCoind_apply_one {k : Type u} {G : Type v} [CommRing k] [Group G] {S : Subgroup G}
    [DecidableRel (QuotientGroup.rightRel S)] (A : Rep.{w} k S) (x : ind S.subtype A) :
    (indToCoind A x).val 1 = Representation.IndV.retract S.subtype_injective A.ρ x := by
  refine LinearMap.congr_fun (f := LinearMap.proj 1 ∘ₗ Submodule.subtype _ ∘ₗ indToCoind A)
    (Representation.IndV.hom_ext _ _ fun g ↦ LinearMap.ext fun a ↦ ?_) x
  refine (congrFun (TauCeti.indToCoind_mk g a) 1).trans ?_
  by_cases hg : g ∈ S
  · have h := indToCoindAux_mul_fst (A := A) 1 1 (A.ρ (⟨g, hg⟩ : S)⁻¹ a) ⟨g, hg⟩
    rw [Representation.self_inv_apply, mul_one, indToCoindAux_self] at h
    exact h.trans (Representation.IndV.retract_mk S.subtype_injective A.ρ ⟨g, hg⟩ a).symm
  · refine (indToCoindAux_of_not_rel _ _ _ ?_).trans (Representation.IndV.retract_mk_of_notMem_range
      S.subtype_injective A.ρ (by rwa [S.range_subtype]) a).symm
    rw [QuotientGroup.rightRel_apply]
    simpa using hg

/-- Under the finite-index adjunction `Rep.resIndAdjunction`, a morphism `f : B ⟶ Ind_S^G(A)`
corresponds to its composite with the retraction `Representation.IndV.retract` onto the summand of
the trivial coset. Tagged `@[simp↓]` rather than `@[simp]`, since `simp` rewrites the objects in the
implicit arguments of the left-hand side before a `@[simp]` lemma could apply. -/
@[simp↓]
theorem resIndAdjunction_homEquiv_symm_apply_hom_apply {k : Type u} {G : Type v} [CommRing k]
    [Group G] {S : Subgroup G} [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex]
    {A : Rep.{max w u v} k S} {B : Rep.{max w u v} k G} (f : B ⟶ ind S.subtype A) (b : B) :
    (((resIndAdjunction.{w} k S).homEquiv B A).symm f).hom b =
      Representation.IndV.retract S.subtype_injective A.ρ (f.hom b) := by
  refine (congrArg (fun φ => φ.hom b) (resIndAdjunction_homEquiv_symm_apply.{w} A f)).trans ?_
  refine (resCoindHomEquiv_symm_hom_apply.{u, v, v, max w u v} S.subtype B A
    (f ≫ (indCoindIso.{max w u v} A).hom) b).trans ?_
  rw [hom_comp, Representation.IntertwiningMap.comp_apply, indCoindIso_hom_hom_apply,
    coe_indToCoind_apply_one]

end Rep

namespace Representation

variable {k G V : Type*} [CommRing k] [Group G] [AddCommGroup V] [Module k V] {S : Subgroup G}
  [DecidableRel (QuotientGroup.rightRel S)] [S.FiniteIndex]

/-- **Induction is coinduction for a finite-index subgroup**, as representations: Mathlib's map
`Rep.indToCoind` from the tensor model `ind S.subtype ρ` to the function model
`coind S.subtype ρ`, with inverse `Rep.coindToInd`. Unlike `Rep.indCoindIso`, this places no
universe constraint on `V`. -/
noncomputable def indCoindEquiv (ρ : Representation k S V) :
    Equiv (ind S.subtype ρ) (coind S.subtype ρ) :=
  .mk (LinearEquiv.ofLinearMap (_root_.Rep.of ρ).indToCoind (_root_.Rep.of ρ).coindToInd
    (_root_.Rep.coindToInd_indToCoind _) (_root_.Rep.indToCoind_coindToInd _)) fun g ↦ by
      refine IndV.hom_ext _ _ fun w ↦ LinearMap.ext fun v ↦ Subtype.ext (funext fun x ↦ ?_)
      -- Evaluate only the outer compositions: `simp` would also unfold the reducible `IndV.mk`.
      rw [LinearMap.comp_apply, LinearMap.comp_apply]
      conv_rhs => rw [LinearMap.comp_apply, LinearMap.comp_apply]
      -- On a generator `⟦w ⊗ v⟧` both sides are `Rep.indToCoindAux` (`TauCeti.indToCoind_mk`);
      -- the right-hand side is the function model evaluated at `x * g`.
      rw [LinearEquiv.coe_toLinearMap, LinearEquiv.coe_ofLinearMap, ind_mk, TauCeti.indToCoind_mk]
      exact (_root_.Rep.indToCoindAux_fst_mul_inv (A := _root_.Rep.of ρ) w g x v).trans
        (congrFun (TauCeti.indToCoind_mk (A := _root_.Rep.of ρ) w v) (x * g)).symm

/-- `indCoindEquiv` is Mathlib's comparison map `Rep.indToCoind`. -/
@[simp]
theorem indCoindEquiv_apply (ρ : Representation k S V) (x : IndV S.subtype ρ) :
    indCoindEquiv ρ x = (_root_.Rep.of ρ).indToCoind x :=
  (rfl)

/-- The inverse of `indCoindEquiv` is Mathlib's map `Rep.coindToInd`. -/
@[simp]
theorem indCoindEquiv_symm_apply (ρ : Representation k S V) (F : coindV S.subtype ρ) :
    (indCoindEquiv ρ).symm F = (_root_.Rep.of ρ).coindToInd F :=
  (rfl)

/-- The function `indCoindEquiv ρ ⟦g ⊗ v⟧` takes at `x` in the right coset `S g` the value
`ρ (x * g⁻¹) v`. -/
theorem indCoindEquiv_mk_apply_of_mem (ρ : Representation k S V) {g x : G} (v : V)
    (hx : x * g⁻¹ ∈ S) :
    (indCoindEquiv ρ (IndV.mk S.subtype ρ g v)).val x = ρ ⟨x * g⁻¹, hx⟩ v := by
  have h := _root_.Rep.indToCoindAux_mul_snd (A := _root_.Rep.of ρ) g g v ⟨x * g⁻¹, hx⟩
  rw [_root_.Rep.indToCoindAux_self, inv_mul_cancel_right] at h
  rw [indCoindEquiv_apply]
  exact (congrFun (TauCeti.indToCoind_mk (A := _root_.Rep.of ρ) g v) x).trans h

/-- The function `indCoindEquiv ρ ⟦g ⊗ v⟧` vanishes outside the right coset `S g`. -/
theorem indCoindEquiv_mk_apply_of_notMem (ρ : Representation k S V) {g x : G} (v : V)
    (hx : x * g⁻¹ ∉ S) :
    (indCoindEquiv ρ (IndV.mk S.subtype ρ g v)).val x = 0 := by
  rw [indCoindEquiv_apply]
  exact (congrFun (TauCeti.indToCoind_mk (A := _root_.Rep.of ρ) g v) x).trans <|
    _root_.Rep.indToCoindAux_of_not_rel _ _ _ fun h ↦
      hx (QuotientGroup.rightRel_apply.1 (Setoid.symm' _ h))

end Representation

namespace Subgroup

open Rep

variable {k : Type u} {G : Type v} [CommRing k] [Group G] (S : Subgroup G) [S.FiniteIndex]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

open Classical in
/-- **Unit followed by trace is the index.** For a finite-index subgroup `S ≤ G`, the unit
`A ⟶ Coind_S^G(Res_S A)` of restriction–coinduction followed by the counit
`Coind_S^G(Res_S A) ⟶ A` of coinduction–restriction is multiplication by `[G : S]`. -/
theorem resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app
    (A : Rep.{max w u v} k G) :
    (resCoindAdjunction.{max u w, u, v, v} k S.subtype).unit.app A ≫
      (coindResAdjunction.{w, u, v} k S).counit.app A = S.index • 𝟙 A := by
  rw [← Nat.cast_smul_eq_nsmul k]
  refine Rep.hom_ext (Representation.IntertwiningMap.ext (LinearMap.ext fun a => ?_))
  rw [Representation.IntertwiningMap.toLinearMap_apply, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply, Subgroup.coindResAdjunction_counit_app_hom_apply]
  have hunit (g : G) :
      (((resCoindAdjunction.{max u w, u, v, v} k S.subtype).unit.app A).hom a).val g =
        A.ρ g a := rfl
  refine (Finset.sum_congr rfl (g := fun _ => a) fun q _ => ?_).trans ?_
  · rw [hunit, Representation.inv_self_apply]
  · rw [Finset.sum_const, Finset.card_univ, QuotientGroup.card_quotient_rightRel,
      Subgroup.index_eq_card, Nat.card_eq_fintype_card]
    simp only [Rep.smul_hom, Representation.IntertwiningMap.toLinearMap_apply,
      Representation.IntertwiningMap.smul_apply]
    rw [Nat.cast_smul_eq_nsmul]
    -- `a` lives in `(𝟭 _).obj A`, so `Rep.hom_id` does not match syntactically; the identity
    -- morphism acts as the identity by definition.
    rfl

open Classical in
/-- **Unit followed by counit is the index, for induction.** For a finite-index subgroup `S ≤ G`,
the unit `A ⟶ Ind_S^G(Res_S A)` of restriction–induction followed by the counit
`Ind_S^G(Res_S A) ⟶ A` of induction–restriction is multiplication by `[G : S]`. -/
@[reassoc]
theorem resIndAdjunction_unit_app_comp_indResAdjunction_counit_app
    (A : Rep.{max w u v} k G) :
    (resIndAdjunction.{w, u, v} k S).unit.app A ≫ (indResAdjunction k S.subtype).counit.app A =
      S.index • 𝟙 A := by
  rw [resIndAdjunction_unit_app, Category.assoc, ← coindResAdjunction_counit_app]
  exact resCoindAdjunction_unit_app_comp_coindResAdjunction_counit_app
    S A

open Classical in
/-- The induction counit has a natural section when the subgroup index is a unit.
It is the restriction–induction unit divided by the index. -/
noncomputable def indResAdjunctionCounitSplitEpi (h : IsUnit (S.index : k)) :
    SplitEpi (indResAdjunction.{w, u, v} k S.subtype).counit :=
  ⟨(↑(h.unit⁻¹) : k) • (resIndAdjunction.{w, u, v} k S).unit, by
    apply NatTrans.ext
    funext A
    simp only [NatTrans.comp_app, NatTrans.app_smul, NatTrans.id_app]
    rw [Rep.smul_comp,
      Subgroup.resIndAdjunction_unit_app_comp_indResAdjunction_counit_app,
      ← Nat.cast_smul_eq_nsmul k]
    exact inv_smul_smul h.unit (𝟙 A)⟩

open Classical in
/-- At each representation the section is the normalized unit. -/
@[simp]
theorem indResAdjunctionCounitSplitEpi_section_app (h : IsUnit (S.index : k))
    (A : Rep.{max w u v} k G) :
    (S.indResAdjunctionCounitSplitEpi h).section_.app A =
      (↑(h.unit⁻¹) : k) • (resIndAdjunction.{w, u, v} k S).unit.app A := (rfl)

end Subgroup

/-! ### The unit of restriction–induction in coinvariants -/

namespace Rep

variable {k G : Type u} [CommRing k] [Group G]

attribute [local instance] Subgroup.fintypeQuotientOfFiniteIndex

-- In the `G`-coinvariants of an induced representation `Ind_S^G A`, the class of `⟦h ⊗ a⟧` does
-- not depend on `h ∈ G`: the element is `h⁻¹` acting on `⟦1 ⊗ a⟧`.
private theorem coinvariantsMk_indVMk (S : Subgroup G) (A : Rep k S) (h : G) (a : A.V) :
    Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ h a) =
      Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ 1 a) := by
  have hmk : Representation.IndV.mk S.subtype A.ρ h a =
      Representation.ind S.subtype A.ρ h⁻¹ (Representation.IndV.mk S.subtype A.ρ 1 a) := by
    rw [Representation.ind_mk, one_mul, inv_inv]
  rw [hmk, Representation.Coinvariants.mk_self_apply]

-- In the `G`-coinvariants of an induced representation `Ind_S^G A`, acting by `s ∈ S` on the
-- second factor of `⟦1 ⊗ a⟧` does not change its class: `⟦1 ⊗ s • a⟧ = ⟦s⁻¹ ⊗ a⟧` in `Ind_S^G A`,
-- and `coinvariantsMk_indVMk` removes the `s⁻¹`.
private theorem coinvariantsMk_indVMk_one_apply (S : Subgroup G) (A : Rep k S) (s : S) (a : A.V) :
    Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ 1 (A.ρ s a)) =
      Representation.Coinvariants.mk (Representation.ind S.subtype A.ρ)
        (Representation.IndV.mk S.subtype A.ρ 1 a) := by
  have hbal : Representation.IndV.mk S.subtype A.ρ 1 (A.ρ s a) =
      Representation.IndV.mk S.subtype A.ρ (s⁻¹ : S) a := by
    -- `IndV.mk S.subtype A.ρ h a` is the class of `single h 1 ⊗ₜ a` in the coinvariants of the
    -- tensor product, where `mk_tmul_inv` moves `s⁻¹` from the left factor to the right one.
    simpa only [LinearMap.coe_comp, Function.comp_apply, TensorProduct.mk_apply,
      InvMemClass.coe_inv, inv_inv, MonoidHom.coe_comp, Subgroup.coe_subtype,
      Representation.ofMulAction_single, smul_eq_mul, mul_one] using
      Representation.Coinvariants.mk_tmul_inv ((Representation.leftRegular k G).comp S.subtype)
        A.ρ (MonoidAlgebra.single 1 1) a s⁻¹
  rw [hbal, coinvariantsMk_indVMk]

open scoped Classical in
/-- **The unit of `Res ⊣ Ind`, read in coinvariants, is the relative transfer.** For a
finite-index subgroup `S ≤ G`, the unit `M ⟶ Ind_S^G Res_S M` sends `m` to `∑ᵢ ⟦gᵢ ⊗ gᵢ • m⟧` over
right coset representatives `gᵢ`; in the `G`-coinvariants of `Ind_S^G Res_S M` this is the class
of `⟦1 ⊗ ∑_{q ∈ G ⧸ S} q⁻¹ • m⟧`. The right coset `S g` is matched with the left coset `g⁻¹ S`,
and each summand depends only on its coset. -/
theorem coinvariantsMk_coindToInd_unit (M : Rep k G) (S : Subgroup G) [S.FiniteIndex]
    (m : M.V) :
    Representation.Coinvariants.mk (Representation.ind S.subtype (res S.subtype M).ρ)
        (coindToInd (res S.subtype M) (((resCoindAdjunction k S.subtype).unit.app M).hom m)) =
      Representation.Coinvariants.mk (Representation.ind S.subtype (res S.subtype M).ρ)
        (Representation.IndV.mk S.subtype (res S.subtype M).ρ 1
          (Representation.relTransfer M.ρ S m)) := by
  rw [coindToInd_apply, map_sum, Representation.relTransfer_apply, map_sum, map_sum]
  refine Fintype.sum_equiv (QuotientGroup.quotientRightRelEquivQuotientLeftRel S) _ _
    fun c => ?_
  induction c using Quotient.inductionOn with
  | h g =>
    set q : G ⧸ S := QuotientGroup.quotientRightRelEquivQuotientLeftRel S (Quotient.mk _ g)
      with _
    have hq' : q = ((g⁻¹ : G) : G ⧸ S) := rfl
    have hs : (q.out : G)⁻¹ * g⁻¹ ∈ S := QuotientGroup.eq.mp (q.out_eq'.trans hq')
    have hg : (q.out : G)⁻¹ = ((⟨_, hs⟩ : S) : G) * g := by simp
    have h1 := coinvariantsMk_indVMk S (res S.subtype M) g (M.ρ g m)
    have h2 := coinvariantsMk_indVMk_one_apply S (res S.subtype M) ⟨_, hs⟩ (M.ρ g m)
    rw [hg, map_mul, mul_apply_eq_comp]
    exact h1.trans h2.symm

end Rep
