/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.RepresentationTheory.Coinduced
public import TauCeti.RepresentationTheory.Induction.Basic
public import TauCeti.RepresentationTheory.Induction.Restriction
import TauCeti.RepresentationTheory.Coinduced

/-!
# Transitivity of induction and coinduction

This file records restriction and coinduction in stages for representations along composable monoid
homomorphisms, and induction in stages along composable group homomorphisms. It obtains the natural
isomorphisms from the equality of restriction functors `MonoidHom.resFunctor_comp` and
Mathlib's induction--restriction and restriction--coinduction adjunctions. This is the categorical
core used by the subgroup form of induction.

Uniqueness of adjoints produces those isomorphisms without ever saying what they *do*, and a
comparison map known only up to an abstract adjoint characterisation is of no use to a computation
with induced characters or with the Mackey decomposition, both of which have to follow a chosen
coset representative through the isomorphism. The second half of this file therefore evaluates them
on representatives:

`⟦κ ⊗ₜ ⟦h ⊗ₜ a⟧⟧ ↦ ⟦ψ(h) κ ⊗ₜ a⟧`,  `⟦κ ⊗ₜ a⟧ ↦ ⟦κ ⊗ₜ ⟦1 ⊗ₜ a⟧⟧`

for induction, and dually `F ↦ (κ ↦ F κ 1)`, `f ↦ (κ ↦ (h ↦ f (ψ(h) κ)))` for coinduction.

The route to these formulas is the mates calculus rather than an unfolding of
`Adjunction.leftAdjointCompIso`. The identity `CategoryTheory.unit_conjugateEquiv` says that
conjugate natural transformations agree after composing with the two units; since the unit of the
induction--restriction adjunction is the generator map `a ↦ ⟦1 ⊗ₜ a⟧` and `resFunctorCompIso` is
the identity on vectors, that identity computes the *inverse* isomorphism
`(indFunctorCompIso φ ψ).inv` on the generator `⟦1 ⊗ₜ a⟧` of the singly induced representation,
which is where both units land. Equivariance then spreads that single value over all group
coordinates, giving the inverse on every generator, and the forward formula follows by inverting
it. Both steps use the relation `⟦κ ⊗ₜ ⟦h ⊗ₜ a⟧⟧ = ⟦ψ(h) κ ⊗ₜ ⟦1 ⊗ₜ a⟧⟧` inside the coinvariants
(`TauCeti.indV_mk_ind_mk`), which also says that the elements with inner coordinate `1`
generate, so that the formula determines the map. The coinduction side is the same argument run
through `CategoryTheory.conjugateEquiv_counit_symm` and the counit, which is evaluation at `1`;
there it is the forward isomorphism that the counits compute, and the inverse that is derived.

## Main definitions

* `TauCeti.Rep.resFunctorCompIso`, `TauCeti.Rep.indFunctorCompIso`,
  `TauCeti.Rep.coindFunctorCompIso`: restriction, induction and coinduction in stages, as natural
  isomorphisms of functors.
* `TauCeti.Rep.indFunctorMulEquivIso`: induction along a group isomorphism is restriction along
  its inverse.
* `TauCeti.Rep.indFunctorSubgroupOfIso`: induction in stages through an intermediate subgroup
  `S ≤ T ≤ G`, with `S` identified with the subgroup `S.subgroupOf T` of `T`.
* `Representation.indTopEquiv`: inducing the restriction of a representation to `⊤` back to the
  whole group returns the representation, with `Representation.indTopEquiv_apply_mk` and
  `Representation.indTopEquiv_symm_apply` computing it on generators.

## Main statements

* `TauCeti.Rep.indFunctorCompIso_hom_app_hom_apply_mk_mk` and
  `TauCeti.Rep.indFunctorCompIso_inv_app_hom_apply_mk`: **induction in stages on representatives**,
  the two directions of the isomorphism computed on the generators of the induced representation.
* `TauCeti.Rep.eq_indFunctorCompIso_hom_app`: those formulas pin the isomorphism down. A morphism
  of representations sending `⟦1 ⊗ₜ ⟦1 ⊗ₜ a⟧⟧` to `⟦1 ⊗ₜ a⟧` for every `a : A` *is* the
  induction-in-stages isomorphism, which is how a comparison map built by hand is identified with
  the adjoint one.
* `TauCeti.Rep.indFunctorMulEquivIso_hom_app_hom_apply_mk_one`: induction along a group
  isomorphism `e`, identified with restriction along `e⁻¹`, sends the generator `⟦1 ⊗ₜ a⟧` to `a`.
* `TauCeti.Rep.coindFunctorCompIso_hom_app_hom_apply_coe_apply` and
  `TauCeti.Rep.coindFunctorCompIso_inv_app_hom_apply_coe_apply_coe_apply`: **coinduction in stages
  on functions**, the dual formulas.
* `TauCeti.indV_mk_apply_inv`, `TauCeti.indV_mk_ind_mk` and `TauCeti.indV_ind_hom_ext`: the
  coinvariants relation moving the group action of an induced representation into its group
  coordinate, its form for a twice-induced representation, and the resulting extensionality
  principle.
* `TauCeti.Rep.ind_hom_apply_mk` and `TauCeti.Rep.ind_ind_hom_ext`: a morphism out of an induced
  representation is the translate of its value at the group coordinate `1`, so two morphisms out of
  a twice-induced representation already agree once they agree on `⟦1 ⊗ₜ ⟦1 ⊗ₜ a⟧⟧`.

## Implementation notes

The four representative formulas are tagged with the pre-order `@[simp↓]` rather than `@[simp]`,
like `TauCeti.Rep.resFunctorCompIso_hom_app_apply` above them. Their left-hand sides are readable
but not in post-order `simp`-normal form: on the induction side `Representation.IndV.mk φ ρ h` is a
reducible abbreviation that `simp` unfolds to `Representation.Coinvariants.mk _ (single h 1 ⊗ₜ a)`,
and on the coinduction side `simp` rewrites the source and target of
`(coindFunctorCompIso φ ψ).hom.app A`, which appear as implicit arguments, with
`CategoryTheory.Functor.comp_obj` and `Rep.coindFunctor_obj`. A plain `@[simp]` tag is therefore
rejected by the `simpNF` linter and would never fire, and restating the formulas in the linter's
normal form is not a way out: that form pairs rewritten implicit type arguments with an unrewritten
`Representation.IntertwiningMap.instFunLike` instance argument, which no surface syntax elaborates
to. `@[simp↓]` fires the lemma before those subterms are normalised, so `simp` closes goals stated
in the readable form, and `rw` and `exact` still apply the lemmas as usual.

## References

C. W. Curtis, I. Reiner, *Methods of Representation Theory, Vol. I*, §10, and J.-P. Serre,
*Linear Representations of Finite Groups*, §7.
-/

public section

namespace TauCeti

open CategoryTheory

universe t u v w x y z

variable {k : Type u} {G : Type v} {H : Type w} {K : Type x}

/-! ### Generators of induced and coinduced representations

The lemmas of this section speak only about `Representation.IndV` and `Representation.coindV` and
mention no object of `Rep`, so they are not declared in the `Rep` namespace. They also stay out of a
`Representation` namespace: `scripts/lint-dot-notation.py` rejects a Mathlib type namespace nested
inside `TauCeti`, because the resulting name would not give dot notation on `Representation`. -/

section IndV

variable [CommRing k] [Group G] [Group H] [Group K]

/-- Moving the group action out of an induced representation into its group coordinate:
`⟦κ ⊗ₜ τ h⁻¹ y⟧ = ⟦ψ(h) κ ⊗ₜ y⟧`. This is `Representation.Coinvariants.mk_tmul_inv` for the
tensor product defining `Representation.IndV`. -/
lemma indV_mk_apply_inv {W : Type*} [AddCommGroup W] [Module k W] (ψ : H →* K)
    (τ : Representation k H W) (h : H) (κ : K) (y : W) :
    Representation.IndV.mk ψ τ κ (τ h⁻¹ y) = Representation.IndV.mk ψ τ (ψ h * κ) y := by
  -- `Representation.Coinvariants.mk_tmul_inv` is the `simp` lemma doing the work; the extra
  -- rewrite evaluates the left regular representation on the group coordinate.
  simp [Representation.ofMulAction_single]

/-- Moving the inner group coordinate of a twice-induced representation out to the outer one:
`⟦κ ⊗ₜ ⟦h ⊗ₜ a⟧⟧ = ⟦ψ(h) κ ⊗ₜ ⟦1 ⊗ₜ a⟧⟧`. Every element of `Ind_ψ (Ind_φ A)` is therefore a sum of
elements whose inner coordinate is `1`, which is what makes the two representative formulas below
determine the induction-in-stages isomorphism. -/
lemma indV_mk_ind_mk {V : Type*} [AddCommGroup V] [Module k V] (φ : G →* H) (ψ : H →* K)
    (ρ : Representation k G V) (h : H) (κ : K) (a : V) :
    Representation.IndV.mk ψ (Representation.ind φ ρ) κ (Representation.IndV.mk φ ρ h a) =
      Representation.IndV.mk ψ (Representation.ind φ ρ) (ψ h * κ)
        (Representation.IndV.mk φ ρ 1 a) := by
  rw [← indV_mk_apply_inv ψ (Representation.ind φ ρ) h κ, Representation.ind_mk, inv_inv, one_mul]

/-- Two linear maps out of a twice-induced representation agree as soon as they agree on the
elements `⟦κ ⊗ₜ ⟦1 ⊗ₜ a⟧⟧` whose inner group coordinate is `1`. -/
lemma indV_ind_hom_ext {V W : Type*} [AddCommGroup V] [Module k V] [AddCommGroup W]
    [Module k W] (φ : G →* H) (ψ : H →* K) (ρ : Representation k G V)
    {f g : Representation.IndV ψ (Representation.ind φ ρ) →ₗ[k] W}
    (hfg : ∀ (κ : K) (a : V),
      f (Representation.IndV.mk ψ (Representation.ind φ ρ) κ
          (Representation.IndV.mk φ ρ 1 a)) =
        g (Representation.IndV.mk ψ (Representation.ind φ ρ) κ
          (Representation.IndV.mk φ ρ 1 a))) :
    f = g := by
  have key : ∀ (κ : K) (h : H) (a : V),
      f (Representation.IndV.mk ψ (Representation.ind φ ρ) κ
          (Representation.IndV.mk φ ρ h a)) =
        g (Representation.IndV.mk ψ (Representation.ind φ ρ) κ
          (Representation.IndV.mk φ ρ h a)) := fun κ h a => by
    rw [indV_mk_ind_mk φ ψ ρ h κ a]
    exact hfg _ a
  exact Representation.IndV.hom_ext ψ _ fun κ =>
    Representation.IndV.hom_ext φ _ fun h => LinearMap.ext fun a => key κ h a

end IndV

section Restriction

variable [Semiring k] [Monoid G] [Monoid H] [Monoid K]

/-- Restriction along two composable group homomorphisms is naturally isomorphic to restriction
along their composite.  The two functors are in fact equal (`MonoidHom.resFunctor_comp`), so this is
that equality read as an isomorphism. -/
def Rep.resFunctorCompIso (φ : G →* H) (ψ : H →* K) :
    Rep.resFunctor.{max u v w x z} (k := k) ψ ⋙
      Rep.resFunctor.{max u v w x z} (k := k) φ ≅
        Rep.resFunctor.{max u v w x z} (k := k) (ψ.comp φ) :=
  eqToIso (MonoidHom.resFunctor_comp ψ φ).symm

/-- The forward component of `resFunctorCompIso` acts as the identity on vectors. -/
@[simp↓]
lemma Rep.resFunctorCompIso_hom_app_apply (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x z} k K) (x : A.V) :
    ((Rep.resFunctorCompIso.{u, v, w, x, z} φ ψ).hom.app A) x = x := by
  unfold Rep.resFunctorCompIso
  rfl

/-- The inverse component of `resFunctorCompIso` acts as the identity on vectors. -/
@[simp↓]
lemma Rep.resFunctorCompIso_inv_app_apply (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x z} k K) (x : A.V) :
    ((Rep.resFunctorCompIso.{u, v, w, x, z} φ ψ).inv.app A) x = x := by
  unfold Rep.resFunctorCompIso
  rfl

end Restriction

section Induction

variable [CommRing k] [Group G] [Group H] [Group K]

/-- Induction in stages: induction along a composite is naturally isomorphic to successive
inductions along the two group homomorphisms. -/
noncomputable def Rep.indFunctorCompIso (φ : G →* H) (ψ : H →* K) :
    Rep.indFunctor.{max u v w x z} k φ ⋙
      Rep.indFunctor.{max u v w x z} k ψ ≅
        Rep.indFunctor.{max u v w x z} k (ψ.comp φ) :=
  Adjunction.leftAdjointCompIso (Rep.indResAdjunction.{max u v w x z} k φ)
    (Rep.indResAdjunction.{max u v w x z} k ψ)
    (Rep.indResAdjunction.{max u v w x z} k (ψ.comp φ))
    (Rep.resFunctorCompIso.{u, v, w, x, z} φ ψ)

/-- The induction-in-stages isomorphism is characterized by the restriction-composition
isomorphism under the adjunction equivalence. -/
@[simp]
lemma Rep.conjugateEquiv_indFunctorCompIso_inv (φ : G →* H) (ψ : H →* K) :
    conjugateEquiv
      ((Rep.indResAdjunction.{max u v w x z} k φ).comp
        (Rep.indResAdjunction.{max u v w x z} k ψ))
      (Rep.indResAdjunction.{max u v w x z} k (ψ.comp φ))
      (Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).inv =
        (Rep.resFunctorCompIso.{u, v, w, x, z} φ ψ).hom :=
  Adjunction.conjugateEquiv_leftAdjointCompIso_inv _ _ _ _

/-- The induction-in-stages isomorphism, backwards, on the generator `⟦1 ⊗ₜ a⟧`. This is the
adjunction identity `unit_conjugateEquiv` read on elements: both units are generator maps and
`resFunctorCompIso` is the identity on vectors, so the abstract characterisation
`conjugateEquiv_indFunctorCompIso_inv` becomes this single value. -/
private lemma Rep.indFunctorCompIso_inv_app_hom_apply_mk_one (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x z} k G) (a : A) :
    ((Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).inv.app A).hom
        (Representation.IndV.mk (ψ.comp φ) A.ρ 1 a) =
      Representation.IndV.mk ψ (Rep.ind φ A).ρ 1
        (Representation.IndV.mk φ A.ρ 1 a) := by
  have key := unit_conjugateEquiv
    ((Rep.indResAdjunction.{max u v w x z} k φ).comp
      (Rep.indResAdjunction.{max u v w x z} k ψ))
    (Rep.indResAdjunction.{max u v w x z} k (ψ.comp φ))
    (Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).inv A
  rw [Rep.conjugateEquiv_indFunctorCompIso_inv] at key
  -- Read the resulting identity of morphisms on `a`, then rewrite the composite unit into the two
  -- generator maps and delete the restriction functors, which act as the identity on vectors.
  have key := congrArg (fun f => f.hom a) key
  simp only [Adjunction.comp_unit_app, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply] at key
  rw [Rep.resMap_hom_apply, Rep.resMap_hom_apply,
    Rep.indResAdjunction_unit_app_hom_apply, Rep.indResAdjunction_unit_app_hom_apply,
    Rep.indResAdjunction_unit_app_hom_apply, Rep.resFunctorCompIso_hom_app_apply] at key
  exact key.symm

/-- A morphism out of an induced representation is the `κ⁻¹`-translate of its value at the group
coordinate `1`: it sends `⟦κ ⊗ₜ b⟧` to `Y.ρ κ⁻¹` of its value on `⟦1 ⊗ₜ b⟧`. Together with
`TauCeti.indV_ind_hom_ext` this is what lets a formula at the coordinate `1` determine a
morphism out of an induced representation. -/
lemma Rep.ind_hom_apply_mk {J : Type y} [Group J] (σ : J →* K) {B : Rep.{z} k J}
    {Y : Rep.{max u x z} k K} (f : Rep.ind σ B ⟶ Y) (κ : K) (b : B) :
    f.hom (Representation.IndV.mk σ B.ρ κ b) =
      Y.ρ κ⁻¹ (f.hom (Representation.IndV.mk σ B.ρ 1 b)) := by
  have hsrc : Representation.IndV.mk σ B.ρ κ b =
      (Rep.ind σ B).ρ κ⁻¹ (Representation.IndV.mk σ B.ρ 1 b) := by
    simp
  rw [hsrc, Rep.hom_comm_apply]

/-- Two morphisms of `K`-representations out of a twice-induced representation agree as soon as
they agree on the elements `⟦1 ⊗ₜ ⟦1 ⊗ₜ a⟧⟧`. This is the `Rep`-morphism companion of
`TauCeti.indV_ind_hom_ext`: equivariance removes the outer group coordinate from its
hypothesis. -/
lemma Rep.ind_ind_hom_ext (φ : G →* H) (ψ : H →* K) (A : Rep.{max u v w x z} k G)
    {B : Rep.{max u v w x z} k K}
    {f g : (Rep.indFunctor.{max u v w x z} k φ ⋙
      Rep.indFunctor.{max u v w x z} k ψ).obj A ⟶ B}
    (hfg : ∀ a : A,
      f.hom (Representation.IndV.mk ψ (Rep.ind φ A).ρ 1
          (Representation.IndV.mk φ A.ρ 1 a)) =
        g.hom (Representation.IndV.mk ψ (Rep.ind φ A).ρ 1
          (Representation.IndV.mk φ A.ρ 1 a))) :
    f = g := by
  refine Rep.hom_ext (Representation.IntertwiningMap.ext
    (indV_ind_hom_ext φ ψ A.ρ fun κ a => ?_))
  rw [Representation.IntertwiningMap.toLinearMap_apply,
    Representation.IntertwiningMap.toLinearMap_apply,
    Rep.ind_hom_apply_mk ψ (B := Rep.ind φ A) f κ _,
    Rep.ind_hom_apply_mk ψ (B := Rep.ind φ A) g κ _, hfg]

/-- **Induction in stages on representatives, backwards**: the inverse of the induction-in-stages
isomorphism sends `⟦κ ⊗ₜ a⟧` to `⟦κ ⊗ₜ ⟦1 ⊗ₜ a⟧⟧`. Tagged `@[simp↓]` rather than `@[simp]` because
`simp` unfolds the reducible `Representation.IndV.mk` in the left-hand side. -/
@[simp↓]
lemma Rep.indFunctorCompIso_inv_app_hom_apply_mk (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x z} k G) (κ : K) (a : A) :
    ((Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).inv.app A).hom
        (Representation.IndV.mk (ψ.comp φ) A.ρ κ a) =
      Representation.IndV.mk ψ (Rep.ind φ A).ρ κ (Representation.IndV.mk φ A.ρ 1 a) := by
  rw [Rep.ind_hom_apply_mk (ψ.comp φ) (B := A)
    ((Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).inv.app A) κ a,
    Rep.indFunctorCompIso_inv_app_hom_apply_mk_one]
  simp

/-- **Induction in stages on representatives**: the induction-in-stages isomorphism sends
`⟦κ ⊗ₜ ⟦h ⊗ₜ a⟧⟧` to `⟦ψ(h) κ ⊗ₜ a⟧`. This is the explicit formula the character and Mackey
computations consume, in place of the abstract adjoint comparison. Tagged `@[simp↓]` for the same
reason as `TauCeti.Rep.indFunctorCompIso_inv_app_hom_apply_mk`. -/
@[simp↓]
lemma Rep.indFunctorCompIso_hom_app_hom_apply_mk_mk (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x z} k G) (h : H) (κ : K) (a : A) :
    ((Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).hom.app A).hom
        (Representation.IndV.mk ψ (Rep.ind φ A).ρ κ (Representation.IndV.mk φ A.ρ h a)) =
      Representation.IndV.mk (ψ.comp φ) A.ρ (ψ h * κ) a := by
  have hinv := Rep.indFunctorCompIso_inv_app_hom_apply_mk φ ψ A (ψ h * κ) a
  rw [← indV_mk_ind_mk φ ψ A.ρ h κ a] at hinv
  rw [← hinv, ← Rep.comp_apply, (Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).inv_hom_id_app,
    Rep.id_apply]

/-- **The induction-in-stages isomorphism is determined by its values on the generators.** A
morphism of `K`-representations `Ind_ψ (Ind_φ A) ⟶ Ind_{ψφ} A` sending `⟦1 ⊗ₜ ⟦1 ⊗ₜ a⟧⟧` to
`⟦1 ⊗ₜ a⟧` for every `a : A` is the induction-in-stages isomorphism. This is how a comparison map
built by hand is identified with the adjoint one produced by `TauCeti.Rep.indFunctorCompIso`. -/
lemma Rep.eq_indFunctorCompIso_hom_app (φ : G →* H) (ψ : H →* K) (A : Rep.{max u v w x z} k G)
    {f : (Rep.indFunctor.{max u v w x z} k φ ⋙
        Rep.indFunctor.{max u v w x z} k ψ).obj A ⟶
      (Rep.indFunctor.{max u v w x z} k (ψ.comp φ)).obj A}
    (hf : ∀ a : A, f.hom (Representation.IndV.mk ψ (Rep.ind φ A).ρ 1
        (Representation.IndV.mk φ A.ρ 1 a)) = Representation.IndV.mk (ψ.comp φ) A.ρ 1 a) :
    f = (Rep.indFunctorCompIso.{u, v, w, x, z} φ ψ).hom.app A := by
  refine Rep.ind_ind_hom_ext φ ψ A fun a => ?_
  rw [hf, Rep.indFunctorCompIso_hom_app_hom_apply_mk_mk φ ψ A 1 1 a, map_one, one_mul]

/-- **Induction along an isomorphism is restriction along its inverse.** For `e : G ≃* H`,
`Ind_e ≅ Res_{e⁻¹}` as functors `Rep k G ⥤ Rep k H`: both are left adjoint to `Res_e`, which is an
equivalence (`MulEquiv.resFunctorEquiv`). -/
noncomputable def Rep.indFunctorMulEquivIso (e : G ≃* H) :
    Rep.indFunctor.{max u v w z} k e.toMonoidHom ≅
      Rep.resFunctor.{max u v w z} e.symm.toMonoidHom :=
  (Rep.indResAdjunction.{max u v w z} k e.toMonoidHom).leftAdjointUniq
      ((MulEquiv.resFunctorEquiv e).symm.toAdjunction.ofNatIsoRight
        (eqToIso (MulEquiv.resFunctorEquiv_functor e))) ≪≫
    eqToIso (MulEquiv.resFunctorEquiv_inverse e)

/-- **Induction along an isomorphism on generators**: the isomorphism
`TauCeti.Rep.indFunctorMulEquivIso` sends the generator `⟦1 ⊗ₜ a⟧` to `a`. This is
`Adjunction.unit_leftAdjointUniq_hom_app` read on `a`: the unit of the induction--restriction
adjunction is the generator map `a ↦ ⟦1 ⊗ₜ a⟧`, and the unit of the adjunction coming from the
restriction equivalence is the identity (`MulEquiv.resFunctorEquiv_counitIso`). -/
lemma Rep.indFunctorMulEquivIso_hom_app_hom_apply_mk_one (e : G ≃* H)
    (A : Rep.{max u v w z} k G) (a : A) :
    ((Rep.indFunctorMulEquivIso.{u, v, w, z} e).hom.app A).hom
        (Representation.IndV.mk e.toMonoidHom A.ρ 1 a) = a := by
  have hid : e.symm.toMonoidHom.comp e.toMonoidHom = MonoidHom.id G :=
    MulEquiv.toMonoidHom_symm_comp_toMonoidHom e
  -- The unit of induction followed by `indFunctorMulEquivIso` is the `eqToHom` of the equality
  -- `A = Res_e (Res_{e⁻¹} A)` coming from `hid`.
  have key : (Rep.indResAdjunction.{max u v w z} k e.toMonoidHom).unit.app A ≫
      (Rep.resFunctor e.toMonoidHom).map ((Rep.indFunctorMulEquivIso.{u, v, w, z} e).hom.app A) =
        eqToHom (congrArg (Rep.res · A) hid).symm := by
    -- Split off the trailing `eqToIso` and evaluate the uniqueness isomorphism of left adjoints
    -- against the units with `Adjunction.unit_leftAdjointUniq_hom_app`.
    rw [Rep.indFunctorMulEquivIso, Iso.trans_hom, NatTrans.comp_app, eqToIso.hom,
      eqToHom_app, Functor.map_comp, eqToHom_map, ← Category.assoc,
      Adjunction.unit_leftAdjointUniq_hom_app]
    -- The remaining unit is the counit of `MulEquiv.resFunctorEquiv`, transported along
    -- `MulEquiv.resFunctorEquiv_functor`. Both are `eqToHom`s, which compose to a single one.
    simp only [Adjunction.ofNatIsoRight, Equivalence.toAdjunction_unit, Equivalence.symm_unit,
      Equivalence.counitInv, MulEquiv.resFunctorEquiv_counitIso, NatTrans.comp_app,
      Functor.whiskerLeft_app, eqToIso.hom, eqToIso.inv, eqToHom_app, eqToHom_trans]
  -- Read the identity of morphisms on `a`; the unit of induction is the generator map.
  have key := congrArg (fun f => f.hom a) key
  simp only [Rep.hom_comp, Representation.IntertwiningMap.comp_apply] at key
  rw [Rep.resMap_hom_apply, Rep.indResAdjunction_unit_app_hom_apply] at key
  rw [key]
  -- Transport along restriction by a homomorphism equal to the identity is the identity on vectors.
  have transport : ∀ (f : G →* G) (hf : f = MonoidHom.id G),
      (eqToHom (congrArg (Rep.res · A) hf).symm).hom a = a := by
    rintro f rfl
    rfl
  exact transport _ hid

-- The subgroup inclusions agree pointwise, but their composite homomorphisms are semireducible.
-- Keep the categorical transport explicit and give its action on a generator its own equation.
private noncomputable def Rep.indFunctorSubgroupOfCompEqIso {S T : Subgroup G} (h : S ≤ T) :
    Rep.indFunctor.{max u v z} k (T.subtype.comp (S.subgroupOf T).subtype) ≅
      Rep.indFunctor.{max u v z} k
        (S.subtype.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) :=
  eqToIso (congrArg (Rep.indFunctor.{max u v z} k)
    (show T.subtype.comp (S.subgroupOf T).subtype =
      S.subtype.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom from rfl))

private lemma Rep.indFunctorSubgroupOfCompEqIso_hom_app_hom_apply_mk {S T : Subgroup G}
    (h : S ≤ T) (A : Rep.{max u v z} k (S.subgroupOf T)) (g : G) (a : A) :
    ((Rep.indFunctorSubgroupOfCompEqIso.{u, v, z} h).hom.app A).hom
        (Representation.IndV.mk (T.subtype.comp (S.subgroupOf T).subtype) A.ρ g a) =
      Representation.IndV.mk
        (S.subtype.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) A.ρ g a := by
  rfl

/-- **Induction in stages through an intermediate subgroup.** For subgroups `S ≤ T` of `G`,
inducing a representation of `S`, viewed as the subgroup `S.subgroupOf T` of `T`, first to `T`
and then to `G` is inducing it from `S` to `G` directly. The identification of `S.subgroupOf T`
with `S` is `Subgroup.subgroupOfEquivOfLe`. -/
noncomputable def Rep.indFunctorSubgroupOfIso {S T : Subgroup G} (h : S ≤ T) :
    Rep.indFunctor.{max u v z} k (S.subgroupOf T).subtype ⋙
        Rep.indFunctor.{max u v z} k T.subtype ≅
      Rep.resFunctor.{max u v z} (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom ⋙
        Rep.indFunctor.{max u v z} k S.subtype :=
  Rep.indFunctorCompIso.{u, v, v, v, z} (S.subgroupOf T).subtype T.subtype ≪≫
    Rep.indFunctorSubgroupOfCompEqIso.{u, v, z} h ≪≫
    (Rep.indFunctorCompIso.{u, v, v, v, z}
      (Subgroup.subgroupOfEquivOfLe h).toMonoidHom S.subtype).symm ≪≫
    Functor.isoWhiskerRight
      (Rep.indFunctorMulEquivIso.{u, v, v, z} (Subgroup.subgroupOfEquivOfLe h))
      (Rep.indFunctor.{max u v z} k S.subtype)

-- Specialize the native induced-map rule to the last subgroup transport component.
-- Its source is an `indFunctor.obj`; the consumer uses the underlying `Representation.ind`.
@[simp↓]
private lemma Rep.indMap_subgroupOfEquivOfLe_hom_apply_mk_one {S T : Subgroup G}
    (h : S ≤ T) (A : Rep.{max u v z} k (S.subgroupOf T)) (g : G) (a : A) :
    (Rep.indMap S.subtype
        ((Rep.indFunctorMulEquivIso.{u, v, v, z}
          (Subgroup.subgroupOfEquivOfLe h)).hom.app A)).hom
        (Representation.IndV.mk S.subtype
          (Representation.ind (Subgroup.subgroupOfEquivOfLe h).toMonoidHom A.ρ) g
          (Representation.IndV.mk (Subgroup.subgroupOfEquivOfLe h).toMonoidHom A.ρ 1 a)) =
      Representation.IndV.mk S.subtype
        (Rep.res (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom A).ρ g a := by
  have generator := Rep.indMap_hom_mk S.subtype
    ((Rep.indFunctorMulEquivIso.{u, v, v, z} (Subgroup.subgroupOfEquivOfLe h)).hom.app A)
  simp only [Rep.indFunctor_obj] at generator
  rw [generator, Rep.indFunctorMulEquivIso_hom_app_hom_apply_mk_one]
  -- `Rep.res` is composition of actions, and the inverse subgroup identifications
  -- cancel; both coefficient maps therefore act as the identity on `a`.
  rfl

/-- Induction in stages through `S ≤ T ≤ G` sends the nested generator with group coordinates
`g` and `t` to the generator with coordinate `t * g`. -/
@[simp↓]
lemma Rep.indFunctorSubgroupOfIso_hom_app_hom_apply_mk_mk {S T : Subgroup G} (h : S ≤ T)
    (A : Rep.{max u v z} k (S.subgroupOf T)) (t : T) (g : G) (a : A) :
    ((Rep.indFunctorSubgroupOfIso.{u, v, z} h).hom.app A).hom
        (Representation.IndV.mk T.subtype (Rep.ind (S.subgroupOf T).subtype A).ρ g
          (Representation.IndV.mk (S.subgroupOf T).subtype A.ρ t a)) =
      Representation.IndV.mk S.subtype
        (Rep.res (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom A).ρ ((t : G) * g) a := by
  simp only [Rep.indFunctorSubgroupOfIso, Iso.trans_hom, NatTrans.comp_app,
    Rep.hom_comp, Representation.IntertwiningMap.comp_apply, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.whiskerRight_app, Rep.indFunctor_map]
  rw [Rep.indFunctorCompIso_hom_app_hom_apply_mk_mk]
  rw [Rep.indFunctorSubgroupOfCompEqIso_hom_app_hom_apply_mk]
  rw [Rep.indFunctorCompIso_inv_app_hom_apply_mk]
  simp only [Rep.indFunctor_obj]
  exact Rep.indMap_subgroupOfEquivOfLe_hom_apply_mk_one.{u, v, z} h A ((t : G) * g) a

/-- The inverse of induction in stages through `S ≤ T ≤ G` inserts the identity as the inner
group coordinate. -/
@[simp↓]
lemma Rep.indFunctorSubgroupOfIso_inv_app_hom_apply_mk {S T : Subgroup G} (h : S ≤ T)
    (A : Rep.{max u v z} k (S.subgroupOf T)) (g : G) (a : A) :
    ((Rep.indFunctorSubgroupOfIso.{u, v, z} h).inv.app A).hom
        (Representation.IndV.mk S.subtype
          (Rep.res (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom A).ρ g a) =
      Representation.IndV.mk T.subtype (Rep.ind (S.subgroupOf T).subtype A).ρ g
        (Representation.IndV.mk (S.subgroupOf T).subtype A.ρ 1 a) := by
  have heq := Rep.indFunctorSubgroupOfIso_hom_app_hom_apply_mk_mk h A 1 g a
  simp only [Subgroup.coe_one, one_mul] at heq
  rw [← heq, ← Rep.comp_apply,
    (Rep.indFunctorSubgroupOfIso.{u, v, z} h).hom_inv_id_app, Rep.id_apply]

end Induction

section Coinduction

variable [CommRing k] [Monoid G] [Monoid H] [Monoid K]

/-- Coinduction in stages: successive coinductions are naturally isomorphic to coinduction along
the composite homomorphism. -/
noncomputable def Rep.coindFunctorCompIso (φ : G →* H) (ψ : H →* K) :
    Rep.coindFunctor.{max u v w x} k φ ⋙
      Rep.coindFunctor.{max u v w x} k ψ ≅
        Rep.coindFunctor.{max u v w x} k (ψ.comp φ) := by
  let adjφ := Rep.resCoindAdjunction.{max u v w x} k φ
  let adjψ := Rep.resCoindAdjunction.{max u v w x} k ψ
  let adjφψ := adjψ.comp adjφ
  let adjψφ := Rep.resCoindAdjunction.{max u v w x} k (ψ.comp φ)
  exact conjugateIsoEquiv adjφψ adjψφ (Rep.resFunctorCompIso.{u, v, w, x, 0} φ ψ).symm

/-- The coinduction-in-stages isomorphism is characterized by the inverse
restriction-composition isomorphism under the inverse adjunction equivalence. -/
@[simp]
lemma Rep.conjugateEquiv_symm_coindFunctorCompIso_hom (φ : G →* H) (ψ : H →* K) : ((conjugateEquiv
      ((Rep.resCoindAdjunction.{max u v w x} k ψ).comp
        (Rep.resCoindAdjunction.{max u v w x} k φ))
      (Rep.resCoindAdjunction.{max u v w x} k (ψ.comp φ))).symm
      (Rep.coindFunctorCompIso φ ψ).hom) = (Rep.resFunctorCompIso.{u, v, w, x, 0} φ ψ).inv := by
  unfold Rep.coindFunctorCompIso
  exact Equiv.symm_apply_apply _ _

/-- The coinduction-in-stages isomorphism evaluated at `1`: it reads off the value of a doubly
coinduced function at the pair `(1, 1)`. This is the adjunction identity
`conjugateEquiv_counit_symm` read on elements, the dual of
`TauCeti.Rep.indFunctorCompIso_inv_app_hom_apply_mk_one`. -/
private lemma Rep.coindFunctorCompIso_hom_app_hom_apply_coe_one (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x} k G) (F : Rep.coind ψ (Rep.coind φ A)) :
    (((Rep.coindFunctorCompIso φ ψ).hom.app A).hom F).val 1 = (F.val 1).val 1 := by
  have key := conjugateEquiv_counit_symm
    ((Rep.resCoindAdjunction.{max u v w x} k ψ).comp
      (Rep.resCoindAdjunction.{max u v w x} k φ))
    (Rep.resCoindAdjunction.{max u v w x} k (ψ.comp φ))
    (Rep.coindFunctorCompIso φ ψ).hom A
  rw [Rep.conjugateEquiv_symm_coindFunctorCompIso_hom] at key
  -- Read the resulting identity of morphisms on `F`, then rewrite the composite counit into the
  -- two evaluations at `1` and delete the restriction functors, which act as the identity.
  have key := congrArg (fun f : _ ⟶ A => f.hom F) key
  simp only [Adjunction.comp_counit_app, Rep.hom_comp,
    Representation.IntertwiningMap.comp_apply] at key
  rw [Rep.resMap_hom_apply, Rep.resMap_hom_apply,
    Rep.resCoindAdjunction_counit_app_hom_apply, Rep.resCoindAdjunction_counit_app_hom_apply,
    Rep.resCoindAdjunction_counit_app_hom_apply, Rep.resFunctorCompIso_inv_app_apply] at key
  exact key

/-- **Coinduction in stages on functions**: the coinduction-in-stages isomorphism sends an
`H`-equivariant function `F : K → coind φ A`, whose values are themselves the `G`-equivariant
functions `H → A`, to `κ ↦ F κ 1`. This is the dual of
`TauCeti.Rep.indFunctorCompIso_hom_app_hom_apply_mk_mk`, and is obtained from its value at `1` by
`K`-equivariance. Tagged `@[simp↓]` rather than `@[simp]` because `simp` rewrites the source and
target of the isomorphism component in the left-hand side. -/
@[simp↓]
lemma Rep.coindFunctorCompIso_hom_app_hom_apply_coe_apply (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x} k G) (F : Rep.coind ψ (Rep.coind φ A)) (κ : K) :
    (((Rep.coindFunctorCompIso φ ψ).hom.app A).hom F).val κ = (F.val κ).val 1 := by
  have hcomm := Rep.hom_comm_apply ((Rep.coindFunctorCompIso φ ψ).hom.app A) κ F
  have h1 := Rep.coindFunctorCompIso_hom_app_hom_apply_coe_one φ ψ A
    (((Rep.coindFunctor.{max u v w x} k φ ⋙
      Rep.coindFunctor.{max u v w x} k ψ).obj A).ρ κ F)
  rw [hcomm] at h1
  simp only [Functor.comp_obj, Rep.coindFunctor_obj, Rep.of_ρ] at h1
  rw [Representation.coind_apply_coe_apply, Representation.coind_apply_coe_apply] at h1
  simpa using h1

/-- **Coinduction in stages on functions, backwards**: the inverse of the coinduction-in-stages
isomorphism turns a `G`-equivariant function `f : K → A` into `κ ↦ (h ↦ f (ψ(h) κ))`, the dual of
`TauCeti.Rep.indFunctorCompIso_inv_app_hom_apply_mk`. Tagged `@[simp↓]` for the same reason as
`TauCeti.Rep.coindFunctorCompIso_hom_app_hom_apply_coe_apply`. -/
@[simp↓]
lemma Rep.coindFunctorCompIso_inv_app_hom_apply_coe_apply_coe_apply (φ : G →* H) (ψ : H →* K)
    (A : Rep.{max u v w x} k G) (f : Rep.coind (ψ.comp φ) A) (κ : K) (h : H) :
    ((((Rep.coindFunctorCompIso φ ψ).inv.app A).hom f).val κ).val h = f.val (ψ h * κ) := by
  have hfF : ((Rep.coindFunctorCompIso φ ψ).hom.app A).hom
      (((Rep.coindFunctorCompIso φ ψ).inv.app A).hom f) = f := by
    rw [← Rep.comp_apply, (Rep.coindFunctorCompIso φ ψ).inv_hom_id_app, Rep.id_apply]
  have hhom : ∀ κ' : K, ((((Rep.coindFunctorCompIso φ ψ).inv.app A).hom f).val κ').val 1 = f.val κ'
      :=
    fun κ' => (Rep.coindFunctorCompIso_hom_app_hom_apply_coe_apply φ ψ A _ κ').symm.trans
      (congrArg (fun y : Rep.coind (ψ.comp φ) A => y.val κ') hfF)
  have hmem := (((Rep.coindFunctorCompIso φ ψ).inv.app A).hom f).property h κ
  simp only [Rep.coindFunctor_obj, Rep.of_ρ] at hmem
  have hx : f.val (ψ h * κ) = ((((Rep.coindFunctorCompIso φ ψ).inv.app A).hom f).val κ).val (1 * h)
      := by
    rw [← hhom (ψ h * κ), hmem, Representation.coind_apply_coe_apply]
  rw [hx, one_mul]

end Coinduction

end TauCeti

/-! ### Induction from the whole group -/

namespace Representation

open CategoryTheory

universe u v

variable {k : Type u} {G : Type v} {V : Type (max u v)} [CommRing k] [Group G] [AddCommGroup V]
  [Module k V]

/-- **Induction from the whole group undoes restriction to it.** The representation of `G` induced
from `⊤` by the restriction of `ρ` to `⊤` is equivalent to `ρ`; it sends `⟦g ⊗ₜ v⟧` to `ρ g⁻¹ v`
(`Representation.indTopEquiv_apply_mk`). -/
noncomputable def indTopEquiv (ρ : Representation k G V) :
    (ind (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype)).Equiv ρ :=
  -- Induction along the isomorphism `Subgroup.topEquiv` is restriction along its inverse
  -- (`TauCeti.Rep.indFunctorMulEquivIso`). The stated target `ρ` is the restriction of
  -- `ρ.comp (⊤ : Subgroup G).subtype` along `Subgroup.topEquiv.symm` by definition: the composite
  -- `g ↦ ρ ((Subgroup.topEquiv.symm g : ⊤) : G)` unfolds to `g ↦ ρ g`.
  equivOfIso ((TauCeti.Rep.indFunctorMulEquivIso.{u, v, v, 0} (k := k)
    (Subgroup.topEquiv (G := G))).app
    (Rep.of (ρ.comp (⊤ : Subgroup G).subtype)))

/-- `Representation.indTopEquiv` sends the generator `⟦1 ⊗ₜ v⟧` to `v`: the case
`e = Subgroup.topEquiv` of `TauCeti.Rep.indFunctorMulEquivIso_hom_app_hom_apply_mk_one`. -/
private lemma indTopEquiv_apply_mk_one (ρ : Representation k G V) (v : V) :
    indTopEquiv ρ (IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) 1 v) =
      v :=
  -- `indTopEquiv ρ` applies the component of `indFunctorMulEquivIso` (`equivOfIso_toFun`), and
  -- `Subgroup.topEquiv.toMonoidHom` is `(⊤ : Subgroup G).subtype` by definition.
  TauCeti.Rep.indFunctorMulEquivIso_hom_app_hom_apply_mk_one Subgroup.topEquiv
    (Rep.of (ρ.comp (⊤ : Subgroup G).subtype)) v

-- Pre-order simplification evaluates the map before `simp` unfolds `Representation.IndV.mk`.
/-- **`Representation.indTopEquiv` on generators**: it sends `⟦g ⊗ₜ v⟧` to `ρ g⁻¹ v`. -/
@[simp↓]
lemma indTopEquiv_apply_mk (ρ : Representation k G V) (g : G) (v : V) :
    indTopEquiv ρ (IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) g v) =
      ρ g⁻¹ v := by
  have hg : IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) g v =
      ind (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) g⁻¹
        (IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) 1 v) := by
    rw [ind_mk, one_mul, inv_inv]
  rw [hg]
  refine (IntertwiningMap.isIntertwining _ _ (indTopEquiv ρ).toIntertwiningMap g⁻¹ _).trans ?_
  exact congrArg (ρ g⁻¹) (indTopEquiv_apply_mk_one ρ v)

/-- **The inverse of `Representation.indTopEquiv`** sends `v` to the generator `⟦1 ⊗ₜ v⟧`. -/
@[simp]
lemma indTopEquiv_symm_apply (ρ : Representation k G V) (v : V) :
    (indTopEquiv ρ).symm v =
      IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) 1 v := by
  have h := (indTopEquiv ρ).symm_apply_apply
    (IndV.mk (⊤ : Subgroup G).subtype (ρ.comp (⊤ : Subgroup G).subtype) 1 v)
  rwa [indTopEquiv_apply_mk_one] at h

end Representation
