/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.BaseChange
public import TauCeti.Algebra.AlgebraicGroup.Pinning.Root.Model.Faithful
public import TauCeti.RepresentationTheory.Langlands.LGroup.BaseChange
public import TauCeti.RepresentationTheory.Langlands.LGroup.ChangeOfPinning
import TauCeti.Algebra.AlgebraicGroup.CommHopfAlgCat.Points.Iso
import TauCeti.GroupTheory.SemidirectProduct.InlConjClasses

/-!
# L-groups of pinned groups over different base rings

Let `R` be a ring with connected spectrum and `S` an `R`-algebra which is a domain of characteristic
zero. Let `G` be a pinned group over `R` and `G'` a pinned group over `S`, and let a group `Γ` act
on both by pinned automorphisms. Suppose that `G_S ≅ G'` is an isomorphism which is pinned
over an equivalence `g` of root data, and that `g` matches the two actions on the based root data.
Then the L-groups `G(A) ⋊ Γ` and `G'(A) ⋊ Γ` are isomorphic for every `S`-algebra `A`, over `Γ` and
compatibly with the sections of `Γ`. The isomorphism depends only on `g`. The ranks of the two
pinnings need not be the same term, so `G` and `G'` can be dual groups of two different root data.
This is why `G_S ≅ G'` is pinned in the sense of `TauCeti.SplitMaximalTorus.RootModel.IsPinnedHom`.

Together with the map `R → S` on coefficients this gives a homomorphism
`G(R) ⋊ Γ → G'(S) ⋊ Γ`. It compares, for example, the L-groups attached to dual groups over `ℂ` and
over an algebraic closure of `ℚ_ℓ`, along an isomorphism of these fields. The two dual groups are
chosen separately, and neither is required to come from a group over `ℤ`.

For two pinned groups over the same ring see `TauCeti.Langlands.LGroup.changeOfPinning`, and for the
base change `G_S` itself, without pinnings, see `TauCeti.Langlands.LGroup.baseChange`.

## Main definitions

* `TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquiv`: the isomorphism `G(A) ⋊ Γ ≅ G'(A) ⋊ Γ`, and
  `TauCeti.Langlands.LGroup.pinnedBaseChangeContinuousMulEquiv`: the same for topological groups.
* `TauCeti.Langlands.LGroup.pinnedBaseChange`: the homomorphism `G(R) ⋊ Γ → G'(S) ⋊ Γ`.
* `TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquivOfBijective`: along an isomorphism `R → S`, the
  homomorphism `pinnedBaseChange` as an isomorphism over `Γ`. The isomorphism `R → S` need not be
  continuous.

## Main results

* `TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquiv_eq`: the isomorphism depends only on `g`.
* `TauCeti.Langlands.LGroup.pinnedBaseChange_inl_torusPoints`: the formula on the maximal tori.
* `TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquiv_trans` and
  `TauCeti.Langlands.LGroup.pinnedBaseChange_comp`: the maps compose along towers `R → S → S'` of
  base rings, where `S'` is a domain of characteristic zero too.
* `TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquiv_self` and
  `TauCeti.Langlands.LGroup.pinnedBaseChange_self`: for `S = R`, `G' = G` and the identity of the
  root data, the maps are the identity. More generally, for `S = R` the isomorphism is a change of
  pinning (`TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquiv_eq_changeOfPinning`).
* `TauCeti.Langlands.LGroup.exists_conj_inl_pinnedBaseChange_iff`: if `R → S` is an isomorphism, the
  homomorphism identifies conjugacy under `G(R)` with conjugacy under `G'(S)`.
* `TauCeti.Langlands.LGroup.isSemisimple_pinnedBaseChange_iff`: over fields of characteristic zero,
  an element is semisimple exactly when its image is.

## References

* A. Borel, *Automorphic L-functions*, §2.
* K. Buzzard and T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §2.1 and §3.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.SplitMaximalTorus
  TauCeti.SplitMaximalTorus.RootModel

namespace TauCeti.Langlands.LGroup

universe u

variable {ι X Y ι' X' Y' ι'' X'' Y'' : Type*} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup X']
  [AddCommGroup Y'] [AddCommGroup X''] [AddCommGroup Y''] {P : RootDatum ι X Y}
  {P' : RootDatum ι' X' Y'} {P'' : RootDatum ι'' X'' Y''} {b : P.Base} {b' : P'.Base}
  {b'' : P''.Base} {g : P.Equiv P'} {g' : P'.Equiv P''} {r r' r'' : ℕ} {Γ : Type*} [Group Γ]
  {a : Γ →* b.basedAut} {a' : Γ →* b'.basedAut} {a'' : Γ →* b''.basedAut}
  {R S S' : Type u} [CommRing R] [ConnectedSpace (PrimeSpectrum R)]
  [CommRing S] [IsDomain S] [CharZero S] [Algebra R S]
  {H : _root_.CommHopfAlgCat.{u} R} [Algebra.Smooth R H]
  {H' : _root_.CommHopfAlgCat.{u} S} [Algebra.Smooth S H']
  {p : Pinning R H r} {p' : Pinning S H' r'}
  {M : p.torus.RootModel p.borel b} {M' : p'.torus.RootModel p'.borel b'}
  {e : CommHopfAlgCat.baseChange (K := S) H ≅ H'}
  (he : (M.baseChange S).IsPinnedHom M' g.toHom e.hom)
  (L : M.PinnedAction a) (L' : M'.PinnedAction a')
  (ha : ∀ γ, (a' γ : P'.Aut) = g.autCongr (a γ : P.Aut))

include he ha in
/-- A pinned isomorphism `G_S ≅ G'` over an equivalence `g` which matches the two actions of `Γ` on
the root data is equivariant. This is the form in which `TauCeti.Langlands.LGroup.congr` uses it. -/
theorem baseChangeAction_coordinate_hom_comp (γ : Γ) :
    (baseChangeAction S L.coordinate γ).asIso.hom ≫ e.hom =
      e.hom ≫ (L'.coordinate (MulEquiv.refl Γ γ)).asIso.hom := by
  rw [MulEquiv.refl_apply, he.baseChangeAction_coordinate_hom_comp L L'
    (by rw [ha γ, RootPairing.Equiv.autCongr_toHom_comp])]

section Algebra

variable (A : Type*) [CommRing A] [Algebra R A] [Algebra S A] [IsScalarTower R S A]

/-- **L-groups of pinned groups over two base rings.** Let `G` be a pinned group over `R` and `G'`
one over an `R`-algebra `S` which is a domain of characteristic zero. Let `G_S ≅ G'` be pinned over
an equivalence `g` of root data which matches the actions of `Γ`. This is the isomorphism
`G(A) ⋊ Γ ≅ G'(A) ⋊ Γ` for an `S`-algebra `A`. -/
def pinnedBaseChangeMulEquiv : LGroup L.coordinate A ≃* LGroup L'.coordinate A :=
  (baseChangeMulEquiv L.coordinate S A).trans
    (congr e (.refl Γ) (baseChangeAction_coordinate_hom_comp he L L' ha) A)

/-- The isomorphism is the one between the L-groups of `G` and `G_S`, followed by the one given by
`G_S ≅ G'`. -/
theorem pinnedBaseChangeMulEquiv_def :
    pinnedBaseChangeMulEquiv he L L' ha A =
      (baseChangeMulEquiv L.coordinate S A).trans
        (congr e (.refl Γ) (baseChangeAction_coordinate_hom_comp he L L' ha) A) :=
  (rfl)

@[simp]
theorem pinnedBaseChangeMulEquiv_left (x : LGroup L.coordinate A) :
    (pinnedBaseChangeMulEquiv he L L' ha A x).left =
      BialgHom.mapDomain e.inv.hom (AlgHom.baseChangePointsMulEquiv (K := S) x.left) := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.trans_apply, congr_left, baseChangeMulEquiv_left]

/-- The isomorphism lies over `Γ`. -/
@[simp]
theorem pinnedBaseChangeMulEquiv_right (x : LGroup L.coordinate A) :
    (pinnedBaseChangeMulEquiv he L L' ha A x).right = x.right := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.trans_apply, congr_right, baseChangeMulEquiv_right,
    MulEquiv.refl_apply]

@[simp]
theorem pinnedBaseChangeMulEquiv_inl (x : WithConv (H →ₐ[R] A)) :
    pinnedBaseChangeMulEquiv he L L' ha A (inl x) =
      inl (BialgHom.mapDomain e.inv.hom (AlgHom.baseChangePointsMulEquiv (K := S) x)) := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.trans_apply, baseChangeMulEquiv_inl, congr_inl]

/-- The isomorphism preserves the section of `Γ`. -/
@[simp]
theorem pinnedBaseChangeMulEquiv_inr (γ : Γ) :
    pinnedBaseChangeMulEquiv he L L' ha A (inr γ) = inr γ := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.trans_apply, baseChangeMulEquiv_inr, congr_inr,
    MulEquiv.refl_apply]

@[simp]
theorem pinnedBaseChangeMulEquiv_symm_left (y : LGroup L'.coordinate A) :
    ((pinnedBaseChangeMulEquiv he L L' ha A).symm y).left =
      (AlgHom.baseChangePointsMulEquiv (K := S)).symm (BialgHom.mapDomain e.hom.hom y.left) := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.symm_trans_apply, baseChangeMulEquiv_symm_left,
    congr_symm, congr_left, Iso.symm_inv]

@[simp]
theorem pinnedBaseChangeMulEquiv_symm_right (y : LGroup L'.coordinate A) :
    ((pinnedBaseChangeMulEquiv he L L' ha A).symm y).right = y.right := by
  rw [← pinnedBaseChangeMulEquiv_right he L L' ha A, MulEquiv.apply_symm_apply]

@[simp]
theorem pinnedBaseChangeMulEquiv_symm_inl (y : WithConv (H' →ₐ[S] A)) :
    (pinnedBaseChangeMulEquiv he L L' ha A).symm (inl y) =
      inl ((AlgHom.baseChangePointsMulEquiv (K := S)).symm (BialgHom.mapDomain e.hom.hom y)) :=
  SemidirectProduct.ext (by simp) (by simp)

@[simp]
theorem pinnedBaseChangeMulEquiv_symm_inr (γ : Γ) :
    (pinnedBaseChangeMulEquiv he L L' ha A).symm (inr γ) = inr γ := by
  rw [MulEquiv.symm_apply_eq, pinnedBaseChangeMulEquiv_inr]

/-- The inverse isomorphism takes the point of `t : X' → Aˣ` to the point of `t ∘ g`. -/
@[simp↓]
theorem pinnedBaseChangeMulEquiv_symm_inl_torusPoints (t : Multiplicative X' →* Aˣ) :
    (pinnedBaseChangeMulEquiv he L L' ha A).symm (inl (M'.torusPoints t)) =
      inl (M.torusPoints (t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative)) := by
  rw [pinnedBaseChangeMulEquiv_symm_inl, he.mapDomain_torusPoints, M.baseChange_torusPoints S,
    MulEquiv.symm_apply_apply, ← RootPairing.Equiv.coe_weightEquiv]

/-- **The isomorphism on the tori.** The point of `t : X → Aˣ` goes to the point of
`t ∘ g⁻¹ : X' → Aˣ`. -/
@[simp↓]
theorem pinnedBaseChangeMulEquiv_inl_torusPoints (t : Multiplicative X →* Aˣ) :
    pinnedBaseChangeMulEquiv he L L' ha A (inl (M.torusPoints t)) =
      inl (M'.torusPoints (t.comp g.weightEquiv.symm.toAddMonoidHom.toMultiplicative)) := by
  rw [← MulEquiv.eq_symm_apply, pinnedBaseChangeMulEquiv_symm_inl_torusPoints]
  exact congrArg (fun s ↦ inl (M.torusPoints s)) (MonoidHom.ext fun x ↦ by simp)

/-- The inverse cancels the isomorphism on `inl x`. Here `simp` must cancel first, because it would
otherwise evaluate the inner map. -/
@[simp↓]
theorem pinnedBaseChangeMulEquiv_symm_apply_apply_inl (x : WithConv (H →ₐ[R] A)) :
    (pinnedBaseChangeMulEquiv he L L' ha A).symm (pinnedBaseChangeMulEquiv he L L' ha A (inl x)) =
      inl x :=
  MulEquiv.symm_apply_apply ..

/-- The isomorphism cancels its inverse on `inl y`, before `simp` evaluates the inverse. -/
@[simp↓]
theorem pinnedBaseChangeMulEquiv_apply_symm_apply_inl (y : WithConv (H' →ₐ[S] A)) :
    pinnedBaseChangeMulEquiv he L L' ha A ((pinnedBaseChangeMulEquiv he L L' ha A).symm (inl y)) =
      inl y :=
  MulEquiv.apply_symm_apply ..

/-- **The isomorphism depends only on the equivalence `g` of root data**, not on the choice of a
pinned isomorphism over `g`. -/
theorem pinnedBaseChangeMulEquiv_eq {f : CommHopfAlgCat.baseChange (K := S) H ≅ H'}
    (hf : (M.baseChange S).IsPinnedHom M' g.toHom f.hom) :
    pinnedBaseChangeMulEquiv he L L' ha A = pinnedBaseChangeMulEquiv hf L L' ha A := by
  obtain rfl := Iso.ext (he.eq hf)
  rfl

/-- The isomorphism is natural in the `S`-algebra `A`. -/
theorem mapValue_pinnedBaseChangeMulEquiv {B : Type*} [CommRing B] [Algebra R B] [Algebra S B]
    [IsScalarTower R S B] (f : A →ₐ[S] B) (x : LGroup L.coordinate A) :
    mapValue _ f (pinnedBaseChangeMulEquiv he L L' ha A x) =
      pinnedBaseChangeMulEquiv he L L' ha B (mapValue _ (f.restrictScalars R) x) := by
  rw [pinnedBaseChangeMulEquiv, pinnedBaseChangeMulEquiv, MulEquiv.trans_apply,
    MulEquiv.trans_apply, baseChangeMulEquiv_mapValue, mapValue_congr]

section Topology

variable [TopologicalSpace Γ] [TopologicalSpace A] [IsTopologicalSemiring A]

@[fun_prop]
theorem continuous_pinnedBaseChangeMulEquiv :
    Continuous (pinnedBaseChangeMulEquiv he L L' ha A) := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.coe_trans]
  exact (continuous_congr _ _ _ A continuous_id).comp (continuous_baseChangeMulEquiv _ S A)

@[fun_prop]
theorem continuous_pinnedBaseChangeMulEquiv_symm :
    Continuous (pinnedBaseChangeMulEquiv he L L' ha A).symm := by
  have h : ⇑(pinnedBaseChangeMulEquiv he L L' ha A).symm =
      (baseChangeMulEquiv L.coordinate S A).symm ∘
        (congr e (.refl Γ) (baseChangeAction_coordinate_hom_comp he L L' ha) A).symm :=
    funext fun y ↦ by
      rw [pinnedBaseChangeMulEquiv, MulEquiv.symm_trans_apply, Function.comp_apply]
  rw [h, congr_symm]
  exact (continuous_baseChangeMulEquiv_symm _ S A).comp (continuous_congr _ _ _ A continuous_id)

/-- The isomorphism `TauCeti.Langlands.LGroup.pinnedBaseChangeMulEquiv` of L-groups as an
isomorphism of topological groups, for a topological `S`-algebra `A`. -/
def pinnedBaseChangeContinuousMulEquiv : LGroup L.coordinate A ≃ₜ* LGroup L'.coordinate A where
  toMulEquiv := pinnedBaseChangeMulEquiv he L L' ha A
  continuous_toFun := continuous_pinnedBaseChangeMulEquiv he L L' ha A
  -- The field `invFun` of an equivalence is the function of its inverse by definition.
  continuous_invFun := continuous_pinnedBaseChangeMulEquiv_symm he L L' ha A

@[simp]
theorem coe_pinnedBaseChangeContinuousMulEquiv :
    (pinnedBaseChangeContinuousMulEquiv he L L' ha A : _ ≃* _) =
      pinnedBaseChangeMulEquiv he L L' ha A :=
  (rfl)

@[simp]
theorem pinnedBaseChangeContinuousMulEquiv_apply (x : LGroup L.coordinate A) :
    pinnedBaseChangeContinuousMulEquiv he L L' ha A x = pinnedBaseChangeMulEquiv he L L' ha A x :=
  (rfl)

@[simp]
theorem pinnedBaseChangeContinuousMulEquiv_symm_apply (y : LGroup L'.coordinate A) :
    (pinnedBaseChangeContinuousMulEquiv he L L' ha A).symm y =
      (pinnedBaseChangeMulEquiv he L L' ha A).symm y :=
  (rfl)

end Topology

end Algebra

section Hom

/-- **Extension of coefficients for L-groups of pinned groups**: the homomorphism
`G(R) ⋊ Γ → G'(S) ⋊ Γ` given by `R → S` and a pinned isomorphism `G_S ≅ G'`. -/
def pinnedBaseChange : LGroup L.coordinate R →* LGroup L'.coordinate S :=
  (pinnedBaseChangeMulEquiv he L L' ha S).toMonoidHom.comp
    (mapValue L.coordinate (Algebra.ofId R S))

theorem pinnedBaseChange_apply (x : LGroup L.coordinate R) :
    pinnedBaseChange he L L' ha x =
      pinnedBaseChangeMulEquiv he L L' ha S (mapValue L.coordinate (Algebra.ofId R S) x) :=
  (rfl)

/-- Extension of coefficients is the base change of the L-group of `G` to `S`, followed by the
isomorphism given by `G_S ≅ G'`. -/
theorem pinnedBaseChange_eq_congr_comp_baseChange :
    ⇑(pinnedBaseChange he L L' ha) =
      congr e (.refl Γ) (baseChangeAction_coordinate_hom_comp he L L' ha) S ∘
        baseChange L.coordinate S :=
  funext fun x ↦ by
    rw [pinnedBaseChange_apply, pinnedBaseChangeMulEquiv, MulEquiv.trans_apply,
      Function.comp_apply, baseChange_apply]

@[simp]
theorem pinnedBaseChange_left (x : LGroup L.coordinate R) :
    (pinnedBaseChange he L L' ha x).left =
      BialgHom.mapDomain e.inv.hom (AlgHom.pointsBaseChange S x.left) := by
  rw [pinnedBaseChange_apply, pinnedBaseChangeMulEquiv_left, mapValue_left,
    AlgHom.pointsBaseChange_def, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]

/-- Extension of coefficients lies over `Γ`. -/
@[simp]
theorem pinnedBaseChange_right (x : LGroup L.coordinate R) :
    (pinnedBaseChange he L L' ha x).right = x.right := by
  rw [pinnedBaseChange_apply, pinnedBaseChangeMulEquiv_right, mapValue_right]

@[simp]
theorem pinnedBaseChange_inl (x : WithConv (H →ₐ[R] R)) :
    pinnedBaseChange he L L' ha (inl x) =
      inl (BialgHom.mapDomain e.inv.hom (AlgHom.pointsBaseChange S x)) :=
  SemidirectProduct.ext (by simp) (by simp)

/-- Extension of coefficients preserves the section of `Γ`. -/
@[simp]
theorem pinnedBaseChange_inr (γ : Γ) : pinnedBaseChange he L L' ha (inr γ) = inr γ := by
  rw [pinnedBaseChange_apply, mapValue_inr, pinnedBaseChangeMulEquiv_inr]

/-- **Extension of coefficients on the tori.** The point of `t : X → Rˣ` goes to the point of
`x' ↦ t (g⁻¹ x')` with values in `Sˣ`. -/
@[simp↓]
theorem pinnedBaseChange_inl_torusPoints (t : Multiplicative X →* Rˣ) :
    pinnedBaseChange he L L' ha (inl (M.torusPoints t)) =
      inl (M'.torusPoints (((Units.map (algebraMap R S).toMonoidHom).comp t).comp
        g.weightEquiv.symm.toAddMonoidHom.toMultiplicative)) := by
  have hS : (Algebra.ofId R S).toMonoidHom = (algebraMap R S).toMonoidHom :=
    MonoidHom.ext fun _ ↦ by simp
  rw [pinnedBaseChange_apply, mapValue_inl, M.mapValue_torusPoints, hS,
    pinnedBaseChangeMulEquiv_inl_torusPoints]

/-- Extension of coefficients depends only on the equivalence `g` of root data. -/
theorem pinnedBaseChange_eq {f : CommHopfAlgCat.baseChange (K := S) H ≅ H'}
    (hf : (M.baseChange S).IsPinnedHom M' g.toHom f.hom) :
    pinnedBaseChange he L L' ha = pinnedBaseChange hf L L' ha := by
  rw [pinnedBaseChange, pinnedBaseChange, pinnedBaseChangeMulEquiv_eq he L L' ha S hf]

/-- Extension of coefficients along an injective map `R → S` is injective. -/
theorem pinnedBaseChange_injective [FaithfulSMul R S] :
    Function.Injective (pinnedBaseChange he L L' ha) := by
  rw [pinnedBaseChange_eq_congr_comp_baseChange]
  exact (MulEquiv.injective _).comp (baseChange_injective L.coordinate S)

section OfBijective

variable (hS : Function.Bijective (algebraMap R S))

/-- **Extension of coefficients along an isomorphism `R → S`**, as an isomorphism from `G(R) ⋊ Γ` to
`G'(S) ⋊ Γ`. So the L-groups with coefficients in two isomorphic fields, for example `ℂ` and an
algebraic closure of `ℚ_ℓ`, are isomorphic as groups. No continuity is assumed. -/
def pinnedBaseChangeMulEquivOfBijective : LGroup L.coordinate R ≃* LGroup L'.coordinate S :=
  (mapValueMulEquiv L.coordinate (AlgEquiv.ofBijective (Algebra.ofId R S) hS)).trans
    (pinnedBaseChangeMulEquiv he L L' ha S)

/-- The isomorphism is given by `pinnedBaseChange`. -/
-- Not `@[simp]`, and neither are the formulas for the inverse and for its values on `inl y` and on
-- the torus: they would keep `simp` from cancelling the isomorphism with its inverse.
theorem pinnedBaseChangeMulEquivOfBijective_apply (x : LGroup L.coordinate R) :
    pinnedBaseChangeMulEquivOfBijective he L L' ha hS x = pinnedBaseChange he L L' ha x := by
  rw [pinnedBaseChangeMulEquivOfBijective, MulEquiv.trans_apply, mapValueMulEquiv_apply,
    pinnedBaseChange_apply]
  exact congrArg (fun f ↦ pinnedBaseChangeMulEquiv he L L' ha S (mapValue _ f x))
    (Subsingleton.elim _ _)

/-- The inverse of the isomorphism is the change of coefficients along `S → R`, after the inverse of
`pinnedBaseChangeMulEquiv`. -/
theorem pinnedBaseChangeMulEquivOfBijective_symm_apply (y : LGroup L'.coordinate S) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm y =
      mapValue L.coordinate ((AlgEquiv.ofBijective (Algebra.ofId R S) hS).symm : S →ₐ[R] R)
        ((pinnedBaseChangeMulEquiv he L L' ha S).symm y) := by
  rw [pinnedBaseChangeMulEquivOfBijective, MulEquiv.symm_trans_apply, mapValueMulEquiv_symm_apply]

@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_left (x : LGroup L.coordinate R) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS x).left =
      BialgHom.mapDomain e.inv.hom (AlgHom.pointsBaseChange S x.left) := by
  rw [pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChange_left]

/-- The isomorphism lies over `Γ`. -/
@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_right (x : LGroup L.coordinate R) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS x).right = x.right := by
  rw [pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChange_right]

@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_inl (x : WithConv (H →ₐ[R] R)) :
    pinnedBaseChangeMulEquivOfBijective he L L' ha hS (inl x) =
      inl (BialgHom.mapDomain e.inv.hom (AlgHom.pointsBaseChange S x)) := by
  rw [pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChange_inl]

/-- The isomorphism preserves the section of `Γ`. -/
@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_inr (γ : Γ) :
    pinnedBaseChangeMulEquivOfBijective he L L' ha hS (inr γ) = inr γ := by
  rw [pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChange_inr]

/-- **The isomorphism on the tori** is the one of `pinnedBaseChange_inl_torusPoints`. -/
@[simp↓]
theorem pinnedBaseChangeMulEquivOfBijective_inl_torusPoints (t : Multiplicative X →* Rˣ) :
    pinnedBaseChangeMulEquivOfBijective he L L' ha hS (inl (M.torusPoints t)) =
      inl (M'.torusPoints (((Units.map (algebraMap R S).toMonoidHom).comp t).comp
        g.weightEquiv.symm.toAddMonoidHom.toMultiplicative)) := by
  rw [pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChange_inl_torusPoints]

@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_symm_left (y : LGroup L'.coordinate S) :
    ((pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm y).left =
      AlgHom.mapValue ((AlgEquiv.ofBijective (Algebra.ofId R S) hS).symm : S →ₐ[R] R)
        ((AlgHom.baseChangePointsMulEquiv (K := S)).symm
          (BialgHom.mapDomain e.hom.hom y.left)) := by
  rw [pinnedBaseChangeMulEquivOfBijective_symm_apply, mapValue_left,
    pinnedBaseChangeMulEquiv_symm_left]

@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_symm_right (y : LGroup L'.coordinate S) :
    ((pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm y).right = y.right := by
  rw [pinnedBaseChangeMulEquivOfBijective_symm_apply, mapValue_right,
    pinnedBaseChangeMulEquiv_symm_right]

theorem pinnedBaseChangeMulEquivOfBijective_symm_inl (y : WithConv (H' →ₐ[S] S)) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm (inl y) =
      inl (AlgHom.mapValue ((AlgEquiv.ofBijective (Algebra.ofId R S) hS).symm : S →ₐ[R] R)
        ((AlgHom.baseChangePointsMulEquiv (K := S)).symm (BialgHom.mapDomain e.hom.hom y))) := by
  rw [pinnedBaseChangeMulEquivOfBijective_symm_apply, pinnedBaseChangeMulEquiv_symm_inl,
    mapValue_inl]

/-- The inverse cancels the isomorphism on `inl x`, before `simp` evaluates the isomorphism. -/
@[simp↓]
theorem pinnedBaseChangeMulEquivOfBijective_symm_apply_apply_inl (x : WithConv (H →ₐ[R] R)) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm
      (pinnedBaseChangeMulEquivOfBijective he L L' ha hS (inl x)) = inl x :=
  MulEquiv.symm_apply_apply ..

@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_symm_inr (γ : Γ) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm (inr γ) = inr γ := by
  rw [MulEquiv.symm_apply_eq, pinnedBaseChangeMulEquivOfBijective_inr]

/-- The inverse isomorphism takes the point of `t : X' → Sˣ` to the point of `x ↦ t (g x)` with
values in `Rˣ`. -/
theorem pinnedBaseChangeMulEquivOfBijective_symm_inl_torusPoints (t : Multiplicative X' →* Sˣ) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).symm (inl (M'.torusPoints t)) =
      inl (M.torusPoints ((Units.map
        ((AlgEquiv.ofBijective (Algebra.ofId R S) hS).symm : S →ₐ[R] R).toMonoidHom).comp
          (t.comp g.weightEquiv.toAddMonoidHom.toMultiplicative))) := by
  rw [pinnedBaseChangeMulEquivOfBijective_symm_apply, pinnedBaseChangeMulEquiv_symm_inl_torusPoints,
    mapValue_inl, M.mapValue_torusPoints]

include hS

/-- Extension of coefficients along an isomorphism `R → S` is bijective. The isomorphism is
`pinnedBaseChangeMulEquivOfBijective`. -/
theorem pinnedBaseChange_bijective : Function.Bijective (pinnedBaseChange he L L' ha) := by
  rw [← funext (pinnedBaseChangeMulEquivOfBijective_apply he L L' ha hS)]
  exact (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).bijective

/-- **Conjugacy under `G(R)` is conjugacy under `G'(S)`**, if `R → S` is an isomorphism. -/
theorem exists_conj_inl_pinnedBaseChange_iff {x y : LGroup L.coordinate R} :
    (∃ h, inl h * pinnedBaseChange he L L' ha x * (inl h)⁻¹ = pinnedBaseChange he L L' ha y) ↔
      ∃ h, inl h * x * (inl h)⁻¹ = y := by
  rw [← InlConjClasses.mk_eq_mk_iff, ← InlConjClasses.mk_eq_mk_iff,
    ← pinnedBaseChangeMulEquivOfBijective_apply he L L' ha hS,
    ← pinnedBaseChangeMulEquivOfBijective_apply he L L' ha hS,
    ← InlConjClasses.congr_mk _ (fun _ ↦ by simp) (fun _ ↦ by simp),
    ← InlConjClasses.congr_mk _ (fun _ ↦ by simp) (fun _ ↦ by simp), EmbeddingLike.apply_eq_iff_eq]

end OfBijective

/-- Extension of coefficients is continuous if `R → S` is. -/
@[fun_prop]
theorem continuous_pinnedBaseChange [TopologicalSpace Γ] [TopologicalSpace R] [TopologicalSpace S]
    [IsTopologicalSemiring S] [ContinuousSMul R S] :
    Continuous (pinnedBaseChange he L L' ha) :=
  ((continuous_pinnedBaseChangeMulEquiv he L L' ha S).comp
    (continuous_mapValue _ (continuous_algebraMap R S))).congr fun x ↦
      (pinnedBaseChange_apply he L L' ha x).symm

end Hom

section Trans

variable [CommRing S'] [IsDomain S'] [CharZero S'] [Algebra R S'] [Algebra S S']
  [IsScalarTower R S S'] {H'' : _root_.CommHopfAlgCat.{u} S'}
  [Algebra.Smooth S' H''] {p'' : Pinning S' H'' r''} {M'' : p''.torus.RootModel p''.borel b''}
  {e' : CommHopfAlgCat.baseChange (K := S') H' ≅ H''}
  (he' : (M'.baseChange S').IsPinnedHom M'' g'.toHom e'.hom)
  {e'' : CommHopfAlgCat.baseChange (K := S') H ≅ H''}
  (he'' : (M.baseChange S').IsPinnedHom M'' (RootPairing.Equiv.comp g' g).toHom e''.hom)
  (L'' : M''.PinnedAction a'') (ha' : ∀ γ, (a'' γ : P''.Aut) = g'.autCongr (a' γ : P'.Aut))

/-- **The isomorphisms of L-groups compose along a tower `R → S → S'` of base rings.** -/
theorem pinnedBaseChangeMulEquiv_trans (A : Type*) [CommRing A] [Algebra R A] [Algebra S A]
    [Algebra S' A] [IsScalarTower R S A] [IsScalarTower R S' A] [IsScalarTower S S' A] :
    (pinnedBaseChangeMulEquiv he L L' ha A).trans (pinnedBaseChangeMulEquiv he' L' L'' ha' A) =
      pinnedBaseChangeMulEquiv he'' L L'' (fun γ ↦ by
        rw [ha', ha, RootPairing.Equiv.autCongr_comp, MulEquiv.trans_apply]) A := by
  refine MulEquiv.ext fun x ↦ SemidirectProduct.ext ?_ (by simp)
  have h := he.baseChange_trans he'
  rw [← RootPairing.Equiv.toHom_comp] at h
  obtain rfl : e'' = (baseChangeTowerIso R S' H).symm ≪≫
      (baseChangeFunctor (K := S')).mapIso e ≪≫ e' := Iso.ext (he''.eq h)
  rw [MulEquiv.trans_apply, pinnedBaseChangeMulEquiv_left, pinnedBaseChangeMulEquiv_left,
    pinnedBaseChangeMulEquiv_left, BialgHom.baseChangePointsMulEquiv_mapDomain,
    ← mapDomain_baseChangeTowerIso_hom_baseChangePointsMulEquiv]
  simp only [Iso.trans_inv, Iso.symm_inv, Functor.mapIso_inv, _root_.CommHopfAlgCat.hom_comp,
    hom_baseChangeMap, BialgHom.mapDomain_comp, MonoidHom.comp_apply]

/-- **Extensions of coefficients compose along a tower `R → S → S'`.** -/
theorem pinnedBaseChange_comp :
    (pinnedBaseChange he' L' L'' ha').comp (pinnedBaseChange he L L' ha) =
      pinnedBaseChange he'' L L'' (fun γ ↦ by
        rw [ha', ha, RootPairing.Equiv.autCongr_comp, MulEquiv.trans_apply]) := by
  refine MonoidHom.ext fun x ↦ ?_
  rw [MonoidHom.comp_apply, pinnedBaseChange_apply, pinnedBaseChange_apply, pinnedBaseChange_apply,
    ← pinnedBaseChangeMulEquiv_trans he L L' ha he' he'' L'' ha' S', MulEquiv.trans_apply,
    mapValue_pinnedBaseChangeMulEquiv he L L' ha S (Algebra.ofId S S'),
    ← MonoidHom.comp_apply (mapValue _ _), ← mapValue_comp, Algebra.comp_ofId]

/-- **The isomorphisms of L-groups along isomorphisms `R → S` and `S → S'` compose.** -/
theorem pinnedBaseChangeMulEquivOfBijective_trans (hS : Function.Bijective (algebraMap R S))
    (hS' : Function.Bijective (algebraMap S S')) :
    (pinnedBaseChangeMulEquivOfBijective he L L' ha hS).trans
        (pinnedBaseChangeMulEquivOfBijective he' L' L'' ha' hS') =
      pinnedBaseChangeMulEquivOfBijective he'' L L'' (fun γ ↦ by
        rw [ha', ha, RootPairing.Equiv.autCongr_comp, MulEquiv.trans_apply]) (by
          rw [IsScalarTower.algebraMap_eq R S S']
          exact hS'.comp hS) :=
  MulEquiv.ext fun x ↦ by
    rw [MulEquiv.trans_apply, pinnedBaseChangeMulEquivOfBijective_apply,
      pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChangeMulEquivOfBijective_apply,
      ← pinnedBaseChange_comp he L L' ha he' he'' L'' ha', MonoidHom.comp_apply]

end Trans

section Semisimple

variable {k K : Type u} [Field k] [CharZero k] [Field K] [CharZero K] [Algebra k K]
  {H : _root_.CommHopfAlgCat.{u} k} [Algebra.Smooth k H]
  {H' : _root_.CommHopfAlgCat.{u} K} [Algebra.Smooth K H']
  {p : Pinning k H r} {p' : Pinning K H' r'} {M : p.torus.RootModel p.borel b}
  {M' : p'.torus.RootModel p'.borel b'} {e : CommHopfAlgCat.baseChange (K := K) H ≅ H'}
  (he : (M.baseChange K).IsPinnedHom M' g.toHom e.hom) (L : M.PinnedAction a)
  (L' : M'.PinnedAction a')
  (ha : ∀ γ, (a' γ : P'.Aut) = g.autCongr (a γ : P.Aut)) [Finite a.range] [Finite a'.range]

/-- The special case of `isSemisimple_pinnedBaseChangeMulEquiv_iff` in which the field of
coefficients is the base field of `G'`. -/
private theorem isSemisimple_pinnedBaseChangeMulEquiv_base_iff {x : LGroup L.coordinate K} :
    IsSemisimple (pinnedBaseChangeMulEquiv he L L' ha K x) ↔ IsSemisimple x := by
  rw [pinnedBaseChangeMulEquiv, MulEquiv.trans_apply, isSemisimple_congr_iff,
    isSemisimple_baseChangeMulEquiv_iff]

/-- **The isomorphism preserves and detects semisimple elements**, for base fields `k` and `K` of
characteristic zero and coefficients in any extension field `F` of `K`. -/
@[simp]
theorem isSemisimple_pinnedBaseChangeMulEquiv_iff {F : Type u} [Field F] [Algebra k F]
    [Algebra K F] [IsScalarTower k K F] {x : LGroup L.coordinate F} :
    IsSemisimple (pinnedBaseChangeMulEquiv he L L' ha F x) ↔ IsSemisimple x := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  -- Extend the base field of `G'` to `F` and use the special case for `K → F` and for `k → F`.
  have he' := (IsPinnedIso.refl (M'.baseChange F)).isPinnedHom
  have he'' := he.baseChange_trans he'
  rw [← RootPairing.Equiv.toHom_comp] at he''
  have h := DFunLike.congr_fun (pinnedBaseChangeMulEquiv_trans he L L' ha he'
    (e'' := (baseChangeTowerIso k F H).symm ≪≫ (baseChangeFunctor (K := F)).mapIso e ≪≫ .refl _)
    he'' (L'.baseChange F) (fun _ ↦ by simp) F) x
  rw [MulEquiv.trans_apply] at h
  rw [← isSemisimple_pinnedBaseChangeMulEquiv_base_iff he' L' (L'.baseChange F)
    (fun _ ↦ by simp), h, isSemisimple_pinnedBaseChangeMulEquiv_base_iff]

/-- **Extension of coefficients preserves and detects semisimple elements**, for fields of
characteristic zero. -/
@[simp]
theorem isSemisimple_pinnedBaseChange_iff {x : LGroup L.coordinate k} :
    IsSemisimple (pinnedBaseChange he L L' ha x) ↔ IsSemisimple x := by
  rw [pinnedBaseChange_eq_congr_comp_baseChange, Function.comp_apply, isSemisimple_congr_iff,
    isSemisimple_baseChange_iff]

/-- **Extension of coefficients along an isomorphism `k → K` preserves and detects semisimple
elements**, as an isomorphism of L-groups. -/
@[simp]
theorem isSemisimple_pinnedBaseChangeMulEquivOfBijective_iff
    (hK : Function.Bijective (algebraMap k K)) {x : LGroup L.coordinate k} :
    IsSemisimple (pinnedBaseChangeMulEquivOfBijective he L L' ha hK x) ↔ IsSemisimple x := by
  rw [pinnedBaseChangeMulEquivOfBijective_apply, isSemisimple_pinnedBaseChange_iff]

end Semisimple

section Self

variable {R : Type u} [CommRing R] [IsDomain R] [CharZero R] {H H' : _root_.CommHopfAlgCat.{u} R}
  [Algebra.Smooth R H] [Algebra.Smooth R H'] {p : Pinning R H r} {M : p.torus.RootModel p.borel b}

/-- **Over one base ring, the isomorphism of L-groups is the change of pinning** given by the pinned
isomorphism `G ≅ G'` over the same equivalence of root data. -/
theorem pinnedBaseChangeMulEquiv_eq_changeOfPinning {p' : Pinning R H' r}
    {M' : p'.torus.RootModel p'.borel b'} {e : CommHopfAlgCat.baseChange (K := R) H ≅ H'}
    (he : (M.baseChange R).IsPinnedHom M' g.toHom e.hom) {f : H ≅ H'} (hf : M.IsPinnedIso M' g f)
    (L : M.PinnedAction a) (L' : M'.PinnedAction a')
    (ha : ∀ γ, (a' γ : P'.Aut) = g.autCongr (a γ : P.Aut)) (A : Type*) [CommRing A] [Algebra R A] :
    pinnedBaseChangeMulEquiv he L L' ha A = changeOfPinning A hf L L' ha := by
  have h := M.isPinnedIso_baseChange_self.symm_of_id.trans hf
  rw [RootPairing.Equiv.id_comp, Iso.symm_symm_eq] at h
  obtain rfl : e = H.baseChangeSelfIso ≪≫ f := Iso.ext (he.eq h.isPinnedHom)
  refine MulEquiv.ext fun x ↦ SemidirectProduct.ext ?_ (by simp)
  rw [pinnedBaseChangeMulEquiv_left, changeOfPinning_left, ← mapDomain_baseChangeSelfIso_hom,
    Iso.trans_inv, _root_.CommHopfAlgCat.hom_comp, BialgHom.mapDomain_comp, MonoidHom.comp_apply,
    mapDomain_inv_mapDomain_hom]

variable {e : CommHopfAlgCat.baseChange (K := R) H ≅ H}
  (he : (M.baseChange R).IsPinnedHom M (RootPairing.Equiv.id P).toHom e.hom) (L : M.PinnedAction a)
  (ha : ∀ γ, (a γ : P.Aut) = (RootPairing.Equiv.id P).autCongr (a γ : P.Aut))

/-- **The identity gives the identity of the L-group**: for `S = R` and a pinned isomorphism over
the identity of the root data, the isomorphism of L-groups is the identity. -/
@[simp]
theorem pinnedBaseChangeMulEquiv_self (A : Type*) [CommRing A] [Algebra R A] :
    pinnedBaseChangeMulEquiv he L L ha A = .refl _ := by
  rw [pinnedBaseChangeMulEquiv_eq_changeOfPinning he (.refl M), changeOfPinning_refl]

/-- **Extension of coefficients along the identity of `R` is the identity.** -/
@[simp]
theorem pinnedBaseChange_self : pinnedBaseChange he L L ha = .id _ :=
  MonoidHom.ext fun x ↦ by
    rw [pinnedBaseChange_apply, pinnedBaseChangeMulEquiv_self, MulEquiv.refl_apply,
      Algebra.ofId_self, mapValue_id]

/-- The isomorphism of L-groups along the identity of `R` is the identity. -/
@[simp]
theorem pinnedBaseChangeMulEquivOfBijective_self (hR : Function.Bijective (algebraMap R R)) :
    pinnedBaseChangeMulEquivOfBijective he L L ha hR = .refl _ :=
  MulEquiv.ext fun x ↦ by
    rw [pinnedBaseChangeMulEquivOfBijective_apply, pinnedBaseChange_self, MonoidHom.id_apply,
      MulEquiv.refl_apply]

end Self

end TauCeti.Langlands.LGroup
