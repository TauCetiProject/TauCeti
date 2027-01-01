/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Evaluation
import TauCeti.CategoryTheory.Monoidal.Closed.InternalCurrying
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Functoriality
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama

/-!
# Tate–Nakayama triples

Let `G` be a finite group, `X` and `A` representations of `G` over `ℤ` and
`α ∈ H²(G, Hom(X, A))`. The triple `(X, A, α)` is a *Tate–Nakayama triple* if for every subgroup
`S` of `G`

* the cup product with the restriction of `α` to `S`, followed by the evaluation
  `X ⊗ Hom(X, A) ⟶ A`, is a bijection `Ĥ^r(S, X) → Ĥ^{r+2}(S, A)` in every integer degree `r`, and
* `H¹(S, Hom(X, A)) = 0`.

For `X = ℤ` with the trivial action, `Hom(ℤ, A)` is `A`, and a class `u ∈ H²(G, A)` gives such a
triple if it satisfies the hypotheses of Tate's theorem
(`TauCeti.TateCohomology.isTateNakayamaTriple_trivial`). This is the form in which the fundamental
class of a finite Galois extension of local fields, or of the idele class group, enters Kottwitz's
construction of the sets `B(F, G)`.

## Main definitions

* `TauCeti.TateCohomology.IsTateNakayamaTriple`: the predicate on `(X, A, α)`.

## Main statements

* `TauCeti.TateCohomology.cupEv_map_unitIsoSelf_inv`: for `X = ℤ`, the cup product followed by
  evaluation is the cup product.
* `TauCeti.TateCohomology.isTateNakayamaTriple_trivial`: Tate's theorem as a triple.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §4.1.
* J. Tate, *The cohomology groups of tori in finite Galois extensions of number fields*,
  Nagoya Math. J. 27 (1966).
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.TateCohomology

section Unit

universe u

variable {k G : Type u} [CommRing k] [Group G]

/-- The evaluation on `k ⊗ Homₖ(k, N)`, after the identification `N ≅ Homₖ(k, N)`, is the left
unitor. -/
private theorem whiskerLeft_unitIsoSelf_inv_comp_ev (N : Rep k G) :
    𝟙_ (Rep k G) ◁ (MonoidalClosed.unitIsoSelf (X := N)).inv ≫ (ihom.ev (𝟙_ (Rep k G))).app N =
      (λ_ N).hom := by
  have h := MonoidalClosed.unitNatIso.hom_inv_id_app N
  rw [MonoidalClosed.unitNatIso_inv_app] at h
  rw [← cancel_epi (λ_ N).inv, Iso.inv_hom_id, ← leftUnitor_inv_naturality_assoc]
  exact h

/-- **The evaluation pairing for the trivial representation is the cup product**: under the
identification `N ≅ Homₖ(k, N)`, `n ↦ (r ↦ r • n)`, the pairing `cupEv` of `Ĥᵖ(G, k)` and
`Ĥ^q(G, N)` is the cup product followed by `k ⊗ N ≅ N`. -/
theorem cupEv_map_unitIsoSelf_inv [Fintype G] (N : Rep k G) (p q r : ℤ) (h : p + q = r)
    (x : tateCohomology (𝟙_ (Rep k G)) p) (y : tateCohomology N q) :
    cupEv (𝟙_ (Rep k G)) N p q r h x
        ((tateCohomologyFunctor q).map (MonoidalClosed.unitIsoSelf (X := N)).inv y) =
      (tateCohomologyFunctor r).map (λ_ N).hom (cup (𝟙_ (Rep k G)) N p q r h x y) := by
  rw [cupEv_apply, cup_map_right, ← whiskerLeft_unitIsoSelf_inv_comp_ev, Functor.map_comp]
  rfl

end Unit

variable {G : Type} [Group G]

/-- **Tate–Nakayama triples** (Kottwitz, *B(G) for all local and global fields*, §4.1). Let `X` and
`A` be representations over `ℤ` of a finite group `G`, and `α ∈ H²(G, Hom(X, A))`. The triple
`(X, A, α)` is a Tate–Nakayama triple if, for every subgroup `S`, the cup product with the
restriction of `α`, followed by evaluation, is bijective from `Ĥ^r(S, X)` to `Ĥ^{r+2}(S, A)` for all
integers `r`, and `H¹(S, Hom(X, A))` vanishes. -/
structure IsTateNakayamaTriple (X A : Rep ℤ G) (α : groupCohomology ((ihom X).obj A) 2) :
    Prop where
  /-- Cup product with the restriction of `α`, followed by evaluation, is bijective. The restricted
  class lies in `H²(S, Hom(X, A))` for the restrictions of `X` and `A` to `S`. -/
  cupEv_bijective (S : Subgroup G) [Fintype S] (r r' : ℤ) (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology (Rep.res S.subtype X) r ↦
      cupEv (Rep.res S.subtype X) (Rep.res S.subtype A) r 2 r' h x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (groupCohomology.map S.subtype
            (S.subtype.ihomPrecomp (𝟙 (Rep.res S.subtype X)) A) 2 α))
  /-- The first cohomology of `Hom(X, A)` vanishes on every subgroup. -/
  isZero_H1 (S : Subgroup G) :
    Limits.IsZero (groupCohomology (Rep.res S.subtype ((ihom X).obj A)) 1)

/-- The restriction of `u`, viewed in `H²(S, Hom(ℤ, A))`, is the restriction of `u` viewed in
`H²(G, Hom(ℤ, A))`. -/
private theorem map_ihomPrecomp_map_unitIsoSelf_inv (A : Rep ℤ G) (S : Subgroup G) (n : ℕ)
    (u : groupCohomology A n) :
    groupCohomology.map S.subtype
        (S.subtype.ihomPrecomp (𝟙 (Rep.res S.subtype (𝟙_ (Rep ℤ G)))) A) n
        (groupCohomology.map (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := A)).inv n u) =
      groupCohomology.map (MonoidHom.id S)
        (MonoidalClosed.unitIsoSelf (X := Rep.res S.subtype A)).inv n
        (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) n u) := by
  have h : groupCohomology.map (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := A)).inv n ≫
      groupCohomology.map S.subtype
        (S.subtype.ihomPrecomp (𝟙 (Rep.res S.subtype (𝟙_ (Rep ℤ G)))) A) n =
      groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) n ≫
        groupCohomology.map (MonoidHom.id S)
          (MonoidalClosed.unitIsoSelf (X := Rep.res S.subtype A)).inv n := by
    refine (groupCohomology.map_comp _ _ _ _ n).symm.trans
      ((groupCohomology.map_congr rfl ?_ n).trans
        (groupCohomology.map_comp S.subtype (MonoidHom.id S) (𝟙 _) _ n))
    refine LinearMap.ext fun a ↦ LinearMap.ext fun m ↦ ?_
    exact ((S.subtype.ihomPrecomp_hom_apply (𝟙 _) A _ m).trans
      (unitIsoSelf_inv_hom_apply A a m)).trans
        (unitIsoSelf_inv_hom_apply (Rep.res S.subtype A) a m).symm
  exact ConcreteCategory.congr_hom h u

/-- Under the hypotheses of Tate's theorem on the subgroups of `G` of prime-power order, cup product
with the restriction of `u` to a subgroup `S` is bijective on the Tate cohomology of `ℤ`. -/
private theorem cup_map_subtype_bijective [Finite G] (A : Rep ℤ G) (u : groupCohomology A 2)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      Limits.IsZero (groupCohomology (Rep.res S.subtype A) 1))
    (hu : Nat.card G ∣ addOrderOf u)
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      Nat.card (groupCohomology (Rep.res S.subtype A) 2) = Nat.card S)
    (S : Subgroup G) [Fintype S] (r r' : ℤ) (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology (𝟙_ (Rep ℤ S)) r ↦
      cup (𝟙_ (Rep ℤ S)) (Rep.res S.subtype A) r 2 r' h x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2 u)) := by
  -- A subgroup `T` of `S` is compared with its image in `G`, which has prime-power order too.
  refine cup_bijective_of_forall_isPGroup_of_lTensor_injective (𝟙_ (Rep ℤ S))
    (Rep.res S.subtype A) _
    (fun p _ T hT ↦ (h1 p _ (hT.map S.subtype)).of_iso (groupCohomology.resMapSubtypeIso A T 1))
    (fun p _ T hT x ↦ ?_) (fun p _ T hT ↦ ?_)
    (fun f _ hf _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := ℤ) f hf) r r' h
  · have hgen := groupCohomology.zmultiples_map_subtype_eq_top
      (Nat.padicValNat_def ▸ (pow_multiplicity_dvd p (Nat.card G)).trans hu) (hT.map S.subtype)
      (hcard p _ (hT.map S.subtype))
    obtain ⟨m, hm⟩ := AddSubgroup.mem_zmultiples_iff.1
      ((AddSubgroup.eq_top_iff' _).1 hgen ((groupCohomology.resMapSubtypeIso A T 2).hom x))
    refine ⟨m, (groupCohomology.resMapSubtypeIso A T 2).toLinearEquiv.injective ?_⟩
    refine (map_zsmul (groupCohomology.resMapSubtypeIso A T 2).toLinearEquiv m _).trans
      (Eq.trans ?_ hm)
    exact congrArg (m • ·) (ConcreteCategory.congr_hom
      (groupCohomology.map_subtype_comp_resMapSubtypeIso_hom A T 2) u)
  · rw [Nat.card_congr (groupCohomology.resMapSubtypeIso A T 2).toLinearEquiv.toEquiv,
      hcard p _ (hT.map S.subtype), Subgroup.card_map_of_injective S.subtype_injective]

/-- **Tate's theorem as a Tate–Nakayama triple.** Let `G` be a finite group, `A` a representation
of `G` over `ℤ` and `u ∈ H²(G, A)` a class whose order is divisible by `|G|`. Suppose that for every
subgroup `S` of `G` of prime-power order, `H¹(S, A) = 0` and `H²(S, A)` has `|S|` elements. Then
`(ℤ, A, u)` is a Tate–Nakayama triple, where `u` is viewed in `H²(G, Hom(ℤ, A))` through
`A ≅ Hom(ℤ, A)`, `a ↦ (m ↦ m • a)`. -/
theorem isTateNakayamaTriple_trivial [Finite G] (A : Rep ℤ G) (u : groupCohomology A 2)
    (h1 : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      Limits.IsZero (groupCohomology (Rep.res S.subtype A) 1))
    (hu : Nat.card G ∣ addOrderOf u)
    (hcard : ∀ (p : ℕ) [Fact p.Prime] (S : Subgroup G), IsPGroup p S →
      Nat.card (groupCohomology (Rep.res S.subtype A) 2) = Nat.card S) :
    IsTateNakayamaTriple (Rep.trivial ℤ G ℤ) A
      (groupCohomology.map (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := A)).inv 2 u) where
  cupEv_bijective S _ r r' h := by
    have hiso := ConcreteCategory.bijective_of_isIso
      ((tateCohomologyFunctor r').map (λ_ (Rep.res S.subtype A)).hom)
    refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr
      (hiso.comp (cup_map_subtype_bijective A u h1 hu hcard S r r' h))
    have hu := congrArg ((_root_.TateCohomology.isoGroupCohomology 2).inv.app _)
      (map_ihomPrecomp_map_unitIsoSelf_inv A S 2 u)
    have hnat := NatTrans.naturality_apply (_root_.TateCohomology.isoGroupCohomology 2).inv
      (MonoidalClosed.unitIsoSelf (X := Rep.res S.subtype A)).inv
      (groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2 u)
    exact (congrArg (cupEv (𝟙_ (Rep ℤ S)) (Rep.res S.subtype A) r 2 r' h x)
      (hu.trans hnat)).trans (cupEv_map_unitIsoSelf_inv _ r 2 r' h x _)
  isZero_H1 S := by
    have h : Limits.IsZero (groupCohomology (Rep.res S.subtype A) 1) :=
      groupCohomology.isZero_of_isZero_sylow (Rep.res S.subtype A) 0 fun p _ _ ↦
        let P : Sylow p S := default
        ⟨P, (h1 p _ (P.isPGroup.map S.subtype)).of_iso
          (groupCohomology.resMapSubtypeIso A (P : Subgroup S) 1)⟩
    exact h.of_iso ((groupCohomology.functor ℤ S 1).mapIso
      ((resFunctor S.subtype).mapIso (MonoidalClosed.unitIsoSelf (X := A))))

end TauCeti.TateCohomology
