/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.Evaluation
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Corestriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Restriction
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Sylow
import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.TateNakayama
import TauCeti.RepresentationTheory.Homological.TateCohomology.Functoriality

/-!
# Tate–Nakayama triples

Let `G` be a group, `X` and `A` representations of `G` over `ℤ` and `α ∈ H²(G, Hom(X, A))`. The
triple `(X, A, α)` is a *Tate–Nakayama triple* if

* for every finite subgroup `S` of `G`, the cup product with the restriction of `α` to `S`, followed
  by the evaluation `X ⊗ Hom(X, A) ⟶ A`, is a bijection `Ĥ^r(S, X) → Ĥ^{r+2}(S, A)` in every
  integer degree `r`, and
* `H¹(S, Hom(X, A)) = 0` for every subgroup `S` of `G`.

In the source `G` is finite.

For `X = ℤ` with the trivial action, `Hom(ℤ, A)` is `A`, and a class `u ∈ H²(G, A)` gives such a
triple if it satisfies the hypotheses of Tate's theorem
(`TauCeti.TateCohomology.isTateNakayamaTriple_trivial`). This is the form in which the fundamental
class of a finite Galois extension of local fields, or of the idele class group, enters Kottwitz's
construction of the sets `B(F, G)`.

## Main definitions

* `TauCeti.TateCohomology.IsTateNakayamaTriple`: the predicate on `(X, A, α)`.

## Main statements

* `TauCeti.TateCohomology.IsTateNakayamaTriple.cupEv_bijective_self`,
  `TauCeti.TateCohomology.IsTateNakayamaTriple.isZero_H1_self`: the two conditions for `G` itself.
* `TauCeti.TateCohomology.IsTateNakayamaTriple.res`: the restriction of a triple along an injective
  homomorphism, in particular to a subgroup, is a triple.
* `TauCeti.TateCohomology.IsTateNakayamaTriple.of_iso`: invariance under isomorphisms of `X` and
  `A`.
* `TauCeti.TateCohomology.isTateNakayamaTriple_trivial`: Tate's theorem as a triple.

## References

* R. Kottwitz, *B(G) for all local and global fields*, arXiv:1401.5728, §4.1.
* J. Tate, *The cohomology groups of tori in finite Galois extensions of number fields*,
  Nagoya Math. J. 27 (1966).
-/

public noncomputable section

open CategoryTheory MonoidalCategory Rep

namespace TauCeti.TateCohomology

variable {G : Type} [Group G]

/-- **Tate–Nakayama triples** (Kottwitz, *B(G) for all local and global fields*, §4.1). Let `X` and
`A` be representations over `ℤ` of a group `G`, and `α ∈ H²(G, Hom(X, A))`. The triple `(X, A, α)`
is a Tate–Nakayama triple if, for every finite subgroup `S`, the cup product with the restriction of
`α`, followed by evaluation, is bijective from `Ĥ^r(S, X)` to `Ĥ^{r+2}(S, A)` for all integers `r`,
and `H¹(S, Hom(X, A))` vanishes for every subgroup `S`. -/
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

/-- The comparison of ordinary with Tate cohomology in degree two is natural in the coefficients. -/
private theorem isoGroupCohomology_inv_map {H : Type} [Group H] [Fintype H]
    {M N : Rep ℤ H} (φ : M ⟶ N) (y : groupCohomology M 2) :
    ((_root_.TateCohomology.isoGroupCohomology 2).app N).inv
        (groupCohomology.map (MonoidHom.id H) φ 2 y) =
      (tateCohomologyFunctor 2).map φ
        (((_root_.TateCohomology.isoGroupCohomology 2).app M).inv y) :=
  -- `groupCohomology.functor ℤ H 2` acts on morphisms by `map (MonoidHom.id H)`, by definition.
  NatTrans.naturality_apply (_root_.TateCohomology.isoGroupCohomology 2).inv φ y

/-- Restriction of a class of `H²(G, Hom(X, A))` is natural in `X` and in `A`. -/
private theorem map_ihomPrecomp_map_pre_comp_ihom_map {H : Type} [Group H] (f : H →* G)
    {X X' A A' : Rep ℤ G} (φ : X' ⟶ X) (ψ : A ⟶ A') (α : groupCohomology ((ihom X).obj A) 2) :
    groupCohomology.map f (f.ihomPrecomp (𝟙 (Rep.res f X')) A') 2
        (groupCohomology.map (MonoidHom.id G)
          ((MonoidalClosed.pre φ).app A ≫ (ihom X').map ψ) 2 α) =
      groupCohomology.map (MonoidHom.id H)
        ((MonoidalClosed.pre ((resFunctor f).map φ)).app (Rep.res f A) ≫
          (ihom (Rep.res f X')).map ((resFunctor f).map ψ)) 2
        (groupCohomology.map f (f.ihomPrecomp (𝟙 (Rep.res f X)) A) 2 α) := by
  let χ : Rep.res (MonoidHom.id G) ((ihom X).obj A) ⟶ (ihom X').obj A' :=
    (MonoidalClosed.pre φ).app A ≫ (ihom X').map ψ
  let χ' : Rep.res (MonoidHom.id H) ((ihom (Rep.res f X)).obj (Rep.res f A)) ⟶
      (ihom (Rep.res f X')).obj (Rep.res f A') :=
    (MonoidalClosed.pre ((resFunctor f).map φ)).app (Rep.res f A) ≫
      (ihom (Rep.res f X')).map ((resFunctor f).map ψ)
  have h₁ := groupCohomology.map_comp (A := (ihom X).obj A) (B := (ihom X').obj A')
    (C := (ihom (Rep.res f X')).obj (Rep.res f A')) (MonoidHom.id G) f χ
    (f.ihomPrecomp (𝟙 (Rep.res f X')) A') 2
  have h₂ := groupCohomology.map_comp (A := (ihom X).obj A)
    (B := (ihom (Rep.res f X)).obj (Rep.res f A))
    (C := (ihom (Rep.res f X')).obj (Rep.res f A')) f (MonoidHom.id H)
    (f.ihomPrecomp (𝟙 (Rep.res f X)) A) χ' 2
  -- `(MonoidHom.id G).comp f` and `f.comp (MonoidHom.id H)` are both `f`, by definition.
  have h := groupCohomology.map_congr (A := (ihom X).obj A)
    (B := (ihom (Rep.res f X')).obj (Rep.res f A'))
    (f := (MonoidHom.id G).comp f) (g := f.comp (MonoidHom.id H))
    (φ := (resFunctor f).map χ ≫ f.ihomPrecomp (𝟙 (Rep.res f X')) A')
    (ψ := (resFunctor (MonoidHom.id H)).map (f.ihomPrecomp (𝟙 (Rep.res f X)) A) ≫ χ') rfl
    (congrArg (fun t ↦ t.hom.toLinearMap)
      (f.map_pre_app_comp_ihom_map_comp_ihomPrecomp φ ψ)) 2
  exact ConcreteCategory.congr_hom (h₁.symm.trans (h.trans h₂)) α

namespace IsTateNakayamaTriple

variable {X A : Rep ℤ G} {α : groupCohomology ((ihom X).obj A) 2} {H : Type} [Group H]

/-- If the pairing with `β ∈ H²(K, Hom(X, A))` is bijective over `K`, then the pairing with the
restriction of `β` along an isomorphism `e : H ≃* K` is bijective over `H`. -/
private theorem cupEv_bijective_of_mulEquiv {K : Type} [Group K] [Fintype H] [Fintype K]
    (e : H ≃* K) (X A : Rep ℤ K) (β : groupCohomology ((ihom X).obj A) 2) {r r' : ℤ}
    (h : r + 2 = r')
    (hβ : Function.Bijective fun x : tateCohomology X r ↦ cupEv X A r 2 r' h x
      (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv β)) :
    Function.Bijective fun x : tateCohomology (Rep.res (e : H →* K) X) r ↦
      cupEv (Rep.res (e : H →* K) X) (Rep.res (e : H →* K) A) r 2 r' h x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (groupCohomology.map (e : H →* K) ((e : H →* K).ihomPrecomp (𝟙 _) A) 2 β)) := by
  have hb (M : Rep ℤ K) (n : ℤ) : Function.Bijective (_root_.TateCohomology.map e
      (Rep.isIntertwiningMap_res M (e : H →* K)).toRes n) := by
    rw [← mapIso_hom_eq_map_toRes (M := Rep.res (e : H →* K) M) (N := M)
      (e' := LinearEquiv.refl ℤ M.V) (Rep.isIntertwiningMap_res M (e : H →* K)) n]
    exact ConcreteCategory.bijective_of_isIso _
  refine (hb A r').of_comp_iff' _ |>.1 ?_
  refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr (hβ.comp (hb X r))
  let I := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := H) 2
  let y := groupCohomology.map (e : H →* K) (𝟙 (Rep.res (e : H →* K) ((ihom X).obj A))) 2 β
  -- The restricted class is the image of `y` under `ihomPrecomp`, so `map_cupEv` applies.
  have h₁ : (I.app _).inv (groupCohomology.map (e : H →* K)
      ((e : H →* K).ihomPrecomp (𝟙 _) A) 2 β) =
        (tateCohomologyFunctor 2).map ((e : H →* K).ihomPrecomp (𝟙 _) A) ((I.app _).inv y) := by
    refine Eq.trans (congrArg (I.app _).inv ?_) (isoGroupCohomology_inv_map _ y)
    -- The pair `(e, ihomPrecomp)` is the composite of `(e, 𝟙)` and `(id, ihomPrecomp)`: the two
    -- homomorphisms and the two linear maps agree by definition.
    exact ConcreteCategory.congr_hom ((groupCohomology.map_congr rfl rfl 2).trans
      (groupCohomology.map_comp (e : H →* K) (MonoidHom.id H) (𝟙 _) _ 2)) β
  exact (congrArg _ (congrArg _ h₁)).trans ((map_cupEv e X A r 2 r' h x _).trans
    (congrArg _ (map_isoGroupCohomology_inv_map e _ 2 β)))

/-- **The pairing of a triple along an injective homomorphism** `f : H →* G` from a finite group:
the cup product with the restriction of `α` along `f`, followed by evaluation, is bijective. For the
inclusion of a subgroup this is the field `IsTateNakayamaTriple.cupEv_bijective`. -/
theorem cupEv_bijective_of_injective (hα : IsTateNakayamaTriple X A α) [Fintype H] {f : H →* G}
    (hf : Function.Injective f) (r r' : ℤ) (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology (Rep.res f X) r ↦
      cupEv (Rep.res f X) (Rep.res f A) r 2 r' h x
        (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv
          (groupCohomology.map f (f.ihomPrecomp (𝟙 (Rep.res f X)) A) 2 α)) := by
  have : Fintype f.range := Fintype.ofEquiv H (MonoidHom.ofInjective hf).toEquiv
  have key := cupEv_bijective_of_mulEquiv (MonoidHom.ofInjective hf) _ _ _ h
    (hα.cupEv_bijective f.range r r' h)
  rw [groupCohomology.map_ihomPrecomp_map_ihomPrecomp_apply] at key
  -- `f` is by definition the composite of `H ≃* f.range` with the inclusion of `f.range`.
  exact key

/-- `H¹(H, Hom(X, A))` vanishes for every injective homomorphism `H →* G`. -/
theorem isZero_H1_of_injective (hα : IsTateNakayamaTriple X A α) {f : H →* G}
    (hf : Function.Injective f) :
    Limits.IsZero (groupCohomology (Rep.res f ((ihom X).obj A)) 1) :=
  -- `Rep.res f` is by definition the restriction to `f.range`, restricted along `H ≃* f.range`.
  (hα.isZero_H1 f.range).of_iso (groupCohomology.mapIso (MonoidHom.ofInjective hf)
    (LinearEquiv.refl ℤ _) (fun _ ↦ rfl) 1)

/-- **The pairing of a triple over the whole group**: `x ↦ ⟨x, α⟩` is bijective from `Ĥ^r(G, X)` to
`Ĥ^{r+2}(G, A)`. -/
theorem cupEv_bijective_self (hα : IsTateNakayamaTriple X A α) [Fintype G] (r r' : ℤ)
    (h : r + 2 = r') :
    Function.Bijective fun x : tateCohomology X r ↦ cupEv X A r 2 r' h x
      (((_root_.TateCohomology.isoGroupCohomology 2).app _).inv α) := by
  have key := hα.cupEv_bijective_of_injective (f := MonoidHom.id G) Function.injective_id r r' h
  have hid : groupCohomology.map (MonoidHom.id G)
      ((MonoidHom.id G).ihomPrecomp (𝟙 (Rep.res (MonoidHom.id G) X)) A) 2 α = α :=
    ConcreteCategory.congr_hom (groupCohomology.map_id_ihomPrecomp A X 2) α
  rw [hid] at key
  -- Restriction along the identity does not change a representation, by definition.
  exact key

/-- `H¹(G, Hom(X, A))` vanishes for a triple `(X, A, α)`. -/
theorem isZero_H1_self (hα : IsTateNakayamaTriple X A α) :
    Limits.IsZero (groupCohomology ((ihom X).obj A) 1) :=
  -- Restriction along the identity does not change a representation: `Rep.res_id` holds by `rfl`.
  hα.isZero_H1_of_injective (f := MonoidHom.id G) Function.injective_id

/-- **Restriction of a triple.** The restriction of a Tate–Nakayama triple along an injective
homomorphism `f : H →* G`, in particular to a subgroup, is a Tate–Nakayama triple. -/
theorem res (hα : IsTateNakayamaTriple X A α) {f : H →* G} (hf : Function.Injective f) :
    IsTateNakayamaTriple (Rep.res f X) (Rep.res f A)
      (groupCohomology.map f (f.ihomPrecomp (𝟙 (Rep.res f X)) A) 2 α) where
  cupEv_bijective S _ r r' h := by
    rw [groupCohomology.map_ihomPrecomp_map_ihomPrecomp_apply]
    -- Restriction along `f` and then to `S` is by definition restriction along `f.comp S.subtype`.
    exact hα.cupEv_bijective_of_injective (f := f.comp S.subtype)
      (hf.comp S.subtype_injective) r r' h
  isZero_H1 S := by
    -- As above, `Rep.res S.subtype (Rep.res f _)` is `Rep.res (f.comp S.subtype) _` by definition.
    have hb := f.ihomPrecomp_bijective (φ := 𝟙 (Rep.res f X)) Function.bijective_id A
    exact (hα.isZero_H1_of_injective (f := f.comp S.subtype) (hf.comp S.subtype_injective)).of_iso
      (groupCohomology.mapIso (MulEquiv.refl S) (B := Rep.res (f.comp S.subtype) ((ihom X).obj A))
        (A := Rep.res S.subtype ((ihom (Rep.res f X)).obj (Rep.res f A)))
        (LinearEquiv.ofBijective (f.ihomPrecomp (𝟙 (Rep.res f X)) A).hom.toLinearMap hb)
        (fun s ↦ LinearMap.ext (Rep.hom_comm_apply (f.ihomPrecomp (𝟙 (Rep.res f X)) A) s)) 1).symm

/-- **Invariance under isomorphisms of the coefficients.** Let `(X, A, α)` be a Tate–Nakayama
triple, `eX : X' ≅ X` and `eA : A ≅ A'`. Then `(X', A', α')` is a Tate–Nakayama triple, where
`α'` is the image of `α` under the map `ℓ ↦ eA ∘ ℓ ∘ eX` from `Hom(X, A)` to `Hom(X', A')`. -/
theorem of_iso (hα : IsTateNakayamaTriple X A α) {X' A' : Rep ℤ G} (eX : X' ≅ X) (eA : A ≅ A') :
    IsTateNakayamaTriple X' A' (groupCohomology.map (MonoidHom.id G)
      ((MonoidalClosed.pre eX.hom).app A ≫ (ihom X').map eA.hom) 2 α) where
  cupEv_bijective S _ r r' h := by
    have hX := ConcreteCategory.bijective_of_isIso
      ((tateCohomologyFunctor r).mapIso ((resFunctor S.subtype).mapIso eX)).hom
    have hA := ConcreteCategory.bijective_of_isIso
      ((tateCohomologyFunctor r').mapIso ((resFunctor S.subtype).mapIso eA)).hom
    refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr
      (hA.comp ((hα.cupEv_bijective S r r' h).comp hX))
    exact (congrArg (cupEv (Rep.res S.subtype X') (Rep.res S.subtype A') r 2 r' h x)
      ((congrArg _ (map_ihomPrecomp_map_pre_comp_ihom_map S.subtype eX.hom eA.hom α)).trans
        (isoGroupCohomology_inv_map _ _))).trans
      (cupEv_map_pre_comp_ihom_map ((resFunctor S.subtype).map eX.hom)
        ((resFunctor S.subtype).map eA.hom) r 2 r' h x _)
  isZero_H1 S := by
    let i : (ihom X').obj A' ≅ (ihom X).obj A :=
      (ihom X').mapIso eA.symm ≪≫ (MonoidalClosed.internalHom.mapIso eX.symm.op).app A
    exact (hα.isZero_H1 S).of_iso
      ((groupCohomology.functor ℤ S 1).mapIso ((resFunctor S.subtype).mapIso i))

end IsTateNakayamaTriple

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
  have hcard' (p : ℕ) [Fact p.Prime] (T : Subgroup S) (hT : IsPGroup p T) :
      Nat.card (groupCohomology (Rep.res T.subtype (Rep.res S.subtype A)) 2) = Nat.card T := by
    rw [Nat.card_congr (groupCohomology.resMapSubtypeIso A T 2).toLinearEquiv.toEquiv,
      hcard p _ (hT.map S.subtype), Subgroup.card_map_of_injective S.subtype_injective]
  refine cup_bijective_of_forall_isPGroup_of_lTensor_injective (𝟙_ (Rep ℤ S))
    (Rep.res S.subtype A) _
    (fun p _ T hT ↦ (h1 p _ (hT.map S.subtype)).of_iso (groupCohomology.resMapSubtypeIso A T 1))
    (fun p _ T hT x ↦ ?_) (fun p _ T hT ↦ hcard' p T hT)
    (fun f _ hf _ _ ↦ Module.Flat.lTensor_preserves_injective_linearMap (M := ℤ) f hf) r r' h
  have hgen := groupCohomology.zmultiples_map_subtype_eq_top
    (Nat.padicValNat_def ▸ (pow_multiplicity_dvd p (Nat.card S)).trans
      (groupCohomology.natCard_dvd_addOrderOf_map_subtype hu S)) hT (hcard' p T hT)
  exact AddSubgroup.mem_zmultiples_iff.1 (hgen ▸ AddSubgroup.mem_top x)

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
    let I := _root_.TateCohomology.isoGroupCohomology (R := ℤ) (G := S) 2
    let v := groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2 u
    -- The trivial representation `ℤ` is the monoidal unit by definition, over `G` and over `S`.
    change Function.Bijective fun x : tateCohomology (𝟙_ (Rep ℤ S)) r ↦
      cupEv (𝟙_ (Rep ℤ S)) (Rep.res S.subtype A) r 2 r' h x
        ((I.app _).inv (groupCohomology.map S.subtype
          (S.subtype.ihomPrecomp (𝟙 (Rep.res S.subtype (𝟙_ (Rep ℤ G)))) A) 2
            (groupCohomology.map (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := A)).inv 2 u)))
    -- The restriction of `u` in `H²(G, Hom(ℤ, A))` is the restriction `v` of `u` in `H²(G, A)`.
    have hres : groupCohomology.map (MonoidHom.id G) (MonoidalClosed.unitIsoSelf (X := A)).inv 2 ≫
        groupCohomology.map S.subtype
          (S.subtype.ihomPrecomp (𝟙 (Rep.res S.subtype (𝟙_ (Rep ℤ G)))) A) 2 =
        groupCohomology.map S.subtype (𝟙 (Rep.res S.subtype A)) 2 ≫
          groupCohomology.map (MonoidHom.id S)
            (MonoidalClosed.unitIsoSelf (X := Rep.res S.subtype A)).inv 2 :=
      (groupCohomology.map_comp _ _ _ _ 2).symm.trans
        ((groupCohomology.map_congr rfl (congrArg (fun φ ↦ φ.hom.toLinearMap)
          (S.subtype.map_unitIsoSelf_inv_comp_ihomPrecomp A)) 2).trans
            (groupCohomology.map_comp S.subtype (MonoidHom.id S) (𝟙 _) _ 2))
    have hv := ConcreteCategory.congr_hom hres u
    have hI : (I.app _).inv (groupCohomology.map (MonoidHom.id S)
        (MonoidalClosed.unitIsoSelf (X := Rep.res S.subtype A)).inv 2 v) =
        (tateCohomologyFunctor 2).map (MonoidalClosed.unitIsoSelf (X := Rep.res S.subtype A)).inv
          ((I.app _).inv v) :=
      isoGroupCohomology_inv_map _ v
    have hiso := ConcreteCategory.bijective_of_isIso
      ((tateCohomologyFunctor r').map (λ_ (Rep.res S.subtype A)).hom)
    refine (congrArg Function.Bijective (funext fun x ↦ ?_)).mpr
      (hiso.comp (cup_map_subtype_bijective A u h1 hu hcard S r r' h))
    exact (congrArg _ ((congrArg (I.app _).inv hv).trans hI)).trans
      (cupEv_map_unitIsoSelf_inv _ r 2 r' h x _)
  isZero_H1 S := by
    have h : Limits.IsZero (groupCohomology (Rep.res S.subtype A) 1) :=
      groupCohomology.isZero_of_isZero_sylow (Rep.res S.subtype A) 0 fun p _ _ ↦
        let P : Sylow p S := default
        ⟨P, (h1 p _ (P.isPGroup.map S.subtype)).of_iso
          (groupCohomology.resMapSubtypeIso A (P : Subgroup S) 1)⟩
    -- `Rep.trivial ℤ G ℤ` is the monoidal unit by definition, so `unitIsoSelf` applies.
    exact h.of_iso ((groupCohomology.functor ℤ S 1).mapIso
      ((resFunctor S.subtype).mapIso (MonoidalClosed.unitIsoSelf (X := A))))

end TauCeti.TateCohomology
