/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.GroupTheory.MonoidLocalization.Lemmas
public import Mathlib.Tactic.Abel
public import TauCeti.GroupTheory.MonoidLocalization.GrothendieckGroup

/-!
# The Grothendieck ring of a semiring

Mathlib's `Algebra.GrothendieckAddGroup M` is the group completion of an additive commutative
monoid `M`, realized as the localization of `M` at its top submonoid. When `M` carries a semiring
structure the completion carries a ring structure, uniquely determined by the requirement that
the canonical map `Algebra.GrothendieckAddGroup.of` be multiplicative, and it is commutative when
the semiring is. This file constructs that ring.

The multiplication is built from the universal property rather than from the underlying
quotient: multiplication by a fixed element of the semiring extends to an additive endomorphism
of the completion, and the assignment of that endomorphism is itself additive, so it extends
once more. No well-definedness computation on the localization relation is needed, and no
cancellativity hypothesis is used.

## Main definitions

* `Algebra.GrothendieckAddGroup.liftAddEquiv`: Mathlib's `lift` as an additive isomorphism.
* `Algebra.GrothendieckAddGroup.lift₂`: the extension of a biadditive map `M → N → G` to the
  Grothendieck groups of `M` and `N`.
* `Algebra.GrothendieckAddGroup.prodEquiv`, `Algebra.GrothendieckAddGroup.piEquiv`: the
  Grothendieck group of a product, binary or of an arbitrary family, is the product of the
  Grothendieck groups.
* `Algebra.GrothendieckAddGroup.natIntLocalizationMap` and
  `Algebra.GrothendieckAddGroup.natIntLocalizationMap_apply`: the localization map witnessing `ℤ`
  as the Grothendieck group of `ℕ`.
* `Algebra.GrothendieckAddGroup.congr`: an isomorphism `M ≃+ N` induces an isomorphism of
  group completions.
* `Algebra.GrothendieckAddGroup.addEquivInt`: an isomorphism `M ≃+ ℕ` induces
  `GrothendieckAddGroup M ≃+ ℤ`.
* `Algebra.GrothendieckAddGroup.instRing` and `Algebra.GrothendieckAddGroup.instCommRing`: the
  ring structure, commutative when the semiring is.
* `Algebra.GrothendieckAddGroup.ofRingHom`: the canonical semiring map into the completion.
* `Algebra.GrothendieckAddGroup.liftRingHom`: the universal property, as an equivalence between
  semiring homomorphisms out of `S` into a ring and ring homomorphisms out of the completion.

## References

* [*Grothendieck group*, Wikipedia](https://en.wikipedia.org/wiki/Grothendieck_group)
-/

public section

namespace Algebra.GrothendieckAddGroup

variable {M : Type*} [AddCommMonoid M] {N : Type*} [AddCommMonoid N] {G : Type*} [AddCommGroup G]

/-! ### The universal property, in additive form -/

/-- The localization map witnessing `ℤ` as the Grothendieck group of `ℕ`. -/
def natIntLocalizationMap : (⊤ : AddSubmonoid ℕ).LocalizationMap ℤ where
  __ := Nat.castAddMonoidHom ℤ
  isLocalizationMap := AddSubmonoid.isLocalizationMap_top_nat_int

/-- Evaluating `natIntLocalizationMap` on a natural number yields its cast to `ℤ`. -/
@[simp]
theorem natIntLocalizationMap_apply (n : ℕ) : natIntLocalizationMap n = (n : ℤ) :=
  (rfl)

/-- An additive isomorphism `M ≃+ N` induces an isomorphism `GrothendieckAddGroup M ≃+
GrothendieckAddGroup N` of group completions. -/
noncomputable def congr (e : M ≃+ N) : GrothendieckAddGroup M ≃+ GrothendieckAddGroup N :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).addEquivOfAddEquiv
    (AddLocalization.addMonoidOf (⊤ : AddSubmonoid N)) (AddSubmonoid.map_equiv_top e)

/-- The isomorphism `congr e` sends `of a` to `of (e a)`. -/
theorem congr_of (e : M ≃+ N) (a : M) : congr e (of a) = of (e a) :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).addEquivOfAddEquiv_eq
    (AddSubmonoid.map_equiv_top e) a

/-- An additive isomorphism `M ≃+ ℕ` induces an isomorphism `GrothendieckAddGroup M ≃+ ℤ` of
group completions: `congr e` followed by the identification of the completion of `ℕ` with `ℤ`
given by `natIntLocalizationMap`. -/
noncomputable def addEquivInt (e : M ≃+ ℕ) : GrothendieckAddGroup M ≃+ ℤ :=
  (congr e).trans
    ((AddLocalization.addMonoidOf (⊤ : AddSubmonoid ℕ)).addEquivOfLocalizations
      natIntLocalizationMap)

/-- The isomorphism `addEquivInt e` sends `of a` to `e a`. -/
theorem addEquivInt_of (e : M ≃+ ℕ) (a : M) : addEquivInt e (of a) = e a := by
  rw [addEquivInt, AddEquiv.trans_apply, congr_of]
  exact (AddLocalization.addMonoidOf (⊤ : AddSubmonoid ℕ)).lift_eq _ (e a)

/-- The inverse of `addEquivInt e` sends a natural number `n` to `of (e.symm n)`. -/
theorem addEquivInt_symm_natCast (e : M ≃+ ℕ) (n : ℕ) :
    (addEquivInt e).symm n = of (e.symm n) :=
  (addEquivInt e).symm_apply_eq.2 <| by rw [addEquivInt_of, AddEquiv.apply_symm_apply]

/-- Restricting the extension of `f` along `of` recovers `f`. -/
theorem lift_comp_of (f : M →+ G) : (lift f).comp (of : M →+ _) = f :=
  lift_symm_apply (lift f) ▸ lift.symm_apply_apply f

-- The characteristic equations below are not `@[simp]`: the simp normal form of `of a` is
-- `AddLocalization.addMonoidOf ⊤ a`, because `AddSubmonoid.LocalizationMap.toAddMonoidHom_apply`
-- is a `simp` lemma and `of` is the `AddMonoidHom` attached to that localization map. They are
-- therefore stated for `rw` rather than for `simp`.

/-- Two additive maps out of the Grothendieck group agree as soon as they agree on the image of
the monoid. -/
theorem addHom_ext {F₁ F₂ : GrothendieckAddGroup M →+ G}
    (h : ∀ a : M, F₁ (of a) = F₂ (of a)) : F₁ = F₂ :=
  lift.symm.injective (AddMonoidHom.ext h)

/-- Every element of the Grothendieck group is a difference of two elements of the monoid. -/
theorem exists_eq_sub_of (x : GrothendieckAddGroup M) : ∃ a b : M, x = of a - of b := by
  obtain ⟨⟨a, s⟩, h⟩ := (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).surj x
  exact ⟨a, s, eq_sub_of_add_eq h⟩

/-- The Grothendieck group of a trivial monoid is trivial. -/
instance instSubsingleton [Subsingleton M] : Subsingleton (GrothendieckAddGroup M) :=
  (AddLocalization.addMonoidOf ⊤).subsingleton_of_subsingleton

/-- Two elements of the monoid have the same image in the Grothendieck group exactly when they
become equal after adding a common element. -/
theorem of_eq_of_iff {a b : M} :
    (of a : GrothendieckAddGroup M) = of b ↔ ∃ c : M, a + c = b + c :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid M)).eq_iff_exists.trans
    ⟨fun ⟨c, h⟩ ↦ ⟨c, by rwa [add_comm a, add_comm b]⟩,
      fun ⟨c, h⟩ ↦ ⟨⟨c, trivial⟩, by rwa [add_comm _ a, add_comm _ b]⟩⟩

/-- The universal property of the Grothendieck group, upgraded to an isomorphism of the additive
groups of homomorphisms. -/
noncomputable def liftAddEquiv : (M →+ G) ≃+ (GrothendieckAddGroup M →+ G) :=
  (AddEquiv.mk' lift.symm fun F₁ F₂ => AddMonoidHom.add_comp F₁ F₂ of).symm

@[simp]
theorem coe_liftAddEquiv : ⇑(liftAddEquiv : (M →+ G) ≃+ _) = lift := (rfl)

/-- **The universal property for biadditive maps.** A biadditive map `f : M → N → G` into an
abelian group extends to the Grothendieck groups of `M` and `N`. -/
noncomputable def lift₂ (f : M →+ N →+ G) :
    GrothendieckAddGroup M →+ GrothendieckAddGroup N →+ G :=
  lift (liftAddEquiv.toAddMonoidHom.comp f)

/-- The extension `lift₂ f` of a biadditive map `f` restricts to `f` on the monoids. -/
theorem lift₂_of_of (f : M →+ N →+ G) (a : M) (b : N) : lift₂ f (of a) (of b) = f a b := by
  rw [lift₂, lift_of, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom, coe_liftAddEquiv,
    lift_of]

/-- **Uniqueness for biadditive maps.** Two biadditive maps out of Grothendieck groups agree as soon
as they agree on the images of the monoids. -/
theorem addHom_ext₂ {F₁ F₂ : GrothendieckAddGroup M →+ GrothendieckAddGroup N →+ G}
    (h : ∀ (a : M) (b : N), F₁ (of a) (of b) = F₂ (of a) (of b)) : F₁ = F₂ :=
  addHom_ext fun a ↦ addHom_ext (h a)

/-! ### Products -/

section Prod

/-- **The Grothendieck group of a product.** The group completion of `M × N` is the product of
the group completions of `M` and `N`, `of (a, b) ↦ (of a, of b)`
(`Algebra.GrothendieckAddGroup.prodEquiv_of`). -/
noncomputable def prodEquiv :
    GrothendieckAddGroup (M × N) ≃+ GrothendieckAddGroup M × GrothendieckAddGroup N :=
  AddMonoidHom.toAddEquiv (lift ((of : M →+ _).prodMap (of : N →+ _)))
    ((lift ((of : M × N →+ _).comp (AddMonoidHom.inl M N))).coprod
      (lift ((of : M × N →+ _).comp (AddMonoidHom.inr M N))))
    (addHom_ext fun a ↦ by
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, lift_of,
        AddMonoidHom.coe_prodMap, Prod.map_fst, Prod.map_snd, AddMonoidHom.coprod_apply,
        AddMonoidHom.inl_apply, AddMonoidHom.inr_apply]
      rw [← map_add, Prod.mk_add_mk, add_zero, zero_add])
    (AddMonoidHom.ext fun ⟨x, y⟩ ↦ by
      obtain ⟨a, a', rfl⟩ := exists_eq_sub_of x
      obtain ⟨b, b', rfl⟩ := exists_eq_sub_of y
      simp only [AddMonoidHom.comp_apply, AddMonoidHom.id_apply, AddMonoidHom.coprod_apply,
        map_sub, map_add, lift_of, AddMonoidHom.inl_apply, AddMonoidHom.inr_apply,
        AddMonoidHom.coe_prodMap, Prod.map_apply, map_zero, Prod.mk_sub_mk, Prod.mk_add_mk,
        sub_self, add_zero, zero_add])

-- Not `@[simp]`, like `Algebra.GrothendieckAddGroup.lift_of`: the simp normal form of
-- `of a` is `AddLocalization.addMonoidOf ⊤ a`, so these left-hand sides are not in simp normal
-- form.
/-- `Algebra.GrothendieckAddGroup.prodEquiv` sends `of (a, b)` to `(of a, of b)`. -/
theorem prodEquiv_of (a : M) (b : N) : prodEquiv (of (a, b)) = (of a, of b) := by
  simp only [prodEquiv, AddMonoidHom.toAddEquiv_apply, lift_of, AddMonoidHom.coe_prodMap,
    Prod.map_apply]

/-- The inverse of `Algebra.GrothendieckAddGroup.prodEquiv` sends `(of a, of b)` to
`of (a, b)`. -/
theorem prodEquiv_symm_of (a : M) (b : N) : prodEquiv.symm (of a, of b) = of (a, b) :=
  prodEquiv.symm_apply_eq.2 (prodEquiv_of a b).symm

end Prod

section Pi

variable {ι : Type*} {P : ι → Type*} [∀ i, AddCommMonoid (P i)]

/-- Taking all components, `of a ↦ (of (a i))ᵢ`, is a localization map of the product at its top
submonoid, by Mathlib's `AddSubmonoid.IsLocalizationMap.pi`. -/
private noncomputable def piLocalizationMap :
    (⊤ : AddSubmonoid (∀ i, P i)).LocalizationMap (∀ i, GrothendieckAddGroup (P i)) where
  toFun := Pi.map fun i ↦ AddLocalization.addMonoidOf (⊤ : AddSubmonoid (P i))
  map_add' a b := funext fun i ↦ map_add _ (a i) (b i)
  isLocalizationMap := by
    rw [← AddSubmonoid.pi_top (M := P) .univ]
    exact AddSubmonoid.IsLocalizationMap.pi (fun _ ↦ ⊤) fun i ↦
      (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (P i))).isLocalizationMap

/-- `piLocalizationMap` sends `a` to the family `(of (a i))ᵢ`. -/
private theorem piLocalizationMap_apply (a : ∀ i, P i) :
    piLocalizationMap a = fun i ↦ of (a i) :=
  (rfl)

/-- **The Grothendieck group of a product.** The group completion of `Π i, P i` is the product of
the group completions of the `P i`, `of a ↦ (of (a i))ᵢ`
(`Algebra.GrothendieckAddGroup.piEquiv_of`). No finiteness of the index type is needed: two
families become equal in the completion exactly when they do componentwise, each after adding
its own element. -/
noncomputable def piEquiv :
    GrothendieckAddGroup (∀ i, P i) ≃+ ∀ i, GrothendieckAddGroup (P i) :=
  (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (∀ i, P i))).addEquivOfLocalizations
    piLocalizationMap

-- Not `@[simp]`, like `Algebra.GrothendieckAddGroup.prodEquiv_of`: the simp normal form of
-- `of a` is `AddLocalization.addMonoidOf ⊤ a`.
/-- `Algebra.GrothendieckAddGroup.piEquiv` sends `of a` to the family `(of (a i))ᵢ`. -/
theorem piEquiv_of (a : ∀ i, P i) : piEquiv (of a) = fun i ↦ of (a i) := by
  rw [piEquiv, AddSubmonoid.LocalizationMap.addEquivOfLocalizations_apply,
    ← piLocalizationMap_apply]
  -- `of` is Mathlib's abbreviation for `(AddLocalization.addMonoidOf ⊤).toAddMonoidHom`, so `of a`
  -- is `addMonoidOf ⊤ a` up to coercion, which `exact` sees but `rw [lift_eq]` does not.
  exact (AddLocalization.addMonoidOf (⊤ : AddSubmonoid (∀ i, P i))).lift_eq _ a

/-- The inverse of `Algebra.GrothendieckAddGroup.piEquiv` sends the family `(of (a i))ᵢ` to
`of a`. -/
theorem piEquiv_symm_of (a : ∀ i, P i) : piEquiv.symm (fun i ↦ of (a i)) = of a :=
  piEquiv.symm_apply_eq.2 (piEquiv_of a).symm

end Pi

/-! ### The multiplication -/

section NonUnitalNonAssoc

variable {S : Type*} [NonUnitalNonAssocSemiring S]

/-- Multiplication on the Grothendieck ring of a semiring: the extension of the biadditive map
`fun a b => of (a * b)`. -/
noncomputable instance instMul : Mul (GrothendieckAddGroup S) :=
  ⟨fun x y => lift₂ (AddMonoidHom.mul.compr₂ of) x y⟩

/-- The canonical map into the Grothendieck ring is multiplicative. -/
theorem of_mul_of (a b : S) : (of a : GrothendieckAddGroup S) * of b = of (a * b) :=
  -- By the definition of `instMul`, `of a * of b` is the biadditive extension evaluated at `of a`
  -- and `of b`.
  lift₂_of_of _ a b

/-- The Grothendieck group of a non-unital non-associative semiring is a non-unital
non-associative ring for the induced multiplication. -/
noncomputable instance instNonUnitalNonAssocRing :
    NonUnitalNonAssocRing (GrothendieckAddGroup S) :=
  -- The multiplication is, by definition, evaluation of this biadditive map.
  let mulHom : GrothendieckAddGroup S →+ GrothendieckAddGroup S →+ GrothendieckAddGroup S :=
    lift₂ (AddMonoidHom.mul.compr₂ of)
  { left_distrib x := map_add (mulHom x)
    right_distrib x y := DFunLike.congr_fun (map_add mulHom x y)
    zero_mul := DFunLike.congr_fun (map_zero mulHom)
    mul_zero x := map_zero (mulHom x) }

end NonUnitalNonAssoc

section NonUnitalSemiring

variable {S : Type*} [NonUnitalSemiring S]

/-- The Grothendieck group of a non-unital semiring is a non-unital ring. -/
noncomputable instance instNonUnitalRing : NonUnitalRing (GrothendieckAddGroup S) where
  __ := (inferInstance : NonUnitalNonAssocRing (GrothendieckAddGroup S))
  mul_assoc x y z := by
    obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
    obtain ⟨c, d, rfl⟩ := exists_eq_sub_of y
    obtain ⟨e, f, rfl⟩ := exists_eq_sub_of z
    simp only [sub_mul, mul_sub, of_mul_of, mul_assoc]

end NonUnitalSemiring

section NonAssocSemiring

variable {S : Type*} [NonAssocSemiring S]

/-- The unit of the Grothendieck ring of a semiring. -/
noncomputable instance instOne : One (GrothendieckAddGroup S) := ⟨of 1⟩

/-- The unit of the Grothendieck ring is the image of the unit of the semiring. -/
theorem one_def : (1 : GrothendieckAddGroup S) = of 1 := (rfl)

/-- The Grothendieck group of a possibly nonassociative semiring is a possibly nonassociative
ring. -/
noncomputable instance instNonAssocRing : NonAssocRing (GrothendieckAddGroup S) where
  __ := (inferInstance : NonUnitalNonAssocRing (GrothendieckAddGroup S))
  one_mul x := by
    obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
    rw [one_def, mul_sub, of_mul_of, of_mul_of, one_mul, one_mul]
  mul_one x := by
    obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
    rw [one_def, sub_mul, of_mul_of, of_mul_of, mul_one, mul_one]

end NonAssocSemiring

section Semiring

variable {S : Type*} [Semiring S]

/-- **The Grothendieck ring**: the group completion of the additive monoid underlying a semiring
is a ring, with the multiplication induced by that of the semiring. -/
noncomputable instance instRing : Ring (GrothendieckAddGroup S) where
  __ := (inferInstance : NonUnitalRing (GrothendieckAddGroup S))
  __ := (inferInstance : NonAssocRing (GrothendieckAddGroup S))

end Semiring

section NonAssocSemiring

variable {S : Type*} [NonAssocSemiring S]

/-- The canonical map from a semiring into its Grothendieck ring. -/
noncomputable def ofRingHom : S →+* GrothendieckAddGroup S where
  __ := (of : S →+ GrothendieckAddGroup S)
  map_one' := (one_def).symm
  map_mul' a b := (of_mul_of a b).symm

@[simp]
theorem coe_ofRingHom : ⇑(ofRingHom : S →+* GrothendieckAddGroup S) = of := (rfl)

/-- The canonical ring map agrees with the canonical additive map on elements. -/
theorem ofRingHom_apply (a : S) : ofRingHom a = of a := (rfl)

/-! ### The universal property, in ring form -/

variable {R : Type*} [NonAssocRing R]

/-- Two ring homomorphisms out of the Grothendieck ring agree as soon as they agree on the image
of the semiring. -/
theorem ringHom_ext {F₁ F₂ : GrothendieckAddGroup S →+* R}
    (h : ∀ a : S, F₁ (of a) = F₂ (of a)) : F₁ = F₂ := by
  refine RingHom.ext fun x => ?_
  obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
  rw [map_sub, map_sub, h, h]

/-- **The universal property of the Grothendieck ring**: a semiring homomorphism from `S` to a
ring extends uniquely to the Grothendieck ring of `S`. -/
noncomputable def liftRingHom : (S →+* R) ≃ (GrothendieckAddGroup S →+* R) where
  toFun f :=
    { __ := lift f.toAddMonoidHom
      map_one' := by rw [one_def]; exact (lift_of _ _).trans f.map_one
      map_mul' x y := by
        obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
        obtain ⟨c, d, rfl⟩ := exists_eq_sub_of y
        simp only [sub_mul, mul_sub, of_mul_of, AddMonoidHom.toFun_eq_coe, map_sub,
          lift_of, RingHom.toAddMonoidHom_eq_coe, AddMonoidHom.coe_ofClass, map_mul] }
  invFun F := F.comp ofRingHom
  left_inv f := RingHom.ext fun a => lift_of f.toAddMonoidHom a
  right_inv F := ringHom_ext fun a => lift_of (F.comp ofRingHom).toAddMonoidHom a

/-- The ring-homomorphism extension evaluates to the original semiring homomorphism on each
generator. -/
theorem liftRingHom_apply_of (f : S →+* R) (a : S) : liftRingHom f (of a) = f a :=
  lift_of f.toAddMonoidHom a

/-- The inverse universal-property equivalence restricts a ring homomorphism along
`ofRingHom`. -/
@[simp]
theorem liftRingHom_symm_apply (F : GrothendieckAddGroup S →+* R) :
    liftRingHom.symm F = F.comp ofRingHom := (rfl)

end NonAssocSemiring

/-- The Grothendieck ring of a commutative semiring is commutative. -/
noncomputable instance instCommRing {S : Type*} [CommSemiring S] :
    CommRing (GrothendieckAddGroup S) where
  __ := (inferInstance : Ring (GrothendieckAddGroup S))
  mul_comm x y := by
    obtain ⟨a, b, rfl⟩ := exists_eq_sub_of x
    obtain ⟨c, d, rfl⟩ := exists_eq_sub_of y
    simp only [sub_mul, mul_sub, of_mul_of, mul_comm]
    abel

end Algebra.GrothendieckAddGroup
