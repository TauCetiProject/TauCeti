/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.OreLocalization.Ring
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Group.Submonoid.MulOpposite

/-!
# Ore localizations of normalizing submonoids and subalgebras

This file develops Ore localization along submonoids of units that normalize a subobject,
together with inclusion morphisms and subalgebra identifications.

For a submonoid `S` of a submonoid or subalgebra `A ⊆ M` consisting of units of `M` whose
conjugation preserves `A`, left and right conjugation yield left and right Ore conditions on `S`
(`OreLocalization.oreSetOfNormalizing` and `OreLocalization.oreSetOpOfNormalizing`). These are
provided as definitions rather than global instances to avoid typeclass diamonds on commutative
rings or trivial submonoids.

For an inclusion `S ≤ T` of Ore sets in an `R₀`-algebra `R`, `OreLocalization.mapOfLE` gives the
canonical `R₀`-algebra map `R[S⁻¹] →ₐ[R₀] R[T⁻¹]`. For an inclusion `A ≤ A'` of subalgebras of
`B` where `A'` is generated over `A` by inverses of elements of `S`,
`Subalgebra.oreLocalizationEquiv` identifies `A[S⁻¹]` with `A'` compatibly with
`OreLocalization.mapOfLE`.

## Main definitions

* `OreLocalization.mapOfLE`: functoriality of Ore localization under inclusion of Ore sets.
* `OreLocalization.oreSetOfNormalizing`: left Ore set structure from left-normalizing ambient
  units.
* `OreLocalization.oreSetOpOfNormalizing`: right Ore set structure (as a left Ore set on the
  opposite submonoid) from right-normalizing ambient units.
* `Subalgebra.oreLocalizationEquiv`: the algebra equivalence `A[S⁻¹] ≃ₐ[R] A'` when `A'` is
  obtained from `A` by adjoining inverses of `S`.

## Main results

* `OreLocalization.universalMulHom_injective`, `OreLocalization.universalHom_injective`,
  `OreLocalization.universalAlgHom_injective`: injectivity of universal lifts out of Ore
  localizations when the base map is injective.
* `OreLocalization.exists_unit_normalizing_left_of_mem_closure` and
  `OreLocalization.exists_unit_normalizing_right_of_mem_closure`: closure of normalizing-unit
  properties under submonoid generation.
* `Subalgebra.oreLocalizationEquiv_comp_mapOfLE`: compatibility of `oreLocalizationEquiv` with
  enlarging the localized submonoid.
-/

public section

namespace OreLocalization

section Injectivity

variable {R T : Type*}

private theorem injective_of_apply_oreDiv [Monoid R] [Monoid T] {S : Submonoid R} [OreSet S]
    (φ : OreLocalization S R → T) (f : R →* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s)
    (hφ : ∀ (r : R) (s : S), φ (r /ₒ s) = ((fS s)⁻¹ : Tˣ) * f r)
    (hinj : Function.Injective f) : Function.Injective φ := by
  intro x y hxy
  induction x using OreLocalization.ind with | _ r₁ s₁
  induction y using OreLocalization.ind with | _ r₂ s₂
  rw [hφ, hφ] at hxy
  obtain ⟨v, u, h⟩ := oreCondition (s₂ : R) s₁
  have hnum : (u : R) * r₂ = v * r₁ := by
    apply hinj
    have hmul : (fS s₂ : T) * (((fS s₁)⁻¹ : Tˣ) * f r₁) = f r₂ := by
      rw [hxy, ← mul_assoc, Units.mul_inv, one_mul]
    calc
      f ((u : R) * r₂) = f u * f r₂ := map_mul f _ _
      _ = (fS u : T) * ((fS s₂ : T) * (((fS s₁)⁻¹ : Tˣ) * f r₁)) := by rw [hf u, hmul]
      _ = ((fS u : T) * fS s₂) * ((fS s₁)⁻¹ : Tˣ) * f r₁ := by simp only [mul_assoc]
      _ = f ((u : R) * s₂) * ((fS s₁)⁻¹ : Tˣ) * f r₁ := by rw [← hf u, ← hf s₂, ← map_mul]
      _ = f (v * s₁) * ((fS s₁)⁻¹ : Tˣ) * f r₁ := by rw [h]
      _ = f v * ((fS s₁ : T) * ((fS s₁)⁻¹ : Tˣ)) * f r₁ := by
        simp only [map_mul, hf s₁, mul_assoc]
      _ = f (v * r₁) := by simp only [Units.mul_inv, mul_one, map_mul]
  exact oreDiv_eq_iff.mpr ⟨u, v, hnum, h⟩

/-- The universal multiplicative lift of an injective monoid homomorphism is injective. -/
theorem universalMulHom_injective [Monoid R] [Monoid T] {S : Submonoid R} [OreSet S]
    (f : R →* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalMulHom f fS hf) :=
  injective_of_apply_oreDiv _ f fS hf (fun _ _ ↦ universalMulHom_apply f fS hf) hinj

/-- The universal ring lift of an injective ring homomorphism is injective. -/
theorem universalHom_injective [Semiring R] [Semiring T] {S : Submonoid R} [OreSet S]
    (f : R →+* T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalHom f fS hf) :=
  injective_of_apply_oreDiv _ f.toMonoidHom fS hf (fun _ _ ↦ universalHom_apply f fS hf) hinj

/-- The universal algebra lift of an injective algebra homomorphism is injective. -/
theorem universalAlgHom_injective {R₀ : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
    [Semiring T] [Algebra R₀ T] {S : Submonoid R} [OreSet S]
    (f : R →ₐ[R₀] T) (fS : S →* Tˣ) (hf : ∀ s : S, f s = fS s) (hinj : Function.Injective f) :
    Function.Injective (universalAlgHom f fS hf) :=
  injective_of_apply_oreDiv _ f.toMonoidHom fS hf (fun r s ↦ universalAlgHom_apply f fS hf r s) hinj

end Injectivity

section MapOfLE

variable (R₀ : Type*) {R : Type*} [CommSemiring R₀] [Semiring R] [Algebra R₀ R]
  {S T : Submonoid R} [OreSet S] [OreSet T]

/-- The canonical `R₀`-algebra map `R[S⁻¹] →ₐ[R₀] R[T⁻¹]` induced by an inclusion `S ≤ T` of
Ore sets. -/
noncomputable def mapOfLE (hST : S ≤ T) : OreLocalization S R →ₐ[R₀] OreLocalization T R :=
  universalAlgHom (numeratorAlgHom R₀ (S := T))
    { toFun s := numeratorUnit ⟨s.val, hST s.property⟩
      map_one' := Units.ext (by simp [numeratorUnit, OreLocalization.one_def])
      map_mul' s₁ s₂ := Units.ext (by simp [numeratorUnit, ← mul_div_one]) }
    (fun s ↦ (numeratorAlgHom_apply R₀ (S := T) s.val).trans rfl)

@[simp]
theorem mapOfLE_apply (hST : S ≤ T) (r : R) (s : S) :
    mapOfLE R₀ hST (r /ₒ s) = r /ₒ ⟨s.val, hST s.property⟩ := by
  rw [mapOfLE, universalAlgHom_apply]
  simp [numeratorUnit]

theorem mapOfLE_numeratorHom (hST : S ≤ T) (r : R) :
    mapOfLE R₀ hST (numeratorHom r) = numeratorHom r := by
  rw [mapOfLE, universalAlgHom_numeratorHom, numeratorAlgHom_apply]

@[simp]
theorem mapOfLE_comp_numeratorAlgHom (hST : S ≤ T) :
    (mapOfLE R₀ hST).comp (numeratorAlgHom R₀) = numeratorAlgHom R₀ :=
  universalAlgHom_comp_numeratorAlgHom _ _ _

@[simp]
theorem mapOfLE_self (S : Submonoid R) [OreSet S] :
    mapOfLE R₀ (le_refl S) = AlgHom.id R₀ (OreLocalization S R) :=
  algHom_ext <| by simp

@[simp]
theorem mapOfLE_comp {U : Submonoid R} [OreSet U] (hST : S ≤ T) (hTU : T ≤ U) :
    (mapOfLE R₀ hTU).comp (mapOfLE R₀ hST) = mapOfLE R₀ (hST.trans hTU) :=
  algHom_ext <| by
    rw [AlgHom.comp_assoc, mapOfLE_comp_numeratorAlgHom, mapOfLE_comp_numeratorAlgHom,
      mapOfLE_comp_numeratorAlgHom]

/-- Composing a universal lift out of `R[T⁻¹]` with `mapOfLE` yields the corresponding universal
lift out of `R[S⁻¹]`. -/
theorem universalAlgHom_comp_mapOfLE {A : Type*} [Semiring A] [Algebra R₀ A]
    (hST : S ≤ T) (f : R →ₐ[R₀] A) (fT : T →* Aˣ) (hfT : ∀ t : T, f t = fT t) :
    (universalAlgHom f fT hfT).comp (mapOfLE R₀ hST) =
      universalAlgHom f (fT.comp (Submonoid.inclusion hST))
        (fun s ↦ hfT ⟨s.val, hST s.property⟩) := by
  apply algHom_ext
  apply AlgHom.ext
  intro r
  simp only [AlgHom.comp_apply, numeratorAlgHom_apply, mapOfLE_numeratorHom]
  rw [universalAlgHom_numeratorHom]
  exact (universalAlgHom_numeratorHom f (fT.comp (Submonoid.inclusion hST)) _ r).symm

end MapOfLE

section Normalizing

variable {M C : Type*} [Monoid M] [SetLike C M] [SubmonoidClass C M] {A : C} {S : Submonoid A}

/-- A submonoid of `A ⊆ M` consisting of units of `M` whose left conjugation preserves `A`
satisfies the left Ore condition. Provided via `@[instance_reducible]` as a definition rather
than a global instance to avoid diamonds with commutative or trivial Ore-set instances. -/
@[instance_reducible]
noncomputable def oreSetOfNormalizing (hunit : ∀ s : S, IsUnit ((s : A) : M))
    (hnorm : ∀ (s : S) (a : A), ((s : A) : M) * (a : M) * ((hunit s).unit⁻¹ : Mˣ) ∈ A) :
    OreSet S where
  ore_right_cancel r₁ r₂ s h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    exact Subtype.ext <| (hunit s).mul_left_injective <| congrArg (fun x : A ↦ (x : M)) h
  oreNum a s := ⟨((s : A) : M) * (a : M) * ((hunit s).unit⁻¹ : Mˣ), hnorm s a⟩
  oreDenom _ s := s
  ore_eq a s := by
    apply Subtype.ext
    simp [mul_assoc]

@[simp]
theorem oreSetOfNormalizing_oreDenom (hunit : ∀ s : S, IsUnit ((s : A) : M))
    (hnorm : ∀ (s : S) (a : A), ((s : A) : M) * (a : M) * ((hunit s).unit⁻¹ : Mˣ) ∈ A)
    (a : A) (s : S) :
    @oreDenom A _ S (oreSetOfNormalizing hunit hnorm) a s = s :=
  (rfl)

@[simp]
theorem coe_oreSetOfNormalizing_oreNum (hunit : ∀ s : S, IsUnit ((s : A) : M))
    (hnorm : ∀ (s : S) (a : A), ((s : A) : M) * (a : M) * ((hunit s).unit⁻¹ : Mˣ) ∈ A)
    (a : A) (s : S) :
    ((@oreNum A _ S (oreSetOfNormalizing hunit hnorm) a s : A) : M) =
      ((s : A) : M) * (a : M) * ((hunit s).unit⁻¹ : Mˣ) :=
  (rfl)

/-- A submonoid of `A ⊆ M` consisting of units of `M` whose right conjugation preserves `A`
satisfies the right Ore condition, realized as a left `OreSet` on `S.op : Submonoid Aᵐᵒᵖ`.
Provided via `@[instance_reducible]` as a definition rather than a global instance to avoid
diamonds with commutative or trivial Ore-set instances. -/
@[instance_reducible]
noncomputable def oreSetOpOfNormalizing (hunit : ∀ s : S, IsUnit ((s : A) : M))
    (hnorm : ∀ (s : S) (a : A), ((hunit s).unit⁻¹ : Mˣ) * (a : M) * ((s : A) : M) ∈ A) :
    OreSet S.op where
  ore_right_cancel r₁ r₂ s h := by
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, one_mul]
    apply MulOpposite.unop_injective
    exact Subtype.ext <| (hunit ⟨s.val.unop, s.property⟩).mul_right_injective <|
      congrArg (fun x : Aᵐᵒᵖ ↦ (x.unop : M)) h
  oreNum a s :=
    MulOpposite.op ⟨((hunit ⟨s.val.unop, s.property⟩).unit⁻¹ : Mˣ) * (a.unop : M) *
      ((s.val.unop : A) : M), hnorm ⟨s.val.unop, s.property⟩ a.unop⟩
  oreDenom _ s := s
  ore_eq a s := by
    apply MulOpposite.unop_injective
    apply Subtype.ext
    have hmul : ((s.val.unop : A) : M) *
        ((hunit ⟨s.val.unop, s.property⟩).unit⁻¹ : Mˣ) = 1 := by simp
    simp only [MulOpposite.unop_mul, MulMemClass.coe_mul, MulOpposite.unop_op, mul_assoc]
    rw [← mul_assoc ((s.val.unop : A) : M), hmul, one_mul]

@[simp]
theorem oreSetOpOfNormalizing_oreDenom (hunit : ∀ s : S, IsUnit ((s : A) : M))
    (hnorm : ∀ (s : S) (a : A), ((hunit s).unit⁻¹ : Mˣ) * (a : M) * ((s : A) : M) ∈ A)
    (a : Aᵐᵒᵖ) (s : S.op) :
    @oreDenom Aᵐᵒᵖ _ S.op (oreSetOpOfNormalizing hunit hnorm) a s = s :=
  (rfl)

@[simp]
theorem unop_oreSetOpOfNormalizing_oreNum (hunit : ∀ s : S, IsUnit ((s : A) : M))
    (hnorm : ∀ (s : S) (a : A), ((hunit s).unit⁻¹ : Mˣ) * (a : M) * ((s : A) : M) ∈ A)
    (a : Aᵐᵒᵖ) (s : S.op) :
    (((@oreNum Aᵐᵒᵖ _ S.op (oreSetOpOfNormalizing hunit hnorm) a s).unop : A) : M) =
      ((hunit ⟨s.val.unop, s.property⟩).unit⁻¹ : Mˣ) * (a.unop : M) * ((s.val.unop : A) : M) :=
  (rfl)

/-- If every generator in `T ⊆ A` is a unit of `M` whose left conjugation preserves `A`, then the
same holds for every element of `Submonoid.closure T`. -/
theorem exists_unit_normalizing_left_of_mem_closure {T : Set A}
    (hT : ∀ x ∈ T, ∃ u : Mˣ, (u : M) = (x : M) ∧
      ∀ a ∈ A, (u : M) * a * (u⁻¹ : Mˣ) ∈ A)
    {m : A} (hm : m ∈ Submonoid.closure T) :
    ∃ u : Mˣ, (u : M) = (m : M) ∧ ∀ a ∈ A, (u : M) * a * (u⁻¹ : Mˣ) ∈ A := by
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact hT x hx
  | one => exact ⟨1, rfl, fun a ha ↦ by simpa using ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, by simp [hu, hv], fun a ha ↦ ?_⟩
    simpa only [Units.val_mul, mul_inv_rev, mul_assoc] using hux _ (hvy a ha)

/-- If every generator in `T ⊆ A` is a unit of `M` whose right conjugation preserves `A`, then the
same holds for every element of `Submonoid.closure T`. -/
theorem exists_unit_normalizing_right_of_mem_closure {T : Set A}
    (hT : ∀ x ∈ T, ∃ u : Mˣ, (u : M) = (x : M) ∧
      ∀ a ∈ A, (u⁻¹ : Mˣ) * a * (u : M) ∈ A)
    {m : A} (hm : m ∈ Submonoid.closure T) :
    ∃ u : Mˣ, (u : M) = (m : M) ∧ ∀ a ∈ A, (u⁻¹ : Mˣ) * a * (u : M) ∈ A := by
  induction hm using Submonoid.closure_induction with
  | mem x hx => exact hT x hx
  | one => exact ⟨1, rfl, fun a ha ↦ by simpa using ha⟩
  | mul x y _ _ hx hy =>
    obtain ⟨u, hu, hux⟩ := hx
    obtain ⟨v, hv, hvy⟩ := hy
    refine ⟨u * v, by simp [hu, hv], fun a ha ↦ ?_⟩
    simpa only [Units.val_mul, mul_inv_rev, mul_assoc] using hvy _ (hux a ha)

end Normalizing

end OreLocalization

namespace Subalgebra

section OreLocalizationEquiv

variable {R B : Type*} [CommSemiring R] [Semiring B] [Algebra R B]
  {A A' : Subalgebra R B} (hAA' : A ≤ A') (S : Submonoid A) [OreLocalization.OreSet S]

/-- If `A ≤ A'` are `R`-subalgebras of `B` and `A'` is generated over `A` by right inverses of a
left Ore set `S ⊆ A` whose elements become units in `A'`, then `A[S⁻¹]` is canonically
`R`-algebra isomorphic to `A'`. -/
noncomputable def oreLocalizationEquiv
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) :
    OreLocalization S A ≃ₐ[R] A' :=
  let fS : S →* A'ˣ :=
    { toFun s := (hunit s).unit
      map_one' := Units.ext (map_one _)
      map_mul' s₁ s₂ := Units.ext (map_mul _ _ _) }
  let φ : OreLocalization S A →ₐ[R] A' :=
    OreLocalization.universalAlgHom (Subalgebra.inclusion hAA') fS
      (fun s ↦ (hunit s).unit_spec.symm)
  AlgEquiv.ofBijective φ
    ⟨OreLocalization.universalAlgHom_injective _ _ _ (Subalgebra.inclusion_injective hAA'),
      fun a' ↦ by
        have hle : A' ≤ (A'.val.comp φ).range := by
          refine hgen.trans (sup_le ?_ (Algebra.adjoin_le ?_))
          · intro a ha
            exact ⟨OreLocalization.numeratorHom ⟨a, ha⟩, by simp [φ]⟩
          · rintro b ⟨s, hb⟩
            refine ⟨(1 : A) /ₒ s, ?_⟩
            have hinv : ((((hunit s).unit⁻¹ : A'ˣ) : B)) * ((s : A) : B) = 1 := by
              have hval := congrArg (fun u : A'ˣ ↦ ((u : A') : B)) (inv_mul_cancel (hunit s).unit)
              simpa only [Units.val_mul, Subalgebra.coe_mul, (hunit s).unit_spec,
                Subalgebra.coe_inclusion, Units.val_one, OneMemClass.coe_one] using hval
            have heq : (A'.val.comp φ) ((1 : A) /ₒ s) = (((hunit s).unit⁻¹ : A'ˣ) : B) := by
              simp [φ, fS]
            rw [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, heq,
              ← mul_one (((hunit s).unit⁻¹ : A'ˣ) : B), ← hb, ← mul_assoc, hinv, one_mul]
        obtain ⟨x, hx⟩ := hle a'.property
        exact ⟨x, Subtype.ext hx⟩⟩

theorem oreLocalizationEquiv_numeratorHom
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) (a : A) :
    oreLocalizationEquiv hAA' S hunit hgen (OreLocalization.numeratorHom a) =
      Subalgebra.inclusion hAA' a :=
  OreLocalization.universalAlgHom_numeratorHom _ _ _ a

@[simp]
theorem oreLocalizationEquiv_symm_inclusion
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) (a : A) :
    (oreLocalizationEquiv hAA' S hunit hgen).symm (Subalgebra.inclusion hAA' a) =
      OreLocalization.numeratorHom a :=
  (oreLocalizationEquiv hAA' S hunit hgen).symm_apply_eq.mpr
    (oreLocalizationEquiv_numeratorHom hAA' S hunit hgen a).symm

theorem oreLocalizationEquiv_apply
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (a : A) (s : S) :
    oreLocalizationEquiv hAA' S hunit hgen (a /ₒ s) =
      ((hunit s).unit⁻¹ : A'ˣ) * Subalgebra.inclusion hAA' a :=
  OreLocalization.universalAlgHom_apply _ _ _ a s

theorem coe_oreLocalizationEquiv_one_oreDiv
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) (s : S) :
    ((oreLocalizationEquiv hAA' S hunit hgen ((1 : A) /ₒ s) : A') : B) =
      (((hunit s).unit⁻¹ : A'ˣ) : B) := by
  simp [oreLocalizationEquiv_apply]

/-- When an element `s : S` coincides in `B` with an ambient unit `u : Bˣ`, `oreLocalizationEquiv`
maps `(1 : A) /ₒ s` to `u⁻¹`. -/
theorem coe_oreLocalizationEquiv_one_oreDiv_eq_inv
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (s : S) {u : Bˣ} (hu : (u : B) = ((s : A) : B)) :
    ((oreLocalizationEquiv hAA' S hunit hgen ((1 : A) /ₒ s) : A') : B) = ((u⁻¹ : Bˣ) : B) := by
  rw [coe_oreLocalizationEquiv_one_oreDiv]
  have hmul := congrArg (fun x : A' ↦ (x : B)) (IsUnit.mul_val_inv (hunit s))
  simp only [Subalgebra.coe_mul, Subalgebra.coe_inclusion, OneMemClass.coe_one, ← hu] at hmul
  calc
    (((hunit s).unit⁻¹ : A'ˣ) : B)
      = ((u⁻¹ : Bˣ) : B) * ((u : B) * (((hunit s).unit⁻¹ : A'ˣ) : B)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
    _ = ((u⁻¹ : Bˣ) : B) * 1 := by rw [hmul]
    _ = ((u⁻¹ : Bˣ) : B) := mul_one _

/-- Any `R`-algebra homomorphism `A[S⁻¹] →ₐ[R] A'` agreeing with `Subalgebra.inclusion hAA'` on
numerators coincides with `oreLocalizationEquiv`. -/
theorem oreLocalizationEquiv_unique
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (φ : OreLocalization S A →ₐ[R] A')
    (hφ : ∀ a : A, φ (OreLocalization.numeratorHom a) = Subalgebra.inclusion hAA' a) :
    φ = (oreLocalizationEquiv hAA' S hunit hgen).toAlgHom := by
  apply OreLocalization.algHom_ext
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply, OreLocalization.numeratorAlgHom_apply, AlgEquiv.coe_toAlgHom,
    oreLocalizationEquiv_numeratorHom]
  exact hφ a

/-- Enlarging the localized submonoid and target subalgebra commutes with `oreLocalizationEquiv`
via `OreLocalization.mapOfLE` and `Subalgebra.inclusion`. -/
theorem oreLocalizationEquiv_comp_mapOfLE {A₁ A₂ : Subalgebra R B}
    (hAA₁ : A ≤ A₁) (hA₁₂ : A₁ ≤ A₂)
    {S₁ S₂ : Submonoid A} [OreLocalization.OreSet S₁] [OreLocalization.OreSet S₂]
    (hS₁₂ : S₁ ≤ S₂)
    (hunit₁ : ∀ s : S₁, IsUnit (Subalgebra.inclusion hAA₁ s))
    (hgen₁ : A₁ ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S₁, ((s : A) : B) * b = 1})
    (hunit₂ : ∀ s : S₂, IsUnit (Subalgebra.inclusion (hAA₁.trans hA₁₂) s))
    (hgen₂ : A₂ ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S₂, ((s : A) : B) * b = 1}) :
    (oreLocalizationEquiv (hAA₁.trans hA₁₂) S₂ hunit₂ hgen₂).toAlgHom.comp
        (OreLocalization.mapOfLE R hS₁₂) =
      (Subalgebra.inclusion hA₁₂).comp
        (oreLocalizationEquiv hAA₁ S₁ hunit₁ hgen₁).toAlgHom := by
  apply OreLocalization.algHom_ext
  apply AlgHom.ext
  intro a
  simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, OreLocalization.numeratorAlgHom_apply,
    OreLocalization.mapOfLE_numeratorHom]
  rw [oreLocalizationEquiv_numeratorHom, oreLocalizationEquiv_numeratorHom]
  exact Subtype.ext rfl

end OreLocalizationEquiv

end Subalgebra
