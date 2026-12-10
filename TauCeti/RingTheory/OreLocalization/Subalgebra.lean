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
together with subalgebra identifications.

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

* `OreLocalization.oreSetOfNormalizing`: left Ore set structure from left-normalizing ambient
  units.
* `OreLocalization.oreSetOpOfNormalizing`: right Ore set structure (as a left Ore set on the
  opposite submonoid) from right-normalizing ambient units.
* `Subalgebra.oreLocalizationEquiv`: the algebra equivalence `A[S⁻¹] ≃ₐ[R] A'` when `A'` is
  obtained from `A` by adjoining inverses of `S`.

## Main results

* `OreLocalization.exists_unit_normalizing_left_of_mem_closure` and
  `OreLocalization.exists_unit_normalizing_right_of_mem_closure`: closure of normalizing-unit
  properties under submonoid generation.
* `Subalgebra.oreLocalizationEquiv_comp_mapOfLE`: compatibility of `oreLocalizationEquiv` with
  enlarging the localized submonoid.
-/

public section

namespace OreLocalization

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

private noncomputable def oreLocalizationLift
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s)) : OreLocalization S A →ₐ[R] A' :=
  OreLocalization.universalAlgHom (Subalgebra.inclusion hAA')
    (IsUnit.liftRight ((Subalgebra.inclusion hAA').toMonoidHom.comp S.subtype) hunit)
    (fun s ↦ (hunit s).unit_spec.symm)

private theorem coe_oreLocalizationLift_one_oreDiv_of_mul_eq_one
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s)) (s : S) {b : B}
    (hb : ((s : A) : B) * b = 1) :
    (oreLocalizationLift hAA' S hunit ((1 : A) /ₒ s) : B) = b := by
  have hφ : oreLocalizationLift hAA' S hunit ((1 : A) /ₒ s) =
      ((hunit s).unit⁻¹ : A'ˣ) * Subalgebra.inclusion hAA' 1 :=
    OreLocalization.universalAlgHom_apply _ _ _ 1 s
  rw [hφ, map_one, mul_one]
  let v := Units.map A'.val.toMonoidHom (hunit s).unit
  change (v⁻¹ : Bˣ).val = b
  apply v.inv_eq_of_mul_eq_one_right
  simpa [v] using hb

private theorem oreLocalizationLift_surjective
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) :
    Function.Surjective (oreLocalizationLift hAA' S hunit) := by
  let φ := oreLocalizationLift hAA' S hunit
  have hle : A' ≤ (A'.val.comp φ).range := by
    refine hgen.trans (sup_le ?_ (Algebra.adjoin_le ?_))
    · intro a ha
      refine (AlgHom.mem_range _).mpr ⟨OreLocalization.numeratorHom ⟨a, ha⟩, ?_⟩
      simp [φ, oreLocalizationLift]
    · rintro b ⟨s, hb⟩
      exact (AlgHom.mem_range _).mpr
        ⟨(1 : A) /ₒ s, coe_oreLocalizationLift_one_oreDiv_of_mul_eq_one hAA' S hunit s hb⟩
  intro a'
  obtain ⟨x, hx⟩ := (AlgHom.mem_range _).mp (hle a'.property)
  exact ⟨x, Subtype.ext hx⟩

/-- If `A ≤ A'` are `R`-subalgebras of `B` and `A'` is generated over `A` by right inverses of a
left Ore set `S ⊆ A` whose elements become units in `A'`, then `A[S⁻¹]` is canonically
`R`-algebra isomorphic to `A'`. -/
noncomputable def oreLocalizationEquiv
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) :
    OreLocalization S A ≃ₐ[R] A' :=
  AlgEquiv.ofBijective (oreLocalizationLift hAA' S hunit)
    ⟨OreLocalization.universalAlgHom_injective _ _ _ (Subalgebra.inclusion_injective hAA'),
      oreLocalizationLift_surjective hAA' S hunit hgen⟩

@[simp]
theorem oreLocalizationEquiv_numeratorHom
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1}) (a : A) :
    oreLocalizationEquiv hAA' S hunit hgen (a /ₒ (1 : S)) =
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
    ((oreLocalizationEquiv hAA' S hunit hgen ((1 : A) /ₒ s) : A') : B) = ((u⁻¹ : Bˣ) : B) :=
  coe_oreLocalizationLift_one_oreDiv_of_mul_eq_one hAA' S hunit s (by rw [← hu, Units.mul_inv])

/-- Any `R`-algebra homomorphism `A[S⁻¹] →ₐ[R] A'` agreeing with `Subalgebra.inclusion hAA'` on
numerators coincides with `oreLocalizationEquiv`. -/
theorem oreLocalizationEquiv_unique
    (hunit : ∀ s : S, IsUnit (Subalgebra.inclusion hAA' s))
    (hgen : A' ≤ A ⊔ Algebra.adjoin R {b : B | ∃ s : S, ((s : A) : B) * b = 1})
    (φ : OreLocalization S A →ₐ[R] A')
    (hφ : ∀ a : A, φ (OreLocalization.numeratorHom a) = Subalgebra.inclusion hAA' a) :
    φ = (oreLocalizationEquiv hAA' S hunit hgen).toAlgHom :=
  OreLocalization.universalAlgHom_unique _ _ _ φ hφ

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
    OreLocalization.numeratorHom_apply, OreLocalization.mapOfLE_apply, map_one,
    oreLocalizationEquiv_numeratorHom]
  exact (Subalgebra.inclusion_inclusion hAA₁ hA₁₂ a).symm

end OreLocalizationEquiv

end Subalgebra
