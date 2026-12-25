/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Localization
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Linear
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.Localization
import TauCeti.Algebra.Homology.ModuleCat.DerivedCategory.SupportedFactorization
import TauCeti.CategoryTheory.Adjunction.Linear
import TauCeti.CategoryTheory.Linear.Endomorphism
import TauCeti.CategoryTheory.ObjectProperty.Reflective
import TauCeti.CategoryTheory.Triangulated.Orthogonal.Basic
import TauCeti.RingTheory.QuotSMulTop

/-!
# Invertible scalars and derived completion

Let `S` be a multiplicative subset of a commutative ring `A`. The objects of `D(A)` that are killed
by the derived completion at `S` are those on which every element of `S` acts invertibly
(`TauCeti.leftOrthogonal_derivedCompleteAt_iff`), that is, the objects of `D(S⁻¹A)`. So a morphism
becomes an isomorphism after derived completion at `S` if and only if every element of `S` acts
invertibly on its cone (`TauCeti.isLocal_derivedCompleteAt_iff`).

This condition can be checked on generators. A morphism becomes an isomorphism after derived
completion at the join of a family of multiplicative subsets if and only if it does so after
derived completion at each of them (`TauCeti.isLocal_derivedCompleteAt_iSup_iff`). Geometrically, a
map is an equivalence near a union of closed subsets if it is one near each of them.

Conversely, elements that are coprime to `S` act invertibly on derived `S`-complete objects.
More generally, `t` acts invertibly on a derived `S`-complete object `N` if for every `s ∈ S` some
combination `a s + b t` does (`TauCeti.derivedCompleteAt.isIso_smul_id_of_forall_exists`).

## Main results

* `TauCeti.derivedCompleteAt_of_distTriang_smul`: the cone of an element of `S` is derived complete
  at `S`.
* `TauCeti.leftOrthogonal_derivedCompleteAt_iff`,
  `TauCeti.leftOrthogonal_derivedCompleteAt_powers_iff`: the objects without nonzero maps to derived
  `S`-complete objects; `TauCeti.isZero_derivedCompletionAt_obj_iff`: they are the objects whose
  derived completion at `S` vanishes.
* `TauCeti.isLocal_derivedCompleteAt_iSup_iff`, `TauCeti.isLocal_derivedCompleteAt_sup_iff`:
  completion at a join detects the same isomorphisms as the completions at the parts.
* `TauCeti.derivedCompleteAt.isIso_smul_id_of_forall_exists`,
  `TauCeti.derivedCompleteAt.isIso_smul_id_of_isCoprime`,
  `TauCeti.derivedCompleteAt.isIso_smul_id_of_mem_span_pair`: scalars that act invertibly on
  derived complete objects.
* `TauCeti.isIso_smul_id_derivedCompletionAt_obj`: a scalar acting invertibly on `M` acts
  invertibly on its derived completions.
* `TauCeti.isZero_derivedCompletionAt_obj_derivedCompletionAt_obj_of_mem_span_pair`: a vanishing
  criterion for iterated derived completions.
-/

public section

noncomputable section

open CategoryTheory Limits DerivedCategory Pretriangulated

universe w u

namespace TauCeti

variable {A : Type u} [CommRing A] [HasDerivedCategory.{w} (ModuleCat.{u} A)] {S : Submonoid A}
  {M N : DerivedCategory (ModuleCat.{u} A)}

/-- The cone of multiplication by an element `s` of `S` is derived complete at `S`: its cohomology
is annihilated by `s ^ 2`. -/
theorem derivedCompleteAt_of_distTriang_smul {s : A} (hs : s ∈ S) {g : M ⟶ N} {k : N ⟶ M⟦(1 : ℤ)⟧}
    (hT : Triangle.mk (s • 𝟙 M) g k ∈ distTriang _) : derivedCompleteAt S N := by
  refine derivedCompleteAt_mono (Submonoid.powers_le.2 hs) _ ?_
  rw [derivedCompleteAt_powers, derivedComplete_iff_isDerivedComplete_homology]
  refine fun n ↦ IsDerivedComplete.of_pow_smul_eq_bot (k := 2) ?_
  rw [Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  exact Module.IsTorsionBy.smul_top_eq_bot
    (isTorsionBy_sq_homologyFunctor_obj_of_distTriang_smul s hT n)

variable (S M) in
/-- **The kernel of derived completion.** An object `M` of `D(A)` has no nonzero map to a derived
`S`-complete object if and only if every element of `S` acts invertibly on `M`. -/
theorem leftOrthogonal_derivedCompleteAt_iff :
    (derivedCompleteAt S).leftOrthogonal M ↔ ∀ s ∈ S, IsIso (s • 𝟙 M) := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ ?_⟩
  · -- The cone of `s` is both left orthogonal to the derived complete objects and derived complete.
    obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle (s • 𝟙 M)
    refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((IsZero.iff_id_eq_zero _).2 ?_)
    exact ObjectProperty.ext_of_isTriangulatedClosed₃ (derivedCompleteAt S).leftOrthogonal _ hT h h
      _ (derivedCompleteAt_of_distTriang_smul hs hT)
  · -- `M` is the restriction of a complex of `S⁻¹A`-modules.
    have := HasDerivedCategory.standard (ModuleCat.{u} (Localization S))
    obtain ⟨Y, ⟨e⟩⟩ :=
      (essImage_mapDerivedCategory_restrictScalars_iff (B := Localization S) S M).2 h
    let F := ModuleCat.restrictScalars.{u} (algebraMap A (Localization S))
    let e' := (F.mapDerivedCategoryFactors.app _).symm ≪≫
      F.mapDerivedCategory.mapIso (Q.objObjPreimageIso Y) ≪≫ e
    refine (derivedCompleteAt S).leftOrthogonal.prop_of_iso e' fun N φ hN ↦
      hN.hom_eq_zero_of_bijective_smul (fun n s hs ↦ ?_) φ
    -- `s` acts on a restricted module by its image in `S⁻¹A`.
    exact show Function.Bijective fun x : (Q.objPreimage Y).X n ↦
        algebraMap A (Localization S) s • x from
      (IsLocalization.map_units (Localization S) ⟨s, hs⟩).smul_bijective

/-- An object `M` of `D(A)` has no nonzero map to an object that is derived complete at the powers
of `f` if and only if `f` acts invertibly on `M`. -/
theorem leftOrthogonal_derivedCompleteAt_powers_iff {f : A} :
    (derivedCompleteAt (.powers f)).leftOrthogonal M ↔ IsIso (f • 𝟙 M) := by
  refine (leftOrthogonal_derivedCompleteAt_iff _ M).trans
    ⟨fun h ↦ h f (Submonoid.mem_powers f), fun h s hs ↦ ?_⟩
  exact Linear.isIso_smul_id_of_mem_closure (S := {f}) (by simpa using h)
    (Submonoid.powers_eq_closure f ▸ hs)

/-- The derived completion of `M` at `S` vanishes if and only if `M` has no nonzero map to a derived
`S`-complete object. By `TauCeti.leftOrthogonal_derivedCompleteAt_iff` this means that every element
of `S` acts invertibly on `M`. -/
theorem isZero_derivedCompletionAt_obj_iff :
    IsZero ((derivedCompletionAt S).obj M) ↔ (derivedCompleteAt S).leftOrthogonal M :=
  ObjectProperty.isZero_ι_obj_leftAdjoint_obj_iff (reflectorAdjunction _)

/-- An object that is derived complete at `S` and on which every element of `S` acts invertibly is
zero. -/
theorem derivedCompleteAt.isZero_of_isIso_smul_id (hN : derivedCompleteAt S N)
    (h : ∀ s ∈ S, IsIso (s • 𝟙 N)) : IsZero N :=
  (IsZero.iff_id_eq_zero N).2 ((leftOrthogonal_derivedCompleteAt_iff S N).2 h _ hN)

/-- A morphism of `D(A)` induces bijections on maps to derived `S`-complete objects if and only if
every element of `S` acts invertibly on its cone. By `TauCeti.isIso_derivedCompletionAt_map_iff`
these are the morphisms inverted by the derived completion at `S`. -/
theorem isLocal_derivedCompleteAt_iff {T : Triangle (DerivedCategory (ModuleCat.{u} A))}
    (hT : T ∈ distTriang _) :
    (derivedCompleteAt S).isLocal T.mor₁ ↔ ∀ s ∈ S, IsIso (s • 𝟙 T.obj₃) :=
  ((derivedCompleteAt S).leftOrthogonal_obj₃_iff_isLocal hT).symm.trans
    (leftOrthogonal_derivedCompleteAt_iff S _)

/-- **Joint detection.** A morphism of `D(A)` becomes an isomorphism after derived completion at the
join of the multiplicative subsets `S i` if and only if it does so after derived completion at each
`S i` (see `TauCeti.isIso_derivedCompletionAt_map_iff`). -/
theorem isLocal_derivedCompleteAt_iSup_iff {ι : Sort*} {S : ι → Submonoid A} {f : M ⟶ N} :
    (derivedCompleteAt (⨆ i, S i)).isLocal f ↔ ∀ i, (derivedCompleteAt (S i)).isLocal f := by
  refine ⟨fun h i K hK ↦ h K (derivedCompleteAt_mono (le_iSup S i) K hK), fun h ↦ ?_⟩
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle f
  refine (isLocal_derivedCompleteAt_iff hT).2 fun s hs ↦ ?_
  rw [Submonoid.iSup_eq_closure] at hs
  refine Linear.isIso_smul_id_of_mem_closure (fun t ht ↦ ?_) hs
  obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ht
  exact (isLocal_derivedCompleteAt_iff hT).1 (h i) t hi

/-- A morphism of `D(A)` becomes an isomorphism after derived completion at `S ⊔ T` if and only if
it does so after derived completion at `S` and at `T`. -/
theorem isLocal_derivedCompleteAt_sup_iff {T : Submonoid A} {f : M ⟶ N} :
    (derivedCompleteAt (S ⊔ T)).isLocal f ↔
      (derivedCompleteAt S).isLocal f ∧ (derivedCompleteAt T).isLocal f := by
  rw [sup_eq_iSup, isLocal_derivedCompleteAt_iSup_iff, Bool.forall_bool, and_comm]
  simp only [Bool.cond_true, Bool.cond_false]

/-- A scalar that acts invertibly on `M` acts invertibly on the derived completion of `M`. -/
theorem isIso_smul_id_derivedCompletionAt_obj {a : A} (_ : IsIso (a • 𝟙 M)) :
    IsIso (a • 𝟙 ((derivedCompletionAt S).obj M)) :=
  (derivedCompletionAt S).isIso_smul_id_obj a M

/-- Let `N` be derived complete at `S`. If for every `s ∈ S` some combination `a s + b t` acts
invertibly on `N`, then `t` acts invertibly on `N`. -/
theorem derivedCompleteAt.isIso_smul_id_of_forall_exists (hN : derivedCompleteAt S N) {t : A}
    (h : ∀ s ∈ S, ∃ a b : A, IsIso ((a * s + b * t) • 𝟙 N)) : IsIso (t • 𝟙 N) := by
  -- The cone `Z` of `t` is derived complete at `S`, so it suffices that `S` acts invertibly on it.
  obtain ⟨Z, g, k, hT⟩ := distinguished_cocone_triangle (t • 𝟙 N)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT).1 (derivedCompleteAt.isZero_of_isIso_smul_id
    (ObjectProperty.ext_of_isTriangulatedClosed₃ _ _ hT hN hN) fun s hs ↦ ?_)
  obtain ⟨a, b, hc⟩ := h s hs
  have hcZ : IsIso ((a * s + b * t) • 𝟙 Z) :=
    isIso₃_of_isIso₁₂ ((a * s + b * t) • 𝟙 (Triangle.mk (t • 𝟙 N) g k)) hT hT hc hc
  rw [isIso_smul_id_iff_bijective_homology] at hcZ ⊢
  intro n
  -- On the cohomology of `Z` the square of `t` vanishes, and `(a s + b t)² - (b t)²` is a multiple
  -- of `s`.
  have ht := isTorsionBy_sq_homologyFunctor_obj_of_distTriang_smul t hT n
  have hs (x : (homologyFunctor (ModuleCat.{u} A) n).obj Z) :
      s • (a * (a * s + 2 * (b * t))) • x = (a * s + b * t) • (a * s + b * t) • x := by
    have hx : (b ^ 2) • (t ^ 2) • x = 0 := by rw [ht, smul_zero]
    rw [← sub_eq_zero, ← neg_eq_zero, ← hx]
    module
  have hcc := (hcZ n).comp (hcZ n)
  refine ⟨fun x y hxy ↦ hcc.1 ?_, fun x ↦ ?_⟩
  · simp only [Function.comp_apply, ← hs, smul_comm s]
    exact congrArg _ hxy
  · obtain ⟨y, hy⟩ := hcc.2 x
    exact ⟨_, (hs y).trans hy⟩

/-- An element coprime to every element of `S` acts invertibly on every derived `S`-complete
object. -/
theorem derivedCompleteAt.isIso_smul_id_of_isCoprime (hN : derivedCompleteAt S N) {t : A}
    (h : ∀ s ∈ S, IsCoprime s t) : IsIso (t • 𝟙 N) :=
  hN.isIso_smul_id_of_forall_exists fun s hs ↦ by
    obtain ⟨a, b, hab⟩ := h s hs
    exact ⟨a, b, by rw [hab, one_smul]; infer_instance⟩

/-- Let `N` be derived complete at the powers of `f`. If an element of the ideal `(f, t)` acts
invertibly on `N`, then so does `t`. -/
theorem derivedCompleteAt.isIso_smul_id_of_mem_span_pair {f t c : A}
    (hN : derivedCompleteAt (.powers f) N) (hc : c ∈ Ideal.span {f, t}) (h : IsIso (c • 𝟙 N)) :
    IsIso (t • 𝟙 N) := by
  obtain ⟨a, b, rfl⟩ := Ideal.mem_span_pair.1 hc
  refine hN.isIso_smul_id_of_forall_exists ?_
  rintro _ ⟨r, rfl⟩
  -- `b t` divides `(a f + b t) ^ r - (a f) ^ r`.
  obtain ⟨d, hd⟩ := sub_dvd_pow_sub_pow (a * f + b * t) (a * f) r
  refine ⟨a ^ r, b * d, ?_⟩
  have hr : a ^ r * f ^ r + b * d * t = (a * f + b * t) ^ r := by
    rw [← mul_pow]
    linear_combination -hd
  rw [hr]
  exact (leftOrthogonal_derivedCompleteAt_iff _ N).1
    (leftOrthogonal_derivedCompleteAt_powers_iff.2 h) _ ⟨r, rfl⟩

/-- **Vanishing overlaps.** If an element of the ideal `(f, g)` acts invertibly on `M`, then the
iterated derived completion of `M` at the powers of `f` and at the powers of `g` vanishes. -/
theorem isZero_derivedCompletionAt_obj_derivedCompletionAt_obj_of_mem_span_pair {f g c : A}
    (hc : c ∈ Ideal.span {f, g}) (h : IsIso (c • 𝟙 M)) :
    IsZero ((derivedCompletionAt (.powers g)).obj ((derivedCompletionAt (.powers f)).obj M)) := by
  rw [isZero_derivedCompletionAt_obj_iff, leftOrthogonal_derivedCompleteAt_powers_iff]
  exact (derivedCompleteAt_derivedCompletionAt_obj _ M).isIso_smul_id_of_mem_span_pair hc
    (isIso_smul_id_derivedCompletionAt_obj h)

end TauCeti
