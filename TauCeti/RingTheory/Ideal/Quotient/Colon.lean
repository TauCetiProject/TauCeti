/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Exact.Basic
public import Mathlib.Algebra.Regular.SMul
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.RingTheory.Ideal.Colon
public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Regular.IsSMulRegular
import TauCeti.RingTheory.Ideal.Colon
import TauCeti.RingTheory.Ideal.Quotient.Finrank

/-!
# Colon ideals and residue classes

For a two-sided ideal `I` of a ring `R` and `c : R`, the annihilator of the class of `c` in the
`R`-module `R ⧸ I`, written as the colon ideal
`(⊥ : Submodule R (R ⧸ I)).colon {Ideal.Quotient.mk I c}`, is `{r | r * c ∈ I}`; for commutative
`R` this is the ideal quotient `(I : c)`. This is the form in which associated primes of `R ⧸ I`
appear (`isAssociatedPrime_iff`).

For an ideal `J` of a commutative ring `B` and `b : B`, multiplication by `b` gives the exact
sequence `B ⧸ (J : b) → B ⧸ J → B ⧸ (J + (b))`, without regularity of `b`, and its first map is
injective. If `b` is a nonzerodivisor modulo `J`, then `(J : b) = J`. If `B` is an algebra over a
field, `F, F'` are subspaces of `B` with `b F' ⊆ F`, and the image of `F` in `B ⧸ J` is
finite-dimensional, counting dimensions along this sequence gives

`dim (F + J + (b)) / (J + (b)) + dim (F' + (J : b)) / (J : b) ≤ dim (F + J) / J`.

## Main results

* `TauCeti.Ideal.Quotient.mem_colon_singleton_mk`: `r` annihilates the class of `c` in
  `R ⧸ I` exactly when `r * c ∈ I`.
* `IsSMulRegular.colon_singleton_eq`: `(I : b) = I` for a nonzerodivisor `b` modulo `I`.
* `Ideal.isSMulRegular_quotient_of_isUnit_algebraMap`: an element that becomes a unit in an algebra
  is a nonzerodivisor modulo every ideal contracted from that algebra.
* `IsSMulRegular.mul_mem_sup_span_singleton_mul_iff` and `IsSMulRegular.inf_sup_span_singleton`: a
  nonzerodivisor `b` modulo `I` cancels from membership in `I + (b c)`, and
  `I ∩ (W + (b)) = W + b I` for `W ⊆ I`.
* `TauCeti.ColonQuotient.mulColon`: multiplication by `b` from `B ⧸ (J : b)` to `B ⧸ J`.
* `TauCeti.ColonQuotient.mulColon_injective`: this map is injective.
* `TauCeti.ColonQuotient.exact_mulColon_factorₐ`: the sequence
  `B ⧸ (J : b) → B ⧸ J → B ⧸ (J + (b))` is exact.
* `TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon_le`: the dimension
  count for subspaces `F, F'` with `b F' ⊆ F`, when the image of `F` in `B ⧸ J` is
  finite-dimensional.
* `TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon`: equality, when
  moreover every element of `F` in `J + (b)` is congruent modulo `J` to `b` times an element of
  `F'`.
-/

public section

open Ideal.Quotient

namespace TauCeti.Ideal.Quotient

variable {R : Type*} [Ring R] {I : Ideal R} [I.IsTwoSided]

/-- An element `r` annihilates the class of `c` in `R ⧸ I` exactly when `r * c ∈ I`. -/
theorem mem_colon_singleton_mk {c r : R} :
    r ∈ (⊥ : Submodule R (R ⧸ I)).colon {mk I c} ↔ r * c ∈ I := by
  -- `R ⧸ I` is an `R`-module as a submodule quotient, so `r • mk I c = mk I (r * c)` is
  -- `Submodule.Quotient.mk_smul` once `mk I` is written as `Submodule.Quotient.mk`.
  rw [Submodule.mem_colon_singleton, ← mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
    Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]

end TauCeti.Ideal.Quotient

/-- If `b` is a nonzerodivisor modulo an ideal `I` of a commutative ring, then `(I : b) = I`. -/
theorem IsSMulRegular.colon_singleton_eq {A : Type*} [CommRing A] {I : Ideal A} {b : A}
    (hb : IsSMulRegular (A ⧸ I) b) : I.colon {b} = I := by
  refine le_antisymm (fun x hx ↦ mem_of_isSMulRegular_quotient_of_smul_mem hb ?_) Ideal.le_colon
  rwa [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] at hx

/-- Let `I` be an ideal of `A` contracted from its extension to an `A`-algebra `B`. An element that
becomes a unit in `B` is a nonzerodivisor modulo `I`. -/
theorem Ideal.isSMulRegular_quotient_of_isUnit_algebraMap {A B : Type*} [CommRing A]
    [CommSemiring B] [Algebra A B] {I : Ideal A}
    (hI : (I.map (algebraMap A B)).comap (algebraMap A B) = I) {b : A}
    (hb : IsUnit (algebraMap A B b)) : IsSMulRegular (A ⧸ I) b := by
  rw [isSMulRegular_quotient_iff_mem_of_smul_mem]
  intro a ha
  rwa [← hI, mem_comap, smul_eq_mul, map_mul, unit_mul_mem_iff_mem _ hb, ← mem_comap, hI] at ha

/-- A nonzerodivisor `b` modulo an ideal `I` of a commutative ring can be cancelled from membership
in `I` modulo a multiple of `b`. -/
theorem IsSMulRegular.mul_mem_sup_span_singleton_mul_iff {A : Type*} [CommRing A] {I : Ideal A}
    {b : A} (hb : IsSMulRegular (A ⧸ I) b) {a c : A} :
    b * a ∈ I ⊔ Ideal.span {b * c} ↔ a ∈ I ⊔ Ideal.span {c} := by
  simp only [Submodule.mem_sup, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨x, hx, _, ⟨t, rfl⟩, h⟩
    refine ⟨a - c * t, mem_of_isSMulRegular_quotient_of_smul_mem hb ?_, c * t, ⟨t, rfl⟩,
      sub_add_cancel _ _⟩
    rwa [smul_eq_mul, mul_sub, ← mul_assoc, ← h, add_sub_cancel_right]
  · rintro ⟨x, hx, _, ⟨t, rfl⟩, rfl⟩
    exact ⟨b * x, I.mul_mem_left _ hx, b * c * t, ⟨t, rfl⟩, by ring⟩

/-- Let `b` be a nonzerodivisor modulo an ideal `I` of a commutative ring, and let `W ⊆ I`. The
elements of `I` that lie in `W` modulo `b` lie in `W` modulo `b I`. -/
theorem IsSMulRegular.inf_sup_span_singleton {A : Type*} [CommRing A] {I W : Ideal A} {b : A}
    (hb : IsSMulRegular (A ⧸ I) b) (hW : W ≤ I) :
    I ⊓ (W ⊔ Ideal.span {b}) = W ⊔ Ideal.span {b} * I := by
  rw [inf_comm, sup_inf_assoc_of_le _ hW, inf_comm,
    Ideal.inf_span_singleton_eq_span_singleton_mul_colon, hb.colon_singleton_eq]

namespace TauCeti.ColonQuotient

variable (R : Type*) {B : Type*} [CommSemiring R] [CommRing B] [Algebra R B]

/-- Multiplication by `b` embeds the quotient by `(J : b)` into the quotient by `J`. -/
def mulColon (J : Ideal B) (b : B) : (B ⧸ J.colon {b}) →ₗ[R] B ⧸ J :=
  (Submodule.mapQ (J.colon {b}) J (LinearMap.mulLeft B b) (by
    intro x hx
    -- Membership in the comap is evaluation of the multiplication map.
    change b * x ∈ J
    simpa only [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hx)).restrictScalars R

/-- On residue classes, `mulColon R J b` is multiplication by `b`. -/
@[simp]
theorem mulColon_mk (J : Ideal B) (b x : B) :
    mulColon R J b (Ideal.Quotient.mk _ x) = Ideal.Quotient.mk _ (b * x) := by
  simp [mulColon, ← Ideal.Quotient.mk_eq_mk]

/-- Multiplication from the quotient by a colon ideal is injective without regularity. -/
theorem mulColon_injective (J : Ideal B) (b : B) : Function.Injective (mulColon R J b) := by
  rw [injective_iff_map_eq_zero]
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  intro hx
  rw [mulColon_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  simpa only [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm] using hx

/-- Multiplication followed by quotienting is the exact sequence
`B/(J : b) → B/J → B/(J + (b))`. -/
theorem exact_mulColon_factorₐ (J : Ideal B) (b : B) :
    Function.Exact (mulColon R J b)
      (Ideal.Quotient.factorₐ R (show J ≤ J ⊔ Ideal.span {b} from le_sup_left)).toLinearMap := by
  intro x
  obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
  simp only [AlgHom.toLinearMap_apply, Ideal.Quotient.factorₐ_apply_mk,
    Ideal.Quotient.eq_zero_iff_mem]
  constructor
  · intro hx
    obtain ⟨j, hj, z, hz, rfl⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hz
    refine ⟨Ideal.Quotient.mk _ c, ?_⟩
    rw [mulColon_mk, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj, zero_add, mul_comm]
  · rintro ⟨y, hy⟩
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    rw [mulColon_mk, Ideal.Quotient.eq] at hy
    have hby : b * y ∈ J ⊔ Ideal.span {b} :=
      Submodule.mem_sup_right (Ideal.mul_mem_right y _ (Ideal.mem_span_singleton_self b))
    exact (Submodule.sub_mem_iff_right _ hby).mp (Submodule.mem_sup_left hy)

section Field

open Module

variable {K A : Type*} [Field K] [CommRing A] [Algebra K A] {I : Ideal A} {b : A}
  {F F' : Submodule K A}

/-- If `b F' ⊆ F`, multiplication by `b` maps the image of `F'` in `A ⧸ (I : b)` into the elements
of the image of `F` in `A ⧸ I` that vanish modulo `I + (b)`. -/
private theorem map_mulColon_le_inf_ker (hbF : ∀ x ∈ F', b * x ∈ F) :
    (F'.map (mkₐ K (I.colon {b})).toLinearMap).map (mulColon K I b) ≤
      F.map (mkₐ K I).toLinearMap ⊓
        LinearMap.ker (factorₐ K (le_sup_left : I ≤ I ⊔ Ideal.span {b})).toLinearMap := by
  rintro _ ⟨_, ⟨y, hy, rfl⟩, rfl⟩
  exact ⟨⟨b * y, hbF y hy, by simp⟩, (exact_mulColon_factorₐ K I b _).2 ⟨_, rfl⟩⟩

/-- **Dimension count for a colon ideal.** Let `I` be an ideal of an algebra `A` over a field, let
`b ∈ A`, and let `F, F'` be subspaces of `A` with `b F' ⊆ F`, such that the image of `F` in
`A ⧸ I` is finite-dimensional. Then the dimension of the image of `F` modulo `I + (b)` plus that of
the image of `F'` modulo `(I : b)` is at most the dimension of the image of `F` modulo `I`. No
regularity of `b` is assumed. -/
theorem finrank_map_sup_span_singleton_add_finrank_map_colon_le (hbF : ∀ x ∈ F', b * x ∈ F)
    [FiniteDimensional K (F.map (mkₐ K I).toLinearMap)] :
    finrank K (F.map (mkₐ K (I ⊔ Ideal.span {b})).toLinearMap) +
        finrank K (F'.map (mkₐ K (I.colon {b})).toLinearMap) ≤
      finrank K (F.map (mkₐ K I).toLinearMap) := by
  rw [← Ideal.finrank_map_mk_add_finrank_inf_ker_factorₐ (le_sup_left : I ≤ I ⊔ Ideal.span {b}) F,
    (Submodule.equivMapOfInjective _ (mulColon_injective K I b) _).finrank_eq]
  exact Nat.add_le_add_left (Submodule.finrank_mono (map_mulColon_le_inf_ker hbF)) _

/-- **Equality in the dimension count for a colon ideal.** In the situation of
`TauCeti.ColonQuotient.finrank_map_sup_span_singleton_add_finrank_map_colon_le`, in particular with
the image of `F` in `A ⧸ I` finite-dimensional, equality holds if every element of `F` lying in
`I + (b)` is congruent modulo `I` to `b y` for some `y ∈ F'`. -/
theorem finrank_map_sup_span_singleton_add_finrank_map_colon (hbF : ∀ x ∈ F', b * x ∈ F)
    (hF : ∀ x ∈ F, x ∈ I ⊔ Ideal.span {b} → ∃ y ∈ F', x - b * y ∈ I)
    [FiniteDimensional K (F.map (mkₐ K I).toLinearMap)] :
    finrank K (F.map (mkₐ K (I ⊔ Ideal.span {b})).toLinearMap) +
        finrank K (F'.map (mkₐ K (I.colon {b})).toLinearMap) =
      finrank K (F.map (mkₐ K I).toLinearMap) := by
  have h : (F'.map (mkₐ K (I.colon {b})).toLinearMap).map (mulColon K I b) =
      F.map (mkₐ K I).toLinearMap ⊓
        LinearMap.ker (factorₐ K (le_sup_left : I ≤ I ⊔ Ideal.span {b})).toLinearMap := by
    refine le_antisymm (map_mulColon_le_inf_ker hbF) ?_
    rintro _ ⟨⟨x, hx, rfl⟩, hker⟩
    obtain ⟨y, hy, hxy⟩ := hF x hx (by simpa [Ideal.Quotient.eq_zero_iff_mem] using hker)
    exact ⟨_, ⟨y, hy, rfl⟩, by simpa using (Ideal.Quotient.eq.2 hxy).symm⟩
  rw [← Ideal.finrank_map_mk_add_finrank_inf_ker_factorₐ (le_sup_left : I ≤ I ⊔ Ideal.span {b}) F,
    ← h, (Submodule.equivMapOfInjective _ (mulColon_injective K I b) _).finrank_eq]

end Field

end TauCeti.ColonQuotient
