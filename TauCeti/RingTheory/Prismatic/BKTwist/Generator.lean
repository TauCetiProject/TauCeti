/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Prismatic.BKTwist.Transversal
import TauCeti.RingTheory.Ideal.Cotangent.Span
import TauCeti.RingTheory.Prismatic.Transversal.Complete

/-!
# Generators of the Breuil–Kisin twist of a transversal prism

Let `(A, I)` be a transversal prism, `I_r = I · φ(I) A ⋯ φ^(r - 1)(I) A`, and
`A{1} = lim_r I_r / I_r ^ 2` its Breuil–Kisin twist (`TauCeti.Prism.IsTransversal.twist`), the
limit along the divided transition maps `c_r`. This file shows that an element `e ∈ A{1}` whose
projections `π_r(e)` generate every conormal module `I_r / I_r ^ 2` is a basis of `A{1}`: the map
`A → A{1}, a ↦ a e` is an isomorphism. The inputs are that `I_r / I_r ^ 2` is then free of rank
one over `A / I_r`, as `I_r` is a finitely generated faithful ideal, and that `A` is complete
and separated for the filtration by the `I_r`.

Such generators exist exactly when `I` is principal (compare Bhatt and Lurie, Proposition 2.2.12).
Given generators of the `I_r / I_r ^ 2`, they are adjusted by units into a family compatible
under the surjections `c_r`, which is possible because the `I_r` lie in the Jacobson radical.
Conversely, by Nakayama's lemma a lift of `π_1(e)` generates `I = I_1`. So the Breuil–Kisin twist
of an orientable transversal prism is free of rank one, `π_r` has kernel `I_r A{1}`, and it
induces `A{1} / I_r A{1} ≃ I_r / I_r ^ 2`.

When `I = ([p]_q)` with `φ(q) = q ^ p`, as for the `q`-de Rham prism, `I_r = ([p ^ r]_q)` and the
element `TauCeti.Prism.IsTransversal.qIntegerTwist` given by the classes of the `q`-integers
`[p ^ r]_q` is such a generator (Bhatt and Lurie, Proposition 2.6.1).

## Main definitions

* `TauCeti.Prism.IsTransversal.twistEquivOfSpan`: the isomorphism `A ≃ A{1}, a ↦ a e`, for `e`
  whose projections generate every `I_r / I_r ^ 2`.
* `TauCeti.Prism.IsTransversal.twistQuotEquiv`: for orientable `(A, I)`, the isomorphism
  `A{1} / I_r A{1} ≃ I_r / I_r ^ 2` induced by `π_r`.

## Main results

* `TauCeti.Prism.IsTransversal.exists_span_twistProj_eq_top_iff`: some `e ∈ A{1}` has projections
  generating every `I_r / I_r ^ 2` if and only if `I` is principal.
* `TauCeti.Prism.IsTransversal.free_twist`, `TauCeti.Prism.IsTransversal.invertible_twist`: the
  Breuil–Kisin twist of an orientable transversal prism is a free, and invertible, module.
* `TauCeti.Prism.IsTransversal.ker_twistProj`: for orientable `(A, I)`, the kernel of `π_r` is
  `I_r A{1}`.
* `TauCeti.Prism.IsTransversal.span_twistProj_qIntegerTwist`: the projections of the
  `q`-integer element generate every `I_r / I_r ^ 2`.

## References

* B. Bhatt and J. Lurie, *Absolute prismatic cohomology*, arXiv:2201.06120, Construction 2.2.11,
  Proposition 2.2.12 and Proposition 2.6.1.
-/

public section

universe u

namespace TauCeti.Prism.IsTransversal

open Ideal DeltaRing Prismatic.BKTwist Submodule

variable {p : ℕ} [Fact p.Prime] {B : Type u} [CommRing B] [DeltaRing p B] {P : Prism p B}
  (hP : P.IsTransversal)
include hP

/-- If `y` generates `I_r / I_r ^ 2`, then only the elements of `I_r` kill `y`, as `I_r` is
finitely generated and faithful (`Ideal.annihilator_cotangent_eq_of_span_eq_top`). -/
private theorem mem_Ir_of_smul_eq_zero {r : ℕ} {y : (Ir (frobenius p B) P.ideal r).Cotangent}
    (hy : span B {y} = ⊤) {a : B} (ha : a • y = 0) : a ∈ Ir (frobenius p B) P.ideal r := by
  have := hP.faithfulSMul_Ir r
  rw [← annihilator_cotangent_eq_of_span_eq_top _ (fg_Ir _ P.fg_ideal r) hy, ← annihilator_top,
    ← hy]
  exact (mem_annihilator_span_singleton _ a).mpr ha

omit hP in
/-- Elements of `I_r / I_r ^ 2` with `r = 0` vanish, as `I_0 = A`. -/
private theorem eq_zero_of_cotangent_Ir_zero (y : (Ir (frobenius p B) P.ideal 0).Cotangent) :
    y = 0 := by
  rw [← one_smul B y]
  exact Cotangent.smul_eq_zero_of_mem (by rw [Ir_zero]; exact Submodule.mem_top) y

section Generator

variable (e : hP.twist) (he : ∀ r, span B {hP.twistProj r e} = ⊤)
include he

private theorem toSpanSingleton_twist_injective :
    Function.Injective (LinearMap.toSpanSingleton B _ e) := by
  refine (injective_iff_map_eq_zero _).mpr fun a ha ↦ ?_
  rw [LinearMap.toSpanSingleton_apply] at ha
  refine (hP.isCompleteFiltration_Ir).eq_zero_of_forall_mem a fun r ↦
    hP.mem_Ir_of_smul_eq_zero (he r) ?_
  rw [← map_smul, ha, map_zero]

private theorem toSpanSingleton_twist_surjective :
    Function.Surjective (LinearMap.toSpanSingleton B _ e) := by
  intro x
  -- Write `π_r x = a_r π_r e`; the `a_r` are compatible modulo the `I_r`, and a limit `a` of
  -- them has `π_r (a e) = π_r x` for all `r`.
  choose a ha using fun r ↦ mem_span_singleton.mp (eq_top_iff'.mp (he r) (hP.twistProj r x))
  obtain ⟨L, hL⟩ := (hP.isCompleteFiltration_Ir).exists_limit a fun r ↦ by
    refine hP.mem_Ir_of_smul_eq_zero (he r) ?_
    rw [sub_smul, ha r, ← hP.cotangentTransition_twistProj r e, ← map_smul, ha (r + 1),
      cotangentTransition_twistProj, sub_self]
  refine ⟨L, hP.twist_ext fun r ↦ ?_⟩
  rw [LinearMap.toSpanSingleton_apply, map_smul, ← sub_add_cancel L (a r), add_smul,
    Cotangent.smul_eq_zero_of_mem (hL r), zero_add, ha]

private theorem toSpanSingleton_twist_bijective :
    Function.Bijective (LinearMap.toSpanSingleton B _ e) :=
  ⟨hP.toSpanSingleton_twist_injective e he, hP.toSpanSingleton_twist_surjective e he⟩

/-- If the projections of `e ∈ A{1}` generate every conormal module `I_r / I_r ^ 2`, then
`a ↦ a e` is an isomorphism from `A` onto the Breuil–Kisin twist `A{1}`: `e` is a basis of
`A{1}`. -/
noncomputable def twistEquivOfSpan : B ≃ₗ[B] hP.twist :=
  LinearEquiv.ofBijective (LinearMap.toSpanSingleton B _ e)
    (hP.toSpanSingleton_twist_bijective e he)

@[simp]
theorem twistEquivOfSpan_apply (a : B) : hP.twistEquivOfSpan e he a = a • e := by
  rw [twistEquivOfSpan, LinearEquiv.ofBijective_apply, LinearMap.toSpanSingleton_apply]

@[simp]
theorem twistEquivOfSpan_symm_smul (x : hP.twist) :
    (hP.twistEquivOfSpan e he).symm x • e = x := by
  rw [← twistEquivOfSpan_apply hP e he, LinearEquiv.apply_symm_apply]

/-- The coordinate of `a • e` in the basis `e` is `a`. Not a simp lemma: `simp` already proves it
from `map_smul` and `TauCeti.Prism.IsTransversal.twistEquivOfSpan_symm_self`. -/
theorem twistEquivOfSpan_symm_apply_smul (a : B) : (hP.twistEquivOfSpan e he).symm (a • e) = a := by
  rw [← twistEquivOfSpan_apply hP e he, LinearEquiv.symm_apply_apply]

@[simp]
theorem twistEquivOfSpan_symm_self : (hP.twistEquivOfSpan e he).symm e = 1 := by
  simpa using hP.twistEquivOfSpan_symm_apply_smul e he 1

end Generator

section Orientable

omit hP in
/-- The class of a generator of the principal ideal `I_r` of an orientable prism generates
`I_r / I_r ^ 2`. -/
private theorem exists_span_cotangent_Ir_eq_top (hO : P.IsOrientable) (r : ℕ) :
    ∃ y : (Ir (frobenius p B) P.ideal r).Cotangent, span B {y} = ⊤ := by
  have := P.isOrientable_iff.mp hO
  obtain ⟨d, hd⟩ := IsPrincipal.principal P.ideal
  have hIr : Ir (frobenius p B) P.ideal r = span {∏ s ∈ Finset.range r, (frobenius p B ^ s) d} :=
    (congrArg (fun J ↦ Ir (frobenius p B) J r) hd).trans (Ir_span_singleton _ d r)
  exact ⟨_, span_singleton_toCotangent_eq_top _
    (x := ⟨_, hIr ▸ Ideal.mem_span_singleton_self _⟩) hIr⟩

/-- A generator of `I_r / I_r ^ 2` lifts along the divided transition map `c_r` to a generator of
`I_(r + 1) / I_(r + 1) ^ 2`: lift a generator of `I_(r + 1) / I_(r + 1) ^ 2` and rescale it by a
unit, which exists as `I_r` lies in the Jacobson radical. -/
private theorem exists_span_eq_top_cotangentTransition_eq (hO : P.IsOrientable) (r : ℕ)
    {y : (Ir (frobenius p B) P.ideal r).Cotangent} (hy : span B {y} = ⊤) :
    ∃ z : (Ir (frobenius p B) P.ideal (r + 1)).Cotangent,
      span B {z} = ⊤ ∧ hP.cotangentTransition r z = y := by
  obtain ⟨x, hx⟩ := exists_span_cotangent_Ir_eq_top hO (r + 1)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨x, hx, (eq_zero_of_cotangent_Ir_zero _).trans (eq_zero_of_cotangent_Ir_zero y).symm⟩
  -- `c_r x` generates `I_r / I_r ^ 2` as `c_r` is surjective, so `y = u c_r x` and `c_r x = v y`.
  have hcx : span B {hP.cotangentTransition r x} = ⊤ := by
    rw [← Set.image_singleton, ← Submodule.map_span, hx, Submodule.map_top,
      LinearMap.range_eq_top.mpr (hP.cotangentTransition_surjective r)]
  obtain ⟨u, hu⟩ := mem_span_singleton.mp (eq_top_iff'.mp hcx y)
  obtain ⟨v, hv⟩ := mem_span_singleton.mp (eq_top_iff'.mp hy _)
  -- Then `1 - u v` kills `y`, so it lies in `I_r`, hence in the Jacobson radical; `u` is a unit.
  have h₁ : (u * v - 1) • y = 0 := by rw [sub_smul, mul_smul, hv, hu, one_smul, sub_self]
  have hunit : IsUnit u := isUnit_of_mul_isUnit_left <| isUnit_of_sub_one_mem_jacobson _ <|
    (Ir_le _ _ hr).trans P.ideal_le_jacobson (hP.mem_Ir_of_smul_eq_zero hy h₁)
  exact ⟨u • x, by rw [span_singleton_smul_eq hunit, hx], by rw [map_smul, hu]⟩

/-- **The Breuil–Kisin twist of a transversal prism has a generator exactly when the prism is
orientable.** Some `e ∈ A{1}` has projections generating every `I_r / I_r ^ 2`, so that
`A{1} ≃ A` by `TauCeti.Prism.IsTransversal.twistEquivOfSpan`, if and only if `I` is principal
(compare Bhatt and Lurie, Proposition 2.2.12). -/
theorem exists_span_twistProj_eq_top_iff :
    (∃ e : hP.twist, ∀ r, span B {hP.twistProj r e} = ⊤) ↔ P.IsOrientable := by
  refine ⟨fun ⟨e, he⟩ ↦ ?_, fun hO ↦ ?_⟩
  · -- `π_1(e)` generates `I / I ^ 2`, so by Nakayama a lift of it generates `I = I_1`.
    obtain ⟨x, hx⟩ := toCotangent_surjective _ (hP.twistProj 1 e)
    have h := eq_span_singleton_of_span_toCotangent_eq_top _ (fg_Ir _ P.fg_ideal 1)
      ((Ir_le _ _ one_pos).trans P.ideal_le_jacobson) (hx ▸ he 1)
    exact P.isOrientable_iff.mpr ⟨⟨x, (Ir_one _ _).symm.trans h⟩⟩
  choose next hnext hc using fun r (y : (Ir (frobenius p B) P.ideal r).Cotangent) ↦
    hP.exists_span_eq_top_cotangentTransition_eq hO r (y := y)
  -- Choose compatible generators `g r` recursively, lifting along the maps `c_r`.
  let g (r : ℕ) : {y : (Ir (frobenius p B) P.ideal r).Cotangent // span B {y} = ⊤} :=
    Nat.rec (motive := fun r ↦ {y : (Ir (frobenius p B) P.ideal r).Cotangent // span B {y} = ⊤})
      ⟨0, eq_top_iff.mpr fun y _ ↦ by rw [eq_zero_of_cotangent_Ir_zero y]; exact zero_mem _⟩
      (fun r y ↦ ⟨next r y.val y.property, hnext r y.val y.property⟩) r
  refine ⟨hP.twistMk (fun r ↦ (g r).val) fun r ↦ hc r _ (g r).property, fun r ↦ ?_⟩
  rw [twistProj_twistMk]
  exact (g r).property

/-- The Breuil–Kisin twist `A{1}` of an orientable transversal prism is a free `A`-module (of rank
one, by `TauCeti.Prism.IsTransversal.twistEquivOfSpan`). -/
theorem free_twist (hO : P.IsOrientable) : Module.Free B hP.twist :=
  have ⟨e, he⟩ := hP.exists_span_twistProj_eq_top_iff.mpr hO
  Module.Free.of_equiv (hP.twistEquivOfSpan e he)

/-- The Breuil–Kisin twist `A{1}` of an orientable transversal prism is an invertible
`A`-module, being free of rank one by `TauCeti.Prism.IsTransversal.twistEquivOfSpan`. -/
theorem invertible_twist (hO : P.IsOrientable) : Module.Invertible B hP.twist :=
  have ⟨e, he⟩ := hP.exists_span_twistProj_eq_top_iff.mpr hO
  .congr (hP.twistEquivOfSpan e he)

/-- For an orientable transversal prism, the kernel of the projection `π_r : A{1} → I_r / I_r ^ 2`
is `I_r A{1}`. -/
theorem ker_twistProj (hO : P.IsOrientable) (r : ℕ) :
    LinearMap.ker (hP.twistProj r) = Ir (frobenius p B) P.ideal r • (⊤ : Submodule B hP.twist) := by
  refine le_antisymm (fun x hx ↦ ?_) (hP.Ir_smul_top_le_ker_twistProj r)
  obtain ⟨e, he⟩ := hP.exists_span_twistProj_eq_top_iff.mpr hO
  rw [← hP.twistEquivOfSpan_symm_smul e he x] at hx ⊢
  refine smul_mem_smul (hP.mem_Ir_of_smul_eq_zero (he r) ?_) mem_top
  rwa [LinearMap.mem_ker, map_smul] at hx

/-- For an orientable transversal prism, the projection `π_r` induces an isomorphism
`A{1} / I_r A{1} ≃ I_r / I_r ^ 2`. -/
noncomputable def twistQuotEquiv (hO : P.IsOrientable) (r : ℕ) :
    (hP.twist ⧸ Ir (frobenius p B) P.ideal r • (⊤ : Submodule B hP.twist)) ≃ₗ[B]
      (Ir (frobenius p B) P.ideal r).Cotangent :=
  (Submodule.quotEquivOfEq _ _ (hP.ker_twistProj hO r).symm).trans
    ((hP.twistProj r).quotKerEquivOfSurjective (hP.twistProj_surjective r))

@[simp]
theorem twistQuotEquiv_mk (hO : P.IsOrientable) (r : ℕ) (x : hP.twist) :
    hP.twistQuotEquiv hO r (Submodule.Quotient.mk x) = hP.twistProj r x := by
  rw [twistQuotEquiv, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk]

@[simp]
theorem twistQuotEquiv_symm_twistProj (hO : P.IsOrientable) (r : ℕ) (x : hP.twist) :
    (hP.twistQuotEquiv hO r).symm (hP.twistProj r x) = Submodule.Quotient.mk x := by
  rw [LinearEquiv.symm_apply_eq, twistQuotEquiv_mk]

end Orientable

section QInteger

open QCrys

variable {q : B} (hI : P.ideal = span {qInteger q p}) (hq : frobenius p B q = q ^ p)

/-- If `I = ([p]_q)` and `φ(q) = q ^ p`, the projections of the `q`-integer element
`TauCeti.Prism.IsTransversal.qIntegerTwist` generate every
`I_r / I_r ^ 2 = ([p ^ r]_q) / ([p ^ r]_q) ^ 2`. So it is a basis of the Breuil–Kisin twist, by
`TauCeti.Prism.IsTransversal.twistEquivOfSpan` (Bhatt and Lurie, Proposition 2.6.1). -/
theorem span_twistProj_qIntegerTwist (r : ℕ) :
    span B {hP.twistProj r (hP.qIntegerTwist hI hq)} = ⊤ := by
  rw [twistProj_qIntegerTwist]
  exact span_singleton_toCotangent_eq_top _
    ((congrArg (fun J ↦ Ir (frobenius p B) J r) hI).trans (Ir_span_qInteger hq r))

end QInteger

end TauCeti.Prism.IsTransversal
