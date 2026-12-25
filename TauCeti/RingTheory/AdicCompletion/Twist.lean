/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Smooth.Basic
public import TauCeti.RingTheory.AdicCompletion.Algebra
public import TauCeti.RingTheory.TensorProduct.Twist

import TauCeti.RingTheory.Ideal.Maps
import TauCeti.RingTheory.Ideal.Quotient.Defs
import TauCeti.RingTheory.Ideal.Quotient.QuotientMap
import TauCeti.RingTheory.Smooth.AdicCompletion
import TauCeti.RingTheory.Unramified.AdicCompletion

/-!
# Completed twists of algebras

Let `θ` be a ring endomorphism of a commutative ring `A`, let `S` be a commutative `A`-algebra and
let `n` be a natural number. This file studies the `n`-adic completion
`TauCeti.AlgebraTwist.Completion S θ n` of the twist `S^(θ) = A ⊗_{A,θ} S`
(`TauCeti.AlgebraTwist`), an `A`-algebra through the factor `A`. The main example is `n = p` a prime
and `θ` a Frobenius lift, or an Adams operation, of `A`.

The completed twist does not change when `S` is replaced by its `n`-adic completion
(`TauCeti.AlgebraTwist.completionEquiv`). No flatness is needed: `S` and its completion have the
same reductions modulo the powers of `n`, and hence so do their twists.

For formally étale `S` and an `n`-adically complete `A`-algebra `T`, the `A`-algebra homomorphisms
from the completed twist of the completion of `S` to `T` are determined by the induced
`θ`-semilinear homomorphisms `S → T ⧸ n`, and all of these occur. Uniqueness needs only that `S` is
formally unramified (`TauCeti.AlgebraTwist.completion_ringHom_ext_of_formallyUnramified`), and
existence only that it is formally smooth (`TauCeti.AlgebraTwist.exists_completion_algHom`).

## Main definitions

* `TauCeti.AlgebraTwist.Completion S θ n`: the `n`-adic completion of the twist `S^(θ)`.
* `TauCeti.AlgebraTwist.completionMk`: the tautological `θ`-semilinear map `s ↦ 1 ⊗ s` to it.
* `TauCeti.AlgebraTwist.completionEquiv`: the completed twists of `S` and of the completion of `S`
  are isomorphic.
* `TauCeti.AlgebraTwist.completionIdEquiv`: the completed twist of a complete algebra along the
  identity is the algebra itself.
* `TauCeti.AlgebraTwist.completionMapRingHom`: functoriality in the pair `(A, S)`.

## Main results

* `TauCeti.AlgebraTwist.quotientMap_map_bijective`: a homomorphism which is bijective modulo an
  ideal remains so after twisting.
* `TauCeti.AlgebraTwist.completion_ringHom_ext`, `TauCeti.AlgebraTwist.completion_algHom_ext`:
  homomorphisms to a separated ring are determined on the elements `a ⊗ s`.
* `TauCeti.AlgebraTwist.completion_ringHom_ext_of_formallyUnramified`,
  `TauCeti.AlgebraTwist.exists_completion_algHom`: maps out of the completed twist of the completion
  of a formally unramified, respectively formally smooth, algebra.
-/

public section

open Ideal

namespace TauCeti.AlgebraTwist

variable {A S S' : Type*} [CommRing A] (θ : A →+* A) [CommRing S] [Algebra A S] [CommRing S']
  [Algebra A S'] (n : ℕ)

variable (S) in
/-- The `n`-adic completion of the twist `S^(θ) = A ⊗_{A,θ} S`, for a natural number `n`. -/
abbrev Completion : Type _ :=
  AdicCompletion (span {(n : AlgebraTwist θ S)}) (AlgebraTwist θ S)

variable (S) in
/-- The tautological map `s ↦ 1 ⊗ s` from `S` to its completed twist. It is `θ`-semilinear
(`TauCeti.AlgebraTwist.completionMk_algebraMap`). -/
noncomputable def completionMk : S →+* Completion S θ n :=
  (algebraMap (AlgebraTwist θ S) _).comp (mk θ S)

/-- The tautological map to the completed twist is that to the twist, followed by the completion
map. -/
theorem algebraMap_mk (s : S) :
    algebraMap (AlgebraTwist θ S) (Completion S θ n) (mk θ S s) = completionMk S θ n s :=
  (rfl)

/-- The tautological map to the completed twist is `θ`-semilinear. -/
@[simp]
theorem completionMk_algebraMap (a : A) :
    completionMk S θ n (algebraMap A S a) = algebraMap A _ (θ a) := by
  rw [← algebraMap_mk, mk_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- If a homomorphism `g : S →ₐ[A] S'` induces a bijection `S ⧸ I → S' ⧸ I'`, then the induced
homomorphism of twists is bijective modulo the extensions `J` and `J'` of `I` and `I'`. -/
theorem quotientMap_map_bijective (g : S →ₐ[A] S') {I : Ideal S} {I' : Ideal S'}
    {hg : I ≤ I'.comap g.toRingHom} (h : Function.Bijective (quotientMap I' g.toRingHom hg))
    {J : Ideal (AlgebraTwist θ S)} (hJ : I.map (mk θ S) = J)
    {J' : Ideal (AlgebraTwist θ S')} (hJ' : I'.map (mk θ S') = J')
    {H : J ≤ J'.comap (map θ g).toRingHom} :
    Function.Bijective (quotientMap J' (map θ g).toRingHom H) := by
  let e := RingEquiv.ofBijective _ h
  -- The inverse sends `a ⊗ s'` to the class of `a ⊗ s`, for `s` with `g s ≡ s'`.
  let q : S' →+* AlgebraTwist θ S ⧸ J :=
    (quotientMap J (mk θ S) (map_le_iff_le_comap.mp hJ.le)).comp
      (e.symm.toRingHom.comp (Ideal.Quotient.mk I'))
  have hq (s : S) : q (g s) = Ideal.Quotient.mk _ (mk θ S s) := by
    have : e.symm (Ideal.Quotient.mk _ (g s)) = Ideal.Quotient.mk _ s :=
      e.symm_apply_eq.mpr (quotientMap_mk (H := hg)).symm
    simp [q, this]
  let v : AlgebraTwist θ S' →ₐ[A] AlgebraTwist θ S ⧸ J :=
    lift θ S' q fun a ↦ by rw [← g.commutes, hq, mk_algebraMap, Ideal.Quotient.mk_algebraMap]
  have hv : v.comp (map θ g) = Ideal.Quotient.mkₐ A _ := algHom_ext _ _ fun s ↦ by simp [v, hq]
  have hv' : J' ≤ RingHom.ker v.toRingHom := by
    rw [← hJ', map_le_iff_le_comap]
    intro x hx
    simp [v, q, Ideal.Quotient.eq_zero_iff_mem.mpr hx]
  refine ⟨quotientMap_injective' fun x hx ↦ ?_, fun y ↦ ?_⟩
  · rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.Quotient.mkₐ_eq_mk A, ← hv]
    exact hv' hx
  · obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction y using induction_on with
    | smul_mk a s' =>
      obtain ⟨x, hx⟩ := h.2 (Ideal.Quotient.mk _ s')
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective x
      refine ⟨Ideal.Quotient.mk _ (a • mk θ S s), ?_⟩
      have := congr(quotientMap J' (mk θ S') (map_le_iff_le_comap.mp hJ'.le) $hx)
      simp only [quotientMap_mk, AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at this
      simp [Algebra.smul_def, this]
    | add x y hx hy =>
      obtain ⟨x', hx⟩ := hx
      obtain ⟨y', hy⟩ := hy
      exact ⟨x' + y', by rw [map_add, map_add, hx, hy]⟩

variable (S) in
/-- An algebra and its `n`-adic completion have the same reductions modulo the powers of `n`. -/
private theorem quotientMap_toAlgHom_bijective (m : ℕ) :
    Function.Bijective (quotientMap (span {(n : AdicCompletion (span {(n : S)}) S)} ^ m)
      (IsScalarTower.toAlgHom A S (AdicCompletion (span {(n : S)}) S)).toRingHom
      ((pow_right_mono span_natCast_le_comap m).trans (le_comap_pow _ m))) :=
  quotientMap_bijective_of_eq (by rw [map_span_natCast]) <|
    AdicCompletion.quotientMap_algebraMap_bijective (Submodule.fg_span_singleton (n : S)) m
      (H := (pow_right_mono le_comap_map m).trans (le_comap_pow _ m))

variable (S) in
/-- **Completed twists do not see the completion of the algebra.** For a natural number `n`, the
`n`-adic completions of the twists of `S` and of the `n`-adic completion of `S` are isomorphic. -/
noncomputable def completionEquiv :
    Completion S θ n ≃ₐ[A] Completion (AdicCompletion (span {(n : S)}) S) θ n :=
  AdicCompletion.mapEquivOfBijective
    (map θ (IsScalarTower.toAlgHom A S (AdicCompletion (span {(n : S)}) S))) span_natCast_le_comap
    fun m ↦ quotientMap_map_bijective θ _ (quotientMap_toAlgHom_bijective S n m)
      (by rw [Ideal.map_pow, map_span_natCast]) (by rw [Ideal.map_pow, map_span_natCast])

/-- The isomorphism `completionEquiv` sends `a ⊗ s` to `a ⊗ s`. -/
@[simp]
theorem completionEquiv_completionMk (s : S) :
    completionEquiv S θ n (completionMk S θ n s) = completionMk _ θ n (algebraMap S _ s) := by
  rw [completionEquiv, AdicCompletion.mapEquivOfBijective_apply, ← algebraMap_mk]
  exact (AdicCompletion.mapₐ_of _ _ _).trans (congrArg _ (map_mk θ _ s))

variable (A S) in
/-- For an `n`-adically complete algebra `S`, the completed twist along the identity is `S`. -/
noncomputable def completionIdEquiv [IsAdicComplete (span {(n : S)}) S] :
    Completion S (RingHom.id A) n ≃ₐ[A] S :=
  (AdicCompletion.congrₐ (idEquiv S) (by simp [Ideal.map_span])).trans
    ((AdicCompletion.ofAlgEquiv (span {(n : S)})).symm.restrictScalars A)

/-- The isomorphism `completionIdEquiv` sends `a ⊗ s` to `a • s`. -/
@[simp]
theorem completionIdEquiv_completionMk [IsAdicComplete (span {(n : S)}) S] (s : S) :
    completionIdEquiv A S n (completionMk S (RingHom.id A) n s) = s := by
  rw [completionIdEquiv, AlgEquiv.trans_apply, ← algebraMap_mk]
  refine (congrArg _ ((AdicCompletion.congrₐ_of _ _ _).trans
    (congrArg _ (idEquiv_mk S s)))).trans ?_
  exact AdicCompletion.ofAlgEquiv_symm_of _ s

section HomExt

variable {T : Type*} [CommRing T] {θ n}

/-- Ring homomorphisms from the completed twist of `S` to an `n`-adically separated ring are
determined by their values on the scalars and on the elements `1 ⊗ s`. -/
theorem completion_ringHom_ext [IsHausdorff (span {(n : T)}) T] {g h : Completion S θ n →+* T}
    (hA : ∀ a, g (algebraMap A _ a) = h (algebraMap A _ a))
    (hS : ∀ s, g (completionMk S θ n s) = h (completionMk S θ n s)) : g = h :=
  AdicCompletion.ringHom_ext (J := span {(n : T)}) (Submodule.fg_span_singleton _)
    (by rw [map_span_natCast]; exact span_natCast_le_comap)
    (by rw [map_span_natCast]; exact span_natCast_le_comap) (AlgebraTwist.ringHom_ext _ _ hA hS)

/-- `A`-algebra homomorphisms from the completed twist of `S` to an `n`-adically separated algebra
are determined by their values on the elements `1 ⊗ s`. -/
theorem completion_algHom_ext [Algebra A T] [IsHausdorff (span {(n : T)}) T]
    {g h : Completion S θ n →ₐ[A] T}
    (hS : ∀ s, g (completionMk S θ n s) = h (completionMk S θ n s)) : g = h :=
  AlgHom.toRingHom_injective <|
    completion_ringHom_ext (fun a ↦ (g.commutes a).trans (h.commutes a).symm) hS

end HomExt

section BaseChange

variable {θ n} {A' : Type*} [CommRing A'] {θ' : A' →+* A'} {B' : Type*} [CommRing B']
  [Algebra A' B']

variable (n) in
/-- The completed twist is functorial in the pair of the scalars and the algebra: a ring
homomorphism `f : A →+* A'` that intertwines `θ` and `θ'`, and a ring homomorphism `g : S →+* B'`
over `f`, induce a homomorphism of completed twists sending `a ⊗ s` to `f a ⊗ g s`. It is the
completion of `TauCeti.AlgebraTwist.mapRingHom`. -/
noncomputable def completionMapRingHom (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a)) (g : S →+* B')
    (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) :
    Completion S θ n →+* Completion B' θ' n :=
  AdicCompletion.liftOfComplete (J := span {(n : Completion B' θ' n)})
    ((algebraMap (AlgebraTwist θ' B') _).comp (mapRingHom f hf g hg)) (map_span_natCast _ n).le

@[simp]
theorem completionMapRingHom_completionMk (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a))
    (g : S →+* B') (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (s : S) :
    completionMapRingHom n f hf g hg (completionMk S θ n s) = completionMk B' θ' n (g s) := by
  rw [completionMapRingHom, ← algebraMap_mk, AdicCompletion.liftOfComplete_algebraMap,
    RingHom.comp_apply, mapRingHom_mk, algebraMap_mk]

@[simp]
theorem completionMapRingHom_algebraMap (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a))
    (g : S →+* B') (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (a : A) :
    completionMapRingHom n f hf g hg (algebraMap A _ a) = algebraMap A' _ (f a) := by
  rw [completionMapRingHom, IsScalarTower.algebraMap_apply A (AlgebraTwist θ S),
    AdicCompletion.liftOfComplete_algebraMap, RingHom.comp_apply, mapRingHom_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- The identity pair induces the identity of the completed twist. -/
@[simp]
theorem completionMapRingHom_id :
    completionMapRingHom n (RingHom.id A) (θ := θ) (θ' := θ) (fun _ ↦ rfl) (RingHom.id S)
      (fun _ ↦ rfl) = RingHom.id (Completion S θ n) :=
  completion_ringHom_ext (fun a ↦ by simp) fun s ↦ by simp

/-- The homomorphisms of completed twists induced by maps of pairs compose. -/
theorem completionMapRingHom_comp {A'' : Type*} [CommRing A''] {θ'' : A'' →+* A''} {B'' : Type*}
    [CommRing B''] [Algebra A'' B''] (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a)) (g : S →+* B')
    (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (f' : A' →+* A'')
    (hf' : ∀ a, f' (θ' a) = θ'' (f' a)) (g' : B' →+* B'')
    (hg' : ∀ a, g' (algebraMap A' B' a) = algebraMap A'' B'' (f' a)) :
    (completionMapRingHom n f' hf' g' hg').comp (completionMapRingHom n f hf g hg) =
      completionMapRingHom n (θ := θ) (θ' := θ'') (f'.comp f) (fun a ↦ by simp [hf, hf'])
        (g'.comp g) fun a ↦ by simp [hg, hg'] :=
  completion_ringHom_ext (fun a ↦ by simp) fun s ↦ by simp

end BaseChange

section Unramified

variable {T : Type*} [CommRing T] {θ n}

/-- Ring homomorphisms from the completed twist of the completion of a formally unramified algebra
`S` to an `n`-adically separated ring agree as soon as they agree on `A` and are congruent modulo
`n` on `S`. -/
theorem completion_ringHom_ext_of_formallyUnramified [Algebra.FormallyUnramified A S]
    [IsHausdorff (span {(n : T)}) T]
    {g h : Completion (AdicCompletion (span {(n : S)}) S) θ n →+* T}
    (hA : g.comp (algebraMap A _) = h.comp (algebraMap A _))
    (hS : ∀ s : S, Ideal.Quotient.mk (span {(n : T)})
        (g (completionMk _ θ n (algebraMap S _ s))) =
      Ideal.Quotient.mk _ (h (completionMk _ θ n (algebraMap S _ s)))) :
    g = h := by
  refine completion_ringHom_ext (fun a ↦ congr($hA a)) fun x ↦ ?_
  have := Algebra.FormallyUnramified.adicCompletion_ringHom_ext (R := A) (K := span {(n : T)})
    (g := g.comp (completionMk _ θ n))
    (h := h.comp (completionMk _ θ n))
    (Submodule.fg_span_singleton (n : S)) (by rw [map_span_natCast]; exact span_natCast_le_comap)
    (RingHom.ext fun a ↦ by simpa using congr($hA (θ a))) hS
  exact congr($this x)

/-- Let `S` be a formally smooth `A`-algebra and `T` an `n`-adically complete `A`-algebra. A
`θ`-semilinear ring homomorphism `S →+* T ⧸ n` lifts to an `A`-algebra homomorphism from the
completed twist of the completion of `S` to `T`. -/
theorem exists_completion_algHom [Algebra A T] [Algebra.FormallySmooth A S]
    [IsAdicComplete (span {(n : T)}) T] (g : S →+* T ⧸ span {(n : T)})
    (hg : ∀ a, g (algebraMap A S a) = algebraMap A _ (θ a)) :
    ∃ h : Completion (AdicCompletion (span {(n : S)}) S) θ n →ₐ[A] T, ∀ s : S,
      Ideal.Quotient.mk (span {(n : T)})
        (h (completionMk _ θ n (algebraMap S _ s))) = g s := by
  obtain ⟨f, hfA, hf⟩ := Algebra.FormallySmooth.exists_adicCompletion_ringHom_lift
    (J := span {(n : S)}) (s := (algebraMap A T).comp θ) (RingHom.ext hg)
    (span_singleton_le_iff_mem _ |>.mpr <| by
      rw [RingHom.mem_ker, map_natCast, Ideal.Quotient.natCast_singleton_self])
  let f' := lift θ _ f fun a ↦ congr($hfA a)
  refine ⟨((AdicCompletion.ofAlgEquiv (span {(n : T)})).symm.restrictScalars A).toAlgHom.comp
    (AdicCompletion.mapₐ f' span_natCast_le_comap), fun s ↦ ?_⟩
  rw [← hf s]
  congr 1
  refine (congrArg _ (AdicCompletion.mapₐ_of _ _ _)).trans
    ((AdicCompletion.ofAlgEquiv_symm_of _ _).trans (lift_mk θ _ _ _ _))

end Unramified

end TauCeti.AlgebraTwist
