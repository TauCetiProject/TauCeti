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
import TauCeti.RingTheory.Smooth.Adic.Completion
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

* `TauCeti.AlgebraTwist.quotientMap_map_toAlgHom_adicCompletion_bijective`: the twists of `S` and of
  its `n`-adic completion have the same reductions modulo the powers of `n`.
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
(`TauCeti.AlgebraTwist.completionMk_smul`). -/
noncomputable def completionMk : S →+* Completion S θ n :=
  (algebraMap (AlgebraTwist θ S) _).comp (mk θ S)

/-- The tautological map to the completed twist is that to the twist, followed by the completion
map. -/
@[simp]
theorem algebraMap_mk_eq_completionMk (s : S) :
    algebraMap (AlgebraTwist θ S) (Completion S θ n) (mk θ S s) = completionMk S θ n s :=
  (rfl)

/-- The tautological map to the completed twist is `θ`-semilinear. -/
@[simp]
theorem completionMk_algebraMap (a : A) :
    completionMk S θ n (algebraMap A S a) = algebraMap A _ (θ a) := by
  rw [← algebraMap_mk_eq_completionMk, mk_algebraMap, ← IsScalarTower.algebraMap_apply]

/-- The tautological map to the completed twist sends `a • s` to `θ a • (1 ⊗ s)`. -/
@[simp]
theorem completionMk_smul (a : A) (s : S) :
    completionMk S θ n (a • s) = θ a • completionMk S θ n s := by
  rw [Algebra.smul_def, map_mul, completionMk_algebraMap, ← Algebra.smul_def]

/-- The twists of `S` and of its `n`-adic completion have the same reductions modulo the powers of
`n`. No flatness is needed: `S` and its completion have the same reductions, and hence so do their
twists. -/
theorem quotientMap_map_toAlgHom_adicCompletion_bijective (m : ℕ)
    {H : span {(n : AlgebraTwist θ S)} ^ m ≤
      (span {(n : AlgebraTwist θ (AdicCompletion (span {(n : S)}) S))} ^ m).comap
        (map θ (IsScalarTower.toAlgHom A S (AdicCompletion (span {(n : S)}) S))).toRingHom} :
    Function.Bijective (quotientMap _
      (map θ (IsScalarTower.toAlgHom A S (AdicCompletion (span {(n : S)}) S))).toRingHom H) :=
  quotientMap_map_bijective θ _
    (I := span {(n : S)} ^ m) (I' := span {(n : AdicCompletion (span {(n : S)}) S)} ^ m)
    (hg := (pow_right_mono span_natCast_le_comap m).trans (le_comap_pow _ m))
    (by
      simpa only [AlgHom.toRingHom_eq_coe, IsScalarTower.coe_toAlgHom] using
        AdicCompletion.quotientMap_algebraMap_bijective_span_natCast (R := S) n m)
    (by rw [Ideal.map_pow, map_span_natCast]) (by rw [Ideal.map_pow, map_span_natCast])

variable (S) in
/-- **Completed twists do not see the completion of the algebra.** For a natural number `n`, the
`n`-adic completions of the twists of `S` and of the `n`-adic completion of `S` are isomorphic. -/
noncomputable def completionEquiv :
    Completion S θ n ≃ₐ[A] Completion (AdicCompletion (span {(n : S)}) S) θ n :=
  AdicCompletion.mapEquivOfBijective
    (map θ (IsScalarTower.toAlgHom A S (AdicCompletion (span {(n : S)}) S))) span_natCast_le_comap
    fun m ↦ quotientMap_map_toAlgHom_adicCompletion_bijective θ n m

/-- The isomorphism `completionEquiv` sends `1 ⊗ s` to `1 ⊗ s`. -/
@[simp]
theorem completionEquiv_completionMk (s : S) :
    completionEquiv S θ n (completionMk S θ n s) = completionMk _ θ n (algebraMap S _ s) := by
  simp [completionEquiv, ← algebraMap_mk_eq_completionMk, AdicCompletion.algebraMap_apply]

/-- The inverse of `completionEquiv` sends `1 ⊗ s`, for `s` in `S`, to `1 ⊗ s`. -/
@[simp]
theorem completionEquiv_symm_completionMk_algebraMap (s : S) :
    (completionEquiv S θ n).symm (completionMk _ θ n (algebraMap S _ s)) = completionMk S θ n s :=
  (AlgEquiv.symm_apply_eq _).mpr (completionEquiv_completionMk θ n s).symm

variable (A S) in
/-- For an `n`-adically complete algebra `S`, the completed twist along the identity is `S`. -/
noncomputable def completionIdEquiv [IsAdicComplete (span {(n : S)}) S] :
    Completion S (RingHom.id A) n ≃ₐ[A] S :=
  (AdicCompletion.congrₐ (idEquiv S) (by simp [Ideal.map_span])).trans
    ((AdicCompletion.ofAlgEquiv (span {(n : S)})).symm.restrictScalars A)

/-- The isomorphism `completionIdEquiv` sends `1 ⊗ s` to `s`. -/
@[simp]
theorem completionIdEquiv_completionMk [IsAdicComplete (span {(n : S)}) S] (s : S) :
    completionIdEquiv A S n (completionMk S (RingHom.id A) n s) = s := by
  simp [completionIdEquiv, ← algebraMap_mk_eq_completionMk, AdicCompletion.algebraMap_apply]

/-- The inverse of `completionIdEquiv` is the tautological map `s ↦ 1 ⊗ s`. -/
@[simp]
theorem completionIdEquiv_symm_apply [IsAdicComplete (span {(n : S)}) S] (s : S) :
    (completionIdEquiv A S n).symm s = completionMk S (RingHom.id A) n s :=
  (AlgEquiv.symm_apply_eq _).mpr (completionIdEquiv_completionMk n s).symm

/-- The tautological map to the completed twist along the identity cancels `completionIdEquiv`. -/
@[simp]
theorem completionMk_completionIdEquiv [IsAdicComplete (span {(n : S)}) S]
    (x : Completion S (RingHom.id A) n) :
    completionMk S (RingHom.id A) n (completionIdEquiv A S n x) = x := by
  rw [← completionIdEquiv_symm_apply, AlgEquiv.symm_apply_apply]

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

/-- On the uncompleted twist, `completionMapRingHom` is `TauCeti.AlgebraTwist.mapRingHom`. -/
@[simp]
theorem completionMapRingHom_algebraMap_algebraTwist (f : A →+* A')
    (hf : ∀ a, f (θ a) = θ' (f a)) (g : S →+* B')
    (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (x : AlgebraTwist θ S) :
    completionMapRingHom n f hf g hg (algebraMap _ (Completion S θ n) x) =
      algebraMap _ (Completion B' θ' n) (mapRingHom f hf g hg x) := by
  rw [completionMapRingHom, AdicCompletion.liftOfComplete_algebraMap, RingHom.comp_apply]

@[simp]
theorem completionMapRingHom_completionMk (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a))
    (g : S →+* B') (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (s : S) :
    completionMapRingHom n f hf g hg (completionMk S θ n s) = completionMk B' θ' n (g s) := by
  rw [← algebraMap_mk_eq_completionMk, completionMapRingHom_algebraMap_algebraTwist, mapRingHom_mk,
    algebraMap_mk_eq_completionMk]

@[simp]
theorem completionMapRingHom_algebraMap (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a))
    (g : S →+* B') (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (a : A) :
    completionMapRingHom n f hf g hg (algebraMap A _ a) = algebraMap A' _ (f a) := by
  rw [IsScalarTower.algebraMap_apply A (AlgebraTwist θ S),
    completionMapRingHom_algebraMap_algebraTwist, mapRingHom_algebraMap,
    ← IsScalarTower.algebraMap_apply]

/-- The homomorphism of completed twists induced by a map of pairs is semilinear over the map of
the scalars. -/
@[simp]
theorem completionMapRingHom_smul (f : A →+* A') (hf : ∀ a, f (θ a) = θ' (f a))
    (g : S →+* B') (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (a : A)
    (x : Completion S θ n) :
    completionMapRingHom n f hf g hg (a • x) = f a • completionMapRingHom n f hf g hg x := by
  rw [Algebra.smul_def, map_mul, completionMapRingHom_algebraMap, ← Algebra.smul_def]

/-- The identity pair induces the identity of the completed twist. -/
@[simp]
theorem completionMapRingHom_id :
    completionMapRingHom n (RingHom.id A) (θ := θ) (θ' := θ) (fun _ ↦ rfl) (RingHom.id S)
      (fun _ ↦ rfl) = RingHom.id (Completion S θ n) :=
  completion_ringHom_ext (fun a ↦ by simp) fun s ↦ by simp

/-- For complete algebras, the isomorphism `completionIdEquiv` is natural in the pair of the scalars
and the algebra. -/
theorem completionIdEquiv_completionMapRingHom [IsAdicComplete (span {(n : S)}) S]
    [IsAdicComplete (span {(n : B')}) B'] (f : A →+* A') (g : S →+* B')
    (hg : ∀ a, g (algebraMap A S a) = algebraMap A' B' (f a)) (x : Completion S (RingHom.id A) n) :
    completionIdEquiv A' B' n (completionMapRingHom n f (fun _ ↦ rfl) g hg x) =
      g (completionIdEquiv A S n x) := by
  have key : (completionIdEquiv A' B' n).toRingEquiv.toRingHom.comp
        (completionMapRingHom n f (θ := RingHom.id A) (fun _ ↦ rfl) g hg) =
      g.comp (completionIdEquiv A S n).toRingEquiv.toRingHom :=
    completion_ringHom_ext (fun a ↦ by simp [hg]) fun s ↦ by simp
  exact congr($key x)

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
completed twist of the completion of `S` to `T`. As for formally smooth algebras in general, the
lift is not unique; it is if `S` is also formally unramified
(`TauCeti.AlgebraTwist.completion_ringHom_ext_of_formallyUnramified`). -/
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
  simp [← hf s, f', ← algebraMap_mk_eq_completionMk, AdicCompletion.algebraMap_apply]

end Unramified

end TauCeti.AlgebraTwist
