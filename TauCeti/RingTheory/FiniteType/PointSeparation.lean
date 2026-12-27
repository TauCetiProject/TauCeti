/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.RingTheory.Idempotents
public import Mathlib.RingTheory.TensorProduct.Maps

import TauCeti.RingTheory.TensorProduct.Quotient

/-!
# Separation by algebraically closed points

Let `A` be a commutative algebra of finite type over a field `k`, and let `K` be an
algebraically closed extension of `k`. An element of `A` vanishes under every `k`-algebra
homomorphism `A →ₐ[k] K` exactly when it is nilpotent. In particular, when `A` is reduced,
its `K`-valued points separate elements of `A`. This turns pointwise identities over an
algebraically closed field into identities in a finite-type algebra, such as the coordinate
algebra of a smooth affine group.

The proof is the weak Nullstellensatz in intrinsic form. A finite-type algebra over a field is a
Jacobson ring, so a non-nilpotent element is avoided by some maximal ideal. The residue field at
that ideal is finite over `k` by Zariski's lemma and therefore embeds into `K`.

Applied to the special fibre `k ⊗[R] C` of an algebra `C` over a ring `R` with an algebraically
closed residue field `k`, this shows that an element of `C` with nonzero reduction is nonzero at
some `k`-point of `C`, provided the special fibre is reduced and of finite type over `k`.

## Main declarations

* `TauCeti.exists_algHom_apply_ne_zero_of_notMem_radical`: an element outside the radical of an
  ideal is nonzero at some algebraically closed point annihilating the ideal.
* `TauCeti.mem_radical_iff_forall_algHom_apply_eq_zero`: the intrinsic affine
  Nullstellensatz for finite-type algebras.
* `TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent`: a non-nilpotent element is nonzero at
  some algebraically closed point.
* `TauCeti.exists_algHom_ker_le`: an algebra-valued point of a finite-type algebra specializes
  through its image to a point over an algebraically closed extension.
* `TauCeti.forall_algHom_apply_eq_zero_iff_isNilpotent`: the common kernel of all algebraically
  closed points is the nilradical.
* `TauCeti.eq_of_isIdempotentElem_of_forall_algHom_apply_eq`: two idempotents that agree at every
  algebraically closed point are equal.
* `TauCeti.eq_one_of_isIdempotentElem_of_forall_algHom_apply_eq_one`: an idempotent evaluating to
  one at every algebraically closed point is one.
* `IsIdempotentElem.exists_algHom_apply_eq_one`: a nonzero idempotent evaluates to one at some
  algebraically closed point.
* `TauCeti.exists_algHom_apply_ne_zero_of_ne_zero`: a nonzero element of a reduced finite-type
  algebra is nonzero at some algebraically closed point.
* `TauCeti.eq_of_forall_algHom_apply_eq`: the corresponding point-separation principle.
* `TauCeti.exists_algHom_apply_ne_zero_of_notMem_map_ker`: for a surjection `R → k` onto an
  algebraically closed field with kernel `𝔪` and an `R`-algebra `C` whose special fibre `k ⊗[R] C`
  is reduced and of finite type, an element of `C` outside `𝔪 C` is nonzero at some `k`-point.
* `Set.Finite.exists_algHom_injOn`: one point simultaneously distinguishes all elements of
  a prescribed finite subset of a finite-type domain.

## References

* D. Eisenbud, *Commutative Algebra with a View Toward Algebraic Geometry*, Chapter 4.
* The Stacks Project, Tag 00FV, *Hilbert Nullstellensatz*.
-/

public section

namespace TauCeti

universe u v w

variable {k : Type u} {A : Type v} {K : Type w}
  [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- An element outside the radical of an ideal in a finite-type algebra over a field is nonzero
at some algebraically closed point annihilating that ideal. -/
theorem exists_algHom_apply_ne_zero_of_notMem_radical (I : Ideal A) {x : A}
    (hx : x ∉ I.radical) :
    ∃ f : A →ₐ[k] K, I ≤ RingHom.ker (f : A →+* K) ∧ f x ≠ 0 := by
  obtain ⟨m, ⟨hIm, hm⟩, hxm⟩ := Ideal.eq_jacobson_iff_notMem.mp
    ((isJacobsonRing_of_finiteType (A := k)).out (Ideal.radical_isRadical I)) x hx
  let : Field (A ⧸ m) := Ideal.Quotient.field m
  have : Module.Finite k (A ⧸ m) := finite_of_finite_type_of_isJacobsonRing k (A ⧸ m)
  let ι : A ⧸ m →ₐ[k] K := IsAlgClosed.lift
  refine ⟨ι.comp (Ideal.Quotient.mkₐ k m), fun y hy ↦ ?_, fun hx0 ↦ hxm ?_⟩
  · simp [Ideal.Quotient.eq_zero_iff_mem.mpr (hIm (Ideal.le_radical hy))]
  · rw [← Ideal.Quotient.eq_zero_iff_mem]
    exact ι.injective (by simpa using hx0)

/-- The intrinsic affine Nullstellensatz for a finite-type algebra over a field: an element lies
in the radical of an ideal exactly when every algebraically closed point annihilating the ideal
also annihilates the element. -/
theorem mem_radical_iff_forall_algHom_apply_eq_zero (I : Ideal A) (x : A) :
    x ∈ I.radical ↔ ∀ f : A →ₐ[k] K, I ≤ RingHom.ker (f : A →+* K) → f x = 0 := by
  refine ⟨fun hx f hIf ↦
    RingHom.mem_ker.mp ((RingHom.ker_isPrime (f : A →+* K)).radical_le_iff.mpr hIf hx),
    fun h ↦ by_contra fun hx ↦ ?_⟩
  obtain ⟨f, hIf, hf⟩ := exists_algHom_apply_ne_zero_of_notMem_radical (k := k) (K := K) I hx
  exact hf (h f hIf)

/-- A non-nilpotent element of a finite-type algebra over a field is nonzero at some point valued
in any algebraically closed extension of the ground field. -/
theorem exists_algHom_apply_ne_zero_of_not_isNilpotent {x : A} (hx : ¬ IsNilpotent x) :
    ∃ f : A →ₐ[k] K, f x ≠ 0 :=
  (exists_algHom_apply_ne_zero_of_notMem_radical ⊥ (mt mem_nilradical.mp hx)).imp
    fun _ ↦ And.right

/-- A point of a finite-type algebra over a nonzero commutative algebra specializes through
its image to a point over any algebraically closed extension of the ground field. All
equations that hold at the original point still hold at the specialization. -/
theorem exists_algHom_ker_le {B R : Type*} [Semiring B] [Algebra k B] [Algebra.FiniteType k B]
    [CommSemiring R] [Algebra k R] [Nontrivial R] (g : B →ₐ[k] R) :
    ∃ e : g.range →ₐ[k] K, RingHom.ker g.toRingHom ≤
      RingHom.ker (e.comp g.rangeRestrict).toRingHom := by
  let := (algebraMap k R).commSemiringToCommRing
  have : Algebra.FiniteType k g.range := .of_surjective g.rangeRestrict g.rangeRestrict_surjective
  obtain ⟨e, _⟩ := exists_algHom_apply_ne_zero_of_not_isNilpotent
    (k := k) (A := g.range) (K := K) (x := 1) not_isNilpotent_one
  exact ⟨e, (AlgHom.ker_rangeRestrict g).ge.trans
    ((Ideal.ker_le_comap _).trans_eq (AlgHom.comap_ker e g.rangeRestrict))⟩

/-- An element of a finite-type algebra over a field vanishes at every point valued in an
algebraically closed extension exactly when it is nilpotent. Equivalently, the common kernel of
all such points is the nilradical. -/
theorem forall_algHom_apply_eq_zero_iff_isNilpotent (x : A) :
    (∀ f : A →ₐ[k] K, f x = 0) ↔ IsNilpotent x := by
  refine ⟨fun h ↦ by_contra fun hx ↦ ?_, fun hx f ↦ (hx.map f).eq_zero⟩
  obtain ⟨f, hf⟩ := exists_algHom_apply_ne_zero_of_not_isNilpotent (k := k) (K := K) hx
  exact hf (h f)

/-- Two idempotents in a finite-type algebra are equal when they have the same value at every
point valued in an algebraically closed extension of the ground field. No reducedness assumption
is needed: idempotents are already insensitive to nilpotents. -/
theorem eq_of_isIdempotentElem_of_forall_algHom_apply_eq {a b : A}
    (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
    (h : ∀ f : A →ₐ[k] K, f a = f b) : a = b :=
  eq_of_isNilpotent_sub_of_isIdempotentElem ha hb <|
    (forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K) _).mp fun f ↦ by
      rw [map_sub, h, sub_self]

/-- An idempotent in a finite-type algebra that evaluates to one at every algebraically closed
point is one. -/
theorem eq_one_of_isIdempotentElem_of_forall_algHom_apply_eq_one {a : A}
    (ha : IsIdempotentElem a) (h : ∀ f : A →ₐ[k] K, f a = 1) : a = 1 :=
  eq_of_isIdempotentElem_of_forall_algHom_apply_eq ha .one fun f ↦ (h f).trans (map_one f).symm

variable [IsReduced A]

/-- A nonzero element of a reduced finite-type algebra over a field is nonzero at some point
valued in any algebraically closed extension of the ground field. -/
theorem exists_algHom_apply_ne_zero_of_ne_zero {x : A} (hx : x ≠ 0) :
    ∃ f : A →ₐ[k] K, f x ≠ 0 :=
  exists_algHom_apply_ne_zero_of_not_isNilpotent fun h ↦ hx h.eq_zero

/-- Algebraically closed points separate the elements of a reduced finite-type algebra over a
field. -/
theorem eq_of_forall_algHom_apply_eq {x y : A} (h : ∀ f : A →ₐ[k] K, f x = f y) :
    x = y :=
  sub_eq_zero.mp <| IsNilpotent.eq_zero <|
    (forall_algHom_apply_eq_zero_iff_isNilpotent (k := k) (K := K) _).mp fun f ↦ by
      rw [map_sub, h, sub_self]

end TauCeti

namespace TauCeti

variable {R C k : Type*} [CommRing R] [CommRing C] [Algebra R C] [Field k] [Algebra R k]

open TensorProduct

/-- **Residue points detect the special fibre.** Let `R → k` be onto an algebraically closed field,
with kernel `𝔪`, and let `C` be an `R`-algebra whose special fibre `k ⊗[R] C` is reduced and of
finite type over `k`. An element of `C` outside `𝔪 C` is nonzero at some `k`-point of `C`. -/
theorem exists_algHom_apply_ne_zero_of_notMem_map_ker [IsAlgClosed k]
    [Algebra.FiniteType k (k ⊗[R] C)] [IsReduced (k ⊗[R] C)]
    (hk : Function.Surjective (algebraMap R k)) {y : C}
    (hy : y ∉ (RingHom.ker (algebraMap R k)).map (algebraMap R C)) :
    ∃ a : C →ₐ[R] k, a y ≠ 0 := by
  have hy' : (1 : k) ⊗ₜ[R] y ≠ 0 := fun h ↦ hy <| by
    rw [← Algebra.TensorProduct.ker_includeRight_of_surjective (T := C) hk]
    exact RingHom.mem_ker.mpr h
  obtain ⟨b, hb⟩ := exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := k) hy'
  exact ⟨(b.restrictScalars R).comp Algebra.TensorProduct.includeRight, hb⟩

end TauCeti

namespace IsIdempotentElem

variable {k A K : Type*} [Field k] [CommRing A] [Algebra k A] [Algebra.FiniteType k A]
  [Field K] [Algebra k K] [IsAlgClosed K]

/-- **Existence of a character at an idempotent.** For an algebraically closed extension `K` of
`k`, some `k`-algebra homomorphism `A → K` takes the value `1` at a nonzero idempotent `e` of a
commutative `k`-algebra `A` of finite type. -/
theorem exists_algHom_apply_eq_one {e : A} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    ∃ φ : A →ₐ[k] K, φ e = 1 := by
  obtain ⟨φ, hφ⟩ := TauCeti.exists_algHom_apply_ne_zero_of_not_isNilpotent (k := k) (K := K)
    (mt he.eq_zero_of_isNilpotent hne)
  exact ⟨φ, (IsIdempotentElem.iff_eq_zero_or_one.1 (he.map φ)).resolve_left hφ⟩

end IsIdempotentElem

namespace Set.Finite

variable {k A K : Type*} [Field k] [CommRing A] [IsDomain A]
  [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K] [IsAlgClosed K]

/-- A finite subset of a finite-type domain admits an algebraically closed specialization
that distinguishes all its elements. The homomorphism need not be injective outside the
specified subset. -/
theorem exists_algHom_injOn {s : Set A} (hs : s.Finite) :
    ∃ f : A →ₐ[k] K, Set.InjOn f s := by
  classical
  have hp : ∏ p ∈ hs.toFinset.offDiag, (p.1 - p.2) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp ↦ sub_ne_zero.mpr (Finset.mem_offDiag.mp hp).2.2
  obtain ⟨f, hf⟩ := TauCeti.exists_algHom_apply_ne_zero_of_ne_zero (k := k) (K := K) hp
  rw [map_prod] at hf
  refine ⟨f, fun x hx y hy hxy ↦ by_contra fun hne ↦ ?_⟩
  have h := Finset.prod_ne_zero_iff.mp hf (x, y)
    (Finset.mem_offDiag.mpr ⟨hs.mem_toFinset.mpr hx, hs.mem_toFinset.mpr hy, hne⟩)
  exact h (by simp [map_sub, hxy])

end Set.Finite
