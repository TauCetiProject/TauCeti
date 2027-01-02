/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.ConjClass
public import TauCeti.RepresentationTheory.Langlands.LGroup.JordanDecomposition.Basic

/-!
# The semisimple part of a conjugacy class in the L-group

Let a group `W` act on an affine group `G` through a finite quotient, and let `K` be a perfect
field. Elements of the L-group `G(K) ⋊ W` are considered up to conjugation by `G(K)`. Taking the
semisimple part (`TauCeti.Langlands.LGroup.semisimplePart`) commutes with conjugation, so it induces
a map on classes. In characteristic zero this map is a retraction of the set of all classes onto the
set of semisimple classes, and it is compatible with homomorphisms of L-groups. Over every perfect
field it preserves the component in `W` and is compatible with a change of the coefficient field.

## Main definitions

* `TauCeti.Langlands.LGroup.ConjClass.semisimplePart`: the class of the semisimple part.

## Main results

* `TauCeti.Langlands.LGroup.ConjClass.isSemisimple_semisimplePart_iff`: the semisimple part of a
  class over `w` is semisimple exactly when `w` acts on `G` with order nonzero in `K`.
* `TauCeti.Langlands.LGroup.ConjClass.IsSemisimple.semisimplePart_eq_self` and
  `TauCeti.Langlands.LGroup.ConjClass.semisimplePart_eq_self_iff`: a semisimple class is its own
  semisimple part, and the converse holds if `w` acts on `G` with order nonzero in `K`.
* `TauCeti.Langlands.LGroup.ConjClass.semisimplePart_map`: compatibility with homomorphisms of
  L-groups, if the components in `W` and `W'` act with orders nonzero in `K`, for example in
  characteristic zero.
* `TauCeti.Langlands.LGroup.ConjClass.semisimplePart_mapValue` and
  `TauCeti.Langlands.LGroup.ConjClass.semisimplePart_baseChange`: compatibility with a change of the
  coefficient field and with base change.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat

namespace TauCeti.Langlands.LGroup.ConjClass

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W : Type*} [Group W]
  {σ : W →* Aut H} [Finite σ.range] {K : Type u} [Field K] [Algebra k K] [PerfectField K]

/-- **The semisimple part of a class** in the L-group: the class of the semisimple part of any of
its elements. -/
noncomputable def semisimplePart : ConjClass σ K → ConjClass σ K :=
  InlConjClasses.lift (fun x ↦ .mk (LGroup.semisimplePart x)) fun g x ↦ by
    rw [semisimplePart_conj, InlConjClasses.mk_conj_inl]

@[simp]
theorem semisimplePart_mk (x : LGroup σ K) :
    ConjClass.semisimplePart (.mk x) = .mk (LGroup.semisimplePart x) :=
  InlConjClasses.lift_mk ..

/-- The semisimple part of a class has the same component in `W`. -/
@[simp]
theorem right_semisimplePart (c : ConjClass σ K) : c.semisimplePart.right = c.right := by
  induction c using InlConjClasses.ind with | h x => simp

/-- The semisimple part of a class over `w` is semisimple exactly when `w` acts on `G` with order
nonzero in `K`. -/
theorem isSemisimple_semisimplePart_iff {c : ConjClass σ K} :
    c.semisimplePart.IsSemisimple ↔ (orderOf (σ c.right) : K) ≠ 0 := by
  induction c using InlConjClasses.ind with | h x =>
  rw [semisimplePart_mk, isSemisimple_mk, InlConjClasses.right_mk,
    LGroup.isSemisimple_semisimplePart_iff]

/-- If the order of `σ(W)` is nonzero in `K`, for example in characteristic zero, then the
semisimple part of every class is semisimple. -/
@[simp]
theorem isSemisimple_semisimplePart [NeZero (Nat.card σ.range : K)] (c : ConjClass σ K) :
    c.semisimplePart.IsSemisimple := by
  induction c using InlConjClasses.ind with | h x => simp

/-- A semisimple class is its own semisimple part. -/
@[simp]
theorem IsSemisimple.semisimplePart_eq_self {c : ConjClass σ K} (hc : c.IsSemisimple) :
    c.semisimplePart = c := by
  induction c using InlConjClasses.ind with | h x =>
  rw [semisimplePart_mk, (isSemisimple_mk.mp hc).semisimplePart_eq_self]

/-- If `w` acts on `G` with order zero in `K`, then a class over `w` is its own semisimple part by
convention. -/
theorem semisimplePart_eq_self_of_natCast_orderOf_eq_zero {c : ConjClass σ K}
    (hc : (orderOf (σ c.right) : K) = 0) : c.semisimplePart = c := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk] at hc
  rw [semisimplePart_mk, LGroup.semisimplePart_eq_self_of_natCast_orderOf_eq_zero hc]

/-- A class over `w` is its own semisimple part exactly when it is semisimple, if `w` acts on `G`
with order nonzero in `K`. -/
theorem semisimplePart_eq_self_iff {c : ConjClass σ K} (hn : (orderOf (σ c.right) : K) ≠ 0) :
    c.semisimplePart = c ↔ c.IsSemisimple :=
  ⟨fun h ↦ h ▸ isSemisimple_semisimplePart_iff.mpr hn, fun h ↦ h.semisimplePart_eq_self⟩

/-- Taking the semisimple part of a class is idempotent. -/
@[simp]
theorem semisimplePart_semisimplePart (c : ConjClass σ K) :
    c.semisimplePart.semisimplePart = c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x => simp

section Map

variable {H' : _root_.CommHopfAlgCat.{u} k} {W' : Type*} [Group W'] {f : W →* W'}

/-- **Homomorphisms of L-groups commute with taking semisimple parts of classes**, if the component
of the class in `W` and its image in `W'` act on the affine groups with orders nonzero in `K`. This
is automatic in characteristic zero. -/
theorem semisimplePart_map {σ' : W' →* Aut H'} [Finite σ'.range] {φ : H' ⟶ H}
    (h : ∀ w, (σ' (f w)).asIso.hom ≫ φ = φ ≫ (σ w).asIso.hom) {c : ConjClass σ K}
    (hσ : (orderOf (σ c.right) : K) ≠ 0) (hσ' : (orderOf (σ' (f c.right)) : K) ≠ 0) :
    ConjClass.semisimplePart (InlConjClasses.map (LGroup.map φ f h K) (fun _ ↦ by simp) c) =
      InlConjClasses.map (LGroup.map φ f h K) (fun _ ↦ by simp) c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.right_mk] at hσ hσ'
  simp only [InlConjClasses.map_mk, semisimplePart_mk, LGroup.semisimplePart_map h hσ hσ']

/-- **Restriction of the action** along `W → W'`, for example passage to a quotient of `W` through
which the action factors, commutes with taking semisimple parts of classes. -/
@[simp]
theorem semisimplePart_map_id_left {σ' : W' →* Aut H} [Finite σ'.range]
    (c : ConjClass (σ'.comp f) K) :
    ConjClass.semisimplePart (InlConjClasses.map (LGroup.map (𝟙 H) f (σ' := σ')
        (fun _ ↦ by simp) K) (fun _ ↦ by simp) c) =
      InlConjClasses.map (LGroup.map (𝟙 H) f (σ' := σ') (fun _ ↦ by simp) K)
        (fun _ ↦ by simp) c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x =>
  simp only [InlConjClasses.map_mk, semisimplePart_mk, LGroup.semisimplePart_map_id_left]

end Map

/-- **Change of coefficients commutes with taking semisimple parts of classes.** -/
@[simp]
theorem semisimplePart_mapValue {L : Type u} [Field L] [Algebra k L] [PerfectField L]
    (f : K →ₐ[k] L) (c : ConjClass σ K) :
    ConjClass.semisimplePart (InlConjClasses.map (LGroup.mapValue σ f) (fun _ ↦ by simp) c) =
      InlConjClasses.map (LGroup.mapValue σ f) (fun _ ↦ by simp) c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x =>
  simp only [InlConjClasses.map_mk, semisimplePart_mk, LGroup.semisimplePart_mapValue]

/-- **Base change commutes with taking semisimple parts of classes**, if `G` is of finite type and
the fields `k` and `K` are perfect. -/
@[simp]
theorem semisimplePart_baseChange [Algebra.FiniteType k H] [PerfectField k] (c : ConjClass σ k) :
    ConjClass.semisimplePart (InlConjClasses.map (LGroup.baseChange σ K)
        (fun _ ↦ by rw [baseChange_right, right_inl]) c) =
      InlConjClasses.map (LGroup.baseChange σ K) (fun _ ↦ by rw [baseChange_right, right_inl])
        c.semisimplePart := by
  induction c using InlConjClasses.ind with | h x =>
  rw [InlConjClasses.map_mk, semisimplePart_mk, semisimplePart_mk, InlConjClasses.map_mk,
    LGroup.semisimplePart_baseChange]

end TauCeti.Langlands.LGroup.ConjClass
