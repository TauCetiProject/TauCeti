/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.CompleteEnvelope
public import TauCeti.RingTheory.DeltaRing.FreeAlgebra
public import TauCeti.RingTheory.DeltaRing.QDividedPower
import Mathlib.RingTheory.Regular.Flat
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Quotient
import TauCeti.RingTheory.AdicCompletion.Regular.Pair
import TauCeti.RingTheory.DeltaRing.DerivedComplete
import TauCeti.RingTheory.DeltaRing.Frobenius.Preimage
import TauCeti.RingTheory.Polynomial.QInteger
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# The `q`-divided power envelope of the variables of a free `δ`-algebra

Let `A` be a `δ`-ring for a prime `p` with an element `q`, for example `ℤ_p⟦q - 1⟧` with `δ q = 0`,
and let `S` be a set. Write `A{x_s}` for the free `δ`-algebra over `A` on `S`. This file constructs
the `δ`-ring `A{x_s, φ(x_s) / [p]_q}^`, the `q`-divided power envelope of the ideal `(x_s)`: the
universal `δ`-ring `T` over `A` with elements `x_s` such that `[p]_q` divides `φ (x_s)`, among those
that are derived `(p, q - 1)`-complete and on which `[p]_q` is a nonzerodivisor. For one variable
and `A = ℤ_p⟦q - 1⟧` it is the envelope whose reduction modulo `q - 1` is compared with the divided
power envelope of `(x)` in Example 4.24 of Wagner's paper cited below.

The main result is that the pair `(q - 1, p)` remains weakly regular on the envelope if it is
weakly regular on `A`. Consequently the reduction modulo `q - 1` has no `p`-torsion. It also has the
universal property of the envelope at `q = 1`: let `T` be a derived `p`-complete and
`p`-torsion-free `δ`-ring over `A` in which `q = 1`. Then the homomorphisms over `A` from the
reduction to `T` whose composite with the projection from the envelope is a `δ`-map correspond to
the families `y_s` in `T` such that `p` divides `φ (y_s)`. No `δ`-structure on the reduction is
needed for this statement; it has one if `δ q = 0`, but not for every `q`. (Bhatt and Scholze
identify such universal rings with `p`-completed divided power envelopes; that is not used here.)

For the proof, let `E` be the universal `δ`-ring over `A` with elements `y_s` such that `[p]_q`
divides `φ (y_s)`, without completeness or torsion conditions. It is faithfully flat over `A`
(`TauCeti.DeltaRing.exists_faithfullyFlat_frobenius_eq_mul`), because the Frobenius of a free
`δ`-ring is faithfully flat. So the pair is weakly regular on `E` and on its adic completion. The
universal properties make the envelope a retract of this completion, and weak regularity passes to
retracts.

## Main definitions

* `TauCeti.QCrys.FreeEnvelope p q S`: the envelope.
* `TauCeti.QCrys.FreeEnvelope.X`: its generators.
* `TauCeti.QCrys.FreeEnvelope.Reduction`, `TauCeti.QCrys.FreeEnvelope.reduction`: the quotient by
  `q - 1`, and the projection to it.

## Main results

* `TauCeti.QCrys.FreeEnvelope.isDerivedComplete`,
  `TauCeti.QCrys.FreeEnvelope.isDerivedComplete_self`: the envelope is derived
  `(q - 1, p)`-complete, over `A` and over itself.
* `TauCeti.QCrys.FreeEnvelope.isRegular_qInteger`,
  `TauCeti.QCrys.FreeEnvelope.algebraMap_mem_frobeniusPreimageIdeal`: `[p]_q` is a nonzerodivisor on
  the envelope and divides the Frobenius of every element of the ideal of the variables.
* `TauCeti.QCrys.FreeEnvelope.existsUnique_ringHom`: the universal property.
* `TauCeti.QCrys.FreeEnvelope.isDeltaMap_ext`: `δ`-maps out of the envelope are determined by their
  restriction to `A` and their values on the generators.
* `TauCeti.QCrys.FreeEnvelope.isWeaklyRegular`: `(q - 1, p)` is weakly regular on the envelope if it
  is so on `A`.
* `TauCeti.QCrys.FreeEnvelope.isRegular_natCast_reduction`,
  `TauCeti.QCrys.FreeEnvelope.isDerivedComplete_reduction`,
  `TauCeti.QCrys.FreeEnvelope.existsUnique_ringHom_reduction`: the reduction has no `p`-torsion, is
  derived `p`-complete, and has the universal property at `q = 1`.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Corollary 2.39 for `q = 1`, and Lemma 16.10 for `q`-divided power envelopes of regular sequences.
* F. Wagner, *q-Hodge complexes over the Habiro ring*, arXiv:2510.04782v2, Example 4.24.
-/

public section

open RingTheory.Sequence

universe u v

namespace TauCeti.QCrys

open DeltaRing

variable (p : ℕ) [hp : Fact p.Prime] {A : Type u} [CommRing A] [DeltaRing p A] (q : A) (S : Type v)

/-- The `q`-divided power envelope of the variables `x_s`, `s ∈ S`, of the free `δ`-algebra
`A{x_s}`: the universal `δ`-ring over `A{x_s}` that is derived `(p, [p]_q)`-complete, on which
`[p]_q` is a nonzerodivisor, and in which `[p]_q` divides `φ (x_s)` for all `s`. Its universal
property over `A` is `TauCeti.QCrys.FreeEnvelope.existsUnique_ringHom`. -/
def FreeEnvelope : Type _ :=
  CompleteEnvelope p
    (Ideal.span {(p : FreeDeltaAlgebra p A S)} ⊔
      Ideal.span {qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p})
    (qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p)
    ((Ideal.span (Set.range fun s : S ↦ FreeDeltaAlgebra.X s 0)).map
      (frobenius p (FreeDeltaAlgebra p A S)))

namespace FreeEnvelope

noncomputable section

/-- The body of `TauCeti.QCrys.FreeEnvelope`, from which the instances are copied. -/
private abbrev Model : Type _ :=
  CompleteEnvelope p
    (Ideal.span {(p : FreeDeltaAlgebra p A S)} ⊔
      Ideal.span {qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p})
    (qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p)
    ((Ideal.span (Set.range fun s : S ↦ FreeDeltaAlgebra.X s 0)).map
      (frobenius p (FreeDeltaAlgebra p A S)))

@[no_expose] instance instCommRing : CommRing (FreeEnvelope p q S) :=
  inferInstanceAs (CommRing (Model p q S))

@[no_expose] instance instDeltaRing : DeltaRing p (FreeEnvelope p q S) :=
  inferInstanceAs (DeltaRing p (Model p q S))

@[no_expose] instance instAlgebra : Algebra (FreeDeltaAlgebra p A S) (FreeEnvelope p q S) :=
  inferInstanceAs (Algebra (FreeDeltaAlgebra p A S) (Model p q S))

/-- The envelope is, by definition, a universal derived complete envelope of the free
`δ`-algebra. The properties of `TauCeti.CompleteEnvelope` are transported along this map. -/
def equivCompleteEnvelope : FreeEnvelope p q S ≃ₐ[FreeDeltaAlgebra p A S]
    CompleteEnvelope p
      (Ideal.span {(p : FreeDeltaAlgebra p A S)} ⊔
        Ideal.span {qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p})
      (qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p)
      ((Ideal.span (Set.range fun s : S ↦ FreeDeltaAlgebra.X s 0)).map
        (frobenius p (FreeDeltaAlgebra p A S))) :=
  -- The algebra structure of `FreeEnvelope` is by definition the one of `Model`.
  (AlgEquiv.refl : Model p q S ≃ₐ[FreeDeltaAlgebra p A S] Model p q S)

/-- The identification with the universal derived complete envelope is a `δ`-map. -/
theorem isDeltaMap_equivCompleteEnvelope :
    IsDeltaMap p (equivCompleteEnvelope p q S).toRingHom :=
  -- The `δ`-structure of `FreeEnvelope` is by definition the one of `Model`.
  ⟨fun _ ↦ rfl⟩

/-- The inverse of the identification with the universal derived complete envelope is a
`δ`-map. -/
theorem isDeltaMap_equivCompleteEnvelope_symm :
    IsDeltaMap p (equivCompleteEnvelope p q S).symm.toRingHom := by
  let e := equivCompleteEnvelope p q S
  refine ((isDeltaMap_equivCompleteEnvelope p q S).comp_iff_of_surjective e.surjective).1 ?_
  convert isDeltaMap_id p (FreeEnvelope p q S)
  exact RingHom.ext e.symm_apply_apply

@[no_expose] instance instAlgebraBase : Algebra A (FreeEnvelope p q S) :=
  ((algebraMap (FreeDeltaAlgebra p A S) (FreeEnvelope p q S)).comp (algebraMap A _)).toAlgebra

instance instIsScalarTower : IsScalarTower A (FreeDeltaAlgebra p A S) (FreeEnvelope p q S) :=
  .of_algebraMap_eq fun _ ↦ rfl

variable {S}

/-- The generator `x_s` of the envelope, the image of the variable `x_s` of the free
`δ`-algebra. -/
def X (s : S) : FreeEnvelope p q S :=
  algebraMap (FreeDeltaAlgebra p A S) _ (FreeDeltaAlgebra.X s 0)

end

variable {p q S}

/-- The structure map from the free `δ`-algebra is a `δ`-map. -/
theorem isDeltaMap_algebraMap_freeDeltaAlgebra :
    IsDeltaMap p (algebraMap (FreeDeltaAlgebra p A S) (FreeEnvelope p q S)) := by
  convert (isDeltaMap_equivCompleteEnvelope_symm p q S).comp CompleteEnvelope.isDeltaMap_algebraMap
  exact RingHom.ext fun x ↦ ((equivCompleteEnvelope p q S).symm.commutes x).symm

variable (p q) in
/-- The variable `x_s` of the free `δ`-algebra maps to the generator `x_s`. -/
theorem algebraMap_X_zero (s : S) :
    algebraMap (FreeDeltaAlgebra p A S) (FreeEnvelope p q S) (FreeDeltaAlgebra.X s 0) = X p q s := by
  rw [X]

/-- The variable `x_{s,n} = δⁿ x_s` of the free `δ`-algebra maps to `δⁿ x_s`. -/
@[simp]
theorem algebraMap_X (s : S) (n : ℕ) :
    algebraMap (FreeDeltaAlgebra p A S) (FreeEnvelope p q S) (FreeDeltaAlgebra.X s n) =
      (delta p)^[n] (X p q s) := by
  induction n with
  | zero => rw [algebraMap_X_zero, Function.iterate_zero_apply]
  | succ n ih =>
    rw [← FreeDeltaAlgebra.delta_X, isDeltaMap_algebraMap_freeDeltaAlgebra.map_delta, ih,
      Function.iterate_succ_apply']

/-- The structure map from the base is a `δ`-map. -/
theorem isDeltaMap_algebraMap : IsDeltaMap p (algebraMap A (FreeEnvelope p q S)) :=
  isDeltaMap_algebraMap_freeDeltaAlgebra.comp FreeDeltaAlgebra.isDeltaMap_algebraMap

/-- The envelope is derived `(q - 1, p)`-complete. -/
theorem isDerivedComplete :
    IsDerivedComplete (Ideal.span {q - 1, (p : A)}) (FreeEnvelope p q S) := by
  have h : IsDerivedComplete (Ideal.span {(p : FreeDeltaAlgebra p A S),
      qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p}) (FreeEnvelope p q S) := by
    rw [Ideal.span_insert]
    exact CompleteEnvelope.isDerivedComplete.of_linearEquiv
      (equivCompleteEnvelope p q S).symm.toLinearEquiv
  replace h := (isDerivedComplete_radical_iff.2 h).of_le
    (span_sub_one_natCast_le_radical_span_natCast_qInteger p _)
  rw [← isDerivedComplete_map_iff (S := FreeDeltaAlgebra p A S)]
  simpa [Ideal.map_span, Set.image_pair] using h

/-- The envelope is derived `(q - 1, p)`-complete, as a module over itself. This is the form of
completeness in `TauCeti.QCrys.FreeEnvelope.existsUnique_ringHom`. -/
theorem isDerivedComplete_self :
    IsDerivedComplete
      (Ideal.span {algebraMap A (FreeEnvelope p q S) q - 1, (p : FreeEnvelope p q S)})
      (FreeEnvelope p q S) := by
  simpa [Ideal.map_span, Set.image_pair] using
    (isDerivedComplete_map_iff (S := FreeEnvelope p q S)).2 (isDerivedComplete (p := p) (q := q))

/-- `[p]_q` divides the Frobenius of every element of the ideal of the variables. -/
theorem algebraMap_mem_frobeniusPreimageIdeal {j : FreeDeltaAlgebra p A S}
    (hj : j ∈ Ideal.span (Set.range fun s : S ↦ (.X s 0 : FreeDeltaAlgebra p A S))) :
    algebraMap _ (FreeEnvelope p q S) j ∈
      frobeniusPreimageIdeal p (algebraMap A (FreeEnvelope p q S) q) := by
  rw [mem_frobeniusPreimageIdeal, IsScalarTower.algebraMap_apply A (FreeDeltaAlgebra p A S),
    ← map_qInteger, ← isDeltaMap_algebraMap_freeDeltaAlgebra.map_frobenius]
  simpa only [AlgEquiv.commutes] using map_dvd (equivCompleteEnvelope p q S).symm
    (CompleteEnvelope.algebraMap_dvd (Ideal.mem_map_of_mem _ hj))

/-- `[p]_q` divides `φ (x_s)`. -/
theorem X_mem_frobeniusPreimageIdeal (s : S) :
    X p q s ∈ frobeniusPreimageIdeal p (algebraMap A (FreeEnvelope p q S) q) :=
  algebraMap_X_zero p q s ▸
    algebraMap_mem_frobeniusPreimageIdeal (Ideal.subset_span (Set.mem_range_self s))

/-- `[p]_q` is regular on the envelope. -/
theorem isRegular_qInteger : IsRegular (qInteger (algebraMap A (FreeEnvelope p q S) q) p) := by
  let e := equivCompleteEnvelope p q S
  rw [isRegular_iff_mem_nonZeroDivisors, mem_nonZeroDivisors_iff_left]
  refine fun x hx ↦ (map_eq_zero_iff e e.injective).1
    (CompleteEnvelope.eq_zero_of_algebraMap_mul_eq_zero ?_)
  rw [← e.commutes, ← map_mul, map_qInteger, ← IsScalarTower.algebraMap_apply, hx, map_zero]

omit hp [DeltaRing p A] in
/-- Derived `(q - 1, p)`-completeness of an algebra `T` over the free `δ`-algebra, in terms of the
ideal `(p, [p]_q)` used to define the envelope. -/
private theorem isDerivedComplete_sup {T : Type*} [CommRing T] [Algebra (FreeDeltaAlgebra p A S) T]
    (hT : IsDerivedComplete (Ideal.span
      {algebraMap (FreeDeltaAlgebra p A S) T (algebraMap A _ q) - 1, (p : T)}) T) :
    IsDerivedComplete (Ideal.span {(p : FreeDeltaAlgebra p A S)} ⊔
      Ideal.span {qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p}) T := by
  rw [← isDerivedComplete_map_iff (S := T)]
  refine hT.of_le ?_
  rw [Ideal.map_sup, Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton,
    map_natCast, map_qInteger, sup_le_iff, Ideal.span_singleton_le_iff_mem,
    Ideal.span_singleton_le_iff_mem]
  exact ⟨Ideal.subset_span (by simp), span_sub_one_natCast_eq_span_sub_one_qInteger (algebraMap
    (FreeDeltaAlgebra p A S) T (algebraMap A _ q)) p ▸ Ideal.subset_span (by simp)⟩

/-- Two `δ`-maps from the envelope to `T` that agree on `A` and on the generators `x_s` are equal, if
`T` is derived `(q - 1, p)`-complete and `[p]_q` is a nonzerodivisor on `T`. -/
theorem isDeltaMap_ext {T : Type*} [CommRing T] [DeltaRing p T] {u v : FreeEnvelope p q S →+* T}
    (hu : IsDeltaMap p u) (hv : IsDeltaMap p v)
    (hT : IsDerivedComplete (Ideal.span {u (algebraMap A _ q) - 1, (p : T)}) T)
    (hreg : IsRegular (qInteger (u (algebraMap A _ q)) p))
    (hA : u.comp (algebraMap A _) = v.comp (algebraMap A _))
    (hX : ∀ s, u (X p q s) = v (X p q s)) : u = v := by
  -- Both are linear over the free `δ`-algebra, which acts on `T` through `u`.
  have h₀ : u.comp (algebraMap (FreeDeltaAlgebra p A S) _) = v.comp (algebraMap _ _) :=
    FreeDeltaAlgebra.isDeltaMap_ringHom_ext (hu.comp isDeltaMap_algebraMap_freeDeltaAlgebra)
      (hv.comp isDeltaMap_algebraMap_freeDeltaAlgebra)
      (by rwa [RingHom.comp_assoc, RingHom.comp_assoc, ← IsScalarTower.algebraMap_eq])
      fun s ↦ by simpa using hX s
  let _ : Algebra (FreeDeltaAlgebra p A S) T := (u.comp (algebraMap _ _)).toAlgebra
  let u' : FreeEnvelope p q S →ₐ[FreeDeltaAlgebra p A S] T := { u with commutes' := fun _ ↦ rfl }
  let v' : FreeEnvelope p q S →ₐ[FreeDeltaAlgebra p A S] T :=
    { v with commutes' := fun x ↦ (RingHom.congr_fun h₀ x).symm }
  have hq : algebraMap (FreeDeltaAlgebra p A S) T (algebraMap A _ q) = u (algebraMap A _ q) := by
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply, ← IsScalarTower.algebraMap_apply]
  have hT' := isDerivedComplete_sup (T := T) (by rwa [hq])
  have he := isDeltaMap_equivCompleteEnvelope_symm p q S
  let e := (equivCompleteEnvelope p q S).symm.toAlgHom
  have h : u'.comp e = v'.comp e := CompleteEnvelope.algHom_ext (fun _ hf ↦ (hT'.bijective hf).1)
    (fun x hx ↦ by
      rw [map_qInteger, hq] at hx
      exact hreg.left.mul_left_eq_zero_iff.1 hx) (hu.comp he) (hv.comp he)
  exact RingHom.ext fun x ↦ by
    simpa [e, u', v'] using DFunLike.congr_fun h (equivCompleteEnvelope p q S x)

/-- **The universal property of the envelope.** Let `T` be a `δ`-ring over `A` that is derived
`(q - 1, p)`-complete and on which `[p]_q` is a nonzerodivisor. For every family `y s` of elements
of `T` such that `[p]_q` divides `φ (y s)`, there is a unique `δ`-map over `A` from the envelope to
`T` with `x_s ↦ y s`. -/
theorem existsUnique_ringHom {T : Type*} [CommRing T] [DeltaRing p T] {f : A →+* T}
    (hf : IsDeltaMap p f) (hT : IsDerivedComplete (Ideal.span {f q - 1, (p : T)}) T)
    (hreg : IsRegular (qInteger (f q) p)) {y : S → T}
    (hy : ∀ s, y s ∈ frobeniusPreimageIdeal p (f q)) :
    ∃! u : FreeEnvelope p q S →+* T,
      IsDeltaMap p u ∧ u.comp (algebraMap A _) = f ∧ ∀ s, u (X p q s) = y s := by
  let _ : Algebra A T := f.toAlgebra
  let g := FreeDeltaAlgebra.lift p A S hf y
  have hg (s : S) : g.val (FreeDeltaAlgebra.X s 0) = y s := by simp [g]
  let _ : Algebra (FreeDeltaAlgebra p A S) T := g.val.toRingHom.toAlgebra
  have hgq : algebraMap (FreeDeltaAlgebra p A S) T (algebraMap A _ q) = f q := g.val.commutes q
  have hT' := isDerivedComplete_sup (hgq ▸ hT)
  have hd (x : T) (hx : algebraMap (FreeDeltaAlgebra p A S) T
      (qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p) * x = 0) : x = 0 := by
    rw [map_qInteger, hgq] at hx
    exact hreg.left.mul_left_eq_zero_iff.1 hx
  have hJ : (Ideal.span (Set.range fun s : S ↦ FreeDeltaAlgebra.X s 0)).map
      (frobenius p (FreeDeltaAlgebra p A S)) ≤ (Ideal.span {(algebraMap (FreeDeltaAlgebra p A S) T
        (qInteger (algebraMap A (FreeDeltaAlgebra p A S) q) p))}).comap (algebraMap _ T) := by
    rw [Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
    rw [SetLike.mem_coe, Ideal.mem_comap, Ideal.mem_span_singleton, map_qInteger, hgq,
      IsDeltaMap.map_frobenius (f := algebraMap (FreeDeltaAlgebra p A S) T) g.property]
    exact mem_frobeniusPreimageIdeal.1 ((hg s).symm ▸ hy s)
  replace hJ := fun j hj ↦ Ideal.mem_span_singleton.1 (hJ (x := j) hj)
  let u : FreeEnvelope p q S →ₐ[FreeDeltaAlgebra p A S] T :=
    (CompleteEnvelope.lift hT' hd hJ g.property).comp (equivCompleteEnvelope p q S).toAlgHom
  have hu : IsDeltaMap p u.toRingHom :=
    (CompleteEnvelope.isDeltaMap_lift hT' hd hJ g.property).comp
      (isDeltaMap_equivCompleteEnvelope p q S)
  have huA : u.toRingHom.comp (algebraMap A _) = f := RingHom.ext fun a ↦
    (u.commutes (algebraMap A _ a)).trans (g.val.commutes a)
  have huX (s : S) : u (X p q s) = y s := by rw [← algebraMap_X_zero, u.commutes]; exact hg s
  refine ⟨u.toRingHom, ⟨hu, huA, huX⟩, fun v ⟨hv, hvA, hvX⟩ ↦ ?_⟩
  have hvq : v (algebraMap A _ q) = f q := RingHom.congr_fun hvA q
  exact isDeltaMap_ext hv hu (hvq ▸ hT) (hvq ▸ hreg) (hvA.trans huA.symm)
    fun s ↦ (hvX s).trans (huX s).symm

omit hp in
/-- Let `(q - 1, p)` be a weakly regular pair of a ring `E`. Then `[p]_q` is regular on the
`(q - 1, p)`-adic completion of `E`, because `(q - 1, [p]_q)` is another weakly regular pair
generating the same ideal. -/
private theorem isRegular_qInteger_adicCompletion {E : Type*} [CommRing E] {q : E}
    (h : IsWeaklyRegular E [q - 1, (p : E)]) :
    IsRegular (qInteger
      (algebraMap E (AdicCompletion (Ideal.span {q - 1, (p : E)}) E) q) p) := by
  have h' : IsWeaklyRegular E [q - 1, qInteger q p] :=
    (isWeaklyRegular_append_singleton_iff_of_ofList_eq (rs := [q - 1]) (by
      simpa [Ideal.ofList, Set.pair_comm, or_comm, Set.insert_def] using
        span_sub_one_natCast_eq_span_sub_one_qInteger q p)).1 h
  rw [← map_qInteger, ← isLeftRegular_iff_isRegular,
    span_sub_one_natCast_eq_span_sub_one_qInteger]
  exact fun a b hab ↦ ((isWeaklyRegular_cons_iff _ _ _).1 h'.adicCompletion_span_pair_swap).1
    (by simpa [Algebra.smul_def] using hab)

omit hp in
/-- The adic completion of a ring for the pair `(q - 1, p)` is derived complete. -/
private theorem isDerivedComplete_adicCompletion {E : Type*} [CommRing E] (q : E) :
    IsDerivedComplete (Ideal.span
        {algebraMap E (AdicCompletion (Ideal.span {q - 1, (p : E)}) E) q - 1,
          (p : AdicCompletion (Ideal.span {q - 1, (p : E)}) E)})
      (AdicCompletion (Ideal.span {q - 1, (p : E)}) E) := by
  have := AdicCompletion.isAdicComplete (I := Ideal.span {q - 1, (p : E)})
    (Submodule.fg_span (by simp)) (M := E)
  have h : IsDerivedComplete (Ideal.span {q - 1, (p : E)})
      (AdicCompletion (Ideal.span {q - 1, (p : E)}) E) := .of_isAdicComplete
  rw [← isDerivedComplete_map_iff (S := AdicCompletion (Ideal.span {q - 1, (p : E)}) E)] at h
  simpa [Ideal.map_span, Set.image_pair] using h

/-- If `(q - 1, p)` is a weakly regular pair of `A`, the envelope is a retract of the
`(q - 1, p)`-adic completion of an `A`-algebra `E` on which the pair is weakly regular too. One
takes for `E` the universal `δ`-ring over `A` with elements `y s` such that `[p]_q` divides
`φ (y s)`, which is flat over `A`. -/
private theorem exists_leftInverse_adicCompletion (h : IsWeaklyRegular A [q - 1, (p : A)]) :
    ∃ (E : Type (max u v)) (_ : CommRing E) (i : A →+* E)
      (u : FreeEnvelope p q S →+* AdicCompletion (Ideal.span {i q - 1, (p : E)}) E)
      (v : AdicCompletion (Ideal.span {i q - 1, (p : E)}) E →+* FreeEnvelope p q S),
      IsWeaklyRegular E [i q - 1, (p : E)] ∧
        u.comp (algebraMap A _) = (algebraMap E _).comp i ∧ Function.LeftInverse v u := by
  obtain ⟨E, _, _, i, y, z, hi, hiδ, hyz, hup⟩ :=
    exists_faithfullyFlat_frobenius_eq_mul (p := p) fun _ : S ↦ qInteger q p
  have hE : IsWeaklyRegular E [i q - 1, (p : E)] := by
    algebraize [i]
    simpa [RingHom.algebraMap_toAlgebra] using h.of_flat (S := E)
  have hpI : (p : E) ∈ Ideal.span {i q - 1, (p : E)} := Ideal.subset_span (by simp)
  let T := AdicCompletion (Ideal.span {i q - 1, (p : E)}) E
  let _ : DeltaRing p T := adicCompletion hpI
  have hET : IsDeltaMap p (algebraMap E T) := isDeltaMap_algebraMap_adicCompletion hpI
  -- The map `u` sends the generators to the `y s`.
  obtain ⟨u, ⟨hu, huA, huX⟩, -⟩ := existsUnique_ringHom (S := S) (hET.comp hiδ)
    (isDerivedComplete_adicCompletion (i q)) (isRegular_qInteger_adicCompletion hE)
    (y := fun s ↦ algebraMap E T (y s)) fun s ↦ by
      rw [mem_frobeniusPreimageIdeal, ← hET.map_frobenius, hyz, RingHom.comp_apply, map_mul,
        ← map_qInteger, ← map_qInteger]
      exact dvd_mul_right _ _
  -- The map `v` extends the map `k` from `E` sending the `y s` to the generators.
  choose z' hz' using fun s : S ↦
    mem_frobeniusPreimageIdeal.1 (X_mem_frobeniusPreimageIdeal (p := p) (q := q) s)
  obtain ⟨k, ⟨hk, hki, hky, -⟩, -⟩ := hup (D := FreeEnvelope p q S) isDeltaMap_algebraMap
    (X p q) z' fun s ↦ by rw [hz', map_qInteger]
  obtain ⟨v, hv, hvk⟩ := exists_isDeltaMap_comp_algebraMap_adicCompletion hE hpI hk
    (by rw [map_sub, map_one, map_natCast, ← RingHom.comp_apply, hki]; exact isDerivedComplete_self)
  -- The `δ`-map `v ∘ u` fixes the generators, so it is the identity.
  have hvu : v.comp u = .id _ := by
    have hA : (v.comp u).comp (algebraMap A _) = algebraMap A _ := by
      rw [RingHom.comp_assoc, huA, ← RingHom.comp_assoc, hvk, hki]
    have hq : v.comp u (algebraMap A _ q) = algebraMap A _ q := RingHom.congr_fun hA q
    refine isDeltaMap_ext (hv.comp hu) (isDeltaMap_id _ _) (hq.symm ▸ isDerivedComplete_self)
      (hq.symm ▸ isRegular_qInteger) (hA.trans (RingHom.id_comp _).symm) fun s ↦ ?_
    rw [RingHom.comp_apply, huX, ← RingHom.comp_apply, hvk, hky, RingHom.id_apply]
  exact ⟨E, inferInstance, i, u, v, hE, huA, RingHom.congr_fun hvu⟩

/-- **The pair `(q - 1, p)` is weakly regular on the envelope** if it is weakly regular on `A`: the
envelope has no `(q - 1)`-torsion, and its reduction modulo `q - 1` has no `p`-torsion. -/
theorem isWeaklyRegular (h : IsWeaklyRegular A [q - 1, (p : A)]) :
    IsWeaklyRegular (FreeEnvelope p q S) [q - 1, (p : A)] := by
  obtain ⟨E, _, i, u, v, hE, hu, hvu⟩ := exists_leftInverse_adicCompletion (S := S) h
  -- Regularity descends along `u`, because `v` maps the extension of an ideal back to it.
  let T := AdicCompletion (Ideal.span {i q - 1, (p : E)}) E
  algebraize [u]
  refine (isWeaklyRegular_map_algebraMap_iff (FreeEnvelope p q S) _ _).1
    (IsWeaklyRegular.of_comap_map_eq (S := T) ?_ fun J ↦ le_antisymm (fun x hx ↦ ?_)
      Ideal.le_comap_map)
  · -- On `T` the pair is weakly regular, as `E → T` is the adic completion.
    rw [← isWeaklyRegular_map_algebraMap_iff T]
    have := (isWeaklyRegular_map_algebraMap_iff T T _).2 hE.adicCompletion_span_pair
    have huq : algebraMap (FreeEnvelope p q S) T (algebraMap A _ q) = algebraMap E T (i q) :=
      RingHom.congr_fun hu q
    simpa only [List.map_cons, List.map_nil, map_sub, map_one, map_natCast,
      huq] using this
  · have := Ideal.mem_map_of_mem v (Ideal.mem_comap.1 hx)
    rwa [Ideal.map_map, RingHom.algebraMap_toAlgebra, RingHom.ext (f := v.comp u) (g := .id _) hvu,
      Ideal.map_id, hvu] at this

/-! ### The reduction modulo `q - 1` -/

variable (p q S) in
/-- The reduction of the `q`-divided power envelope modulo `q - 1`. -/
abbrev Reduction : Type _ :=
  FreeEnvelope p q S ⧸ Ideal.span {algebraMap A (FreeEnvelope p q S) q - 1}

variable (p q S) in
/-- The projection to the reduction modulo `q - 1`. -/
noncomputable abbrev reduction : FreeEnvelope p q S →+* Reduction p q S :=
  Ideal.Quotient.mk _

variable (p q S) in
/-- In the reduction modulo `q - 1`, the element `q` becomes `1`. -/
theorem reduction_algebraMap_self :
    reduction p q S (algebraMap A (FreeEnvelope p q S) q) = 1 := by
  rw [← sub_eq_zero, ← map_one (reduction p q S), ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

/-- If `(q - 1, p)` is a weakly regular pair of `A`, the reduction of the envelope modulo `q - 1`
has no `p`-torsion. -/
theorem isRegular_natCast_reduction (h : IsWeaklyRegular A [q - 1, (p : A)]) :
    IsRegular (p : Reduction p q S) := by
  have h' : IsWeaklyRegular (FreeEnvelope p q S)
      ([algebraMap A (FreeEnvelope p q S) q - 1] ++ [(p : FreeEnvelope p q S)]) := by
    simpa only [List.map_cons, List.map_nil, map_sub, map_one, map_natCast,
      List.singleton_append] using
      (isWeaklyRegular_map_algebraMap_iff (FreeEnvelope p q S) _ _).2 (isWeaklyRegular (S := S) h)
  have := h'.isLeftRegular_mk_ofList
  rwa [Ideal.ofList_singleton, map_natCast, isLeftRegular_iff_isRegular] at this

/-- The reduction of the envelope modulo `q - 1` is derived `p`-complete. -/
theorem isDerivedComplete_reduction :
    IsDerivedComplete (Ideal.span {(p : Reduction p q S)}) (Reduction p q S) := by
  have h := (isDerivedComplete_self (p := p) (q := q) (S := S)).of_le
    (Ideal.span_mono (Set.singleton_subset_iff.2 (.inr rfl)))
  have h' := h.quotient_of_fg h
    (L := Ideal.span {algebraMap A (FreeEnvelope p q S) q - 1}) (Submodule.fg_span_singleton _)
  rw [← isDerivedComplete_map_iff (S := Reduction p q S)] at h'
  simpa [Ideal.map_span] using h'

/-- **The universal property of the reduction modulo `q - 1`.** Let `T` be a `δ`-ring over `A` on
which `q = 1`, derived `p`-complete and without `p`-torsion. For every family `y s` of elements of
`T` such that `p` divides `φ (y s)`, there is a unique homomorphism over `A` from the reduction to
`T` with `x_s ↦ y s` whose composite with the projection from the envelope is a `δ`-map. -/
theorem existsUnique_ringHom_reduction {T : Type*} [CommRing T] [DeltaRing p T] {f : A →+* T}
    (hf : IsDeltaMap p f) (hfq : f q = 1) (hT : IsDerivedComplete (Ideal.span {(p : T)}) T)
    (hreg : IsRegular (p : T)) {y : S → T} (hy : ∀ s, (p : T) ∣ frobenius p T (y s)) :
    ∃! u : Reduction p q S →+* T, IsDeltaMap p (u.comp (reduction p q S)) ∧
      (u.comp (reduction p q S)).comp (algebraMap A _) = f ∧
        ∀ s, u (reduction p q S (X p q s)) = y s := by
  have hp : qInteger (f q) p = p := by rw [hfq, qInteger_one_left]
  obtain ⟨u, ⟨hu, huA, huX⟩, huniq⟩ := existsUnique_ringHom (S := S) hf
    (by rwa [hfq, sub_self, Ideal.span_insert_zero]) (hp ▸ hreg)
    fun s ↦ mem_frobeniusPreimageIdeal.2 (hp ▸ hy s)
  have hker (a) (ha : a ∈ Ideal.span {algebraMap A (FreeEnvelope p q S) q - 1}) : u a = 0 := by
    obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
    have : u (algebraMap A _ q) = f q := RingHom.congr_fun huA q
    rw [map_mul, map_sub, this, hfq, map_one, sub_self, mul_zero]
  have hcomp : (Ideal.Quotient.lift _ u hker).comp (reduction p q S) = u :=
    Ideal.Quotient.lift_comp_mk _ _ _
  refine ⟨Ideal.Quotient.lift _ u hker, ⟨by rwa [hcomp], by rwa [hcomp], fun s ↦ ?_⟩,
    fun v ⟨hv, hvA, hvX⟩ ↦ Ideal.Quotient.ringHom_ext ?_⟩
  · exact (Ideal.Quotient.lift_mk _ _ _).trans (huX s)
  · exact (huniq _ ⟨hv, hvA, hvX⟩).trans hcomp.symm

end FreeEnvelope

end TauCeti.QCrys
