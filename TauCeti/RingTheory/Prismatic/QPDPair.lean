/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Category.ModuleCat.AB
public import TauCeti.Algebra.Homology.DerivedCategory.Grothendieck
public import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.Basic
public import TauCeti.RingTheory.DeltaRing.QDividedPower.Denominators
public import TauCeti.RingTheory.Prismatic.Crystalline
public import TauCeti.RingTheory.Prismatic.Hom
public import TauCeti.RingTheory.Prismatic.QDeRham

import TauCeti.Algebra.Homology.ModuleCat.CompletelyFlat.RegularElement
import TauCeti.Algebra.Regular.SMul
import TauCeti.RingTheory.AdicCompletion.DerivedComplete.Endomorphism
import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.PowerSeries.Ideal
import TauCeti.RingTheory.PowerSeries.QInteger

/-!
# `q`-PD pairs

Fix a prime `p`. A *`q`-PD pair* (Bhatt and Scholze, Definition 16.2) is a `δ`-ring `D` with an
element `q` satisfying `δ q = 0`, together with an ideal `I ∋ q - 1`, such that, writing
`[p]_q = 1 + q + ⋯ + q ^ (p - 1)` and `γ` for the `q`-divided power operation
`γ x = φ x / [p]_q - δ x` (`TauCeti.QCrys.gamma`):

* `D` and `I` are derived `(p, [p]_q)`-complete;
* `φ (I) ⊆ [p]_q D` and `γ (I) ⊆ I`;
* `[p]_q` is a nonzerodivisor and `D ⧸ [p]_q` has bounded `p`-power torsion;
* `D ⧸ (q - 1)` is `p`-torsion-free and has finite `p`-complete Tor-amplitude over `D`.

These are the `q`-analogues of divided-power thickenings on which `q`-crystalline cohomology is
built. A `q`-PD pair is data `(q, I)` subject to conditions, so two pairs on the same ring are
equal when their elements `q` and their ideals agree. Bhatt and Scholze phrase this for
`ℤ_p⟦q - 1⟧`-algebras `D`, with `q` the image of the variable; here `q` is just an element of `D`
with `δ q = 0`, and no algebra structure is part of the data.

The last condition asks `D ⧸ (q - 1)`, placed in degree zero of `D(D)`, to have `p`-complete
Tor-amplitude in some interval `[a, b]` (`TauCeti.DerivedDeRham.HasCompleteTorAmplitude`): for
every `D ⧸ p`-module `N`, the derived tensor product `(D ⧸ (q - 1) ⊗^L_D D ⧸ p) ⊗^L_{D ⧸ p} N` has
cohomology only in degrees `a` to `b`.

Since `δ q = 0`, the congruence `δ [p]_q ≡ 1` modulo `[p]_q`, together with `[p]_q` lying in the
Jacobson radical of `D` (as `D` is derived `(p, [p]_q)`-complete), makes `[p]_q` distinguished, so
`(D, ([p]_q))` is a bounded prism (`TauCeti.QCrys.QPDPair.prism`). Maps of `q`-PD pairs are
`δ`-maps preserving `q` and the ideals, and they are maps of these prisms
(`TauCeti.QCrys.QPDPair.Hom.toPrismHom`).

The ideal `(q - 1)` satisfies the conditions on `I` as soon as `D` satisfies those on `D`, so it is
the smallest `q`-PD ideal (`TauCeti.QCrys.QPDPair.ofSpanSubOne`,
`TauCeti.QCrys.QPDPair.span_sub_one_le`). Examples are the `q`-PD pair
`(ℤ_p⟦q - 1⟧, (q - 1))` over the `q`-de Rham prism (`TauCeti.QCrys.QPDPair.qDeRham`), built from
the `p`-torsion-freeness of `ℤ_p⟦X⟧ ⧸ (X)`
(`PowerSeries.isLeftRegular_natCast_quotient_span_X_iff`) and its complete Tor-amplitude `[-1, 0]`
over `ℤ_p⟦X⟧` (`TauCeti.DerivedDeRham.hasCompleteTorAmplitude_quotient`), and, at `q = 1`, the
pair `(D, (p))` of a `p`-torsion-free derived `p`-complete `δ`-ring
(`TauCeti.QCrys.QPDPair.crystalline`), whose prism is the crystalline prism `(D, (p))`.

## Main definitions

* `TauCeti.QCrys.QPDPair p D`: `q`-PD pairs on the `δ`-ring `D`.
* `TauCeti.QCrys.QPDPair.Hom P Q`: maps of `q`-PD pairs.
* `TauCeti.QCrys.QPDPair.prism`: the bounded prism `(D, ([p]_q))` of a `q`-PD pair.
* `TauCeti.QCrys.QPDPair.IsDeltaPD`: the `q`-PD pairs with `q = 1`.
* `TauCeti.QCrys.QPDPair.ofSpanSubOne`, `TauCeti.QCrys.QPDPair.qDeRham`,
  `TauCeti.QCrys.QPDPair.crystalline`: the examples above.

## Main results

* `TauCeti.QCrys.QPDPair.frobenius_mem`, `TauCeti.QCrys.QPDPair.gamma_mem`: `φ (I) ⊆ [p]_q D` and
  `γ (I) ⊆ I`.
* `TauCeti.QCrys.QPDPair.frobenius_sub_one`: `φ (q - 1) = [p]_q (q - 1)`.
* `TauCeti.QCrys.QPDPair.isDistinguished_qInteger`, `TauCeti.QCrys.QPDPair.isBounded_prism`:
  `[p]_q` is distinguished and the prism `(D, ([p]_q))` is bounded.
* `TauCeti.QCrys.QPDPair.exists_iterate_inv_smul_pow_eq_add`: the iterates of `x ↦ x ^ p / p` on
  `I`, computed in a `ℚ`-algebra over `D`, up to explicit denominators.
* `TauCeti.QCrys.QPDPair.exists_uniformDenominator_mul_eq_add`: modulo `(q - 1) ^ n`, the
  denominators of the divided powers `x ^ m / m!` of elements of `I` are cleared by an integer that
  depends only on `n`.
* `TauCeti.QCrys.QPDPair.IsDeltaPD.natCast_mul_gamma`: for `q = 1`, `p γ x = x ^ p` on `I`.
* `TauCeti.QCrys.QPDPair.Hom.toPrismHom_id`, `TauCeti.QCrys.QPDPair.Hom.toPrismHom_comp`: maps of
  `q`-PD pairs give maps of their prisms, functorially.
* `TauCeti.QCrys.QPDPair.prism_crystalline`, `TauCeti.QCrys.QPDPair.prism_qDeRham`: the prisms of
  `(D, (p))` at `q = 1` and of `(ℤ_p⟦q - 1⟧, (q - 1))` are the crystalline and `q`-de Rham prisms.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022), §16,
  Notation 16.1, Definition 16.2, Corollary 16.8 and Example 16.9.
-/

public section

open CategoryTheory Limits Ideal

open scoped PowerSeries

universe u

namespace TauCeti.QCrys

open DeltaRing DerivedDeRham

variable (p : ℕ) [hp : Fact p.Prime] (D : Type u) [CommRing D] [DeltaRing p D]

/-- A **`q`-PD pair** on the `δ`-ring `D` (Bhatt and Scholze, Definition 16.2): an element `q`
with `δ q = 0` and an ideal `I` containing `q - 1` such that `D` and `I` are derived
`(p, [p]_q)`-complete, `φ (I) ⊆ [p]_q D` and `γ (I) ⊆ I`, `[p]_q` is a nonzerodivisor with
`D ⧸ [p]_q` of bounded `p`-power torsion, and `D ⧸ (q - 1)` is `p`-torsion-free of finite
`p`-complete Tor-amplitude over `D`. -/
@[ext]
structure QPDPair where
  /-- The element `q` of `D`, with `δ q = 0`. -/
  q : D
  /-- The ideal `I` of the pair. -/
  ideal : Ideal D
  /-- `δ q = 0`. -/
  delta_q_eq_zero : delta p q = 0
  /-- `q - 1 ∈ I`. -/
  sub_one_mem : q - 1 ∈ ideal
  /-- `D` is derived `(p, [p]_q)`-complete. -/
  isDerivedComplete : IsDerivedComplete (span {(p : D)} ⊔ span {qInteger q p}) D
  /-- `I` is derived `(p, [p]_q)`-complete. -/
  isDerivedComplete_ideal : IsDerivedComplete (span {(p : D)} ⊔ span {qInteger q p}) ideal
  /-- `φ (I) ⊆ [p]_q D`. -/
  le_frobeniusPreimageIdeal : ideal ≤ frobeniusPreimageIdeal p q
  /-- `γ (I) ⊆ I`. -/
  gamma_mem {x : D} : x ∈ ideal → gamma p q x ∈ ideal
  /-- `[p]_q` is a nonzerodivisor. -/
  isRegular_qInteger : IsRegular (qInteger q p)
  /-- `D ⧸ [p]_q` has bounded `p`-power torsion. -/
  bounded_torsion : ∃ n : ℕ, ∀ x : D ⧸ span {qInteger q p},
    (∃ m : ℕ, (p : D ⧸ span {qInteger q p}) ^ m * x = 0) → (p : D ⧸ span {qInteger q p}) ^ n * x = 0
  /-- `D ⧸ (q - 1)` is `p`-torsion-free. -/
  isLeftRegular_natCast : IsLeftRegular (p : D ⧸ span {q - 1})
  /-- `D ⧸ (q - 1)` has finite `p`-complete Tor-amplitude over `D`. -/
  exists_hasCompleteTorAmplitude : ∃ a b : ℤ, HasCompleteTorAmplitude (span {(p : D)}) a b
    ((DerivedCategory.singleFunctor (ModuleCat.{u} D) 0).obj (ModuleCat.of D (D ⧸ span {q - 1})))

namespace QPDPair

variable {p D} (P : QPDPair p D)

/-- The ideal `(q - 1)` is contained in the ideal of every `q`-PD pair. -/
theorem span_sub_one_le : span {P.q - 1} ≤ P.ideal :=
  (span_singleton_le_iff_mem _).2 P.sub_one_mem

/-- **`φ (I) ⊆ [p]_q D`** for a `q`-PD pair `(D, I)`. -/
theorem frobenius_mem {x : D} (hx : x ∈ P.ideal) :
    frobenius p D x ∈ span {qInteger P.q p} :=
  mem_span_singleton.2 (mem_frobeniusPreimageIdeal.1 (P.le_frobeniusPreimageIdeal hx))

/-- The ideal of a `q`-PD pair satisfies the conditions defining `gammaIdeal`. -/
theorem le_gammaIdeal : P.ideal ≤ gammaIdeal P.isRegular_qInteger P.ideal :=
  fun _ hx ↦ (mem_gammaIdeal _).2 ⟨hx, P.le_frobeniusPreimageIdeal hx, P.gamma_mem hx⟩

/-- In a `q`-PD pair, `φ (q - 1) = [p]_q (q - 1)`. -/
theorem frobenius_sub_one : frobenius p D (P.q - 1) = qInteger P.q p * (P.q - 1) :=
  frobenius_sub_one_of_delta_eq_zero P.delta_q_eq_zero

/-- In a `q`-PD pair, `[p]_q` is distinguished. -/
theorem isDistinguished_qInteger : IsDistinguished p (qInteger P.q p) :=
  -- `[p]_q` lies in the Jacobson radical since `D` is derived `[p]_q`-complete.
  isDistinguished_qInteger_of_delta_eq_zero P.delta_q_eq_zero
    (P.isDerivedComplete.le_jacobson (mem_sup_right (mem_span_singleton_self _)))

include P in
/-- In a `q`-PD pair, every natural number prime to `p` is a unit, since `D` is derived
`p`-complete. -/
theorem isUnit_natCast_of_coprime {m : ℕ} (hm : p.Coprime m) : IsUnit (m : D) :=
  Ring.isUnit_natCast_of_coprime_of_mem_jacobson
    (P.isDerivedComplete.le_jacobson (mem_sup_left (mem_span_singleton_self _))) hm

/-- **The expansion of iterated divided powers in a `q`-PD pair** `(D, I)`. For `x ∈ I` and a
`D`-algebra `E` that is a `ℚ`-algebra, the `n`-fold iterate of `z ↦ z ^ p / p` at `x` is
`y₀ + ∑ p ^ (-e_i) (q - 1) ^ (p - 2 + i) y_i`, the sum being over `1 ≤ i ≤ n`, with `y₀ ∈ I` and
`y_i ∈ D`, where `e_i = 2 (1 + p + ⋯ + p ^ (i - 1))`. -/
theorem exists_iterate_inv_smul_pow_eq_add {E : Type*} [CommRing E] [Algebra D E] [Algebra ℚ E]
    {x : D} (hx : x ∈ P.ideal) (n : ℕ) :
    ∃ y₀ ∈ P.ideal, ∃ y : ℕ → D, (fun z : E ↦ (p : ℚ)⁻¹ • z ^ p)^[n] (algebraMap D E x) =
      algebraMap D E y₀ + ∑ i ∈ Finset.Icc 1 n, ((p : ℚ) ^ denominatorExponent p i)⁻¹ •
        algebraMap D E ((P.q - 1) ^ (p - 2 + i) * y i) := by
  have h := QCrys.exists_iterate_inv_smul_pow_eq_add (E := E) P.le_frobeniusPreimageIdeal
    (fun _ hx ↦ P.gamma_mem hx) (mem_sup_left hx) n
  rwa [sup_eq_left.2 P.span_sub_one_le] at h

/-- **One denominator for the divided powers in all `q`-PD pairs.** Let `(D, I)` be a `q`-PD pair
and `E` a `D`-algebra that is a `ℚ`-algebra. The integer `N_n = TauCeti.QCrys.uniformDenominator n`,
which does not depend on `p`, multiplies the `D`-subalgebra of `E` generated by the divided powers
`x ^ m / m!` of the elements `x ∈ I` into `D + (q - 1) ^ n E`. -/
theorem exists_uniformDenominator_mul_eq_add {E : Type*} [CommRing E] [Algebra D E] [Algebra ℚ E]
    {a : E} (ha : a ∈ Algebra.adjoin D
      {a : E | ∃ x ∈ P.ideal, ∃ m : ℕ, a = (m.factorial : ℚ)⁻¹ • algebraMap D E x ^ m}) (n : ℕ) :
    ∃ (d : D) (b : E), (uniformDenominator n : E) * a =
      algebraMap D E d + algebraMap D E ((P.q - 1) ^ n) * b := by
  have h := adjoin_inv_factorial_smul_pow_le (E := E) P.le_frobeniusPreimageIdeal
    (fun _ hx ↦ P.gamma_mem hx) (fun _ ↦ P.isUnit_natCast_of_coprime)
  rw [sup_eq_left.2 P.span_sub_one_le] at h
  exact QCrys.exists_uniformDenominator_mul_eq_add (h ha) n

/-- The **prism `(D, ([p]_q))`** of a `q`-PD pair (Bhatt and Scholze, Definition 16.2): `[p]_q` is
a distinguished nonzerodivisor and `D` is derived `(p, [p]_q)`-complete. -/
def prism : Prism p D :=
  Prism.ofIsDistinguished P.isRegular_qInteger P.isDistinguished_qInteger P.isDerivedComplete

/-- The ideal of the prism of a `q`-PD pair is `([p]_q)`. -/
@[simp]
theorem prism_ideal : P.prism.ideal = span {qInteger P.q p} :=
  Prism.ofIsDistinguished_ideal _ _ _

/-- The prism `(D, ([p]_q))` of a `q`-PD pair is bounded. -/
theorem isBounded_prism : P.prism.IsBounded := by
  rw [Prism.isBounded_iff, prism_ideal]
  exact P.bounded_torsion

section Hom

variable {E F G : Type*} [CommRing E] [CommRing F] [CommRing G] [DeltaRing p E] [DeltaRing p F]
  [DeltaRing p G]

/-- A **map of `q`-PD pairs** `(D, I) → (E, J)`: a `δ`-map `f : D → E` with `f q = q` and
`f (I) ⊆ J`. -/
@[ext]
structure Hom (P : QPDPair p D) (Q : QPDPair p E) where
  /-- The underlying ring homomorphism. -/
  toRingHom : D →+* E
  /-- The underlying ring homomorphism is a `δ`-map. -/
  isDeltaMap : IsDeltaMap p toRingHom
  /-- The element `q` is preserved. -/
  map_q : toRingHom P.q = Q.q
  /-- The ideal of the source is carried into the ideal of the target. -/
  map_ideal_le : P.ideal.map toRingHom ≤ Q.ideal

namespace Hom

variable {P : QPDPair p D} {Q : QPDPair p E} {R : QPDPair p F} {S : QPDPair p G}

instance : FunLike (Hom P Q) D E where
  coe f := f.toRingHom
  coe_injective _ _ h := Hom.ext (DFunLike.coe_injective h)

instance : RingHomClass (Hom P Q) D E where
  map_add f := f.toRingHom.map_add
  map_mul f := f.toRingHom.map_mul
  map_zero f := f.toRingHom.map_zero
  map_one f := f.toRingHom.map_one

@[simp]
theorem coe_toRingHom (f : Hom P Q) : ⇑f.toRingHom = f :=
  (rfl)

/-- A map of `q`-PD pairs preserves `q`. -/
@[simp]
theorem apply_q (f : Hom P Q) : f P.q = Q.q :=
  f.map_q

/-- A map of `q`-PD pairs carries the ideal of the source into the ideal of the target. -/
theorem map_mem (f : Hom P Q) {x : D} (hx : x ∈ P.ideal) : f x ∈ Q.ideal :=
  f.map_ideal_le (mem_map_of_mem _ hx)

/-- A map of `q`-PD pairs commutes with `δ`. -/
@[simp]
theorem map_delta (f : Hom P Q) (x : D) : f (delta p x) = delta p (f x) :=
  f.isDeltaMap.map_delta x

/-- A map of `q`-PD pairs commutes with the Frobenius lifts. -/
@[simp]
theorem map_frobenius (f : Hom P Q) (x : D) : f (frobenius p D x) = frobenius p E (f x) :=
  f.isDeltaMap.map_frobenius x

/-- A map of `q`-PD pairs sends `[p]_q` to `[p]_q`. -/
theorem map_qInteger (f : Hom P Q) : f (qInteger P.q p) = qInteger Q.q p := by
  rw [QCrys.map_qInteger, apply_q]

variable (P) in
/-- The identity map of a `q`-PD pair. -/
protected def id : Hom P P :=
  ⟨RingHom.id D, isDeltaMap_id p D, rfl, by rw [map_id]⟩

/-- The composite of two maps of `q`-PD pairs. -/
def comp (g : Hom Q R) (f : Hom P Q) : Hom P R where
  toRingHom := g.toRingHom.comp f.toRingHom
  isDeltaMap := g.isDeltaMap.comp f.isDeltaMap
  map_q := by rw [RingHom.comp_apply, f.map_q, g.map_q]
  map_ideal_le := by
    rw [← map_map]
    exact (map_mono f.map_ideal_le).trans g.map_ideal_le

/-- The ring homomorphism underlying the identity map is the identity. -/
@[simp]
theorem id_toRingHom : (Hom.id P).toRingHom = RingHom.id D :=
  (rfl)

@[simp]
theorem id_apply (x : D) : Hom.id P x = x :=
  (rfl)

/-- The identity map of a `q`-PD pair is the identity function. -/
@[simp]
theorem coe_id : ⇑(Hom.id P) = id :=
  (rfl)

/-- The ring homomorphism underlying a composite is the composite. -/
@[simp]
theorem comp_toRingHom (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).toRingHom = g.toRingHom.comp f.toRingHom :=
  (rfl)

@[simp]
theorem comp_apply (g : Hom Q R) (f : Hom P Q) (x : D) : g.comp f x = g (f x) :=
  (rfl)

@[simp]
theorem id_comp (f : Hom P Q) : (Hom.id Q).comp f = f :=
  (rfl)

@[simp]
theorem comp_id (f : Hom P Q) : f.comp (Hom.id P) = f :=
  (rfl)

theorem comp_assoc (h : Hom R S) (g : Hom Q R) (f : Hom P Q) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  (rfl)

/-- A map of `q`-PD pairs is a map of their prisms `(D, ([p]_q)) → (E, ([p]_q))`. -/
def toPrismHom (f : Hom P Q) : Prism.Hom P.prism Q.prism where
  toRingHom := f.toRingHom
  isDeltaMap := f.isDeltaMap
  map_ideal_le := by
    rw [prism_ideal, prism_ideal, map_span, Set.image_singleton, coe_toRingHom, map_qInteger]

@[simp]
theorem toPrismHom_apply (f : Hom P Q) (x : D) : f.toPrismHom x = f x :=
  (rfl)

/-- The identity map of a `q`-PD pair is the identity map of its prism. -/
@[simp]
theorem toPrismHom_id : (Hom.id P).toPrismHom = Prism.Hom.id P.prism :=
  Prism.Hom.ext (Prism.Hom.id_toRingHom _).symm

/-- The map of prisms of a composite is the composite of the maps of prisms. -/
@[simp]
theorem toPrismHom_comp (g : Hom Q R) (f : Hom P Q) :
    (g.comp f).toPrismHom = g.toPrismHom.comp f.toPrismHom :=
  Prism.Hom.ext (Prism.Hom.comp_toRingHom g.toPrismHom f.toPrismHom).symm

end Hom

end Hom

/-- A `q`-PD pair is a **`δ`-PD pair** when `q = 1` (Bhatt and Scholze, Remark 16.3). Then
`[p]_q = p` and `γ x = x ^ p / p`. -/
def IsDeltaPD : Prop :=
  P.q = 1

theorem isDeltaPD_iff : P.IsDeltaPD ↔ P.q = 1 :=
  Iff.rfl

namespace IsDeltaPD

variable {P}

/-- In a `δ`-PD pair, `p` is a nonzerodivisor. -/
theorem isRegular_natCast (h : P.IsDeltaPD) : IsRegular (p : D) := by
  simpa [(isDeltaPD_iff P).1 h, qInteger_one_left] using P.isRegular_qInteger

/-- In a `δ`-PD pair, `γ` is `x ↦ x ^ p / p` on the ideal: `p * γ x = x ^ p`. -/
theorem natCast_mul_gamma (h : P.IsDeltaPD) {x : D} (hx : x ∈ P.ideal) :
    (p : D) * gamma p P.q x = x ^ p :=
  natCast_mul_gamma_of_eq_one ((isDeltaPD_iff P).1 h) (P.le_frobeniusPreimageIdeal hx)

end IsDeltaPD

section OfSpanSubOne

variable {q : D} (hq : delta p q = 0)
  (hc : IsDerivedComplete (span {(p : D)} ⊔ span {qInteger q p}) D)
  (hreg : IsRegular (qInteger q p))
  (hb : ∃ n : ℕ, ∀ x : D ⧸ span {qInteger q p},
    (∃ m : ℕ, (p : D ⧸ span {qInteger q p}) ^ m * x = 0) →
      (p : D ⧸ span {qInteger q p}) ^ n * x = 0)
  (ht : IsLeftRegular (p : D ⧸ span {q - 1}))
  (hTor : ∃ a b : ℤ, HasCompleteTorAmplitude (span {(p : D)}) a b
    ((DerivedCategory.singleFunctor (ModuleCat.{u} D) 0).obj (ModuleCat.of D (D ⧸ span {q - 1}))))

/-- **The `q`-PD pair `(D, (q - 1))`** (Bhatt and Scholze, Corollary 16.8): when `D` with `q`
satisfies the conditions of a `q`-PD pair that do not involve the ideal, `(q - 1)` is a `q`-PD
ideal, the smallest one by `TauCeti.QCrys.QPDPair.span_sub_one_le`. -/
def ofSpanSubOne : QPDPair p D where
  q := q
  ideal := span {q - 1}
  delta_q_eq_zero := hq
  sub_one_mem := mem_span_singleton_self _
  isDerivedComplete := hc
  isDerivedComplete_ideal := hc.span_singleton hc (q - 1)
  le_frobeniusPreimageIdeal :=
    (span_sub_one_le_gammaIdeal hq hreg).trans (gammaIdeal_le_frobeniusPreimageIdeal hreg _)
  gamma_mem hx := gamma_mem_of_mem_gammaIdeal hreg (span_sub_one_le_gammaIdeal hq hreg hx)
  isRegular_qInteger := hreg
  bounded_torsion := hb
  isLeftRegular_natCast := ht
  exists_hasCompleteTorAmplitude := hTor

@[simp]
theorem ofSpanSubOne_q : (ofSpanSubOne hq hc hreg hb ht hTor).q = q :=
  (rfl)

@[simp]
theorem ofSpanSubOne_ideal : (ofSpanSubOne hq hc hreg hb ht hTor).ideal = span {q - 1} :=
  (rfl)

end OfSpanSubOne

section Crystalline

variable (hB : IsRegular (p : D)) (hc : IsDerivedComplete (span {(p : D)}) D)
include hB

/-- **The `δ`-PD pair `(D, (p))`** with `q = 1`, for a `p`-torsion-free derived `p`-complete
`δ`-ring `D` (Bhatt and Scholze, Remark 16.3). For `D = ℤ_p` this is the classical
divided-power pair `(ℤ_p, (p))`. -/
def crystalline : QPDPair p D where
  q := 1
  ideal := span {(p : D)}
  delta_q_eq_zero := delta_one
  sub_one_mem := by rw [sub_self]; exact zero_mem _
  isDerivedComplete := by rwa [qInteger_one_left, sup_idem]
  isDerivedComplete_ideal := by
    rw [qInteger_one_left, sup_idem]
    exact hc.span_singleton hc (p : D)
  le_frobeniusPreimageIdeal := (span_natCast_le_gammaIdeal _).trans
    (gammaIdeal_le_frobeniusPreimageIdeal (by rwa [qInteger_one_left]) _)
  gamma_mem hx := gamma_mem_of_mem_gammaIdeal _
    (span_natCast_le_gammaIdeal (by rwa [qInteger_one_left]) hx)
  isRegular_qInteger := by rwa [qInteger_one_left]
  bounded_torsion := by
    have hb := (Prism.isBounded_iff _).1 (Prism.isBounded_crystalline hB hc)
    rwa [Prism.crystalline_ideal, ← qInteger_one_left] at hb
  isLeftRegular_natCast := by
    -- `D ⧸ (1 - 1)` is `D`.
    let e : D ⧸ span {(1 : D) - 1} ≃+* D :=
      (quotEquivOfEq (by rw [sub_self, span_singleton_eq_bot])).trans (RingEquiv.quotientBot D)
    rw [← isLeftRegular_map_iff e, map_natCast]
    exact hB.left
  exists_hasCompleteTorAmplitude := by
    -- `D ⧸ (1 - 1)` is `D`, a flat `D`-module.
    have : Module.Flat D (D ⧸ span {(1 : D) - 1}) := Module.Flat.of_linearEquiv
      (Submodule.quotEquivOfEqBot _ (by rw [sub_self, span_singleton_eq_bot]))
    exact ⟨0, 0, (ModuleCat.isCompletelyFlat_single _).hasCompleteTorAmplitude⟩

@[simp]
theorem crystalline_q : (crystalline hB hc).q = 1 :=
  (rfl)

@[simp]
theorem crystalline_ideal : (crystalline hB hc).ideal = span {(p : D)} :=
  (rfl)

/-- The `q`-PD pair `(D, (p))` at `q = 1` is a `δ`-PD pair. -/
theorem isDeltaPD_crystalline : (crystalline hB hc).IsDeltaPD :=
  (isDeltaPD_iff _).2 (crystalline_q hB hc)

/-- The prism of the `δ`-PD pair `(D, (p))` is the crystalline prism `(D, (p))`. -/
@[simp]
theorem prism_crystalline : (crystalline hB hc).prism = Prism.crystalline hB hc :=
  Prism.ext (by rw [prism_ideal, Prism.crystalline_ideal, crystalline_q, qInteger_one_left])

end Crystalline

variable (p) in
/-- **The `q`-PD pair `(ℤ_p⟦q - 1⟧, (q - 1))`** over the `q`-de Rham prism, for the `δ`-structure
`TauCeti.DeltaRing.qDeRham` with `φ (q) = q ^ p` (Bhatt and Scholze, Example 16.9 (1)). -/
noncomputable def qDeRham : letI := DeltaRing.qDeRham p; QPDPair p ℤ_[p]⟦X⟧ :=
  letI := DeltaRing.qDeRham p
  ofSpanSubOne delta_one_add_X_qDeRham
    (by
      have hc := (Prism.qDeRham p).isDerivedComplete
      rwa [Prism.qDeRham_ideal] at hc)
    (isRegular_qInteger_one_add_X (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    (by
      have hb := (Prism.isBounded_iff _).1 (Prism.isBounded_qDeRham (p := p))
      rwa [Prism.qDeRham_ideal] at hb)
    (by
      rw [add_sub_cancel_left, PowerSeries.isLeftRegular_natCast_quotient_span_X_iff]
      exact (IsRegular.of_ne_zero (Nat.cast_ne_zero.mpr hp.out.ne_zero)).left)
    ⟨-1, 0, by
      rw [add_sub_cancel_left]
      exact hasCompleteTorAmplitude_quotient (mem_nonZeroDivisors_of_ne_zero PowerSeries.X_ne_zero)
        _⟩

@[simp]
theorem qDeRham_q : letI := DeltaRing.qDeRham p; (qDeRham p).q = 1 + PowerSeries.X :=
  letI := DeltaRing.qDeRham p
  (rfl)

@[simp]
theorem qDeRham_ideal :
    letI := DeltaRing.qDeRham p; (qDeRham p).ideal = span {(PowerSeries.X : ℤ_[p]⟦X⟧)} := by
  let := DeltaRing.qDeRham p
  exact (ofSpanSubOne_ideal ..).trans (by rw [add_sub_cancel_left])

/-- The prism of the `q`-PD pair `(ℤ_p⟦q - 1⟧, (q - 1))` is the `q`-de Rham prism. -/
@[simp]
theorem prism_qDeRham : letI := DeltaRing.qDeRham p; (qDeRham p).prism = Prism.qDeRham p := by
  let := DeltaRing.qDeRham p
  exact Prism.ext (by rw [prism_ideal, Prism.qDeRham_ideal, qDeRham_q])

end QPDPair

end TauCeti.QCrys
