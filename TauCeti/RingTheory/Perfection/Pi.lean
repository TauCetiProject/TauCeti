/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Basic
public import Mathlib.Algebra.CharP.Pi
public import Mathlib.RingTheory.Perfection

/-!
# Perfections of products

Perfections are computed coordinatewise: for a nonempty family of commutative semirings `R i` of
characteristic `p`, the perfections of the projections give a ring isomorphism
`Perfection (∀ i, R i) p ≃+* ∀ i, Perfection (R i) p`, under which the `n`-th coordinate of a
family is the family of `n`-th coordinates. The family is assumed nonempty so that the product
has characteristic `p` (`Pi.instCharP`).

## Main definitions

* `Perfection.piEquiv`: `Perfection (∀ i, R i) p ≃+* ∀ i, Perfection (R i) p`.
* `Perfection.prodEquiv`: `Perfection (A × B) p ≃+* Perfection A p × Perfection B p`.

## Main results

* `Perfection.coeff_piEquiv_apply`, `Perfection.coeff_piEquiv_symm`: coordinates under
  `Perfection.piEquiv`.
* `Perfection.coeff_prodEquiv_apply`, `Perfection.coeff_prodEquiv_symm`: coordinates under
  `Perfection.prodEquiv`.
-/

public section

variable {ι : Type*} [Nonempty ι]

namespace Perfection

variable (p : ℕ) [Fact p.Prime] {R : ι → Type*} [∀ i, CommSemiring (R i)] [∀ i, CharP (R i) p]

/-- **Perfections commute with products**: `Perfection (∀ i, R i) p ≃+* ∀ i, Perfection (R i) p`,
by the perfections of the projections; coordinates are taken coordinatewise. -/
def piEquiv : Perfection (∀ i, R i) p ≃+* ∀ i, Perfection (R i) p where
  __ := RingHom.pi fun i ↦ map p (Pi.evalRingHom R i)
  invFun y := ⟨fun n i ↦ coeff (R i) p n (y i), fun n ↦ funext fun i ↦ by
    rw [Pi.pow_apply, coeff_pow_p']⟩
  left_inv x := ext fun n ↦ funext fun i ↦ by simp [coeff_mk]
  right_inv y := funext fun i ↦ ext fun n ↦ by
    refine (coeff_map p (Pi.evalRingHom R i) _ n).trans ?_
    simp [coeff_mk]

variable {p}

@[simp]
theorem piEquiv_apply (x : Perfection (∀ i, R i) p) (i : ι) :
    piEquiv p x i = map p (Pi.evalRingHom R i) x :=
  (rfl)

theorem coeff_piEquiv_apply (x : Perfection (∀ i, R i) p) (i : ι) (n : ℕ) :
    coeff (R i) p n (piEquiv p x i) = coeff _ p n x i := by
  rw [piEquiv_apply, coeff_map, Pi.evalRingHom_apply]

@[simp]
theorem coeff_piEquiv_symm (y : ∀ i, Perfection (R i) p) (n : ℕ) :
    coeff _ p n ((piEquiv p).symm y) = fun i ↦ coeff (R i) p n (y i) :=
  funext fun i ↦ by rw [← coeff_piEquiv_apply, RingEquiv.apply_symm_apply]

/-- **Perfections commute with binary products**:
`Perfection (A × B) p ≃+* Perfection A p × Perfection B p`, by the perfections of the two
projections; coordinates are taken componentwise. -/
def prodEquiv (p : ℕ) [Fact p.Prime] {A B : Type*} [CommSemiring A] [CommSemiring B]
    [CharP A p] [CharP B p] :
    Perfection (A × B) p ≃+* Perfection A p × Perfection B p :=
  -- Mathlib's `Nat.lcm.charP` shadows `Prod.charP` by synthesizing `CharP (A × B) (p.lcm p)`,
  -- so we supply `Prod.charP` explicitly.
  letI : CharP (A × B) p := Prod.charP A B p
  { __ := (map p (RingHom.fst A B)).prod (map p (RingHom.snd A B))
    invFun q := ⟨fun n ↦ (coeff A p n q.1, coeff B p n q.2), fun n ↦
      Prod.ext (coeff_pow_p' q.1 n) (coeff_pow_p' q.2 n)⟩
    left_inv x := ext fun n ↦ by refine Prod.ext ?_ ?_ <;> simp [coeff_mk]
    right_inv q := by
      refine Prod.ext (ext fun n ↦ ?_) (ext fun n ↦ ?_)
      · exact (coeff_map p (RingHom.fst A B) _ n).trans (by simp [coeff_mk])
      · exact (coeff_map p (RingHom.snd A B) _ n).trans (by simp [coeff_mk]) }

-- `[CharP (A × B) p]` is retained on the `map`/`coeff` lemmas below because `Nat.lcm.charP`
-- shadows `Prod.charP` during typeclass synthesis (`CharP (A × B) (p.lcm p)` is not defeq to `p`).
@[simp]
theorem prodEquiv_apply {p : ℕ} [Fact p.Prime] {A B : Type*} [CommSemiring A] [CommSemiring B]
    [CharP A p] [CharP B p] [CharP (A × B) p] (x : Perfection (A × B) p) :
    prodEquiv p x = (map p (RingHom.fst A B) x, map p (RingHom.snd A B) x) :=
  (rfl)

theorem coeff_prodEquiv_apply {p : ℕ} [Fact p.Prime] {A B : Type*} [CommSemiring A]
    [CommSemiring B] [CharP A p] [CharP B p] [CharP (A × B) p] (x : Perfection (A × B) p)
    (n : ℕ) :
    (coeff A p n (prodEquiv p x).1, coeff B p n (prodEquiv p x).2) = coeff _ p n x := by
  simp [prodEquiv_apply]

@[simp]
theorem coeff_prodEquiv_symm {p : ℕ} [Fact p.Prime] {A B : Type*} [CommSemiring A]
    [CommSemiring B] [CharP A p] [CharP B p] [CharP (A × B) p]
    (q : Perfection A p × Perfection B p) (n : ℕ) :
    coeff _ p n ((prodEquiv p).symm q) = (coeff A p n q.1, coeff B p n q.2) := by
  rw [← coeff_prodEquiv_apply, RingEquiv.apply_symm_apply]

end Perfection
