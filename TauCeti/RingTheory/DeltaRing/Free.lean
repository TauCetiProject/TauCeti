/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DeltaRing.Basic
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.RingTheory.RingHom.FaithfullyFlat

import Mathlib.Algebra.MvPolynomial.Variables
import Mathlib.RingTheory.Polynomial.Basic
import TauCeti.RingTheory.MvPolynomial.Flat
import TauCeti.RingTheory.Regular.Pair
import TauCeti.RingTheory.RingHom.FaithfullyFlat

/-!
# Free `δ`-rings

Fix a prime `p` and a type `S`. The free `δ`-ring on `S` is the polynomial ring
`ℤ[x_{s,n} | s ∈ S, n ∈ ℕ]` with `δ x_{s,n} = x_{s,n+1}`. Its Frobenius sends `x_{s,n}` to
`x_{s,n} ^ p + p * x_{s,n+1}`; since `p` is a nonzerodivisor on this polynomial ring and this
endomorphism lifts the `p`-th power map modulo `p`, it determines the `δ`-structure
(`TauCeti.DeltaRing.ofFrobeniusLift`).

The ring is free on `S` among `δ`-rings: for every `δ`-ring `B`, `δ`-maps
`FreeDeltaRing p S → B` correspond to functions `S → B`, by restriction to the generators
`x_{s,0}`. The `δ`-map attached to `f : S → B` sends `x_{s,n}` to `δ^[n] (f s)`. For nonempty
`S`, the polynomial ring `ℤ[x_{s,0} | s ∈ S]` is strictly smaller: `x_{s,1} = δ x_{s,0}` is not
a polynomial in the `x_{t,0}`. No hypothesis on `B` is needed: it may have `p`-torsion or be the
zero ring.

The free `δ`-ring is a type synonym for `MvPolynomial (S × ℕ) ℤ` rather than an instance on that
ring, which carries other natural `δ`-structures, such as the one with `δ x = 0` on every
variable, coming from viewing it as the monoid algebra of its monomials (cf.
`TauCeti.DeltaRing.monoidAlgebra`, via `Multiplicative`). The identification with the
polynomial ring is `TauCeti.FreeDeltaRing.equivMvPolynomial`.

The Frobenius of the free `δ`-ring is faithfully flat. Any finitely many elements involve only the
variables `x_u` with `u` in a finite set `T`, on which the Frobenius is `x_u ↦ x_u ^ p + p * x_{u'}`
with `u' = (u.1, u.2 + 1)`. Substituting `x_u ^ p + p * x_{u'}` for a single variable `x_u` is
faithfully flat, being the structure map of the free algebra `R[T] ⧸ (T ^ p + p * x_{u'} - x_u)`
over `R = ℤ[x_{s,n}]`; performing these substitutions in decreasing order of `u.2`, the variables
`x_{u'}` are still untouched at each step. Faithful flatness of the Frobenius then follows from
`RingHom.FaithfullyFlat.of_forall_finite_exists_restrict`.

## Main definitions

* `TauCeti.FreeDeltaRing p S`: the free `δ`-ring on `S`, with generators
  `TauCeti.FreeDeltaRing.X s n` standing for `x_{s,n}`.
* `TauCeti.FreeDeltaRing.equivMvPolynomial`: its identification with `MvPolynomial (S × ℕ) ℤ`.
* `TauCeti.FreeDeltaRing.lift`: the universal property, `(S → B) ≃` the `δ`-maps
  `FreeDeltaRing p S → B`.

## Main results

* `TauCeti.FreeDeltaRing.delta_X`: `δ x_{s,n} = x_{s,n+1}`.
* `TauCeti.FreeDeltaRing.frobenius_X`: `φ x_{s,n} = x_{s,n} ^ p + p * x_{s,n+1}`.
* `TauCeti.FreeDeltaRing.isWeaklyRegular_natCast_X`: `p` is a nonzerodivisor, and `x_{s,n}` is a
  nonzerodivisor modulo `p`.
* `TauCeti.FreeDeltaRing.lift_apply_X`: the `δ`-map attached to `f` sends `x_{s,n}` to
  `δ^[n] (f s)`.
* `TauCeti.FreeDeltaRing.isDeltaMap_ext`: `δ`-maps out of `FreeDeltaRing p S` agreeing on every
  `x_{s,0}` are equal.
* `TauCeti.FreeDeltaRing.faithfullyFlat_frobenius`: the Frobenius of the free `δ`-ring is
  faithfully flat, and in particular injective (`TauCeti.FreeDeltaRing.frobenius_injective`).
* `TauCeti.DeltaRing.delta_frobenius`, `TauCeti.DeltaRing.isDeltaMap_frobenius`: in every
  `δ`-ring the Frobenius lift commutes with `δ`. On the free `δ`-ring, where `p` is a
  nonzerodivisor, this follows from `p δ (φ x) = φ (φ x) - (φ x) ^ p = p φ (δ x)`, and the general
  case is its image under a `δ`-map out of the free `δ`-ring on one generator.
* `TauCeti.DeltaRing.IsPerfect.isDeltaMap_frobeniusEquiv_symm`: in a perfect `δ`-ring the inverse
  of the Frobenius lift is a `δ`-map.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  Lemma 2.11 and its proof.
-/

public section

namespace TauCeti

open DeltaRing

/-- The free `δ`-ring on a type `S` for the prime `p`: the polynomial ring
`ℤ[x_{s,n} | s ∈ S, n ∈ ℕ]` with `δ x_{s,n} = x_{s,n+1}` (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Lemma 2.11). The ring does not depend on `p`, but its `δ`-structure does. -/
def FreeDeltaRing (_p : ℕ) (S : Type*) : Type _ :=
  MvPolynomial (S × ℕ) ℤ

namespace FreeDeltaRing

variable (p : ℕ) (S : Type*)

noncomputable instance instCommRing : CommRing (FreeDeltaRing p S) :=
  inferInstanceAs (CommRing (MvPolynomial (S × ℕ) ℤ))

instance instIsDomain : IsDomain (FreeDeltaRing p S) :=
  inferInstanceAs (IsDomain (MvPolynomial (S × ℕ) ℤ))

instance instCharZero : CharZero (FreeDeltaRing p S) :=
  inferInstanceAs (CharZero (MvPolynomial (S × ℕ) ℤ))

/-- The free `δ`-ring on `S` is the polynomial ring `ℤ[x_{s,n} | s ∈ S, n ∈ ℕ]`. -/
noncomputable def equivMvPolynomial : FreeDeltaRing p S ≃+* MvPolynomial (S × ℕ) ℤ :=
  RingEquiv.refl _

variable {p S}

/-- The generator `x_{s,n}` of the free `δ`-ring, equal to `δ^[n] x_{s,0}`
(`delta_iterate_X`). -/
noncomputable def X (s : S) (n : ℕ) : FreeDeltaRing p S :=
  (equivMvPolynomial p S).symm (MvPolynomial.X (s, n))

/-- The identification with the polynomial ring sends `x_{s,n}` to the variable `X (s, n)`. -/
@[simp]
theorem equivMvPolynomial_X (s : S) (n : ℕ) :
    equivMvPolynomial p S (X s n) = MvPolynomial.X (s, n) :=
  (equivMvPolynomial p S).apply_symm_apply _

/-- The variable `X (s, n)` of the polynomial ring is the generator `x_{s,n}`. -/
@[simp]
theorem equivMvPolynomial_symm_X (s : S) (n : ℕ) :
    (equivMvPolynomial p S).symm (MvPolynomial.X (s, n)) = X s n :=
  (rfl)

variable (p S) in
/-- The generators `x_{s,n}` generate the free `δ`-ring as a ring. -/
theorem closure_range_X :
    Subring.closure (Set.range fun i : S × ℕ => (X i.1 i.2 : FreeDeltaRing p S)) = ⊤ := by
  have h : Subring.closure (Set.range (MvPolynomial.X : S × ℕ → MvPolynomial (S × ℕ) ℤ)) = ⊤ :=
    Algebra.toSubring_eq_top.mpr ((Algebra.adjoin_int _).symm.trans MvPolynomial.adjoin_range_X)
  simpa [RingHom.map_closure, Subring.map_equiv_eq_comap_symm, ← Set.range_comp,
    Function.comp_def, ← equivMvPolynomial_symm_X] using congrArg (Subring.map
      ((equivMvPolynomial p S).symm : MvPolynomial (S × ℕ) ℤ →+* FreeDeltaRing p S)) h

/-- Two ring homomorphisms out of the free `δ`-ring agreeing on every generator `x_{s,n}` are
equal. -/
@[ext]
theorem ringHom_ext {B : Type*} [Semiring B] {f g : FreeDeltaRing p S →+* B}
    (h : ∀ s n, f (X s n) = g (X s n)) : f = g := by
  have hint := RingHom.ext_int (f.comp (Int.castRingHom _)) (g.comp (Int.castRingHom _))
  have := MvPolynomial.ringHom_ext (f := f.comp (equivMvPolynomial p S).symm.toRingHom)
    (g := g.comp (equivMvPolynomial p S).symm.toRingHom)
    (fun r => by simpa using RingHom.congr_fun hint r) fun i => h i.1 i.2
  exact RingHom.ext fun x => by simpa using RingHom.congr_fun this (equivMvPolynomial p S x)

section LiftRingHom

variable {B : Type*} [CommRing B] [DeltaRing p B]

variable (p) in
/-- The ring homomorphism `x_{s,n} ↦ δ^[n] (f s)` out of the free `δ`-ring. -/
private noncomputable def liftRingHom (f : S → B) : FreeDeltaRing p S →+* B :=
  (MvPolynomial.aeval fun i : S × ℕ => (delta p)^[i.2] (f i.1)).toRingHom.comp
    (equivMvPolynomial p S).toRingHom

private theorem liftRingHom_X (f : S → B) (s : S) (n : ℕ) :
    liftRingHom p f (X s n) = (delta p)^[n] (f s) := by
  simp [liftRingHom]

end LiftRingHom

section Delta

variable [hp : Fact p.Prime]

/-- `p` is a nonzerodivisor on the free `δ`-ring, a polynomial ring over `ℤ`. -/
private theorem isRegular_natCast : IsRegular (p : FreeDeltaRing p S) :=
  isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)

variable (p S) in
/-- The Frobenius lift of the free `δ`-ring, `x_{s,n} ↦ x_{s,n} ^ p + p * x_{s,n+1}`. -/
private noncomputable def frobeniusLift : FreeDeltaRing p S →+* FreeDeltaRing p S :=
  ((equivMvPolynomial p S).symm.toRingHom.comp
      (MvPolynomial.aeval fun i : S × ℕ =>
        MvPolynomial.X i ^ p +
          (p : MvPolynomial (S × ℕ) ℤ) * MvPolynomial.X (i.1, i.2 + 1)).toRingHom).comp
    (equivMvPolynomial p S).toRingHom

omit hp in
private theorem frobeniusLift_X (s : S) (n : ℕ) :
    frobeniusLift p S (X s n) = X s n ^ p + (p : FreeDeltaRing p S) * X s (n + 1) := by
  simp [frobeniusLift]

/-- The endomorphism `x_{s,n} ↦ x_{s,n} ^ p + p * x_{s,n+1}` lifts Frobenius modulo `p`, as it
does on the generators. -/
private theorem isFrobeniusLift_frobeniusLift : IsFrobeniusLift p (frobeniusLift p S) := by
  refine isFrobeniusLift_of_closure_eq_top (closure_range_X p S) _ ?_
  rintro _ ⟨⟨s, n⟩, rfl⟩
  exact ⟨X s (n + 1), by rw [frobeniusLift_X]; ring⟩

variable (p S) in
/-- The `δ`-structure of the Frobenius lift `frobeniusLift`, on which `instDeltaRing` is built. -/
@[instance_reducible]
private noncomputable def deltaRingOfFrobeniusLift : DeltaRing p (FreeDeltaRing p S) :=
  ofFrobeniusLift isRegular_natCast (frobeniusLift p S) isFrobeniusLift_frobeniusLift

variable (p S) in
/-- The `δ`-operation of the free `δ`-ring. -/
-- A separate, semireducible definition, so that `simp` does not unfold `instDeltaRing` to
-- `ofFrobeniusLift` and rewrite `frobenius` through `frobenius_ofFrobeniusLift` to the private
-- `frobeniusLift`.
private noncomputable def deltaFun : FreeDeltaRing p S → FreeDeltaRing p S :=
  (deltaRingOfFrobeniusLift p S).delta

/-- The `δ`-structure of the free `δ`-ring, with `δ x_{s,n} = x_{s,n+1}` (`delta_X`). -/
-- A `def` made an instance afterwards, rather than an `instance`, so that its body, which uses
-- private definitions, is not exported; `delta_X` characterises it.
@[instance_reducible]
noncomputable def instDeltaRing : DeltaRing p (FreeDeltaRing p S) where
  delta := deltaFun p S
  delta_zero := (deltaRingOfFrobeniusLift p S).delta_zero
  delta_one := (deltaRingOfFrobeniusLift p S).delta_one
  delta_add := (deltaRingOfFrobeniusLift p S).delta_add
  delta_mul := (deltaRingOfFrobeniusLift p S).delta_mul

attribute [instance] instDeltaRing

/-- `δ x_{s,n} = x_{s,n+1}` in the free `δ`-ring. -/
@[simp]
theorem delta_X (s : S) (n : ℕ) : delta p (X s n : FreeDeltaRing p S) = X s (n + 1) := by
  apply isRegular_natCast.left
  have h := natCast_mul_delta_ofFrobeniusLift isRegular_natCast (frobeniusLift p S)
    isFrobeniusLift_frobeniusLift (X s n)
  rw [frobeniusLift_X] at h
  -- `h` is about `deltaRingOfFrobeniusLift`, whose `δ`-operation is `deltaFun` by definition.
  exact h.trans (by ring)

/-- `δ^[k] x_{s,n} = x_{s,n+k}` in the free `δ`-ring. -/
@[simp]
theorem delta_iterate_X (s : S) (n k : ℕ) :
    (delta p)^[k] (X s n : FreeDeltaRing p S) = X s (n + k) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', ih, delta_X, add_assoc]

/-- The Frobenius of the free `δ`-ring: `φ x_{s,n} = x_{s,n} ^ p + p * x_{s,n+1}`. -/
@[simp]
theorem frobenius_X (s : S) (n : ℕ) :
    frobenius p (FreeDeltaRing p S) (X s n) =
      X s n ^ p + (p : FreeDeltaRing p S) * X s (n + 1) := by
  rw [frobenius_apply, delta_X]

/-- In a free `δ`-ring, `p` is a nonzerodivisor and every generator `x_{s,n}` is a nonzerodivisor
modulo `p`. -/
theorem isWeaklyRegular_natCast_X (s : S) (n : ℕ) :
    RingTheory.Sequence.IsWeaklyRegular (FreeDeltaRing p S) [(p : FreeDeltaRing p S), X s n] := by
  let e := equivMvPolynomial p S
  have he : e (p : FreeDeltaRing p S) = MvPolynomial.C (p : ℤ) := by simp [e]
  have hprime : Prime (p : FreeDeltaRing p S) := by
    rw [← MulEquiv.prime_iff e, he, MvPolynomial.prime_C_iff]
    exact Nat.prime_iff_prime_int.mp hp.out
  have hX : ¬(p : FreeDeltaRing p S) ∣ X s n := fun h ↦ by
    classical
    replace h := map_dvd e h
    rw [he, equivMvPolynomial_X, MvPolynomial.C_dvd_iff_dvd_coeff] at h
    have h1 := h (Finsupp.single (s, n) 1)
    rw [MvPolynomial.coeff_X, ite_eq_left rfl] at h1
    exact (Nat.prime_iff_prime_int.mp hp.out).not_dvd_one h1
  rw [RingTheory.Sequence.isWeaklyRegular_cons_iff,
    RingTheory.Sequence.isWeaklyRegular_singleton_iff, isSMulRegular_quotSMulTop_iff]
  refine ⟨(IsLeftCancelMulZero.mul_left_cancel_of_ne_zero hprime.ne_zero).isSMulRegular,
    fun m c hc ↦ ?_⟩
  obtain ⟨x, rfl⟩ := (hprime.dvd_or_dvd (Dvd.intro c hc)).resolve_left hX
  exact Submodule.smul_mem_pointwise_smul x _ ⊤ trivial

/-- Two `δ`-maps out of the free `δ`-ring agreeing on every generator `x_{s,0}` are equal. -/
theorem isDeltaMap_ext {B : Type*} [CommRing B] [DeltaRing p B] {f g : FreeDeltaRing p S →+* B}
    (hf : IsDeltaMap p f) (hg : IsDeltaMap p g) (h : ∀ s, f (X s 0) = g (X s 0)) : f = g := by
  refine ringHom_ext fun s n => ?_
  induction n with
  | zero => exact h s
  | succ n ih => rw [← delta_X, hf.map_delta, hg.map_delta, ih]

section Lift

variable {B : Type*} [CommRing B] [DeltaRing p B]

private theorem isDeltaMap_liftRingHom (f : S → B) : IsDeltaMap p (liftRingHom p f) := by
  refine isDeltaMap_of_closure_eq_top (closure_range_X p S) _ ?_
  rintro _ ⟨⟨s, n⟩, rfl⟩
  rw [delta_X, liftRingHom_X, liftRingHom_X, Function.iterate_succ_apply']

private theorem liftRingHom_apply_X_zero {f : FreeDeltaRing p S →+* B} (hf : IsDeltaMap p f) :
    liftRingHom p (fun s => f (X s 0)) = f := by
  refine isDeltaMap_ext (isDeltaMap_liftRingHom _) hf fun s => ?_
  rw [liftRingHom_X, Function.iterate_zero_apply]

variable (p S B) in
/-- The universal property of the free `δ`-ring (Bhatt and Scholze, *Prisms and prismatic
cohomology*, Lemma 2.11): `δ`-maps `FreeDeltaRing p S → B` correspond to functions `S → B`. The
`δ`-map attached to `f` sends `x_{s,n}` to `δ^[n] (f s)` (`lift_apply_X`), and a `δ`-map
corresponds to its values on the generators `x_{s,0}` (`lift_symm_apply`). -/
noncomputable def lift : (S → B) ≃ {f : FreeDeltaRing p S →+* B // IsDeltaMap p f} where
  toFun f := ⟨liftRingHom p f, isDeltaMap_liftRingHom f⟩
  invFun f s := f.val (X s 0)
  left_inv f := funext fun s => by simp only [liftRingHom_X, Function.iterate_zero_apply]
  right_inv f := Subtype.ext (liftRingHom_apply_X_zero f.property)

/-- The `δ`-map attached to `f : S → B` sends `x_{s,n}` to `δ^[n] (f s)`. -/
@[simp]
theorem lift_apply_X (f : S → B) (s : S) (n : ℕ) :
    (lift p S B f).val (X s n) = (delta p)^[n] (f s) :=
  liftRingHom_X f s n

/-- The function attached to a `δ`-map out of the free `δ`-ring is its restriction to the
generators `x_{s,0}`. -/
@[simp]
theorem lift_symm_apply (f : {f : FreeDeltaRing p S →+* B // IsDeltaMap p f}) (s : S) :
    (lift p S B).symm f s = f.val (X s 0) :=
  (rfl)

end Lift

section FaithfullyFlat

/-! ### Faithful flatness of the Frobenius -/

variable (p) in
/-- The endomorphism of `ℤ[x_{s,n}]` acting as the Frobenius `x_u ↦ x_u ^ p + p * x_{u'}` of the
free `δ`-ring on the variables `x_u` with `u ∈ T`, where `u' = (u.1, u.2 + 1)`, and fixing the
other variables. -/
private noncomputable def partialFrobenius [DecidableEq S] (T : Finset (S × ℕ)) :
    MvPolynomial (S × ℕ) ℤ →+* MvPolynomial (S × ℕ) ℤ :=
  (MvPolynomial.aeval fun u ↦ if u ∈ T then
    MvPolynomial.X u ^ p + MvPolynomial.C (p : ℤ) * MvPolynomial.X (u.1, u.2 + 1)
    else MvPolynomial.X u).toRingHom

omit hp in
private theorem partialFrobenius_X [DecidableEq S] (T : Finset (S × ℕ)) (u : S × ℕ) :
    partialFrobenius p T (MvPolynomial.X u) = if u ∈ T then
      MvPolynomial.X u ^ p + MvPolynomial.C (p : ℤ) * MvPolynomial.X (u.1, u.2 + 1)
      else MvPolynomial.X u := by
  simp [partialFrobenius]

/-- `partialFrobenius p T` is faithfully flat. -/
private theorem faithfullyFlat_partialFrobenius [DecidableEq S] (T : Finset (S × ℕ)) :
    (partialFrobenius p T).FaithfullyFlat := by
  -- Removing from `T` an index `a` with `a.2` maximal factors `partialFrobenius p T` as the
  -- substitution `x_a ↦ x_a ^ p + p * x_{a'}`, which is faithfully flat, followed by
  -- `partialFrobenius p (T.erase a)`, which fixes `x_{a'}` since `a' ∉ T`.
  refine Finset.induction_on_max_value Prod.snd T ?_ fun a T ha hmax ih ↦ ?_
  · have : partialFrobenius p (∅ : Finset (S × ℕ)) = RingHom.id _ :=
      MvPolynomial.ringHom_ext (fun r ↦ by simp [partialFrobenius])
        fun u ↦ by simp [partialFrobenius_X]
    rw [this]
    exact .of_bijective Function.bijective_id
  · have hnext : (a.1, a.2 + 1) ∉ T := fun h ↦ by have := hmax _ h; omega
    have hne : a ≠ (a.1, a.2 + 1) := fun h ↦ by simpa using congrArg Prod.snd h
    have hw : a ∉ (MvPolynomial.C (p : ℤ) * MvPolynomial.X (a.1, a.2 + 1) :
        MvPolynomial (S × ℕ) ℤ).vars := by
      rw [MvPolynomial.vars_C_mul _ (by exact_mod_cast hp.out.ne_zero), MvPolynomial.vars_X]
      simpa using hne
    have heq : partialFrobenius p (insert a T) = (partialFrobenius p T).comp
        (MvPolynomial.aeval (Function.update MvPolynomial.X a (MvPolynomial.X a ^ p +
          MvPolynomial.C (p : ℤ) * MvPolynomial.X (a.1, a.2 + 1)))).toRingHom := by
      refine MvPolynomial.ringHom_ext (fun r ↦ by simp [partialFrobenius]) fun u ↦ ?_
      by_cases hu : u = a
      · subst hu
        simp [partialFrobenius_X, ha, hnext]
      · simp [partialFrobenius_X, hu]
    rw [heq]
    exact (MvPolynomial.faithfullyFlat_aeval_update_X_pow_add hw hp.out.ne_zero).comp ih

/-- The Frobenius of the free `δ`-ring is faithfully flat (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Lemma 2.11). -/
theorem faithfullyFlat_frobenius : (frobenius p (FreeDeltaRing p S)).FaithfullyFlat := by
  classical
  refine RingHom.FaithfullyFlat.of_forall_finite_exists_restrict
    (σA := Subring (FreeDeltaRing p S)) (σB := Subring (FreeDeltaRing p S)) fun s hs t _ ↦ ?_
  -- The elements of `s` are polynomials in the finitely many variables indexed by `T`.
  let T : Finset (S × ℕ) := hs.toFinset.biUnion fun x ↦ (equivMvPolynomial p S x).vars
  let α : MvPolynomial T ℤ →+* FreeDeltaRing p S :=
    (equivMvPolynomial p S).symm.toRingHom.comp
      (MvPolynomial.rename (Subtype.val : T → _)).toRingHom
  have hαinj : Function.Injective α :=
    (equivMvPolynomial p S).symm.injective.comp
      (MvPolynomial.rename_injective _ Subtype.val_injective)
  -- On the variables indexed by `T`, the Frobenius is `partialFrobenius p T`.
  have hα : (frobenius p (FreeDeltaRing p S)).comp α =
      ((equivMvPolynomial p S).symm.toRingHom.comp (partialFrobenius p T)).comp
        (MvPolynomial.rename (Subtype.val : T → _)).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ by simp [α]) fun ⟨⟨s', n⟩, hu⟩ ↦ ?_
    simp [α, partialFrobenius_X, hu]
  have hff : ((frobenius p (FreeDeltaRing p S)).comp α).FaithfullyFlat := by
    rw [hα]
    exact (MvPolynomial.faithfullyFlat_rename Subtype.val_injective).comp
      ((faithfullyFlat_partialFrobenius T).comp
        (.of_bijective (equivMvPolynomial p S).symm.bijective))
  -- Take `A' = α.range ⊇ s` and `B' = ⊤`.
  refine ⟨α.range, ⊤, fun _ _ ↦ Subring.mem_top _, fun x hx ↦ ?_, fun _ _ ↦ Subring.mem_top _,
    ?_⟩
  · obtain ⟨q, hq⟩ := MvPolynomial.exists_rename_eq_of_vars_subset_range
      (equivMvPolynomial p S x) (Subtype.val : T → _) Subtype.val_injective
      fun u hu ↦ ⟨⟨u, Finset.mem_biUnion.2 ⟨x, hs.mem_toFinset.2 hx, hu⟩⟩, rfl⟩
    exact ⟨q, by simp [α, hq]⟩
  · -- The restriction is `hff` up to the isomorphisms `α.range ≃ MvPolynomial T ℤ` and `⊤ ≃ _`.
    let e := RingEquiv.ofBijective α.rangeRestrict
      ⟨fun _ _ h ↦ hαinj (congrArg Subtype.val h), α.rangeRestrict_surjective⟩
    have : (frobenius p (FreeDeltaRing p S)).restrict α.range ⊤ (fun _ _ ↦ Subring.mem_top _) =
        (((Subring.topEquiv : (⊤ : Subring (FreeDeltaRing p S)) ≃+* _).symm.toRingHom.comp
          ((frobenius p (FreeDeltaRing p S)).comp α)).comp e.symm.toRingHom) := by
      ext x
      obtain ⟨y, rfl⟩ := α.rangeRestrict_surjective x
      -- `e y` is `α.rangeRestrict y` by the definition of `RingEquiv.ofBijective`.
      have hy : e.symm (α.rangeRestrict y) = y := e.symm_apply_apply y
      simp [hy]
    rw [this]
    exact (RingHom.FaithfullyFlat.of_bijective e.symm.bijective).comp
      (hff.comp (.of_bijective Subring.topEquiv.symm.bijective))

/-- The Frobenius of the free `δ`-ring is injective. -/
theorem frobenius_injective : Function.Injective (frobenius p (FreeDeltaRing p S)) :=
  faithfullyFlat_frobenius.injective

end FaithfullyFlat

end Delta

end FreeDeltaRing

namespace DeltaRing

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A] [DeltaRing p A]

/-- **The Frobenius lift commutes with `δ`**: `δ (φ x) = φ (δ x)` in every `δ`-ring. -/
theorem delta_frobenius (x : A) : delta p (frobenius p A x) = frobenius p A (delta p x) := by
  -- On the free `δ`-ring on one generator, where `p` is a nonzerodivisor, the Frobenius lift is a
  -- `δ`-map; the general case is its image under the `δ`-map sending the generator to `x`.
  have hF : IsDeltaMap p (frobenius p (FreeDeltaRing p Unit)) :=
    (isDeltaMap_iff_comp_frobenius
      (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)) _).2 rfl
  set f := FreeDeltaRing.lift p Unit A fun _ ↦ x
  have hx : f.val (FreeDeltaRing.X () 0) = x := by
    simp [f, FreeDeltaRing.lift_apply_X]
  rw [← hx, ← f.property.map_frobenius, ← f.property.map_delta, ← hF.map_delta,
    f.property.map_frobenius, f.property.map_delta]

/-- **The Frobenius lift of a `δ`-ring is a `δ`-map.** -/
theorem isDeltaMap_frobenius : IsDeltaMap p (frobenius p A) :=
  ⟨fun x ↦ (delta_frobenius x).symm⟩

/-- In a perfect `δ`-ring the inverse of the Frobenius lift commutes with `δ`:
`δ (φ⁻¹ x) = φ⁻¹ (δ x)`. -/
theorem IsPerfect.delta_frobeniusEquiv_symm (h : IsPerfect p A) (x : A) :
    delta p (h.frobeniusEquiv.symm x) = h.frobeniusEquiv.symm (delta p x) := by
  apply h.bijective.injective
  rw [← delta_frobenius, IsPerfect.frobenius_frobeniusEquiv_symm,
    IsPerfect.frobenius_frobeniusEquiv_symm]

/-- **The inverse of the Frobenius lift of a perfect `δ`-ring is a `δ`-map.** -/
theorem IsPerfect.isDeltaMap_frobeniusEquiv_symm (h : IsPerfect p A) :
    IsDeltaMap p (h.frobeniusEquiv.symm : A →+* A) :=
  ⟨fun x ↦ (h.delta_frobeniusEquiv_symm x).symm⟩

end DeltaRing

end TauCeti
