/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Ring.TransferInstance
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.Teichmuller
public import TauCeti.RingTheory.Perfection

import Mathlib.Algebra.CharP.Algebra
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Polynomial.AdicEvaluation

/-!
# Inverse limits of Frobenius-lifting polynomials

A compatible system for a polynomial `Q` has coordinates `xₙ` with `Q(xₙ₊₁) = xₙ`. If `Q`
reduces to `X^(p^f)` modulo `I`, reduction identifies these systems over an `I`-adically complete
ring with the `p^f`-power systems over the residue ring. To lift a system, lift each residue
coordinate and iterate `Q`. Each iteration gains a power of `I`, giving a unique limit for each
coordinate. For positive `f`, the residue systems identify with Mathlib's `Perfection` at `p`.
The resulting perfect ring operations on the lifted systems are transported through reduction.

This is the polynomial inverse-limit construction of Fargues and Fontaine,
*Courbes et fibrés vectoriels en théorie de Hodge p-adique*, §2.1.1.
-/

public section

namespace TauCeti

open Polynomial

/-- The compatible systems for `Q` over `R`. The parameters record the ideal of reduction and
the prime and exponent used for the transported ring structure. -/
@[ext]
structure TwistedPreTilt {R : Type*} [CommRing R] (I : Ideal R) (p f : ℕ) (Q : R[X]) where
  /-- The coordinates before reduction. -/
  coeff : ℕ → R
  /-- Applying the polynomial to a coordinate gives the preceding coordinate. -/
  eval_coeff_succ (n : ℕ) : Q.eval (coeff (n + 1)) = coeff n

namespace TwistedPreTilt

variable {R : Type*} [CommRing R] {I : Ideal R} {p f : ℕ} {Q : R[X]}

local notation "res" => Ideal.Quotient.mk I
local notation "T" => TwistedPreTilt I p f Q

/-- The `m`-fold polynomial iterate carries the `(n + m)`-th coordinate to the `n`-th. -/
theorem iterate_eval_coeff (x : T) (n m : ℕ) : (Q.eval)^[m] (x.coeff (n + m)) = x.coeff n := by
  induction m with
  | zero => rfl
  | succ m ih => rw [Function.iterate_succ_apply, ← Nat.add_assoc, x.eval_coeff_succ, ih]

private theorem mk_eval (hQ : Q.map res = X ^ (p ^ f)) (x : R) :
    res (Q.eval x) = res x ^ (p ^ f) := by
  rw [← eval_map_apply, hQ, eval_pow, eval_X]

/-- Reduce each coordinate modulo `I` to obtain a compatible system of `p^f`-power roots. -/
def toResidue (hQ : Q.map res = X ^ (p ^ f)) (x : T) : Perfection (R ⧸ I) (p ^ f) :=
  ⟨fun n ↦ res (x.coeff n), fun n ↦ by rw [← mk_eval hQ, x.eval_coeff_succ]⟩

@[simp]
theorem coeffMonoidHom_toResidue (hQ : Q.map res = X ^ (p ^ f)) (x : T) (n : ℕ) :
    Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) n (toResidue hQ x) = res (x.coeff n) :=
  (rfl)

section Contraction

variable (hq : (↑(p ^ f : ℕ) : R) ∈ I) (hQ : Q.map (Ideal.Quotient.mk I) = X ^ (p ^ f))
include hq hQ

private theorem derivative_eval_mem (y : R) : Q.derivative.eval y ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← eval_map_apply, ← derivative_map, hQ, derivative_X_pow]
  have hq' : (↑(p ^ f : ℕ) : R ⧸ I) = 0 := by
    simpa only [map_natCast] using Ideal.Quotient.eq_zero_iff_mem.mpr hq
  simp [hq']

private theorem iterate_eval_sub_mem {x y : R} (h : res x = res y) (m : ℕ) :
    (Q.eval)^[m] x - (Q.eval)^[m] y ∈ I ^ (m + 1) := by
  induction m with
  | zero => simpa using (Ideal.Quotient.mk_eq_mk_iff_sub_mem x y).mp h
  | succ m ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact Q.eval_sub_eval_mem_pow_succ m.succ_ne_zero (derivative_eval_mem hq hQ _) ih

/-- An iterated lift of a residue coordinate approximates the corresponding compatible
coordinate modulo the next power of `I`. -/
theorem coeff_sub_iterate_eval_mem (x : T) (n m : ℕ) {a : R}
    (ha : res a = res (x.coeff (n + m))) :
    x.coeff n - (Q.eval)^[m] a ∈ I ^ (m + 1) := by
  rw [← x.iterate_eval_coeff n m]
  exact iterate_eval_sub_mem hq hQ ha.symm m

/-- In a separated ring a compatible system is determined by its reduced coordinates. -/
theorem toResidue_injective [IsHausdorff I R] : Function.Injective (toResidue hQ : T → _) := by
  intro x y heq
  ext n
  apply (IsHausdorff.eq_iff_smodEq (I := I)).2
  intro m
  rw [SModEq.ideal_smul_top_iff_sub_mem]
  apply Ideal.pow_le_pow_right (Nat.le_succ m)
  rw [← y.iterate_eval_coeff n m]
  exact coeff_sub_iterate_eval_mem hq hQ x n m
    (congrArg (Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) (n + m)) heq.symm)

/-- Over a complete ring each compatible system of residues has a compatible lift. -/
theorem toResidue_surjective [IsAdicComplete I R] : Function.Surjective (toResidue hQ : T → _) := by
  intro x
  choose a ha using fun n ↦ Ideal.Quotient.mk_surjective (I := I)
    (Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) n x)
  let t (m n : ℕ) := (Q.eval)^[m] (a (n + m))
  have hstep (m n : ℕ) : t (m + 1) n - t m n ∈ I ^ (m + 1) := by
    have hr : res (Q.eval (a (n + m + 1))) = res (a (n + m)) := by
      rw [mk_eval hQ, ha, ha]
      exact Perfection.coeffMonoidHom_pow_p' x (n + m)
    simpa only [t, Function.iterate_succ_apply, Nat.add_assoc] using
      iterate_eval_sub_mem hq hQ hr m
  obtain ⟨L, hL⟩ := exists_forall_sub_mem_pow (I := I) (fun m ↦ t (m - 1)) (fun m n ↦ by
    cases m with
    | zero => simp
    | succ m => simpa using hstep m n)
  have hlim (m n : ℕ) : L n - t m n ∈ I ^ (m + 1) := hL (m + 1) n
  refine ⟨⟨L, fun n ↦ ?_⟩, Perfection.extMonoid fun n ↦ ?_⟩
  · apply (IsHausdorff.eq_iff_smodEq (I := I)).2
    intro m
    rw [SModEq.ideal_smul_top_iff_sub_mem]
    have ht : Q.eval (t m (n + 1)) = t (m + 1) n := by
      simp only [t, Function.iterate_succ_apply']
      rw [Nat.add_right_comm, Nat.add_assoc]
    have he := Q.eval_sub_eval_mem_pow_succ m.succ_ne_zero (derivative_eval_mem hq hQ _)
      (hlim m (n + 1))
    rw [ht] at he
    apply Ideal.pow_le_pow_right (show m ≤ m + 2 by omega)
    convert sub_mem he (hlim (m + 1) n) using 1
    ring
  · rw [coeffMonoidHom_toResidue]
    exact ((Ideal.Quotient.mk_eq_mk_iff_sub_mem (L n) (a n)).mpr
      (by simpa [t] using hlim 0 n)).trans (ha n)

end Contraction

/-- Coordinatewise reduction identifies polynomial-compatible systems over a complete ring with
power-compatible systems over its residue ring. -/
noncomputable def reductionEquiv [IsAdicComplete I R] (hq : (↑(p ^ f : ℕ) : R) ∈ I)
    (hQ : Q.map res = X ^ (p ^ f)) : T ≃ Perfection (R ⧸ I) (p ^ f) :=
  Equiv.ofBijective (toResidue hQ) ⟨toResidue_injective hq hQ, toResidue_surjective hq hQ⟩

@[simp]
theorem coeffMonoidHom_reductionEquiv [IsAdicComplete I R] (hq : (↑(p ^ f : ℕ) : R) ∈ I)
    (hQ : Q.map res = X ^ (p ^ f)) (x : T) (n : ℕ) :
    Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) n (reductionEquiv hq hQ x) = res (x.coeff n) :=
  (rfl)

section Ring

variable [Fact p.Prime] [Fact (f ≠ 0)] [CharP (R ⧸ I) p] [IsAdicComplete I R]
  [Fact (Q.map (Ideal.Quotient.mk I) = X ^ (p ^ f))]

omit [Fact p.Prime] [IsAdicComplete I R] in
private theorem cast_q_mem : (↑(p ^ f : ℕ) : R) ∈ I := by
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_natCast, Nat.cast_pow, CharP.cast_eq_zero,
    zero_pow (Fact.out : f ≠ 0)]

private noncomputable def ringPerfectionEquiv : T ≃ Perfection (R ⧸ I) p :=
  (reductionEquiv cast_q_mem Fact.out).trans (Perfection.powIndexEquiv Fact.out).symm.toEquiv

/-- The ring operations on the polynomial-compatible systems are transported from the
perfection of the residue ring. -/
@[instance_reducible]
noncomputable def instCommRing : CommRing T :=
  Equiv.commRing (ringPerfectionEquiv (I := I) (p := p) (f := f) (Q := Q))

attribute [instance] instCommRing

/-- Reduction as a ring equivalence to the perfection of the residue ring. Its coordinate at
index `n * f` is the reduction of the `n`-th polynomial-compatible coordinate. -/
noncomputable def perfectionEquiv : T ≃+* Perfection (R ⧸ I) p :=
  Equiv.ringEquiv (ringPerfectionEquiv (I := I) (p := p) (f := f) (Q := Q))

@[simp]
theorem coeff_perfectionEquiv (x : T) (n : ℕ) :
    Perfection.coeff (R ⧸ I) p (n * f) (perfectionEquiv x) = res (x.coeff n) := by
  calc
    _ = Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) n
        (Perfection.powIndexEquiv (Fact.out : f ≠ 0) (perfectionEquiv x)) := by
      rw [Perfection.coeffMonoidHom_powIndexEquiv]
      rfl
    _ = res (x.coeff n) := by
      -- The ring equivalence uses the same underlying function as the transport.
      have he : perfectionEquiv x = (Perfection.powIndexEquiv (Fact.out : f ≠ 0)).symm
          (reductionEquiv cast_q_mem Fact.out x) := rfl
      rw [he, MulEquiv.apply_symm_apply, coeffMonoidHom_reductionEquiv]

instance : CharP T p := charP_of_injective_ringHom
  (f := (perfectionEquiv : T ≃+* Perfection (R ⧸ I) p).symm.toRingHom)
  perfectionEquiv.symm.injective p

instance : PerfectRing T p where
  bijective_frobenius := by
    let e : T ≃+* Perfection (R ⧸ I) p := perfectionEquiv
    have he := e.symm.bijective.comp
      ((powMulEquiv (Perfection (R ⧸ I) p) p).bijective.comp e.bijective)
    convert he using 1
    funext x
    simp only [Function.comp_apply, powMulEquiv_apply, ← map_pow, RingEquiv.symm_apply_apply]

omit [Fact p.Prime] in
/-- Reduced coordinates distinguish elements of the twisted pretilt. -/
theorem ext_mk_coeff {x y : T} (h : ∀ n, res (x.coeff n) = res (y.coeff n)) : x = y :=
  toResidue_injective cast_q_mem (Fact.out : Q.map res = X ^ (p ^ f))
    (Perfection.extMonoid fun n ↦ by simpa only [coeffMonoidHom_toResidue] using h n)

@[simp]
theorem mk_coeff_perfectionEquiv_symm (x : Perfection (R ⧸ I) p) (n : ℕ) :
    res ((perfectionEquiv.symm x : T).coeff n) = Perfection.coeff (R ⧸ I) p (n * f) x := by
  rw [← coeff_perfectionEquiv (perfectionEquiv.symm x : T), RingEquiv.apply_symm_apply]

/-- Inverse reduction is computed by iterating the polynomial on lifts at increasing
coordinate indices. The congruence gives the precision at every stage. -/
theorem coeff_perfectionEquiv_symm_sub_iterate_eval_mem (x : Perfection (R ⧸ I) p)
    (n m : ℕ) {a : R} (ha : res a = Perfection.coeff (R ⧸ I) p ((n + m) * f) x) :
    (perfectionEquiv.symm x : T).coeff n - (Q.eval)^[m] a ∈ I ^ (m + 1) :=
  coeff_sub_iterate_eval_mem cast_q_mem Fact.out _ n m
    (ha.trans (mk_coeff_perfectionEquiv_symm x (n + m)).symm)

section Map

variable {S : Type*} [CommRing S] {J : Ideal S} {P : S[X]} [CharP (S ⧸ J) p]
  [IsAdicComplete J S] [Fact (P.map (Ideal.Quotient.mk J) = X ^ (p ^ f))]

/-- A ring map carrying the source ideal into the target ideal acts on twisted pretilts by
applying the induced residue map. -/
noncomputable def map (g : R →+* S) (hg : I ≤ J.comap g) : T →+* TwistedPreTilt J p f P :=
  perfectionEquiv.symm.toRingHom.comp
    ((Perfection.map p (Ideal.quotientMap J g hg)).comp perfectionEquiv.toRingHom)

theorem perfectionEquiv_map (g : R →+* S) (hg : I ≤ J.comap g) (x : T) :
    perfectionEquiv (map (P := P) g hg x) =
      Perfection.map p (Ideal.quotientMap J g hg) (perfectionEquiv x) :=
  RingEquiv.apply_symm_apply ..

@[simp]
theorem mk_coeff_map (g : R →+* S) (hg : I ≤ J.comap g) (x : T) (n : ℕ) :
    Ideal.Quotient.mk J ((map (P := P) g hg x).coeff n) = Ideal.Quotient.mk J (g (x.coeff n)) := by
  rw [← coeff_perfectionEquiv (map (P := P) g hg x) n, perfectionEquiv_map, Perfection.coeff_map,
    coeff_perfectionEquiv, Ideal.quotientMap_mk]

/-- When a ring map also carries the polynomial to the target polynomial, its action on
compatible systems applies the ring map to each lifted coordinate. -/
theorem coeff_map (g : R →+* S) (hg : I ≤ J.comap g) (hP : Q.map g = P)
    (x : T) (n : ℕ) : (map (P := P) g hg x).coeff n = g (x.coeff n) := by
  let z : TwistedPreTilt J p f P := ⟨fun n ↦ g (x.coeff n), fun n ↦ by
    rw [← hP, eval_map_apply, x.eval_coeff_succ]⟩
  have hz : map (P := P) g hg x = z := ext_mk_coeff (mk_coeff_map g hg x)
  exact congrArg (fun y ↦ y.coeff n) hz

@[simp]
theorem map_id (h : I ≤ I.comap (RingHom.id R)) :
    map (P := Q) (Q := Q) (RingHom.id R) h = RingHom.id T := by
  apply RingHom.ext
  intro x
  apply ext_mk_coeff
  intro n
  rw [mk_coeff_map, RingHom.id_apply, RingHom.id_apply]

variable {U : Type*} [CommRing U] {K : Ideal U} {A : U[X]} [CharP (U ⧸ K) p]
  [IsAdicComplete K U] [Fact (A.map (Ideal.Quotient.mk K) = X ^ (p ^ f))]

theorem map_comp (g : R →+* S) (h : S →+* U) (hg : I ≤ J.comap g)
    (hh : J ≤ K.comap h) :
    map (Q := Q) (P := A) (h.comp g)
        ((hg.trans (Ideal.comap_mono (f := g) hh)).trans (Ideal.comap_comap g h).le) =
      (map (f := f) (Q := P) (P := A) h hh).comp (map (Q := Q) (P := P) g hg) := by
  apply RingHom.ext
  intro x
  apply ext_mk_coeff
  intro n
  rw [mk_coeff_map, RingHom.comp_apply, RingHom.comp_apply, mk_coeff_map]
  simpa only [Ideal.quotientMap_mk] using
    (congrArg (Ideal.quotientMap K h hh) (mk_coeff_map (P := P) g hg x n)).symm

end Map

section ChangePolynomial

variable {P : R[X]} [Fact (P.map (Ideal.Quotient.mk I) = X ^ (p ^ f))]

/-- Two polynomial lifts of the same Frobenius power give canonically isomorphic pretilts,
by preserving their reduced coordinates. -/
noncomputable def changePolynomial : T ≃+* TwistedPreTilt I p f P :=
  perfectionEquiv.trans perfectionEquiv.symm

@[simp]
theorem mk_coeff_changePolynomial (x : T) (n : ℕ) :
    res ((changePolynomial x : TwistedPreTilt I p f P).coeff n) = res (x.coeff n) := by
  simp [changePolynomial]

end ChangePolynomial

section Algebra

variable {k : Type*} [CommSemiring k] [CharP k p] [PerfectRing k p] [Algebra k (R ⧸ I)]

/-- A perfect coefficient algebra acts through the caller's scalar map to the residue ring. -/
noncomputable instance : Algebra k T :=
  (perfectionEquiv.symm.toRingHom.comp
    (Perfection.lift p k (R ⧸ I) (algebraMap k (R ⧸ I)))).toAlgebra

/-- The reduced scalar coordinates are the images of inverse iterates of Frobenius on the
coefficient algebra. -/
theorem mk_coeff_algebraMap (a : k) (n : ℕ) :
    res ((algebraMap k T a).coeff n) =
      algebraMap k (R ⧸ I) ((iterateFrobeniusEquiv k p (n * f)).symm a) := by
  have he : algebraMap k T a = perfectionEquiv.symm
    (Perfection.lift p k (R ⧸ I) (algebraMap k (R ⧸ I)) a) := rfl
  rw [he, mk_coeff_perfectionEquiv_symm, Perfection.coeff_lift_apply]

variable {S : Type*} [CommRing S] {J : Ideal S} {P : S[X]} [CharP (S ⧸ J) p]
  [IsAdicComplete J S] [Fact (P.map (Ideal.Quotient.mk J) = X ^ (p ^ f))] [Algebra k (S ⧸ J)]

/-- If the induced residue map preserves the coefficient algebra, the induced map of twisted
pretilts is an algebra homomorphism. -/
noncomputable def mapₐ (g : R →+* S) (hg : I ≤ J.comap g)
    (h : ∀ a : k, Ideal.quotientMap J g hg (algebraMap k (R ⧸ I) a) = algebraMap k (S ⧸ J) a) :
    T →ₐ[k] TwistedPreTilt J p f P where
  toRingHom := map g hg
  commutes' a := ext_mk_coeff fun n ↦ by
    rw [RingHom.toFun_eq_coe, mk_coeff_map, mk_coeff_algebraMap]
    rw [← Ideal.quotientMap_mk (f := g) (H := hg), mk_coeff_algebraMap, h]

@[simp]
theorem mapₐ_apply (g : R →+* S) (hg : I ≤ J.comap g)
    (h : ∀ a : k, Ideal.quotientMap J g hg (algebraMap k (R ⧸ I) a) = algebraMap k (S ⧸ J) a)
    (x : T) : mapₐ (P := P) g hg h x = map (P := P) g hg x :=
  (rfl)

end Algebra

/-- If the polynomial fixes zero, the zero of the twisted pretilt is the zero sequence. -/
@[simp]
theorem coeff_zero (hQ₀ : Q.eval 0 = 0) (n : ℕ) : (0 : T).coeff n = 0 := by
  let z : T := ⟨fun _ ↦ 0, fun _ ↦ hQ₀⟩
  have hz : (0 : T) = z := ext_mk_coeff fun m ↦ by
    rw [← coeff_perfectionEquiv (0 : T), map_zero, map_zero]
    exact (map_zero res).symm
  exact congrArg (fun y ↦ y.coeff n) hz

end Ring

section Monomial

variable [Fact p.Prime] [Fact (f ≠ 0)] [CharP (R ⧸ I) p] [IsAdicComplete I R]

local instance : Fact (((X : R[X]) ^ (p ^ f)).map res = X ^ (p ^ f)) := ⟨by simp⟩

/-- For the power polynomial, the zeroth lifted coordinate is Mathlib's multiplicative
Teichmüller lift from the perfection of the residue ring. -/
theorem coeff_zero_X_pow (x : TwistedPreTilt I p f ((X : R[X]) ^ (p ^ f))) :
    x.coeff 0 = Perfection.teichmuller₀ p I (perfectionEquiv x) := by
  let e := Perfection.quotientMulEquiv p I
  let y : Perfection R p := e.symm (perfectionEquiv x)
  let w : Perfection R (p ^ f) := Perfection.powIndexEquiv (Fact.out : f ≠ 0) y
  let z : TwistedPreTilt I p f ((X : R[X]) ^ (p ^ f)) :=
    ⟨fun n ↦ Perfection.coeffMonoidHom R (p ^ f) n w, fun n ↦ by
      simpa only [eval_pow, eval_X] using Perfection.coeffMonoidHom_pow_p' w n⟩
  have hy : e y = perfectionEquiv x := e.apply_symm_apply _
  have hz : x = z := ext_mk_coeff fun n ↦ by
    calc
      res (x.coeff n) = Perfection.coeff (R ⧸ I) p (n * f) (perfectionEquiv x) :=
        (coeff_perfectionEquiv x n).symm
      _ = res (Perfection.coeffMonoidHom R p (n * f) y) := by
        rw [← hy]
        exact Perfection.coeff_quotientMulEquiv y (n * f)
      _ = res (z.coeff n) :=
        congrArg res (Perfection.coeffMonoidHom_powIndexEquiv (Fact.out : f ≠ 0) y n).symm
  calc
    x.coeff 0 = z.coeff 0 := congrArg (fun w ↦ w.coeff 0) hz
    _ = Perfection.coeffMonoidHom R p 0 y := by
      simpa only [Nat.zero_mul] using
        Perfection.coeffMonoidHom_powIndexEquiv (Fact.out : f ≠ 0) y 0
    _ = _ := Perfection.coeff_zero_symm_quotientMulEquiv _

end Monomial

end TwistedPreTilt

end TauCeti
