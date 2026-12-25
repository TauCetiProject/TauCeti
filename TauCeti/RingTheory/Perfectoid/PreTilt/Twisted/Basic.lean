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
import Mathlib.Algebra.CharP.Quotient
import TauCeti.LinearAlgebra.SModEq.Basic
import TauCeti.RingTheory.AdicCompletion.Pi
import TauCeti.RingTheory.Polynomial.AdicEvaluation

/-!
# Inverse limits of Frobenius-lifting polynomials

A compatible system for a polynomial `Q` has coordinates `xₙ` with `Q(xₙ₊₁) = xₙ`. If `Q`
reduces to `X^(p^f)` modulo `I` and `p^f ∈ I`, reduction identifies these systems over an
`I`-adically complete ring with the `p^f`-power systems over the residue ring. To lift a system,
lift each residue coordinate and iterate `Q`. Each iteration gains a power of `I`, giving a
unique limit for each coordinate. For positive `f`, the residue systems identify with Mathlib's
`Perfection` at `p`. When `p` is prime and the residue ring has characteristic `p`, the perfect
ring operations on the lifted systems are transported through reduction. When the residue ring is
moreover perfect, reducing the zeroth coordinate identifies the lifted systems with the residue
ring itself (`TauCeti.TwistedPreTilt.equivOfPerfectRing`).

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

/-- Reduce each coordinate modulo `I` to obtain a compatible system of `p^f`-power roots. -/
def toResidue (hQ : Q.map res = X ^ (p ^ f)) (x : T) : Perfection (R ⧸ I) (p ^ f) :=
  ⟨fun n ↦ res (x.coeff n), fun n ↦ by rw [← map_eval_of_map_eq_X_pow hQ, x.eval_coeff_succ]⟩

@[simp]
theorem coeffMonoidHom_toResidue (hQ : Q.map res = X ^ (p ^ f)) (x : T) (n : ℕ) :
    Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) n (toResidue hQ x) = res (x.coeff n) :=
  (rfl)

section Contraction

variable (hq : (↑(p ^ f : ℕ) : R) ∈ I) (hQ : Q.map (Ideal.Quotient.mk I) = X ^ (p ^ f))
include hq hQ

/-- An iterated lift of a residue coordinate approximates the corresponding compatible
coordinate modulo the next power of `I`. -/
theorem coeff_sub_iterate_eval_mem (x : T) (n m : ℕ) {a : R}
    (ha : res a = res (x.coeff (n + m))) :
    x.coeff n - (Q.eval)^[m] a ∈ I ^ (m + 1) := by
  rw [← x.iterate_eval_coeff n m]
  have h := (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp ha.symm
  exact Q.iterate_eval_sub_eval_mem_pow_succ h m
    (fun k _ ↦ derivative_eval_mem_of_map_eq_X_pow hq hQ ((Q.eval)^[k] a))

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
      rw [map_eval_of_map_eq_X_pow hQ, ha, ha]
      exact Perfection.coeffMonoidHom_pow_p' x (n + m)
    simpa only [t, Function.iterate_succ_apply, Nat.add_assoc] using
      Q.iterate_eval_sub_eval_mem_pow_succ ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mp hr) m
        (fun _ _ ↦ derivative_eval_mem_of_map_eq_X_pow hq hQ _)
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
    have he := Q.eval_sub_eval_mem_pow_succ m.succ_ne_zero
      (derivative_eval_mem_of_map_eq_X_pow hq hQ _) (hlim m (n + 1))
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
  rw [Nat.cast_pow]
  exact I.pow_mem_of_mem (Ideal.natCast_mem_of_charP_quotient p I) f
    (Nat.pos_of_ne_zero Fact.out)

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
noncomputable def equivPerfection : T ≃+* Perfection (R ⧸ I) p :=
  Equiv.ringEquiv (ringPerfectionEquiv (I := I) (p := p) (f := f) (Q := Q))

/-- The ring equivalence reduces each coordinate and recovers the omitted indices by inverse
resampling. -/
theorem equivPerfection_apply (x : T) :
    equivPerfection x = (Perfection.powIndexEquiv (Fact.out : f ≠ 0)).symm (toResidue Fact.out x) :=
  (rfl)

@[simp]
theorem coeff_equivPerfection (x : T) (n : ℕ) :
    Perfection.coeff (R ⧸ I) p (n * f) (equivPerfection x) = res (x.coeff n) := by
  calc
    _ = Perfection.coeffMonoidHom (R ⧸ I) (p ^ f) n
        (Perfection.powIndexEquiv (Fact.out : f ≠ 0) (equivPerfection x)) := by
      rw [Perfection.coeffMonoidHom_powIndexEquiv, Perfection.coeffMonoidHom_eq_coeff]
    _ = res (x.coeff n) := by
      rw [equivPerfection_apply, MulEquiv.apply_symm_apply, coeffMonoidHom_toResidue]

instance : CharP T p := charP_of_injective_ringHom
  (f := (equivPerfection : T ≃+* Perfection (R ⧸ I) p).symm.toRingHom)
  equivPerfection.symm.injective p

instance : PerfectRing T p where
  bijective_frobenius := by
    let e : T ≃+* Perfection (R ⧸ I) p := equivPerfection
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
theorem mk_coeff_equivPerfection_symm (x : Perfection (R ⧸ I) p) (n : ℕ) :
    res ((equivPerfection.symm x : T).coeff n) = Perfection.coeff (R ⧸ I) p (n * f) x := by
  rw [← coeff_equivPerfection (equivPerfection.symm x : T), RingEquiv.apply_symm_apply]

/-- Inverse reduction is computed by iterating the polynomial on lifts at increasing
coordinate indices. The congruence gives the precision at every stage. -/
theorem coeff_equivPerfection_symm_sub_iterate_eval_mem (x : Perfection (R ⧸ I) p)
    (n m : ℕ) {a : R} (ha : res a = Perfection.coeff (R ⧸ I) p ((n + m) * f) x) :
    (equivPerfection.symm x : T).coeff n - (Q.eval)^[m] a ∈ I ^ (m + 1) :=
  coeff_sub_iterate_eval_mem cast_q_mem Fact.out _ n m
    (ha.trans (mk_coeff_equivPerfection_symm x (n + m)).symm)

section PerfectRing

variable [PerfectRing (R ⧸ I) p]

/-- When the residue ring is perfect, reducing the zeroth coordinate identifies the twisted
pretilt with the residue ring. -/
noncomputable def equivOfPerfectRing : T ≃+* R ⧸ I :=
  equivPerfection.trans (PerfectionMap.id p (R ⧸ I)).equiv.symm

@[simp]
theorem equivOfPerfectRing_apply (x : T) : equivOfPerfectRing x = res (x.coeff 0) := by
  simpa [equivOfPerfectRing] using ((PerfectionMap.id p (R ⧸ I)).comp_symm_equiv _).trans
    (by simpa using coeff_equivPerfection x 0)

/-- The inverse identification lifts the inverse Frobenius iterates of a residue class: the
`n`-th coordinate reduces to its `p ^ (n * f)`-th root. -/
@[simp]
theorem mk_coeff_equivOfPerfectRing_symm (a : R ⧸ I) (n : ℕ) :
    res ((equivOfPerfectRing.symm a : T).coeff n) =
      (iterateFrobeniusEquiv (R ⧸ I) p (n * f)).symm a := by
  simp [equivOfPerfectRing, PerfectionMap.equiv_apply, Perfection.coeff_lift_apply]

end PerfectRing

section Map

variable {S : Type*} [CommRing S] {J : Ideal S} {P : S[X]} [CharP (S ⧸ J) p]
  [IsAdicComplete J S] [Fact (P.map (Ideal.Quotient.mk J) = X ^ (p ^ f))]

/-- A ring map carrying the source ideal into the target ideal acts on twisted pretilts by
applying the induced residue map. -/
noncomputable def map (g : R →+* S) (hg : I ≤ J.comap g) : T →+* TwistedPreTilt J p f P :=
  equivPerfection.symm.toRingHom.comp
    ((Perfection.map p (Ideal.quotientMap J g hg)).comp equivPerfection.toRingHom)

/-- The induced map of twisted pretilts commutes with reduction to the residue perfections. -/
@[simp]
theorem equivPerfection_map (g : R →+* S) (hg : I ≤ J.comap g) (x : T) :
    equivPerfection (map (P := P) g hg x) =
      Perfection.map p (Ideal.quotientMap J g hg) (equivPerfection x) := by
  simp only [map, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe,
    RingHom.coe_coe, RingEquiv.apply_symm_apply]

@[simp]
theorem mk_coeff_map (g : R →+* S) (hg : I ≤ J.comap g) (x : T) (n : ℕ) :
    Ideal.Quotient.mk J ((map (P := P) g hg x).coeff n) = Ideal.Quotient.mk J (g (x.coeff n)) := by
  rw [← coeff_equivPerfection (map (P := P) g hg x) n, equivPerfection_map, Perfection.coeff_map,
    coeff_equivPerfection, Ideal.quotientMap_mk]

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
  equivPerfection.trans equivPerfection.symm

/-- Changing the polynomial preserves the corresponding point of the residue perfection. -/
@[simp]
theorem equivPerfection_changePolynomial (x : T) :
    equivPerfection (changePolynomial (P := P) x) = equivPerfection x := by
  simp only [changePolynomial, RingEquiv.trans_apply, RingEquiv.apply_symm_apply]

/-- Reversing the change of polynomial exchanges the source and target polynomials. -/
theorem changePolynomial_symm : (changePolynomial (Q := Q) (P := P)).symm =
    changePolynomial (I := I) (p := p) (f := f) (Q := P) (P := Q) := by
  simp only [changePolynomial, RingEquiv.symm_trans, RingEquiv.symm_symm]

/-- Changing to the same polynomial gives the identity equivalence. -/
theorem changePolynomial_refl : changePolynomial (Q := Q) (P := Q) = RingEquiv.refl T :=
  RingEquiv.self_trans_symm _

/-- Consecutive changes of polynomial give the direct change between the endpoints. -/
theorem changePolynomial_trans {A : R[X]} [Fact (A.map res = X ^ (p ^ f))] :
    (changePolynomial (I := I) (p := p) (f := f) (Q := Q) (P := P)).trans
      (changePolynomial (Q := P) (P := A)) = changePolynomial (Q := Q) (P := A) := by
  ext x : 1
  apply equivPerfection.injective
  simp only [RingEquiv.trans_apply, equivPerfection_changePolynomial]

@[simp]
theorem mk_coeff_changePolynomial (x : T) (n : ℕ) :
    res ((changePolynomial x : TwistedPreTilt I p f P).coeff n) = res (x.coeff n) := by
  rw [← coeff_equivPerfection (changePolynomial (P := P) x), equivPerfection_changePolynomial,
    coeff_equivPerfection]

end ChangePolynomial

section Algebra

variable {k : Type*} [CommSemiring k] [CharP k p] [PerfectRing k p] [Algebra k (R ⧸ I)]

/-- A perfect coefficient algebra acts through the caller's scalar map to the residue ring. -/
noncomputable instance instAlgebra : Algebra k T :=
  (equivPerfection.symm.toRingHom.comp
    (Perfection.lift p k (R ⧸ I) (algebraMap k (R ⧸ I)))).toAlgebra

/-- The scalar map is the lift to the residue perfection followed by inverse reduction. -/
theorem algebraMap_apply (a : k) : algebraMap k T a = equivPerfection.symm
    (Perfection.lift p k (R ⧸ I) (algebraMap k (R ⧸ I)) a) := by
  rw [instAlgebra, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
    RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]

/-- The reduced scalar coordinates are the images of inverse iterates of Frobenius on the
coefficient algebra. -/
@[simp]
theorem mk_coeff_algebraMap (a : k) (n : ℕ) :
    res ((algebraMap k T a).coeff n) =
      algebraMap k (R ⧸ I) ((iterateFrobeniusEquiv k p (n * f)).symm a) := by
  rw [algebraMap_apply, mk_coeff_equivPerfection_symm, Perfection.coeff_lift_apply]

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
    rw [← coeff_equivPerfection (0 : T), map_zero, map_zero]
    exact (map_zero res).symm
  exact congrArg (fun y ↦ y.coeff n) hz

/-- If the polynomial is `X ^ (p ^ f)`, powers in the twisted pretilt are computed
coordinatewise. -/
theorem coeff_pow_of_eq_X_pow (hQ : Q = X ^ (p ^ f)) (x : T) (k n : ℕ) :
    (x ^ k).coeff n = x.coeff n ^ k := by
  have heval (a : R) : Q.eval a = a ^ p ^ f := by rw [hQ, eval_pow, eval_X]
  let z : T := ⟨fun n ↦ x.coeff n ^ k, fun n ↦ by
    rw [← x.eval_coeff_succ n, heval, heval, pow_right_comm]⟩
  have hz : x ^ k = z := ext_mk_coeff fun m ↦ by
    rw [← coeff_equivPerfection (x ^ k), map_pow, map_pow, coeff_equivPerfection, ← map_pow]
  exact congrArg (fun y ↦ y.coeff n) hz

end Ring

section Monomial

variable [Fact p.Prime] [Fact (f ≠ 0)] [CharP (R ⧸ I) p] [IsAdicComplete I R]

local instance : Fact (((X : R[X]) ^ (p ^ f)).map res = X ^ (p ^ f)) := ⟨by simp⟩

/-- For the power polynomial, the zeroth lifted coordinate is Mathlib's multiplicative
Teichmüller lift from the perfection of the residue ring. -/
theorem coeff_zero_eq_teichmuller₀ (x : TwistedPreTilt I p f ((X : R[X]) ^ (p ^ f))) :
    x.coeff 0 = Perfection.teichmuller₀ p I (equivPerfection x) := by
  let e := Perfection.quotientMulEquiv p I
  let y : Perfection R p := e.symm (equivPerfection x)
  let w : Perfection R (p ^ f) := Perfection.powIndexEquiv (Fact.out : f ≠ 0) y
  let z : TwistedPreTilt I p f ((X : R[X]) ^ (p ^ f)) :=
    ⟨fun n ↦ Perfection.coeffMonoidHom R (p ^ f) n w, fun n ↦ by
      simpa only [eval_pow, eval_X] using Perfection.coeffMonoidHom_pow_p' w n⟩
  have hy : e y = equivPerfection x := e.apply_symm_apply _
  have hz : x = z := ext_mk_coeff fun n ↦ by
    calc
      res (x.coeff n) = Perfection.coeff (R ⧸ I) p (n * f) (equivPerfection x) :=
        (coeff_equivPerfection x n).symm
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
