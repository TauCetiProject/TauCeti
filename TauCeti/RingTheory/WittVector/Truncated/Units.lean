/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Jacobson.Radical
public import TauCeti.RingTheory.WittVector.Truncated.Ghost

import TauCeti.RingTheory.Jacobson.Basic
import TauCeti.RingTheory.WittVector.Truncated.Teichmuller
import TauCeti.RingTheory.WittVector.Truncated.Verschiebung

/-!
# Units in finite Witt rings via ghost components

Over any commutative ring `R`, a finite Witt vector `x : W_n(R)` is a unit if and only if all of
its ghost components are units (`TruncatedWittVector.isUnit_iff_forall_isUnit_ghostComponent`). In
particular, an integer invertible in `R` is invertible in every `W_n(R)`, and conversely when `n`
is positive, so `W_n(R)` is a `ℤ_(p)`-algebra whenever `R` is one.

A Witt vector `x : W(R)` is a unit exactly when all of its truncations are
(`WittVector.isUnit_iff_forall_isUnit_truncate`), since the inverses of the truncations are
compatible. The `n`-th ghost component of `x` is `x₀ ^ (p ^ n)` modulo `p`
(`WittVector.natCast_dvd_ghostComponent_sub_coeff_zero_pow`), so when `p` lies in the Jacobson
radical of `R`, the Witt vector `x` is a unit exactly when its zeroth coordinate `x₀` is
(`WittVector.isUnit_iff_isUnit_coeff_zero_of_natCast_mem_jacobson`). This holds for instance over
a ring complete for an ideal containing `p`; in characteristic `p` it is
`WittVector.isUnit_iff_isUnit_coeff_zero`. Some hypothesis on `p` is needed: over `ℚ`, the Witt
vector with ghost components `(1, 0, 0, …)` has zeroth coordinate `1` but is not a unit.

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Lemma 2.15 (length-two case).
* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*, §1.1.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- Over any commutative ring, a finite Witt vector is a unit if and only if every ghost component
is a unit. -/
theorem isUnit_iff_forall_isUnit_ghostComponent {n : ℕ} (x : TruncatedWittVector p n R) :
    IsUnit x ↔ ∀ i, IsUnit (ghostComponent i x) := by
  refine ⟨fun hx i ↦ hx.map (ghostComponent i), fun hx ↦ ?_⟩
  induction n with
  | zero =>
    have : Subsingleton (TruncatedWittVector p 0 R) := ⟨fun _ _ ↦ ext fun i ↦ i.elim0⟩
    exact isUnit_of_subsingleton x
  | succ n ih =>
    obtain ⟨u, hu⟩ := (hx 0).exists_right_inv
    -- The error `1 - x [u]` has zeroth coordinate `0`, so it is a Verschiebung `V w`.
    have hker : 1 - x * teichmuller p (n + 1) u ∈
        (RingHom.ker (truncate (p := p) (R := R) (Nat.le_add_left 1 n)) :
          Set (TruncatedWittVector p (n + 1) R)) := by
      rw [SetLike.mem_coe, RingHom.mem_ker]
      ext i
      rw [Subsingleton.elim i 0, ← ghostComponent_zero, ← ghostComponent_zero]
      rw [ghostComponent_zero] at hu
      simp [hu]
    rw [ker_truncate_eq_range_iterateVerschiebung] at hker
    obtain ⟨w, hw⟩ := hker
    simp only [iterateVerschiebung_succ, iterateVerschiebung_zero, AddMonoidHom.comp_apply,
      AddMonoidHom.id_apply, Nat.add_zero] at hw
    -- The ghost components of `F x` are the remaining ghost components of `x`, so `F x` is a unit.
    have hF : IsUnit (frobenius n x) :=
      ih (frobenius n x) fun i ↦ by simpa only [ghostComponent_frobenius] using hx i.succ
    obtain ⟨v, hv⟩ := hF.exists_right_inv
    refine IsUnit.of_mul_eq_one (teichmuller p (n + 1) u + verschiebung n (w * v)) ?_
    rw [mul_add, mul_comm x (verschiebung n _), ← verschiebung_mul_frobenius, mul_assoc,
      mul_comm v, hv, mul_one, hw]
    ring

/-- A natural number invertible in `R` is invertible in the finite Witt ring `W_n(R)`. -/
theorem isUnit_natCast {m : ℕ} (hm : IsUnit (m : R)) (n : ℕ) :
    IsUnit (m : TruncatedWittVector p n R) :=
  (isUnit_iff_forall_isUnit_ghostComponent _).mpr fun _ ↦ by simpa only [map_natCast] using hm

/-- A natural number is invertible in a finite Witt ring of positive length exactly when it is
invertible in the coefficient ring. -/
@[simp]
theorem isUnit_natCast_iff {m n : ℕ} :
    IsUnit (m : TruncatedWittVector p (n + 1) R) ↔ IsUnit (m : R) :=
  ⟨fun h ↦ by simpa using h.map (ghostComponent (p := p) (R := R) (0 : Fin (n + 1))),
    fun h ↦ isUnit_natCast h _⟩

end TruncatedWittVector

namespace WittVector

variable {p : ℕ} [Fact p.Prime] {R : Type*} [CommRing R]

/-- A Witt vector is a unit exactly when all of its truncations are units. -/
theorem isUnit_iff_forall_isUnit_truncate {x : WittVector p R} :
    IsUnit x ↔ ∀ n, IsUnit (truncate n x) := by
  refine ⟨fun hx n ↦ hx.map _, fun hx ↦ ?_⟩
  -- The inverses of the truncations are compatible under restriction, so their coordinates are
  -- the coordinates of a single Witt vector `y`, which is then an inverse of `x`.
  have hcompat {m n : ℕ} (h : m ≤ n) : TruncatedWittVector.truncate h ↑(hx n).unit⁻¹ =
      (↑(hx m).unit⁻¹ : TruncatedWittVector p m R) := by
    refine (Units.inv_eq_of_mul_eq_one_left ?_).symm
    rw [IsUnit.unit_spec, ← TruncatedWittVector.truncate_wittVector_truncate h x, ← map_mul,
      IsUnit.val_inv_mul, map_one]
  let y : WittVector p R :=
    mk p fun k ↦ (↑(hx (k + 1)).unit⁻¹ : TruncatedWittVector p (k + 1) R).coeff (Fin.last k)
  have hy (n : ℕ) : truncate n y = ↑(hx n).unit⁻¹ := by
    refine TruncatedWittVector.ext fun i ↦ ?_
    rw [coeff_truncate, coeff_mk, ← hcompat (Nat.succ_le_of_lt i.isLt),
      TruncatedWittVector.coeff_truncate]
    rfl
  refine IsUnit.of_mul_eq_one y (sub_eq_zero.1 ?_)
  rw [← Ideal.mem_bot, ← TruncatedWittVector.iInf_ker_truncate, Submodule.mem_iInf]
  intro n
  rw [RingHom.mem_ker, map_sub, map_mul, hy, IsUnit.mul_val_inv, map_one, sub_self]

/-- The `n`-th ghost component of a Witt vector `x` is `x₀ ^ (p ^ n)` modulo `p`. -/
theorem natCast_dvd_ghostComponent_sub_coeff_zero_pow (n : ℕ) (x : WittVector p R) :
    (p : R) ∣ ghostComponent n x - x.coeff 0 ^ p ^ n := by
  rw [ghostComponent_apply, aeval_wittPolynomial, Finset.sum_range_succ', pow_zero, one_mul,
    Nat.sub_zero, add_sub_cancel_right]
  exact Finset.dvd_sum fun i _ ↦ (dvd_pow_self _ i.succ_ne_zero).mul_right _

/-- **Units of Witt vectors.** If `p` lies in the Jacobson radical of `R`, a Witt vector over `R`
is a unit exactly when its zeroth Witt coordinate is a unit of `R`. -/
theorem isUnit_iff_isUnit_coeff_zero_of_natCast_mem_jacobson (hp : (p : R) ∈ Ring.jacobson R)
    {x : WittVector p R} : IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine ⟨fun hx ↦ by simpa using hx.map (constantCoeff (p := p) (R := R)), fun hx ↦ ?_⟩
  refine isUnit_iff_forall_isUnit_truncate.2 fun n ↦
    (TruncatedWittVector.isUnit_iff_forall_isUnit_ghostComponent _).2 fun i ↦ ?_
  obtain ⟨c, hc⟩ := natCast_dvd_ghostComponent_sub_coeff_zero_pow (p := p) i x
  rw [TruncatedWittVector.ghostComponent_wittVector_truncate, ← sub_add_cancel
    (ghostComponent i x) (x.coeff 0 ^ p ^ (i : ℕ)), hc, add_comm,
    TauCeti.Ring.isUnit_add_iff_of_mem_jacobson (Ideal.mul_mem_right c _ hp)]
  exact hx.pow _

end WittVector
