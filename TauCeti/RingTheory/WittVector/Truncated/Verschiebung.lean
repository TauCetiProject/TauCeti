/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import TauCeti.Algebra.CharP.Frobenius.PowRingHom
public import TauCeti.RingTheory.WittVector.Truncated.Frobenius

import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
import Mathlib.RingTheory.WittVector.Identities
import TauCeti.Algebra.CharP.Lemmas
import TauCeti.RingTheory.WittVector.Frobenius.Basic

/-!
# Verschiebung on truncated Witt vectors

The additive Verschiebung inserts a zero at the start of the coordinate list,
taking length `n` to length `n + 1`. Repeated Verschiebung identifies the kernel
of restriction with the additive group of the discarded Witt coordinates.
Products and powers of Verschiebungen satisfy `V x * V y = p V (x y)` and
`(V x) ^ (k + 1) = p ^ k V (x ^ (k + 1))`, the identities behind the canonical divided powers
on the Verschiebung ideal.

If `p = 0` in `R`, powers of a Verschiebung image are divisible by powers of `p`, so for `n ≠ 0` the
kernel of the zeroth coordinate `W_n(R) → R` consists of nilpotent elements and `W_n(R) → R` induces
a homeomorphism of spectra (`TruncatedWittVector.isHomeomorph_comap_constantCoeff`).

## References

* Langer and Zink, *De Rham–Witt cohomology for a proper and smooth morphism*,
  Introduction and §1.2.
-/

public section

namespace TruncatedWittVector

variable {p : ℕ} [Fact p.Prime] {R S : Type*} [CommRing R] [CommRing S]

/-- The length-increasing Witt Verschiebung `W_n(R) → W_(n+1)(R)`. -/
noncomputable def verschiebung (n : ℕ) :
    TruncatedWittVector p n R →+ TruncatedWittVector p (n + 1) R :=
  (WittVector.truncate n).toAddMonoidHom.liftOfRightInverse out (fun x ↦ by
    -- Use the ring homomorphism's coordinate formula on the underlying additive map.
    change WittVector.truncate n x.out = x
    exact truncateFun_out x)
    ⟨(WittVector.truncate (n + 1)).toAddMonoidHom.comp WittVector.verschiebung, by
      intro x hx
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply]
      -- Both additive maps are the underlying maps of the full Witt truncations.
      change WittVector.truncate n x = 0 at hx
      change WittVector.truncate (n + 1) (WittVector.verschiebung x) = 0
      rw [← RingHom.mem_ker, WittVector.mem_ker_truncate] at hx ⊢
      intro i hi
      cases i with
      | zero => exact WittVector.verschiebung_coeff_zero x
      | succ i =>
        rw [WittVector.verschiebung_coeff_succ]
        exact hx i (Nat.lt_of_succ_lt_succ hi)⟩

/-- Finite Verschiebung agrees with full Witt Verschiebung on a truncated vector. -/
@[simp]
theorem verschiebung_wittVector_truncate (n : ℕ) (x : WittVector p R) :
    verschiebung n (WittVector.truncate n x) =
      WittVector.truncate (n + 1) (WittVector.verschiebung x) :=
  AddMonoidHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The initial coordinate of a Verschiebung is zero. -/
@[simp]
theorem verschiebung_coeff_zero (n : ℕ) (x : TruncatedWittVector p n R) :
    (verschiebung n x).coeff 0 = 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [verschiebung_wittVector_truncate, WittVector.coeff_truncate, Fin.val_zero,
    WittVector.verschiebung_coeff_zero]

/-- Verschiebung shifts every input coordinate one place to the right. -/
@[simp]
theorem verschiebung_coeff_succ (n : ℕ) (x : TruncatedWittVector p n R) (i : Fin n) :
    (verschiebung n x).coeff i.succ = x.coeff i := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [verschiebung_wittVector_truncate, WittVector.coeff_truncate, Fin.val_succ,
    WittVector.verschiebung_coeff_succ]

/-- Coordinate one of a Verschiebung is the initial input coordinate. -/
@[simp]
theorem verschiebung_coeff_one (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    (verschiebung (n + 1) x).coeff 1 = x.coeff 0 := by
  rw [← Fin.succ_zero_eq_one, verschiebung_coeff_succ]

/-- Verschiebung shifts the ghost components and multiplies them by `p`. -/
@[simp]
theorem ghostComponent_succ_verschiebung (n : ℕ) (x : TruncatedWittVector p n R) (i : Fin n) :
    ghostComponent i.succ (verschiebung n x) = p * ghostComponent i x := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [verschiebung_wittVector_truncate, ghostComponent_wittVector_truncate,
    Fin.val_succ, WittVector.ghostComponent_verschiebung]

/-- Finite Witt Verschiebung commutes with changing the coefficient ring. -/
@[simp]
theorem map_verschiebung (n : ℕ) (f : R →+* S) (x : TruncatedWittVector p n R) :
    map (n + 1) f (verschiebung n x) = verschiebung n (map n f x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [verschiebung_wittVector_truncate, map_wittVector_truncate, WittVector.map_verschiebung]

/-- Restricting the output of Verschiebung agrees with restricting its input. -/
@[simp]
theorem truncate_verschiebung {n m : ℕ} (h : n + 1 ≤ m + 1) (x : TruncatedWittVector p m R) :
    truncate h (verschiebung m x) = verschiebung n (truncate (Nat.le_of_succ_le_succ h) x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p m R x
  simp only [verschiebung_wittVector_truncate, truncate_wittVector_truncate]

/-- The finite Witt projection formula for Verschiebung along Frobenius. -/
theorem verschiebung_mul_frobenius (n : ℕ) (x : TruncatedWittVector p n R)
    (y : TruncatedWittVector p (n + 1) R) :
    verschiebung n (x * frobenius n y) = verschiebung n x * y := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p (n + 1) R y
  simp only [frobenius_wittVector_truncate, ← map_mul, verschiebung_wittVector_truncate,
    WittVector.verschiebung_mul_frobenius]

/-- Verschiebung is linear when scalars on the source act through Witt Frobenius. -/
noncomputable def verschiebungLinear {B : Type*} [CommSemiring B] {n : ℕ}
    (f : B →+* TruncatedWittVector p (n + 1) R) :
    letI := f.toAlgebra
    letI := ((frobenius n).comp f).toAlgebra
    TruncatedWittVector p n R →ₗ[B] TruncatedWittVector p (n + 1) R := by
  letI := f.toAlgebra
  letI := ((frobenius n).comp f).toAlgebra
  exact
    { toFun := verschiebung n
      map_add' := map_add _
      map_smul' := fun b x => by
        simp only [Algebra.smul_def, RingHom.algebraMap_toAlgebra, RingHom.comp_apply,
          RingHom.id_apply]
        rw [mul_comm, verschiebung_mul_frobenius, mul_comm] }

/-- The underlying function of the linear Verschiebung is Verschiebung. -/
@[simp]
theorem verschiebungLinear_apply {B : Type*} [CommSemiring B] {n : ℕ}
    (f : B →+* TruncatedWittVector p (n + 1) R)
    (x : TruncatedWittVector p n R) : verschiebungLinear f x = verschiebung n x := (rfl)

/-- The composite of Verschiebung followed by Frobenius is multiplication by `p`. -/
@[simp]
theorem frobenius_verschiebung (n : ℕ) (x : TruncatedWittVector p n R) :
    frobenius n (verschiebung n x) = x * p := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [verschiebung_wittVector_truncate, frobenius_wittVector_truncate,
    WittVector.frobenius_verschiebung, map_mul, map_natCast]

/-- The product of two finite Verschiebungen satisfies `V(x) * V(y) = p * V(x * y)`. -/
theorem verschiebung_mul_verschiebung (n : ℕ) (x y : TruncatedWittVector p n R) :
    verschiebung n x * verschiebung n y = p * verschiebung n (x * y) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective p n R y
  simp only [← map_mul, verschiebung_wittVector_truncate,
    WittVector.verschiebung_mul_verschiebung, map_mul _ (p : WittVector p R), map_natCast]

/-- Powers of a finite Verschiebung satisfy `V(x)^(k + 1) = p^k * V(x^(k + 1))`. -/
theorem verschiebung_pow_succ (n : ℕ) (x : TruncatedWittVector p n R) (k : ℕ) :
    verschiebung n x ^ (k + 1) = p ^ k * verschiebung n (x ^ (k + 1)) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [verschiebung_wittVector_truncate, ← map_pow (WittVector.truncate (n + 1)),
    WittVector.verschiebung_pow_succ, map_mul, map_pow, map_natCast,
    ← map_pow (WittVector.truncate n), verschiebung_wittVector_truncate]

/-- The composite of Frobenius followed by Verschiebung is multiplication by `V(1)`. -/
theorem verschiebung_frobenius_eq_verschiebung_one_mul (n : ℕ)
    (x : TruncatedWittVector p (n + 1) R) :
    verschiebung n (frobenius n x) = verschiebung n 1 * x := by
  simpa only [one_mul] using verschiebung_mul_frobenius n 1 x

/-- In characteristic `p`, Frobenius followed by Verschiebung is multiplication by `p`. -/
theorem verschiebung_frobenius [CharP R p] (n : ℕ) (x : TruncatedWittVector p (n + 1) R) :
    verschiebung n (frobenius n x) = x * p := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p (n + 1) R x
  simp only [frobenius_wittVector_truncate, verschiebung_wittVector_truncate,
    WittVector.verschiebung_frobenius, map_mul, map_natCast]

/-- If `p = 0` in `R`, then the Verschiebung of the coordinatewise `p`-th power of `x`, cut off at
the length of `x`, is `p * x`. This is the version of
`TruncatedWittVector.verschiebung_frobenius` with a Frobenius that preserves the length. -/
theorem truncate_verschiebung_map_powRingHom (h : (p : R) = 0) (n : ℕ)
    (x : TruncatedWittVector p n R) :
    truncate n.le_succ (verschiebung n (map n (TauCeti.powRingHom R p h) x)) = p * x := by
  rcases TauCeti.subsingleton_or_charP_of_natCast_eq_zero Fact.out h with _ | _
  · exact Subsingleton.elim _ _
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [TauCeti.powRingHom_eq_frobenius, map_frobenius_wittVector_truncate,
    verschiebung_wittVector_truncate, WittVector.verschiebung_frobenius,
    truncate_wittVector_truncate, map_mul, map_natCast, mul_comm]

/-- The additive map which shifts Witt coordinates up by `k` positions. -/
noncomputable def iterateVerschiebung (n : ℕ) :
    (k : ℕ) → TruncatedWittVector p n R →+ TruncatedWittVector p (n + k) R
  | 0 => AddMonoidHom.id _
  | k + 1 => (verschiebung (n + k)).comp (iterateVerschiebung n k)

/-- Zero iterations of Verschiebung give the identity. -/
@[simp]
theorem iterateVerschiebung_zero (n : ℕ) :
    iterateVerschiebung (p := p) (R := R) n 0 = AddMonoidHom.id _ := (rfl)

/-- One more iteration applies Verschiebung at the current length. -/
theorem iterateVerschiebung_succ (n k : ℕ) :
    iterateVerschiebung (p := p) (R := R) n (k + 1) =
      (verschiebung (n + k)).comp (iterateVerschiebung n k) := (rfl)

/-- Iterating finite Verschiebung agrees with truncating the full iterate. -/
@[simp]
theorem iterateVerschiebung_wittVector_truncate (n k : ℕ) (x : WittVector p R) :
    iterateVerschiebung n k (WittVector.truncate n x) =
      WittVector.truncate (n + k) ((WittVector.verschiebung^[k]) x) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterateVerschiebung_succ, AddMonoidHom.comp_apply, ih, verschiebung_wittVector_truncate,
      Function.iterate_succ_apply']
    -- Both `n + k + 1` and `n + (k + 1)` reduce to `Nat.succ (n + k)`.
    rfl

/-- Iterated finite Verschiebung commutes with changing the coefficient ring. -/
@[simp]
theorem map_iterateVerschiebung (n k : ℕ) (f : R →+* S) (x : TruncatedWittVector p n R) :
    map (n + k) f (iterateVerschiebung n k x) = iterateVerschiebung n k (map n f x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [iterateVerschiebung_wittVector_truncate, map_wittVector_truncate,
    WittVector.map_iterate_verschiebung]

/-- Restricting the output of an iterated Verschiebung agrees with restricting its input. -/
@[simp]
theorem truncate_iterateVerschiebung {m n : ℕ} (k : ℕ) (h : m + k ≤ n + k)
    (x : TruncatedWittVector p n R) :
    truncate h (iterateVerschiebung n k x) =
      iterateVerschiebung m k (truncate (Nat.le_of_add_le_add_right h) x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simp only [iterateVerschiebung_wittVector_truncate, truncate_wittVector_truncate]

/-- An iterated Verschiebung vanishes on each of the inserted coordinates. -/
theorem iterateVerschiebung_coeff_of_lt (n k : ℕ) (x : TruncatedWittVector p n R)
    (i : Fin (n + k)) (hi : i.val < k) : (iterateVerschiebung n k x).coeff i = 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  rw [iterateVerschiebung_wittVector_truncate, WittVector.coeff_truncate]
  exact WittVector.iterate_verschiebung_coeff_eq_zero x hi

/-- Reading a shifted coordinate of the iterated Verschiebung recovers the input. -/
@[simp]
theorem iterateVerschiebung_coeff_addNat (n k : ℕ) (x : TruncatedWittVector p n R) (i : Fin n) :
    (iterateVerschiebung n k x).coeff (i.addNat k) = x.coeff i := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
  simpa only [iterateVerschiebung_wittVector_truncate, WittVector.coeff_truncate,
    Fin.val_addNat, Nat.add_comm] using WittVector.iterate_verschiebung_coeff x k i.val

/-- Every iterated Verschiebung is injective, including over rings with `p`-torsion. -/
theorem iterateVerschiebung_injective (n k : ℕ) :
    Function.Injective (iterateVerschiebung (p := p) (R := R) n k) := by
  intro x y h
  ext i
  simpa only [iterateVerschiebung_coeff_addNat] using
    congrArg (fun z : TruncatedWittVector p (n + k) R ↦ z.coeff (i.addNat k)) h

/-- The finite Witt Verschiebung is injective. -/
theorem verschiebung_injective (n : ℕ) :
    Function.Injective (verschiebung (p := p) (R := R) n) := by
  intro x y h
  ext i
  simpa only [verschiebung_coeff_succ] using
    congrArg (fun z : TruncatedWittVector p (n + 1) R ↦ z.coeff i.succ) h

/-- The kernel of restriction to length `k` is the image of the `k`-fold Verschiebung. -/
theorem ker_truncate_eq_range_iterateVerschiebung (n k : ℕ) :
    (RingHom.ker (truncate (p := p) (R := R) (Nat.le_add_left k n)) :
      Set (TruncatedWittVector p (n + k) R)) = Set.range (iterateVerschiebung n k) := by
  ext x
  rw [SetLike.mem_coe, RingHom.mem_ker, Set.mem_range]
  constructor
  · intro hx
    refine ⟨mk p (fun i ↦ x.coeff (i.addNat k)), ?_⟩
    ext i
    by_cases hi : i.val < k
    · have hxi := congrArg (fun y : TruncatedWittVector p k R ↦ y.coeff ⟨i.val, hi⟩) hx
      rw [iterateVerschiebung_coeff_of_lt _ _ _ _ hi]
      have hj : Fin.castLE (Nat.le_add_left k n) ⟨i.val, hi⟩ = i := Fin.ext rfl
      simpa only [coeff_truncate, coeff_zero, hj] using hxi.symm
    · let j : Fin n := ⟨i.val - k, by omega⟩
      have hj : j.addNat k = i := Fin.ext (by simp only [Fin.val_addNat, j]; omega)
      rw [← hj, iterateVerschiebung_coeff_addNat, coeff_mk]
  · rintro ⟨y, rfl⟩
    ext i
    simp only [coeff_truncate, coeff_zero]
    exact iterateVerschiebung_coeff_of_lt n k y _ i.isLt

/-- A Witt vector of length `n + 1` is a Verschiebung exactly when its initial coordinate is
zero. -/
theorem coeff_zero_eq_zero_iff_exists_verschiebung {n : ℕ} {x : TruncatedWittVector p (n + 1) R} :
    x.coeff 0 = 0 ↔ ∃ y, verschiebung n y = x := by
  have h := Set.ext_iff.mp (ker_truncate_eq_range_iterateVerschiebung (p := p) (R := R) n 1) x
  rw [SetLike.mem_coe, RingHom.mem_ker, Set.mem_range, iterateVerschiebung_succ,
    iterateVerschiebung_zero, AddMonoidHom.comp_id] at h
  have h₀ : (truncate (Nat.le_add_left 1 n) x).coeff 0 = x.coeff 0 := by
    rw [coeff_truncate, Fin.castLE_zero]
  rw [← h₀]
  -- The length `n + 0` in `h` reduces to `n`.
  refine Iff.trans ⟨fun hx ↦ ext fun i ↦ ?_, fun hx ↦ ?_⟩ h
  · rw [Subsingleton.elim i 0, hx, coeff_zero]
  · rw [hx, coeff_zero]

/-- For a ring `R` with `p = 0` and `n ≠ 0`, the zeroth coordinate `W_n(R) → R` induces a
homeomorphism of spectra: it is surjective, and its kernel consists of nilpotent elements since
`V(y) ^ (n + 1) = p ^ n * V(y ^ (n + 1))`. The ring `R` need not be perfect. -/
theorem isHomeomorph_comap_constantCoeff {n : ℕ} [NeZero n] (hR : (p : R) = 0) :
    IsHomeomorph (PrimeSpectrum.comap (constantCoeff : TruncatedWittVector p n R →+* R)) := by
  refine PrimeSpectrum.isHomeomorph_comap _ (fun x ↦ ⟨1, one_pos, ?_⟩) fun x hx ↦ ?_
  · simpa using constantCoeff_surjective (p := p) (n := n) x
  · obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n R x
    rw [RingHom.mem_ker, constantCoeff_wittVector_truncate] at hx
    obtain ⟨y, rfl⟩ : ∃ y, x = WittVector.verschiebung y :=
      ⟨_, WittVector.eq_iterate_verschiebung (n := 1) fun i hi ↦ by rwa [Nat.lt_one_iff.1 hi]⟩
    refine mem_nilradical.2 ⟨n + 1, ?_⟩
    rw [← map_pow, WittVector.verschiebung_pow_succ, map_mul, map_pow, map_natCast,
      natCast_pow_eq_zero hR, zero_mul]

end TruncatedWittVector
