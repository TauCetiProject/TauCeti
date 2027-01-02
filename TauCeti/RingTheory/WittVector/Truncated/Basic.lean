/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Quotient
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.RingTheory.WittVector.Compare
public import Mathlib.RingTheory.WittVector.Complete
public import TauCeti.RingTheory.DeltaRing.Basic
public import TauCeti.RingTheory.TowerLimit
public import TauCeti.RingTheory.WittVector.Truncated.Ghost

import Mathlib.RingTheory.WittVector.InitTail
import TauCeti.RingTheory.Jacobson.Associated
import TauCeti.RingTheory.WittVector.Defs
import TauCeti.RingTheory.WittVector.MapEquiv
import TauCeti.RingTheory.WittVector.Units

/-!
# Coefficient maps, reduction modulo `p` and length-two Witt arithmetic

A ring homomorphism `f : A →+* B` induces a ring homomorphism `W_n(A) →+* W_n(B)` acting on Witt
coordinates and ghost components by `f`, compatibly with truncation from `W(A)`. For `A` of
characteristic `p` the Witt-vector Frobenius of `W_n(A)` is
`TruncatedWittVector.map n (frobenius A p)`
(`TruncatedWittVector.map_frobenius_wittVector_truncate`), and for perfect `A` it is the
automorphism `TruncatedWittVector.mapEquiv n (frobeniusEquiv A p)`. For `A` of exponential
characteristic `p`, a ring endomorphism of `A` raising the coordinates of a truncated Witt vector
to their `p ^ m`-th powers acts on it as the iterated Frobenius
(`TruncatedWittVector.map_mk_eq_map_iterateFrobenius`). The functor `W_n` commutes with arbitrary
products (`TruncatedWittVector.bijective_pi_map_evalRingHom`). The ring `W(A)` is the limit of the
tower of its truncations `W_n(A)` (`WittVector.isRingTowerLimit_truncate`).

For `n ≠ 0` the zeroth coordinate is a ring homomorphism `W_n(A) →+* A`. When `A` has
characteristic `p`, a truncated Witt vector is a unit exactly when its zeroth coordinate is
(`TruncatedWittVector.isUnit_iff_isUnit_coeff_zero`), the ring `W_n(A)` has characteristic `p ^ n`,
and when moreover `A` is perfect,
the kernel of the zeroth coordinate is the ideal `(p)`, so that `W_n(A) ⧸ (p) ≃+* A`. These are the
truncated analogues of `WittVector.ker_constantCoeff` and `WittVector.quotientPEquiv`. For such `A`
the kernel of the truncation `W(A) →+* W_n(A)` is `(p ^ n)` (`WittVector.ker_truncate`), so
`W(A) ⧸ (p ^ n) ≃+* W_n(A)` (`WittVector.quotientPPowEquiv`), and an element of `W_h(A)` is `p ^ n`
times a unit, for `n < h`, exactly when its coordinates below `n` vanish and its `n`-th coordinate
is a unit (`TruncatedWittVector.associated_p_pow_iff`). If only `p = 0` in `A`, so that `A` may be
the zero ring, then still `p ^ n = 0` in `W_n(A)` (`TruncatedWittVector.natCast_pow_eq_zero`), and
for perfect `A` the elements of `W(A)` with zero truncation are those of `p ^ n W(A)`
(`WittVector.truncate_eq_zero_iff_mem_pow_smul_top`).

For a subring `S` of `A`, the Witt vectors over `A` whose first `n` coordinates lie in `S` form the
subring `WittVector.coeffSubring p S n` of `W(A)`, the preimage of the image of `W_n(S)`.

The truncation makes `W_n(A)` an algebra over `W(A)`, by the scoped instance
`TruncatedWittVector.truncateAlgebra`.

The length-two Witt ring has ghost components `x₀` and `x₀ ^ p + p * x₁`. The second coordinate
of a sum is the sum of the two second coordinates plus the integral δ-ring correction polynomial
evaluated at the zeroth coordinates.
The coordinate identities hold over arbitrary commutative rings, including rings with
`p`-torsion. Cancellation by `p` is used only over a universal polynomial ring over `ℤ`.

The sum formula is first proved for full Witt vectors (`WittVector.add_coeff_one`), from
Mathlib's universal Witt addition polynomial `WittVector.wittAdd p 1`. Truncation then gives the
coordinate formulas for sums and products of truncated Witt vectors of every length at least
two.

These are the length-two arithmetic formulas used in Bhatt and Scholze,
*Prisms and prismatic cohomology*, Remark 2.4; for the unit criterion see
`TruncatedWittVector.isUnit_iff_forall_isUnit_ghostComponent`.
-/

public section

noncomputable section

namespace WittVector

variable {p : ℕ} [hp : Fact p.Prime] {R : Type*} [CommRing R]

open MvPolynomial in
/-- The Witt polynomial computing the second coordinate of a sum:
`(x + y)₁ = x₁ + y₁ + C_p(x₀, y₀)`. -/
theorem wittAdd_one :
    wittAdd p 1 =
      X (0, 1) + X (1, 1) + TauCeti.DeltaRing.addCorrection p (X (0, 0)) (X (1, 0)) := by
  have h := wittStructureInt_prop p (X 0 + X 1 : MvPolynomial (Fin 2) ℤ) 1
  simp only [wittPolynomial_one, map_add, map_mul, map_pow, aeval_X, algHom_C,
    rename_X, ← wittAdd.eq_1] at h
  have hc := TauCeti.DeltaRing.natCast_mul_addCorrection (p := p)
    (X (0, 0) : MvPolynomial (Fin 2 × ℕ) ℤ) (X (1, 0))
  rw [wittAdd_zero] at h
  apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero : (p : MvPolynomial _ ℤ) ≠ 0)
  simp only [eq_intCast, Int.cast_natCast] at h
  linear_combination h - hc

/-- The second coordinate of a sum of Witt vectors is `x₁ + y₁ + C_p(x₀, y₀)`, where
`C_p = TauCeti.DeltaRing.addCorrection p` is the polynomial `(X ^ p + Y ^ p - (X + Y) ^ p) / p`. -/
theorem add_coeff_one (x y : WittVector p R) :
    (x + y).coeff 1 =
      x.coeff 1 + y.coeff 1 + TauCeti.DeltaRing.addCorrection p (x.coeff 0) (y.coeff 0) := by
  simp [add_coeff, wittAdd_one, peval, TauCeti.DeltaRing.map_addCorrection]

/-- `W(R)` is the limit of the tower `⋯ → W_2(R) → W_1(R) → W_0(R)` of its truncations. -/
theorem isRingTowerLimit_truncate :
    TauCeti.IsRingTowerLimit
      (fun n ↦ TruncatedWittVector.truncate (p := p) (R := R) n.le_succ)
      (fun n ↦ truncate (p := p) (R := R) n) where
  comp_eq n := TruncatedWittVector.truncate_comp_wittVector_truncate n.le_succ
  existsUnique x hx := by
    -- The `k`-th coordinate of a compatible family can be read off at any length above `k`.
    have hcoeff {k n : ℕ} (hk : k < n) :
        (x n).coeff ⟨k, hk⟩ = (x (k + 1)).coeff (Fin.last k) := by
      induction n, hk using Nat.le_induction with
      | base => exact congrArg (fun i ↦ (x (k + 1)).coeff i) (Fin.ext (Fin.val_last k).symm)
      | succ n hk ih =>
        rw [← ih, ← hx n, TruncatedWittVector.coeff_truncate, Fin.castLE_mk]
    refine ⟨mk p fun k ↦ (x (k + 1)).coeff (Fin.last k), fun n ↦ ?_, fun y hy ↦ ?_⟩
    · exact TruncatedWittVector.ext fun i ↦ by rw [coeff_truncate, coeff_mk, ← hcoeff i.isLt]
    · ext k
      simp [← hy (k + 1)]

end WittVector

namespace TruncatedWittVector

variable {p : ℕ} [hp : Fact p.Prime]
variable {A B C : Type*} [CommRing A] [CommRing B] [CommRing C]

/-- There is only one truncated Witt vector of length `0`. -/
instance subsingleton_zero : Subsingleton (TruncatedWittVector p 0 A) :=
  ⟨fun _ _ ↦ ext fun i ↦ i.elim0⟩

/-- Truncated Witt vectors over the zero ring form the zero ring. -/
instance [Subsingleton A] (n : ℕ) : Subsingleton (TruncatedWittVector p n A) :=
  ⟨fun _ _ ↦ ext fun _ ↦ Subsingleton.elim _ _⟩

/-- The coordinates of the lift `x.out` beyond the truncation length vanish. -/
theorem coeff_out_eq_zero_of_le {n : ℕ} (x : TruncatedWittVector p n A) {i : ℕ} (hi : n ≤ i) :
    x.out.coeff i = 0 := by
  rw [out, WittVector.coeff_mk, dite_eq_right (Nat.not_lt.mpr hi)]

/-- Truncating the lift `x.out` gives back `x`. -/
@[simp]
theorem wittVector_truncate_out {n : ℕ} (x : TruncatedWittVector p n A) :
    WittVector.truncate n x.out = x := by
  ext i
  simp

/-- A truncated Witt vector is the sum of the vector of its first `N` coordinates and the vector of
its remaining coordinates, each extended by zero. -/
theorem exists_add_eq_of_coeff {n : ℕ} (x : TruncatedWittVector p n A) (N : ℕ) :
    ∃ y z : TruncatedWittVector p n A, y + z = x ∧
      (∀ i, y.coeff i = if (i : ℕ) < N then x.coeff i else 0) ∧
      ∀ i, z.coeff i = if (i : ℕ) < N then 0 else x.coeff i := by
  refine ⟨WittVector.truncate n (WittVector.init N x.out),
    WittVector.truncate n (WittVector.tail N x.out), ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · rw [← map_add, WittVector.init_add_tail, wittVector_truncate_out]
  · simp [WittVector.init, WittVector.select]
  · simp only [WittVector.tail, WittVector.select, WittVector.coeff_truncate, coeff_out]
    split_ifs <;> first | rfl | omega

/-- The truncated Witt vectors `W_n(A)` as an algebra over `W(A)`, through the truncation map. -/
scoped instance truncateAlgebra (n : ℕ) : Algebra (WittVector p A) (TruncatedWittVector p n A) :=
  (WittVector.truncate n).toAlgebra

/-- The structure map of `W_n(A)` as an algebra over `W(A)` is the truncation. -/
@[simp]
theorem algebraMap_eq_truncate (n : ℕ) :
    algebraMap (WittVector p A) (TruncatedWittVector p n A) = WittVector.truncate n :=
  rfl

variable (p) in
/-- A truncated Witt vector of length `n` is the same as the tuple of its `n` coordinates. -/
def coeffEquiv (n : ℕ) (A : Type*) [CommRing A] : TruncatedWittVector p n A ≃ (Fin n → A) where
  toFun x i := x.coeff i
  invFun := mk p
  left_inv := mk_coeff
  right_inv x := _root_.funext (coeff_mk x)

/-- The tuple of a truncated Witt vector consists of its coordinates. -/
@[simp]
theorem coeffEquiv_apply {n : ℕ} (x : TruncatedWittVector p n A) (i : Fin n) :
    coeffEquiv p n A x i = x.coeff i :=
  (rfl)

/-- The truncated Witt vector of a tuple has the entries of the tuple as coordinates. -/
@[simp]
theorem coeff_coeffEquiv_symm {n : ℕ} (x : Fin n → A) (i : Fin n) :
    ((coeffEquiv p n A).symm x).coeff i = x i :=
  coeff_mk x i

/-- Change the coefficient ring of a truncated Witt vector. -/
def map (n : ℕ) (f : A →+* B) :
    TruncatedWittVector p n A →+* TruncatedWittVector p n B :=
  RingHom.liftOfRightInverse (WittVector.truncate n) out truncateFun_out
    ⟨(WittVector.truncate n).comp (WittVector.map f), by
      intro x hx
      rw [RingHom.mem_ker, RingHom.comp_apply, ← RingHom.mem_ker,
        WittVector.mem_ker_truncate]
      intro i hi
      rw [WittVector.map_coeff, (WittVector.mem_ker_truncate n x).mp hx i hi, map_zero]⟩

/-- Coefficient change commutes with truncation from full Witt vectors. -/
@[simp]
theorem map_wittVector_truncate (n : ℕ) (f : A →+* B) (x : WittVector p A) :
    map n f (WittVector.truncate n x) = WittVector.truncate n (WittVector.map f x) :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- Coefficient change commutes with the structure maps of `W_n(A)` as an algebra over `W(A)`. -/
theorem map_comp_algebraMap (n : ℕ) (f : A →+* B) :
    (map n f).comp (algebraMap (WittVector p A) (TruncatedWittVector p n A)) =
      (algebraMap (WittVector p B) (TruncatedWittVector p n B)).comp (WittVector.map f) :=
  RingHom.ext fun x ↦ by simp

/-- Coefficient change applies the coefficient homomorphism in every coordinate. -/
@[simp]
theorem map_coeff (n : ℕ) (f : A →+* B) (x : TruncatedWittVector p n A) (i : Fin n) :
    (map n f x).coeff i = f (x.coeff i) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) n A x
  simp only [map_wittVector_truncate, WittVector.coeff_truncate, WittVector.map_coeff]

/-- The Witt coordinates of the determinant of the image of a matrix under coefficient change are
the images of those of its determinant. -/
@[simp]
theorem coeff_det_map {ι : Type*} [Fintype ι] [DecidableEq ι] (n : ℕ) (f : A →+* B)
    (M : Matrix ι ι (TruncatedWittVector p n A)) (i : Fin n) :
    (M.map (map n f)).det.coeff i = f (M.det.coeff i) := by
  rw [← RingHom.mapMatrix_apply, ← RingHom.map_det, map_coeff]

/-- The lift `x ↦ x.out` of truncated Witt vectors is natural in the coefficient ring. -/
@[simp]
theorem out_map (n : ℕ) (f : A →+* B) (x : TruncatedWittVector p n A) :
    (map n f x).out = WittVector.map f x.out := by
  ext i
  rcases lt_or_ge i n with hi | hi
  · lift i to Fin n using hi
    rw [WittVector.map_coeff, coeff_out, coeff_out, map_coeff]
  · rw [WittVector.map_coeff, coeff_out_eq_zero_of_le _ hi, coeff_out_eq_zero_of_le _ hi, map_zero]

/-- Changing the coefficient ring applies the coefficient homomorphism to each ghost component. -/
@[simp]
theorem ghostComponent_map {n : ℕ} (f : A →+* B) (i : Fin n) (x : TruncatedWittVector p n A) :
    ghostComponent i (map n f x) = f (ghostComponent i x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n A x
  rw [map_wittVector_truncate, ghostComponent_wittVector_truncate,
    ghostComponent_wittVector_truncate, WittVector.ghostComponent_map]

/-- Changing coefficients by the identity is the identity. -/
@[simp]
theorem map_id (n : ℕ) : map (p := p) n (RingHom.id A) = RingHom.id _ := by
  ext x i
  simp only [map_coeff, RingHom.id_apply]

/-- Coefficient change respects composition. -/
theorem map_comp (n : ℕ) (f : A →+* B) (g : B →+* C) :
    map (p := p) n (g.comp f) = (map n g).comp (map n f) := by
  ext x i
  simp only [map_coeff, RingHom.comp_apply]

/-- **Truncated Witt vectors commute with products**: the projections identify `W_n(∏ R i)` with
`∏ W_n(R i)`, for an arbitrary family of commutative rings `R i`. -/
theorem bijective_pi_map_evalRingHom {ι : Type*} (n : ℕ) (R : ι → Type*) [∀ i, CommRing (R i)] :
    Function.Bijective (RingHom.pi fun i ↦ map (p := p) n (Pi.evalRingHom R i)) := by
  refine ⟨fun x y hxy ↦ ext fun k ↦ funext fun i ↦ ?_, fun y ↦
    ⟨mk p fun k i ↦ (y i).coeff k, funext fun i ↦ ext fun k ↦ by simp⟩⟩
  simpa using congr(($hxy i).coeff k)

/-- An `A`-algebra map `B → C` sends the truncated Witt vectors coming from `A` over `B` to the
same truncated Witt vectors over `C`; in particular an `A`-algebra automorphism of `B` fixes
them. -/
@[simp]
theorem map_map_algebraMap {F : Type*} [Algebra A B] [Algebra A C] [FunLike F B C]
    [AlgHomClass F A B C] (n : ℕ) (σ : F) (a : TruncatedWittVector p n A) :
    map n (σ : B →+* C) (map n (algebraMap A B) a) = map n (algebraMap A C) a := by
  ext i
  simp [AlgHomClass.commutes]

/-- The map of truncated Witt vectors induced by an injection is injective. -/
theorem map_injective (n : ℕ) (f : A →+* B) (hf : Function.Injective f) :
    Function.Injective (map (p := p) n f) := by
  intro x y h
  ext i
  exact hf (by simpa only [map_coeff] using congrArg (coeff i) h)

/-- The map of truncated Witt vectors induced by a surjection is surjective. -/
theorem map_surjective (n : ℕ) (f : A →+* B) (hf : Function.Surjective f) :
    Function.Surjective (map (p := p) n f) := by
  intro y
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) n B y
  obtain ⟨x, rfl⟩ := WittVector.map_surjective f hf x
  exact ⟨WittVector.truncate n x, map_wittVector_truncate n f x⟩

/-- A truncated Witt vector comes from `A` along `f : A →+* B` exactly when its coordinates do. -/
theorem mem_range_map_iff {n : ℕ} (x : TruncatedWittVector p n B) (f : A →+* B) :
    x ∈ (map n f).range ↔ ∀ i, x.coeff i ∈ f.range := by
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨y, rfl⟩ i
    exact ⟨y.coeff i, (map_coeff n f y i).symm⟩
  · choose y hy using h
    exact ⟨mk p y, by ext i; simp [hy]⟩

/-- Coefficient change commutes with truncation between finite lengths. -/
@[simp]
theorem map_truncate {m n : ℕ} (h : n ≤ m) (f : A →+* B) (x : TruncatedWittVector p m A) :
    map n f (truncate h x) = truncate h (map m f x) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) m A x
  simp only [map_wittVector_truncate, truncate_wittVector_truncate]

/-- Truncation from length `n` to length `n` is the identity. -/
@[simp]
theorem truncate_refl (n : ℕ) : truncate (le_refl n) = RingHom.id (TruncatedWittVector p n A) := by
  ext x i
  simp only [coeff_truncate, Fin.castLE_refl, RingHom.id_apply]

/-- The Witt vector Frobenius of `W(A)` descends to `TruncatedWittVector.map n (frobenius A p)` on
`W_n(A)` for `A` of characteristic `p`. -/
theorem map_frobenius_wittVector_truncate [CharP A p] (n : ℕ) (x : WittVector p A) :
    map n (frobenius A p) (WittVector.truncate n x) =
      WittVector.truncate n (WittVector.frobenius x) := by
  rw [map_wittVector_truncate, WittVector.frobenius_eq_map_frobenius]

/-- A ring endomorphism raising each coordinate of a truncated Witt vector to its `p ^ m`-th power
acts on it as the iterated Frobenius of `A`. -/
theorem map_mk_eq_map_iterateFrobenius [ExpChar A p] {n : ℕ} (m : ℕ) (ψ : A →+* A)
    (x : Fin n → A) (hx : ∀ j, ψ (x j) = x j ^ p ^ m) :
    map n ψ (mk p x) = map n (iterateFrobenius A p m) (mk p x) := by
  ext j
  simp [coeff_mk, hx, iterateFrobenius_def]

/-- The ring isomorphism of truncated Witt vectors induced by a ring isomorphism `e`, acting on
Witt coordinates by `e`. -/
def mapEquiv (n : ℕ) (e : A ≃+* B) :
    TruncatedWittVector p n A ≃+* TruncatedWittVector p n B :=
  RingEquiv.ofRingHom (map n e) (map n e.symm)
    (RingHom.ext fun x ↦ ext fun i ↦ by simp) (RingHom.ext fun x ↦ ext fun i ↦ by simp)

@[simp]
theorem mapEquiv_apply (n : ℕ) (e : A ≃+* B) (x : TruncatedWittVector p n A) :
    mapEquiv n e x = map n e x :=
  (rfl)

@[simp]
theorem mapEquiv_symm (n : ℕ) (e : A ≃+* B) :
    (mapEquiv (p := p) n e).symm = mapEquiv n e.symm :=
  (rfl)

variable (p A) in
/-- Truncated Witt vectors of length `n` over a ring of characteristic `p` have characteristic
`p ^ n`. -/
instance charP (n : ℕ) [CharP A p] :
    CharP (TruncatedWittVector p n A) (p ^ n) := by
  have : Nontrivial A := CharP.nontrivial_of_char_ne_one hp.out.ne_one
  have := charP_zmod p n
  refine charP_of_injective_ringHom (f := map n (ZMod.castHom (dvd_refl p) A)) ?_ (p ^ n)
  intro x y hxy
  ext i
  have h := congr_arg (coeff i) hxy
  rw [map_coeff, map_coeff] at h
  exact (ZMod.castHom (dvd_refl p) A).injective h

/-- If `p = 0` in `A`, possibly the zero ring, then `p ^ n = 0` in `W_n(A)`. -/
theorem natCast_pow_eq_zero (h : (p : A) = 0) (n : ℕ) :
    (p : TruncatedWittVector p n A) ^ n = 0 := by
  rcases subsingleton_or_nontrivial A with _ | _
  · exact Subsingleton.elim _ _
  · have : CharP A p := (CharP.charP_iff_prime_eq_zero hp.out).2 h
    exact_mod_cast CharP.cast_eq_zero (TruncatedWittVector p n A) (p ^ n)

section ConstantCoeff

variable {n : ℕ} [NeZero n]

/-- The zeroth Witt coordinate, as a ring homomorphism `W_n(A) →+* A` for `n ≠ 0`. In length two
it is the zeroth ghost component. -/
def constantCoeff : TruncatedWittVector p n A →+* A :=
  RingHom.liftOfRightInverse (WittVector.truncate n) out truncateFun_out
    ⟨WittVector.constantCoeff, by
      intro x hx
      exact (WittVector.mem_ker_truncate n x).mp hx 0 (Nat.pos_of_neZero n)⟩

/-- Truncation preserves the zeroth coordinate. -/
theorem constantCoeff_comp_wittVector_truncate :
    (constantCoeff (p := p) (n := n) (A := A)).comp (WittVector.truncate n) =
      WittVector.constantCoeff :=
  RingHom.liftOfRightInverse_comp _ _ _ _

/-- Truncation preserves the zeroth coordinate, applied to an element. -/
@[simp]
theorem constantCoeff_wittVector_truncate (x : WittVector p A) :
    constantCoeff (WittVector.truncate n x) = x.coeff 0 :=
  RingHom.liftOfRightInverse_comp_apply _ _ _ _ _

/-- The zeroth coordinate map reads off the zeroth Witt coordinate.
Kept as a named equation so generic ring-homomorphism laws retain their bundled form. -/
theorem constantCoeff_apply (x : TruncatedWittVector p n A) :
    constantCoeff x = x.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) n A x
  rw [constantCoeff_wittVector_truncate, WittVector.coeff_truncate, Fin.val_zero]

@[simp]
theorem constantCoeff_map (f : A →+* B) (x : TruncatedWittVector p n A) :
    constantCoeff (map n f x) = f (constantCoeff x) := by
  simp [constantCoeff_apply]

/-- Over a ring of characteristic `p`, a truncated Witt vector of nonzero length is a unit exactly
when its zeroth Witt coordinate is a unit. -/
theorem isUnit_iff_isUnit_coeff_zero [CharP A p] {x : TruncatedWittVector p n A} :
    IsUnit x ↔ IsUnit (x.coeff 0) := by
  refine ⟨fun h ↦ constantCoeff_apply x ▸ h.map constantCoeff, fun h ↦ ?_⟩
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n A x
  rw [WittVector.coeff_truncate, Fin.val_zero, ← WittVector.isUnit_iff_isUnit_coeff_zero] at h
  exact h.map _

theorem constantCoeff_surjective :
    Function.Surjective (constantCoeff : TruncatedWittVector p n A → A) := fun r ↦ by
  obtain ⟨x, rfl⟩ := WittVector.constantCoeff_surjective p r
  exact ⟨WittVector.truncate n x, constantCoeff_wittVector_truncate x⟩

variable (p A) in
/-- Witt vectors of length one are the coefficient ring: the zeroth coordinate is a ring
isomorphism `W₁(A) ≃+* A`. -/
def oneEquiv : TruncatedWittVector p 1 A ≃+* A :=
  RingEquiv.ofBijective constantCoeff
    ⟨fun x y h ↦ ext fun i ↦ by
      rwa [Subsingleton.elim i 0, ← constantCoeff_apply, ← constantCoeff_apply],
      constantCoeff_surjective⟩

@[simp]
theorem oneEquiv_apply (x : TruncatedWittVector p 1 A) : oneEquiv p A x = x.coeff 0 :=
  constantCoeff_apply x

/-- The inverse of `oneEquiv` sends `a` to the Witt vector of length one with zeroth coordinate
`a`. -/
@[simp]
theorem oneEquiv_symm_apply_coeff (a : A) : ((oneEquiv p A).symm a).coeff 0 = a := by
  rw [← oneEquiv_apply, RingEquiv.apply_symm_apply]

variable [CharP A p]

/-- For `n ≠ 0`, the reduction modulo `p` of `W_n(A)` has characteristic `p`. -/
instance charP_quotient :
    CharP (TruncatedWittVector p n A ⧸ Ideal.span {(p : TruncatedWittVector p n A)}) p := by
  have : Nontrivial (TruncatedWittVector p n A) :=
    CharP.nontrivial_of_char_ne_one (v := p ^ n) (Nat.one_lt_pow (NeZero.ne n) hp.out.one_lt).ne'
  refine CharP.quotient _ p fun hu ↦ not_isUnit_zero (M₀ := TruncatedWittVector p n A) ?_
  simpa [← Nat.cast_pow, CharP.cast_eq_zero] using hu.pow n

variable [PerfectRing A p]

/-- For a perfect ring `A` of characteristic `p`, the kernel of the zeroth coordinate of `W_n(A)`
is the ideal `(p)`. -/
theorem ker_constantCoeff :
    RingHom.ker (constantCoeff : TruncatedWittVector p n A →+* A) =
      Ideal.span {(p : TruncatedWittVector p n A)} := by
  refine le_antisymm (fun x hx ↦ ?_) (Ideal.span_le.mpr ?_)
  · obtain ⟨x, rfl⟩ := WittVector.truncate_surjective p n A x
    rw [RingHom.mem_ker, constantCoeff_wittVector_truncate,
      ← WittVector.mem_span_p_iff_coeff_zero_eq_zero] at hx
    simpa [Ideal.map_span] using Ideal.mem_map_of_mem (WittVector.truncate n) hx
  · simp

/-- For a perfect ring `A` of characteristic `p` and `n ≠ 0`, the zeroth coordinate induces an
isomorphism `W_n(A) ⧸ (p) ≃+* A`. -/
def quotientPEquiv :
    TruncatedWittVector p n A ⧸ Ideal.span {(p : TruncatedWittVector p n A)} ≃+* A :=
  (Ideal.quotEquivOfEq ker_constantCoeff.symm).trans
    (RingHom.quotientKerEquivOfSurjective constantCoeff_surjective)

@[simp]
theorem quotientPEquiv_mk (x : TruncatedWittVector p n A) :
    quotientPEquiv (Ideal.Quotient.mk _ x) = constantCoeff x := by
  simp [quotientPEquiv, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

/-- For a perfect ring `A` of characteristic `p` and `n ≠ 0`, the reduction modulo `p` of `W_n(A)`
is perfect, being isomorphic to `A`. -/
instance perfectRing_quotient :
    PerfectRing (TruncatedWittVector p n A ⧸ Ideal.span {(p : TruncatedWittVector p n A)}) p := by
  let e := (quotientPEquiv (p := p) (n := n) (A := A))
  refine ⟨?_⟩
  have h : (fun x ↦ x ^ p) = e.symm ∘ (fun y : A ↦ y ^ p) ∘ e := funext fun x ↦ by simp
  rw [h]
  exact e.symm.bijective.comp (PerfectRing.bijective_frobenius.comp e.bijective)

end ConstantCoeff

/-- The zeroth coordinate of a sum of truncated Witt vectors. -/
@[simp]
theorem add_coeff_zero {n : ℕ} (x y : TruncatedWittVector p (n + 1) A) :
    (x + y).coeff 0 = x.coeff 0 + y.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 1) A x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 1) A y
  simp only [← map_add, WittVector.coeff_truncate, Fin.val_zero, WittVector.add_coeff_zero]

/-- The zeroth coordinate of a product of truncated Witt vectors. -/
@[simp]
theorem mul_coeff_zero {n : ℕ} (x y : TruncatedWittVector p (n + 1) A) :
    (x * y).coeff 0 = x.coeff 0 * y.coeff 0 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 1) A x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 1) A y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero, WittVector.mul_coeff_zero]

/-- The zeroth coordinate of the unit truncated Witt vector is one. -/
@[simp]
theorem one_coeff_zero {n : ℕ} : (1 : TruncatedWittVector p (n + 1) A).coeff 0 = 1 := by
  rw [← map_one (WittVector.truncate (p := p) (R := A) (n + 1)), WittVector.coeff_truncate]
  exact WittVector.one_coeff_zero p A

/-- The second coordinate of the unit truncated Witt vector is zero. -/
@[simp]
theorem one_coeff_one {n : ℕ} : (1 : TruncatedWittVector p (n + 2) A).coeff 1 = 0 := by
  rw [← map_one (WittVector.truncate (p := p) (R := A) (n + 2)), WittVector.coeff_truncate]
  exact WittVector.one_coeff_eq_of_pos p A _ (by simp)

/-- The second coordinate of `x + y` is `x₁ + y₁ + TauCeti.DeltaRing.addCorrection p x₀ y₀`,
for truncated Witt vectors of every length at least two. -/
theorem add_coeff_one {n : ℕ} (x y : TruncatedWittVector p (n + 2) A) :
    (x + y).coeff 1 = x.coeff 1 + y.coeff 1 +
      TauCeti.DeltaRing.addCorrection p (x.coeff 0) (y.coeff 0) := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 2) A x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 2) A y
  simp only [← map_add, WittVector.coeff_truncate, Fin.val_zero, Fin.val_one,
    WittVector.add_coeff_one]

/-- The second multiplication coordinate over any commutative ring, for truncated Witt vectors of
every length at least two. -/
theorem mul_coeff_one {n : ℕ} (x y : TruncatedWittVector p (n + 2) A) :
    (x * y).coeff 1 = x.coeff 0 ^ p * y.coeff 1 + y.coeff 0 ^ p * x.coeff 1 +
      p * x.coeff 1 * y.coeff 1 := by
  obtain ⟨x, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 2) A x
  obtain ⟨y, rfl⟩ := WittVector.truncate_surjective (p := p) (n + 2) A y
  simp only [← map_mul, WittVector.coeff_truncate, Fin.val_zero, Fin.val_one,
    WittVector.mul_coeff_one]

end TruncatedWittVector

namespace WittVector

section CoeffSubring

variable {p : ℕ} [Fact p.Prime] {A : Type*} [CommRing A]

variable (p) in
/-- The subring of the Witt vectors over `A` whose first `n` coordinates lie in the subring `S`
of `A`. -/
def coeffSubring (S : Subring A) (n : ℕ) : Subring (WittVector p A) :=
  (TruncatedWittVector.map n S.subtype).range.comap (truncate n)

/-- The subring `coeffSubring p S n` is the preimage under truncation of the image of `W_n(S)`. -/
theorem coeffSubring_def (S : Subring A) (n : ℕ) : coeffSubring p S n =
    (TruncatedWittVector.map n S.subtype).range.comap (truncate n) :=
  (rfl)

/-- A Witt vector lies in `coeffSubring p S n` exactly when its first `n` coordinates lie in
`S`. -/
@[simp]
theorem mem_coeffSubring {S : Subring A} {n : ℕ} {x : WittVector p A} :
    x ∈ coeffSubring p S n ↔ ∀ m < n, x.coeff m ∈ S := by
  rw [coeffSubring, Subring.mem_comap, TruncatedWittVector.mem_range_map_iff, Fin.forall_iff]
  simp

end CoeffSubring

variable {p : ℕ} [hp : Fact p.Prime] {A : Type*} [CommRing A] [CharP A p] [PerfectRing A p]

/-- For a perfect ring `A` of characteristic `p`, the kernel of the truncation `W(A) →+* W_n(A)`
is the ideal `(p ^ n)`. -/
theorem ker_truncate (n : ℕ) :
    RingHom.ker (truncate (p := p) (R := A) n) = Ideal.span {(p : WittVector p A) ^ n} := by
  ext x
  rw [mem_ker_truncate, mem_span_p_pow_iff_le_coeff_eq_zero]

/-- For a perfect ring `A` of characteristic `p`, the truncation induces an isomorphism
`W(A) ⧸ (p ^ n) ≃+* W_n(A)`. -/
def quotientPPowEquiv (n : ℕ) :
    WittVector p A ⧸ Ideal.span {(p : WittVector p A) ^ n} ≃+* TruncatedWittVector p n A :=
  (Ideal.quotEquivOfEq (ker_truncate n).symm).trans
    (RingHom.quotientKerEquivOfSurjective (truncate_surjective p n A))

/-- The isomorphism `W(A) ⧸ (p ^ n) ≃+* W_n(A)` sends the class of `x` to its truncation. -/
@[simp]
theorem quotientPPowEquiv_mk (n : ℕ) (x : WittVector p A) :
    quotientPPowEquiv n (Ideal.Quotient.mk _ x) = truncate n x := by
  simp [quotientPPowEquiv, Ideal.quotEquivOfEq_mk, RingHom.quotientKerEquivOfSurjective_apply_mk]

open Pointwise in
/-- For a perfect ring `B` with `p = 0`, possibly zero, and any algebra structure on `W(B)` over a
commutative ring `S`, the elements of `W(B)` with zero truncation in `W_n(B)` are those of the
`S`-submodule `p ^ n W(B)`. -/
theorem truncate_eq_zero_iff_mem_pow_smul_top {B : Type*} [CommRing B] [PerfectRing B p]
    (h : (p : B) = 0) (S : Type*) [CommRing S] [Algebra S (WittVector p B)] {n : ℕ}
    {x : WittVector p B} :
    truncate n x = 0 ↔ x ∈ ((p : S) ^ n • ⊤ : Submodule S (WittVector p B)) := by
  rcases subsingleton_or_nontrivial B with _ | _
  · simp [Subsingleton.elim x 0]
  have : CharP B p := (CharP.charP_iff_prime_eq_zero hp.out).2 h
  rw [← RingHom.mem_ker, ker_truncate, Submodule.mem_smul_pointwise_iff_exists,
    Ideal.mem_span_singleton']
  simp [Algebra.smul_def, mul_comm]

/-- Over a perfect ring `A` of characteristic `p` and for `n < h`, a truncated Witt vector in
`W_h(A)` is `p ^ n` times a unit exactly when its first `n` Witt coordinates vanish and its `n`-th
Witt coordinate is a unit. -/
theorem _root_.TruncatedWittVector.associated_p_pow_iff {n h : ℕ} (hnh : n < h)
    {x : TruncatedWittVector p h A} : Associated ((p : TruncatedWittVector p h A) ^ n) x ↔
      (∀ m : Fin h, (m : ℕ) < n → x.coeff m = 0) ∧ IsUnit (x.coeff ⟨n, hnh⟩) := by
  obtain ⟨x, rfl⟩ := truncate_surjective p h A x
  rw [← map_natCast (truncate (p := p) h), TauCeti.associated_map_pow_iff
    (truncate_surjective p h A) (ker_truncate h).le p_mem_jacobson hnh,
    WittVector.associated_p_pow_iff]
  simp only [coeff_truncate]
  exact and_congr_left fun _ ↦ ⟨fun hx m ↦ hx m, fun hx m hm ↦ hx ⟨m, hm.trans hnh⟩ hm⟩

end WittVector
