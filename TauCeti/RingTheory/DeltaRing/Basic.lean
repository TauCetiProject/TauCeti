/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.CharP.Lemmas
public import Mathlib.Algebra.GradedMonoid
public import Mathlib.Algebra.Ring.Regular
public import Mathlib.FieldTheory.Finite.Basic
import TauCeti.Algebra.Module.Rat
import TauCeti.Algebra.Ring.Frobenius.Lift
import TauCeti.RingTheory.Ideal.Quotient.Defs

/-!
# δ-rings

Fix a prime `p`. A `δ`-ring is a commutative ring `A` with a map `δ : A → A` such that
`δ 0 = δ 1 = 0`, `δ (x * y) = x ^ p * δ y + y ^ p * δ x + p * δ x * δ y` and
`δ (x + y) = δ x + δ y + (x ^ p + y ^ p - (x + y) ^ p) / p`. The last quotient is the integral
polynomial `DeltaRing.addCorrection p x y`, a sum over the binomial coefficients `p.choose i`
with `0 < i < p`, each divided by `p`.

The map `φ x = x ^ p + p * δ x` is a ring endomorphism lifting Frobenius modulo `p`
(`DeltaRing.frobenius`). Conversely, on a ring in which `p` is a nonzerodivisor, a ring
endomorphism lifting Frobenius modulo `p` determines a unique `δ`-structure with that Frobenius
(`DeltaRing.ofFrobeniusLift` and `DeltaRing.ext_of_frobenius`), and a ring homomorphism into
such a ring commutes with `δ` exactly when it commutes with the Frobenius lifts. In particular
`ℤ` has a unique `δ`-structure (`DeltaRing.instInt` and `DeltaRing.instSubsingletonInt`), with
`δ n = (n - n ^ p) / p`.

## Main definitions

* `TauCeti.DeltaRing.addCorrection`: the polynomial `(x ^ p + y ^ p - (x + y) ^ p) / p`.
* `TauCeti.AddPDerivation p R`: additive `p`-derivations on `R`, maps satisfying the sum rule
  of a `δ`-ring and `δ 1 = 0` but no product rule.
* `TauCeti.DeltaRing`: a `δ`-structure on a commutative ring.
* `TauCeti.DeltaRing.toAddPDerivation`: the `δ`-operation of a `δ`-ring, as an additive
  `p`-derivation.
* `TauCeti.DeltaRing.IsDeltaMap`: ring homomorphisms of `δ`-rings commuting with `δ`.
* `TauCeti.DeltaRing.IsFrobeniusLift`: ring endomorphisms lifting the `p`-th power map modulo `p`.
* `TauCeti.DeltaRing.frobenius`: the Frobenius lift `x ↦ x ^ p + p * δ x`.
* `TauCeti.DeltaRing.IsPerfect`: the Frobenius lift of a `δ`-ring is bijective.
* `TauCeti.DeltaRing.IsPerfect.frobeniusEquiv`: the Frobenius lift of a perfect `δ`-ring, as a
  ring automorphism.
* `TauCeti.DeltaRing.ofFrobeniusLift`: the `δ`-structure of a Frobenius lift on a ring in which
  `p` is a nonzerodivisor.
* `TauCeti.DeltaRing.equivFrobeniusLift`: on a ring in which `p` is a nonzerodivisor,
  `δ`-structures are equivalent to Frobenius lifts.

## Main results

* `TauCeti.DeltaRing.addCorrection_mem`: subrings are closed under
  `TauCeti.DeltaRing.addCorrection`.
* `TauCeti.DeltaRing.addCorrection_mem_graded`: the step of a multiplicative filtration that
  contains `addCorrection p x y`, for given steps containing `x` and `y`.
* `TauCeti.DeltaRing.delta_sub_mem_iff`: for `x - y ∈ I`, `δ (x - y) ∈ I` if and only if
  `δ x - δ y ∈ I`; `TauCeti.AddPDerivation.map_sub_mem_iff` is the version for additive
  `p`-derivations.
* `TauCeti.DeltaRing.IsFrobeniusLift.mem_span_natCast_self`: a Frobenius lift carries every `x`
  into the ideal `(p, x)`.
* `TauCeti.DeltaRing.IsFrobeniusLift.map_le_sup_span_natCast`: a Frobenius lift carries every
  ideal `I` into `I + (p)`.
* `TauCeti.DeltaRing.map_frobenius_span_natCast_pair`: the Frobenius lift maps the ideal `(p, d)`
  onto `(p, d ^ p)`.
* `TauCeti.DeltaRing.delta_inv_pow_smul`, `TauCeti.DeltaRing.IsDeltaMap.delta_inv_pow_smul_map`:
  the value of `δ` on `p ^ (-a) x` in a `ℚ`-algebra.
* `TauCeti.DeltaRing.IsDeltaMap.comp_frobenius`: `δ`-maps intertwine the Frobenius lifts.
* `TauCeti.DeltaRing.IsDeltaMap.natCast_mem_map_sup`: a `δ`-map `A → B` carries an ideal `J` with
  `p ∈ J + φ(J) A` to an ideal `J B` with `p ∈ J B + φ(J B) B`.
* `TauCeti.DeltaRing.isDeltaMap_iff_comp_frobenius`: if `p` is a nonzerodivisor on the target,
  the converse holds.
* `TauCeti.DeltaRing.IsFrobeniusLift.natCast_dvd_map_sub_map`: every ring homomorphism intertwines
  Frobenius lifts modulo `p`.
* `TauCeti.DeltaRing.isPerfect_int`: `ℤ` is a perfect `δ`-ring.
* `TauCeti.DeltaRing.isDeltaMap_intCastRingHom`: the ring homomorphism `ℤ →+* A` into a
  `δ`-ring is a `δ`-map, so `δ` of the image in `A` of an integer `n` is the image in `A` of the
  exact integer quotient `(n - n ^ p) / p` (`delta_intCast`).
* `TauCeti.DeltaRing.IsFrobeniusLift.of_semiconj_algebraMap`: if a Frobenius lift on an algebra
  with a residue point is semilinear for an endomorphism of the base, then that endomorphism is a
  Frobenius lift.
* `TauCeti.DeltaRing.eq_of_isDeltaMap_of_surjective`: at most one `δ`-structure on the target of a
  surjective ring homomorphism out of a `δ`-ring makes it a `δ`-map.
* `TauCeti.DeltaRing.isEmpty_of_natCast_eq_zero`: a nonzero ring in which `p = 0` has no
  `δ`-structure.
* `TauCeti.DeltaRing.delta_natCast_mul_notMem`: for a radical ideal `m ∋ p` and `w ∉ m`,
  `δ (p w) ∉ m`; consequently `p w ≠ e c` when `e, c ∈ m` (`natCast_mul_ne_mul`), and
  `p w ≠ e a + φ(e) b` when `e, a, b ∈ m` (`natCast_mul_ne_mul_add_frobenius_mul`).

## References

* B. Bhatt and P. Scholze, *Prisms and prismatic cohomology*, Ann. of Math. 196 (2022),
  arXiv:1905.08229v4, §2.1, Definition 2.1, Remarks 2.2 and 2.5, Example 2.6.
* S. Carmeli, T. M. Schlank and L. Yanovski, *Ambidexterity in chromatic homotopy theory*,
  Invent. Math. 228 (2022), Definition 4.1.1.
-/

public section

namespace TauCeti

namespace DeltaRing

variable (p : ℕ) {A : Type*} [CommRing A]

/-- The integral polynomial `(x ^ p + y ^ p - (x + y) ^ p) / p`, written as
`-∑_{0 < i < p} x ^ i y ^ (p - i) (p.choose i / p)`. For prime `p` it satisfies
`p * addCorrection p x y = x ^ p + y ^ p - (x + y) ^ p` (`natCast_mul_addCorrection`). -/
def addCorrection (x y : A) : A :=
  -∑ i ∈ Finset.Ioo 0 p, x ^ i * y ^ (p - i) * ((p.choose i / p : ℕ) : A)

/-- The explicit binomial sum defining `addCorrection p x y`. -/
theorem addCorrection_def (x y : A) :
    addCorrection p x y = -∑ i ∈ Finset.Ioo 0 p, x ^ i * y ^ (p - i) * ((p.choose i / p : ℕ) : A) :=
  (rfl)

variable {p}

/-- For prime `p`, `p * addCorrection p x y = x ^ p + y ^ p - (x + y) ^ p`, so `addCorrection`
is the integral quotient `(x ^ p + y ^ p - (x + y) ^ p) / p` appearing in the sum rule of a
`δ`-ring. -/
theorem natCast_mul_addCorrection [hp : Fact p.Prime] (x y : A) :
    (p : A) * addCorrection p x y = x ^ p + y ^ p - (x + y) ^ p := by
  rw [addCorrection_def, add_pow_prime_eq' hp.out x y]
  ring

/-- Ring homomorphisms commute with `addCorrection`. -/
@[simp]
theorem map_addCorrection {B F : Type*} [CommRing B] [FunLike F A B] [RingHomClass F A B]
    (f : F) (x y : A) : f (addCorrection p x y) = addCorrection p (f x) (f y) := by
  simp [addCorrection_def]

/-- A subring is closed under `TauCeti.DeltaRing.addCorrection p`, a polynomial with integral
coefficients. -/
theorem addCorrection_mem {σ : Type*} [SetLike σ A] [SubringClass σ A] {s : σ} {x y : A}
    (hx : x ∈ s) (hy : y ∈ s) : addCorrection p x y ∈ s := by
  have h := map_addCorrection (p := p) (SubringClass.subtype s) ⟨x, hx⟩ ⟨y, hy⟩
  simp only [SubringClass.subtype_apply] at h
  exact h ▸ SetLike.coe_mem _

/-- `addCorrection p 0 y = 0`. -/
@[simp]
theorem addCorrection_zero_left (y : A) : addCorrection p 0 y = 0 := by
  rw [addCorrection_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [zero_pow (Finset.mem_Ioo.mp hi).1.ne', zero_mul, zero_mul]

/-- `addCorrection p x 0 = 0`. -/
@[simp]
theorem addCorrection_zero_right (x : A) : addCorrection p x 0 = 0 := by
  rw [addCorrection_def, neg_eq_zero]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [zero_pow (Nat.sub_ne_zero_of_lt (Finset.mem_Ioo.mp hi).2), mul_zero, zero_mul]

/-- `addCorrection` is symmetric in its two arguments. -/
theorem addCorrection_comm (x y : A) : addCorrection p x y = addCorrection p y x := by
  rw [addCorrection_def, addCorrection_def, neg_inj]
  refine Finset.sum_nbij' (p - ·) (p - ·) (fun i hi => ?_) (fun i hi => ?_) (fun i hi => ?_)
    (fun i hi => ?_) fun i hi => ?_ <;> simp only [Finset.mem_Ioo] at hi ⊢ <;> try omega
  rw [Nat.sub_sub_self hi.2.le, Nat.choose_symm hi.2.le]
  ring

/-- `addCorrection` is homogeneous of degree `p`: scaling both arguments by `z` scales it by
`z ^ p`. -/
theorem addCorrection_mul_right (x y z : A) :
    addCorrection p (x * z) (y * z) = addCorrection p x y * z ^ p := by
  rw [addCorrection_def, addCorrection_def, neg_mul, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hip : i + (p - i) = p := Nat.add_sub_cancel' (Finset.mem_Ioo.mp hi).2.le
  rw [mul_pow, mul_pow, show z ^ p = z ^ i * z ^ (p - i) by rw [← pow_add, hip]]
  ring

/-- For `p = 2` the addition correction is `-x * y`. -/
@[simp]
theorem addCorrection_two (x y : A) : addCorrection 2 x y = -(x * y) := by
  have h : Finset.Ioo 0 2 = ({1} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_singleton]
    omega
  rw [addCorrection_def, h]
  simp

/-- For `p = 3` the addition correction is `-x * y * (x + y)`. -/
@[simp]
theorem addCorrection_three (x y : A) : addCorrection 3 x y = -(x * y * (x + y)) := by
  have h : Finset.Ioo 0 3 = ({1, 2} : Finset ℕ) := by
    ext i
    simp only [Finset.mem_Ioo, Finset.mem_insert, Finset.mem_singleton]
    omega
  rw [addCorrection_def, h]
  norm_num [Nat.choose]
  ring

/-- A ring endomorphism `f` of `A` is a Frobenius lift for `p` if `f x ≡ x ^ p` modulo `p` for
every `x` (Bhatt and Scholze, *Prisms and prismatic cohomology*, Remarks 2.2 and 2.5). This is a
proposition: the witnesses `y` with `f x = x ^ p + p * y` are not part of the data. -/
structure IsFrobeniusLift (p : ℕ) (f : A →+* A) : Prop where
  /-- `p` divides `f x - x ^ p`. -/
  dvd_sub_pow (x : A) : (p : A) ∣ f x - x ^ p

/-- The defining condition of `IsFrobeniusLift`. -/
theorem isFrobeniusLift_iff (f : A →+* A) :
    IsFrobeniusLift p f ↔ ∀ x, (p : A) ∣ f x - x ^ p :=
  ⟨fun h => h.dvd_sub_pow, fun h => ⟨h⟩⟩

/-- `f` is a Frobenius lift if and only if every `f x` has the form `x ^ p + p * y`. -/
theorem isFrobeniusLift_iff_exists (f : A →+* A) :
    IsFrobeniusLift p f ↔ ∀ x, ∃ y, f x = x ^ p + p * y := by
  simp only [isFrobeniusLift_iff, dvd_def, sub_eq_iff_eq_add']

/-- `f` is a Frobenius lift if and only if `f x` and `x ^ p` have the same image modulo `p`. -/
theorem isFrobeniusLift_iff_mk_eq (f : A →+* A) :
    IsFrobeniusLift p f ↔
      ∀ x, Ideal.Quotient.mk (Ideal.span {(p : A)}) (f x) =
        Ideal.Quotient.mk (Ideal.span {(p : A)}) (x ^ p) := by
  simp only [isFrobeniusLift_iff, Ideal.Quotient.eq, Ideal.mem_span_singleton]

/-- Let `σ` be a Frobenius lift on an `R`-algebra `A` that is semilinear for a ring endomorphism `F`
of `R`. If `A` has a residue point `a : A →ₐ[R] R ⧸ p`, then `F` is a Frobenius lift. -/
theorem IsFrobeniusLift.of_semiconj_algebraMap {R : Type*} [CommRing R] [Algebra R A] {σ : A →+* A}
    (hσ : IsFrobeniusLift p σ) {F : R →+* R} (hσF : Function.Semiconj (algebraMap R A) F σ)
    (a : A →ₐ[R] R ⧸ Ideal.span {(p : R)}) : IsFrobeniusLift p F := by
  refine (isFrobeniusLift_iff_mk_eq F).mpr fun r ↦ ?_
  -- Apply `a` to the congruence `σ (r • 1) ≡ (r • 1) ^ p` modulo `p`.
  have h := map_dvd a (hσ.dvd_sub_pow (algebraMap R A r))
  simpa [← hσF r, sub_eq_zero] using h

/-- A Frobenius lift `f` satisfies `f x ≡ x ^ p` modulo `p`. -/
theorem IsFrobeniusLift.mk_eq {f : A →+* A} (hf : IsFrobeniusLift p f) (x : A) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (f x) =
      Ideal.Quotient.mk (Ideal.span {(p : A)}) (x ^ p) :=
  (isFrobeniusLift_iff_mk_eq f).mp hf x

/-- Every ring homomorphism `g : A →+* B` intertwines a Frobenius lift `f` on `A` with a Frobenius
lift `f'` on `B` modulo `p`: both `g (f x)` and `f' (g x)` are congruent to `g x ^ p`. -/
theorem IsFrobeniusLift.natCast_dvd_map_sub_map {B : Type*} [CommRing B] {f : A →+* A}
    {f' : B →+* B} (hf : IsFrobeniusLift p f) (hf' : IsFrobeniusLift p f') (g : A →+* B) (x : A) :
    (p : B) ∣ g (f x) - f' (g x) := by
  have h := map_dvd g (hf.dvd_sub_pow x)
  rw [map_natCast, map_sub, map_pow] at h
  simpa using dvd_sub h (hf'.dvd_sub_pow (g x))

/-- A ring homomorphism `g : A →+* B` to a ring in which `p` vanishes sends `f x`, for a Frobenius
lift `f` on `A`, to `g x ^ p`. -/
theorem IsFrobeniusLift.map_apply_eq_pow {B : Type*} [Semiring B] {f : A →+* A}
    (hf : IsFrobeniusLift p f) (hB : (p : B) = 0) (g : A →+* B) (x : A) : g (f x) = g x ^ p := by
  obtain ⟨y, hy⟩ := (isFrobeniusLift_iff_exists f).mp hf x
  rw [hy, map_add, map_mul, map_natCast, hB, zero_mul, add_zero, map_pow]

/-- The `n`-th iterate of a Frobenius lift `f` satisfies `f^[n] x ≡ x ^ p ^ n` modulo `p`. -/
theorem IsFrobeniusLift.mk_pow_apply {f : A →+* A} (hf : IsFrobeniusLift p f) (n : ℕ) (x : A) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) ((f ^ n) x) =
      Ideal.Quotient.mk (Ideal.span {(p : A)}) x ^ p ^ n := by
  rw [← map_pow, Ideal.Quotient.eq, Ideal.mem_span_singleton]
  exact dvd_pow_apply_sub_pow_pow hf.dvd_sub_pow n x

/-- Modulo `p`, the product `x · f(x) ⋯ f^(r - 1)(x)` of the iterates of a Frobenius lift `f` is
`x ^ (1 + p + ⋯ + p ^ (r - 1))`. -/
theorem IsFrobeniusLift.mk_prod_pow_apply {f : A →+* A} (hf : IsFrobeniusLift p f) (x : A)
    (r : ℕ) :
    Ideal.Quotient.mk (Ideal.span {(p : A)}) (∏ s ∈ Finset.range r, (f ^ s) x) =
      Ideal.Quotient.mk (Ideal.span {(p : A)}) x ^ ∑ s ∈ Finset.range r, p ^ s := by
  rw [map_prod, Finset.prod_congr rfl fun s _ => hf.mk_pow_apply s x, Finset.prod_pow_eq_pow_sum]

/-- A Frobenius lift `f` carries every `x` into the ideal `(p, x)`: `f x ≡ x ^ p` modulo `p`, and
`x ^ p` lies in `(x)`. No hypothesis on `p` is needed: a Frobenius lift for `p = 0` exists only on
the zero ring, since then `0` divides `f 0 - 0 ^ 0 = -1`. -/
theorem IsFrobeniusLift.mem_span_natCast_self {f : A →+* A} (hf : IsFrobeniusLift p f) (x : A) :
    f x ∈ Ideal.span {(p : A), x} := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · have h := hf.dvd_sub_pow 0
    rw [Nat.cast_zero, zero_dvd_iff, map_zero, pow_zero, zero_sub, neg_eq_zero] at h
    exact (subsingleton_of_zero_eq_one h.symm).elim 0 (f x) ▸ zero_mem _
  obtain ⟨y, hy⟩ := hf.dvd_sub_pow x
  refine Ideal.mem_span_pair.mpr ⟨y, x ^ (p - 1), ?_⟩
  rw [← pow_succ, Nat.sub_add_cancel hp]
  linear_combination -hy

/-- A Frobenius lift carries an ideal `I` into `I + (p)`, since `f x ≡ x ^ p` modulo `p`. -/
theorem IsFrobeniusLift.map_le_sup_span_natCast {f : A →+* A} (hf : IsFrobeniusLift p f)
    (I : Ideal A) : I.map f ≤ I ⊔ Ideal.span {(p : A)} := by
  refine Ideal.map_le_iff_le_comap.mpr fun x hx => ?_
  have h := hf.mem_span_natCast_self x
  rw [Ideal.span_insert, sup_comm] at h
  exact sup_le_sup_right ((Ideal.span_singleton_le_iff_mem _).mpr hx) _ h

/-- A ring endomorphism is a Frobenius lift as soon as it lifts the `p`-th power map modulo `p`
on a set generating its source as a ring: the elements `x` with `p ∣ f x - x ^ p` form a
subring, by the binomial theorem modulo `p`. -/
theorem isFrobeniusLift_of_closure_eq_top [hp : Fact p.Prime] {s : Set A}
    (hs : Subring.closure s = ⊤) (f : A →+* A) (h : ∀ x ∈ s, (p : A) ∣ f x - x ^ p) :
    IsFrobeniusLift p f := by
  refine ⟨fun x => ?_⟩
  induction (hs ▸ Subring.mem_top x : x ∈ Subring.closure s) using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => simp [zero_pow hp.out.ne_zero]
  | one => simp
  | add x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a + b + addCorrection p x y, ?_⟩
    rw [map_add]
    linear_combination ha + hb - natCast_mul_addCorrection (p := p) x y
  | neg x _ hx =>
    obtain ⟨a, ha⟩ := hx
    refine ⟨-a - addCorrection p x (-x), ?_⟩
    have h0 := natCast_mul_addCorrection (p := p) x (-x)
    rw [add_neg_cancel, zero_pow hp.out.ne_zero, sub_zero] at h0
    rw [map_neg]
    linear_combination -ha + h0
  | mul x y _ _ hx hy =>
    obtain ⟨a, ha⟩ := hx
    obtain ⟨b, hb⟩ := hy
    refine ⟨a * f y + x ^ p * b, ?_⟩
    rw [map_mul]
    linear_combination f y * ha + x ^ p * hb

/-- If `x` lies in an ideal `I`, so does `addCorrection p x y`: each of its monomials
`x ^ i * y ^ (p - i)` has `0 < i`. -/
theorem addCorrection_mem_of_mem_left {I : Ideal A} {x : A} (y : A) (hx : x ∈ I) :
    addCorrection p x y ∈ I := by
  rw [addCorrection_def]
  refine I.neg_mem (I.sum_mem fun i hi => ?_)
  exact I.mul_mem_right _ (I.mul_mem_right _ (I.pow_mem_of_mem hx i (Finset.mem_Ioo.mp hi).1))

/-- Let `F` be a multiplicative family of additive subgroups of `A`, for instance an increasing or
decreasing filtration. If `x ∈ F a` and `y ∈ F a ∩ F b`, then `addCorrection p x y` lies in
`F ((p - 1) • a + b)`: each of its monomials is a product of `p - 1` factors in `F a`, each equal to
`x` or `y`, and a last factor `y` in `F b`. In an increasing filtration `y ∈ F a` follows from
`y ∈ F b` if `b ≤ a`, in a decreasing one if `a ≤ b`. -/
theorem addCorrection_mem_graded {ι σ : Type*} [AddMonoid ι] [SetLike σ A] [AddSubgroupClass σ A]
    {F : ι → σ} [SetLike.GradedMul F] {a b : ι} {x y : A} (hx : x ∈ F a) (hya : y ∈ F a)
    (hyb : y ∈ F b) : addCorrection p x y ∈ F ((p - 1) • a + b) := by
  have h {c : ι} {z w : A} (hz : z ∈ F a) (hw : w ∈ F c) (n : ℕ) : z ^ n * w ∈ F (n • a + c) := by
    induction n with
    | zero => simpa using hw
    | succ n ih =>
      rw [pow_succ', succ_nsmul', mul_assoc, add_assoc]
      exact SetLike.mul_mem_graded hz ih
  rw [addCorrection_def]
  refine neg_mem (sum_mem fun i hi => ?_)
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt (Finset.mem_Ioo.mp hi).2
  have hk : i + k + 1 - i = k + 1 := by omega
  rw [← nsmul_eq_mul', hk, Nat.add_sub_cancel, pow_succ, add_nsmul, add_assoc]
  exact nsmul_mem (h hx (h hya hyb k) i) _

end DeltaRing

/-- An *additive `p`-derivation* on a commutative ring `R` (Carmeli, Schlank and Yanovski,
*Ambidexterity in chromatic homotopy theory*, Definition 4.1.1): a function `δ : R → R` with
`δ 1 = 0` satisfying the sum rule `δ (x + y) = δ x + δ y + (x ^ p + y ^ p - (x + y) ^ p) / p` of a
`δ`-ring, where the quotient is the integral polynomial `TauCeti.DeltaRing.addCorrection p x y`.
No product rule is imposed. The `δ`-operation of a `δ`-ring is one
(`TauCeti.DeltaRing.toAddPDerivation`), and the lemmas below that use only the sum rule are proved
here once for both. -/
structure AddPDerivation (p : ℕ) (R : Type*) [CommRing R] where
  /-- The underlying function. -/
  toFun : R → R
  map_add' (x y : R) : toFun (x + y) = toFun x + toFun y + DeltaRing.addCorrection p x y
  map_one_eq_zero' : toFun 1 = 0

namespace AddPDerivation

open DeltaRing

variable {p : ℕ} {R : Type*} [CommRing R]

instance : FunLike (AddPDerivation p R) R R where
  coe := toFun
  coe_injective := by
    rintro ⟨f, _, _⟩ ⟨g, _, _⟩ h
    congr

@[ext]
theorem ext {δ₁ δ₂ : AddPDerivation p R} (h : ∀ x, δ₁ x = δ₂ x) : δ₁ = δ₂ :=
  DFunLike.ext _ _ h

@[simp]
theorem coe_mk (f : R → R) (h₁ h₂) : ⇑(⟨f, h₁, h₂⟩ : AddPDerivation p R) = f :=
  (rfl)

@[simp]
theorem toFun_eq_coe (δ : AddPDerivation p R) : δ.toFun = ⇑δ :=
  (rfl)

variable (δ : AddPDerivation p R)

/-- The sum rule of an additive `p`-derivation. -/
protected theorem map_add (x y : R) : δ (x + y) = δ x + δ y + addCorrection p x y :=
  δ.map_add' x y

@[simp]
theorem map_one_eq_zero : δ 1 = 0 :=
  δ.map_one_eq_zero'

@[simp]
protected theorem map_zero : δ 0 = 0 := by
  have h := δ.map_add 0 0
  rw [add_zero, addCorrection_zero_left, add_zero, left_eq_add] at h
  exact h

/-- The value of an additive `p`-derivation at `-x`. -/
protected theorem map_neg (x : R) : δ (-x) = -δ x - addCorrection p x (-x) := by
  have h := δ.map_add x (-x)
  rw [add_neg_cancel, δ.map_zero] at h
  linear_combination -h

/-- For `x ≡ y` modulo an ideal `I`, the element `δ (x - y)` lies in `I` if and only if
`δ x ≡ δ y` modulo `I`. The ideal `I` need not be `δ`-stable. -/
theorem map_sub_mem_iff {I : Ideal R} {x y : R} (h : x - y ∈ I) :
    δ (x - y) ∈ I ↔ δ x - δ y ∈ I := by
  have hx : δ x - δ y = δ (x - y) + addCorrection p (x - y) y := by
    have h' := δ.map_add (x - y) y
    rw [sub_add_cancel] at h'
    rw [h']
    ring
  rw [hx, I.add_mem_iff_left (addCorrection_mem_of_mem_left y h)]

/-- If `δ` maps the ideal `I` into itself, then `δ x - δ y ∈ I` whenever `x - y ∈ I`. -/
theorem map_sub_map_mem {I : Ideal R} (hI : ∀ x ∈ I, δ x ∈ I) {x y : R} (h : x - y ∈ I) :
    δ x - δ y ∈ I :=
  (δ.map_sub_mem_iff h).1 (hI _ h)

end AddPDerivation

/-- A `δ`-structure on a commutative ring `A` for the prime `p` (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Definition 2.1): a map
`delta` with `delta 0 = delta 1 = 0`, the product rule
`delta (x * y) = x ^ p * delta y + y ^ p * delta x + p * delta x * delta y` and the sum rule
`delta (x + y) = delta x + delta y + (x ^ p + y ^ p - (x + y) ^ p) / p`, where the last quotient
is the polynomial `DeltaRing.addCorrection p x y`.

The prime `p` is a parameter rather than a hypothesis of the class; the results that need its
primality assume `Fact p.Prime`. -/
@[ext]
class DeltaRing (p : ℕ) (A : Type*) [CommRing A] where
  /-- The `δ`-operation. -/
  delta : A → A
  delta_zero : delta 0 = 0
  delta_one : delta 1 = 0
  delta_add (x y : A) : delta (x + y) = delta x + delta y + DeltaRing.addCorrection p x y
  delta_mul (x y : A) :
    delta (x * y) = x ^ p * delta y + y ^ p * delta x + p * delta x * delta y

namespace DeltaRing

variable {p : ℕ} {A : Type*} [CommRing A]

attribute [simp] delta_zero delta_one

section Basic

variable [DeltaRing p A]

/-- For `p = 0` every `δ` vanishes: the product rule applied to `x * 0` gives `δ x = 0`. -/
theorem delta_eq_zero_of_p_eq_zero (hp : p = 0) (x : A) : delta p x = 0 := by
  subst hp
  simpa using (delta_mul (p := 0) x 0).symm

variable (p A) in
/-- The `δ`-operation of a `δ`-ring is an additive `p`-derivation. -/
def toAddPDerivation : AddPDerivation p A where
  toFun := delta p
  map_add' := delta_add
  map_one_eq_zero' := delta_one

variable (p A) in
@[simp]
theorem coe_toAddPDerivation : ⇑(toAddPDerivation p A) = delta p :=
  (rfl)

/-- `δ (-x) = -δ x - addCorrection p x (-x)`. -/
theorem delta_neg (x : A) : delta p (-x) = -delta p x - addCorrection p x (-x) :=
  (toAddPDerivation p A).map_neg x

/-- For `x ≡ y` modulo an ideal `I`, the element `δ (x - y)` lies in `I` if and only if
`δ x ≡ δ y` modulo `I`. The ideal `I` need not be `δ`-stable. -/
theorem delta_sub_mem_iff {I : Ideal A} {x y : A} (h : x - y ∈ I) :
    delta p (x - y) ∈ I ↔ delta p x - delta p y ∈ I := by
  simpa only [coe_toAddPDerivation] using (toAddPDerivation p A).map_sub_mem_iff h

/-- `δ (1 + 1) = addCorrection p 1 1`. -/
theorem delta_one_add_one : delta p (1 + 1 : A) = addCorrection p 1 1 := by
  simp [delta_add]

/-- If `δ x = 0`, then `δ (x ^ n) = 0` for every `n`. -/
theorem delta_pow_eq_zero {x : A} (hx : delta p x = 0) (n : ℕ) :
    delta p (x ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [pow_succ, delta_mul, ih, hx]; ring

end Basic

section Subsingleton

variable [Subsingleton A]

/-- The `δ`-structure on a zero ring. -/
instance instUniqueOfSubsingleton : Unique (DeltaRing p A) where
  default :=
    { delta := id
      delta_zero := Subsingleton.elim _ _
      delta_one := Subsingleton.elim _ _
      delta_add _ _ := Subsingleton.elim _ _
      delta_mul _ _ := Subsingleton.elim _ _ }
  uniq _ := DeltaRing.ext (funext fun _ => Subsingleton.elim _ _)

end Subsingleton

section IsDeltaMap

variable {B C : Type*} [CommRing B] [CommRing C] [DeltaRing p A] [DeltaRing p B] [DeltaRing p C]

variable (p) in
/-- A ring homomorphism between `δ`-rings is a `δ`-map if it commutes with `δ`. -/
structure IsDeltaMap (f : A →+* B) : Prop where
  /-- `f` commutes with `δ`. -/
  map_delta (x : A) : f (delta p x) = delta p (f x)

/-- The defining condition of `IsDeltaMap`. -/
theorem isDeltaMap_iff (f : A →+* B) :
    IsDeltaMap p f ↔ ∀ x, f (delta p x) = delta p (f x) :=
  ⟨fun h => h.map_delta, fun h => ⟨h⟩⟩

/-- The `δ`-maps from `A` to `B` are coerced to functions through their underlying ring
homomorphisms. -/
instance instFunLikeSubtypeIsDeltaMap : FunLike {f : A →+* B // IsDeltaMap p f} A B where
  coe f := f.val
  coe_injective _ _ h := Subtype.ext (DFunLike.coe_injective h)

instance instRingHomClassSubtypeIsDeltaMap :
    RingHomClass {f : A →+* B // IsDeltaMap p f} A B where
  map_mul f := map_mul f.val
  map_one f := map_one f.val
  map_add f := map_add f.val
  map_zero f := map_zero f.val

variable (p A) in
/-- The identity is a `δ`-map. -/
@[simp]
theorem isDeltaMap_id : IsDeltaMap p (RingHom.id A) :=
  ⟨fun _ => rfl⟩

/-- A composite of `δ`-maps is a `δ`-map. -/
theorem IsDeltaMap.comp {g : B →+* C} {f : A →+* B} (hg : IsDeltaMap p g)
    (hf : IsDeltaMap p f) : IsDeltaMap p (g.comp f) :=
  ⟨fun x => by rw [RingHom.comp_apply, hf.map_delta, hg.map_delta, RingHom.comp_apply]⟩

/-- Along a surjective `δ`-map `f`, a ring homomorphism `g` is a `δ`-map if and only if
`g.comp f` is. -/
theorem IsDeltaMap.comp_iff_of_surjective {f : A →+* B} (hf : IsDeltaMap p f)
    (hs : Function.Surjective f) {g : B →+* C} : IsDeltaMap p (g.comp f) ↔ IsDeltaMap p g := by
  refine ⟨fun h => ⟨fun y => ?_⟩, fun hg => hg.comp hf⟩
  obtain ⟨x, rfl⟩ := hs y
  rw [← hf.map_delta, ← RingHom.comp_apply, h.map_delta, RingHom.comp_apply]

omit [DeltaRing p B] in
/-- At most one `δ`-structure on the target of a surjective ring homomorphism out of a `δ`-ring
makes it a `δ`-map. -/
theorem eq_of_isDeltaMap_of_surjective {f : A →+* B} (hf : Function.Surjective f)
    {δ₁ δ₂ : DeltaRing p B} (h₁ : @IsDeltaMap p A _ B _ _ δ₁ f)
    (h₂ : @IsDeltaMap p A _ B _ _ δ₂ f) : δ₁ = δ₂ := by
  ext y
  obtain ⟨x, rfl⟩ := hf y
  exact (@IsDeltaMap.map_delta p A _ B _ _ δ₁ f h₁ x).symm.trans
    (@IsDeltaMap.map_delta p A _ B _ _ δ₂ f h₂ x)

/-- A ring homomorphism is a `δ`-map as soon as it commutes with `δ` on a set generating its
source as a ring: the elements on which it commutes with `δ` form a subring, by the sum and
product rules of `δ`. -/
theorem isDeltaMap_of_closure_eq_top {s : Set A} (hs : Subring.closure s = ⊤) (f : A →+* B)
    (h : ∀ x ∈ s, f (delta p x) = delta p (f x)) : IsDeltaMap p f := by
  refine ⟨fun x => ?_⟩
  induction (hs ▸ Subring.mem_top x : x ∈ Subring.closure s) using Subring.closure_induction with
  | mem x hx => exact h x hx
  | zero => simp
  | one => simp
  | add x y _ _ hx hy => simp [delta_add, hx, hy]
  | neg x _ hx => simp [delta_neg, hx]
  | mul x y _ _ hx hy => simp [delta_mul, hx, hy]

end IsDeltaMap

section Frobenius

variable [Fact p.Prime] [DeltaRing p A]

variable (p A) in
/-- The Frobenius lift `φ x = x ^ p + p * δ x` of a `δ`-ring, a ring endomorphism
(Bhatt and Scholze, *Prisms and prismatic cohomology*, Remark 2.2). -/
def frobenius : A →+* A where
  toFun x := x ^ p + p * delta p x
  map_one' := by simp
  map_mul' x y := by
    simp only [delta_mul, mul_pow]
    ring
  map_zero' := by simp [(Fact.out : p.Prime).ne_zero]
  map_add' x y := by
    simp only [delta_add, mul_add, natCast_mul_addCorrection]
    ring

theorem frobenius_apply (x : A) : frobenius p A x = x ^ p + p * delta p x := (rfl)

theorem frobenius_sub_pow (x : A) : frobenius p A x - x ^ p = p * delta p x := by
  rw [frobenius_apply]
  ring

/-- If `p = u a + v b`, then `φ x - v b δ x = x ^ p + u a δ x`. -/
theorem frobenius_sub_mul_delta_eq {x a b u v : A} (hab : (p : A) = u * a + v * b) :
    frobenius p A x - v * (b * delta p x) = x ^ p + u * (a * delta p x) := by
  rw [frobenius_apply]
  linear_combination delta p x * hab

/-- In a `δ`-ring that is a `ℚ`-algebra,
`δ (p ^ (-a) x) = p ^ (-(a + 1)) φ x - p ^ (-(p a + 1)) x ^ p`. -/
theorem delta_inv_pow_smul [Algebra ℚ A] (a : ℕ) (x : A) :
    delta p (((p : ℚ) ^ a)⁻¹ • x) =
      ((p : ℚ) ^ (a + 1))⁻¹ • frobenius p A x - ((p : ℚ) ^ (p * a + 1))⁻¹ • x ^ p := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  rw [← inv_natCast_smul_natCast_mul hp (delta p _), ← frobenius_sub_pow, map_rat_smul, smul_pow]
  match_scalars <;> ring

/-- The Frobenius of a `δ`-ring lifts the `p`-th power map modulo `p`. -/
theorem natCast_dvd_frobenius_sub_pow (x : A) : (p : A) ∣ frobenius p A x - x ^ p :=
  ⟨delta p x, frobenius_sub_pow x⟩

/-- For a radical ideal `m` containing `p`, the Frobenius preserves and reflects membership in
`m`, as `φ x ≡ x ^ p` modulo `p`. -/
theorem frobenius_mem_iff_of_natCast_mem {m : Ideal A} (hm : m.IsRadical) (hpm : (p : A) ∈ m)
    {x : A} : frobenius p A x ∈ m ↔ x ∈ m := by
  have h : frobenius p A x - x ^ p ∈ m := by
    rw [frobenius_sub_pow]
    exact m.mul_mem_right _ hpm
  refine ⟨fun hx ↦ hm ⟨p, by simpa using m.sub_mem hx h⟩, fun hx ↦ ?_⟩
  simpa using m.add_mem h (m.pow_mem_of_mem hx p (Fact.out : p.Prime).pos)

/-- For a radical ideal `m` containing `p`, the iterates of the Frobenius preserve and reflect
membership in `m`. -/
theorem frobenius_pow_mem_iff_of_natCast_mem {m : Ideal A} (hm : m.IsRadical)
    (hpm : (p : A) ∈ m) (k : ℕ) {x : A} : (frobenius p A ^ k) x ∈ m ↔ x ∈ m := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', RingHom.mul_def, RingHom.comp_apply, frobenius_mem_iff_of_natCast_mem hm hpm,
      ih]

/-- If `p ∈ J` and the Frobenius lift maps `I` into `J`, then so does `x ↦ x ^ p`. -/
theorem pow_mem_of_le_comap_frobenius {I J : Ideal A} (hp : (p : A) ∈ J)
    (h : I ≤ J.comap (frobenius p A)) {x : A} (hx : x ∈ I) : x ^ p ∈ J := by
  have h1 : frobenius p A x ∈ J := h hx
  rw [frobenius_apply] at h1
  exact (J.add_mem_iff_left (J.mul_mem_right _ hp)).mp h1

/-- For `I = (p, d)`, the ideal `φ(I) A` is `(p, d ^ p)`. -/
theorem map_frobenius_span_natCast_pair (d : A) :
    (Ideal.span {(p : A), d}).map (frobenius p A) = Ideal.span {(p : A), d ^ p} := by
  rw [Ideal.map_span, Set.image_pair, map_natCast, frobenius_apply, Ideal.span_pair_add_left_mul]

/-- The Frobenius lift maps `(p, d)` into `(p, d ^ p)`, so it induces a map
`A ⧸ (p, d) → A ⧸ (p, d ^ p)`, which is `x ↦ x ^ p` by
`TauCeti.DeltaRing.quotientMap_frobenius_eq_frobeniusQuot`. -/
theorem span_natCast_pair_le_comap_frobenius (d : A) :
    Ideal.span {(p : A), d} ≤ (Ideal.span {(p : A), d ^ p}).comap (frobenius p A) :=
  Ideal.map_le_iff_le_comap.mp (map_frobenius_span_natCast_pair d).le

variable (p A) in
/-- The Frobenius of a `δ`-ring is a Frobenius lift. -/
@[simp]
theorem isFrobeniusLift_frobenius : IsFrobeniusLift p (frobenius p A) :=
  ⟨natCast_dvd_frobenius_sub_pow⟩

/-- An element with `δ x = 0` has `φ x = x ^ p`. -/
theorem frobenius_apply_of_delta_eq_zero {x : A} (hx : delta p x = 0) :
    frobenius p A x = x ^ p := by
  rw [frobenius_apply, hx, mul_zero, add_zero]

/-- A ring homomorphism commuting with `δ` commutes with the Frobenius lifts. -/
theorem map_frobenius {B F : Type*} [CommRing B] [DeltaRing p B] [FunLike F A B]
    [RingHomClass F A B] (f : F) (hf : ∀ x, f (delta p x) = delta p (f x)) (x : A) :
    f (frobenius p A x) = frobenius p B (f x) := by
  simp [frobenius_apply, hf]

/-- A `δ`-map commutes with the Frobenius lifts. -/
theorem IsDeltaMap.map_frobenius {B : Type*} [CommRing B] [DeltaRing p B] {f : A →+* B}
    (hf : IsDeltaMap p f) (x : A) : f (frobenius p A x) = frobenius p B (f x) :=
  DeltaRing.map_frobenius f hf.map_delta x

/-- For a `δ`-map `f : A → B` into a `ℚ`-algebra, the value of `δ` on `p ^ (-a) f x` over the common
denominator `p ^ (p a + 1)`: it is `p ^ (-(p a + 1)) f (p ^ ((p - 1) a) φ x - x ^ p)`. -/
theorem IsDeltaMap.delta_inv_pow_smul_map {B : Type*} [CommRing B] [DeltaRing p B] [Algebra ℚ B]
    {f : A →+* B} (hf : IsDeltaMap p f) (a : ℕ) (x : A) :
    delta p (((p : ℚ) ^ a)⁻¹ • f x) = ((p : ℚ) ^ (p * a + 1))⁻¹ •
      f (p ^ ((p - 1) * a) * frobenius p A x - x ^ p) := by
  have hp : p.Prime := Fact.out
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp.ne_zero
  have ha : p * a = (p - 1) * a + a := by
    rw [← add_one_mul, Nat.sub_add_cancel hp.one_le]
  have h : f (p ^ ((p - 1) * a) * frobenius p A x) =
      (p : ℚ) ^ ((p - 1) * a) • f (frobenius p A x) := by simp [Algebra.smul_def]
  rw [delta_inv_pow_smul, map_sub, h, map_pow, hf.map_frobenius, ha]
  match_scalars <;> field_simp
  ring

/-- A `δ`-map intertwines the Frobenius lifts. -/
theorem IsDeltaMap.comp_frobenius {B : Type*} [CommRing B] [DeltaRing p B] {f : A →+* B}
    (hf : IsDeltaMap p f) : f.comp (frobenius p A) = (frobenius p B).comp f :=
  RingHom.ext hf.map_frobenius

/-- A `δ`-map `f : A → B` carries an ideal `J` with `p ∈ J + φ(J) A` to an ideal `J B` with
`p ∈ J B + φ(J B) B`. -/
theorem IsDeltaMap.natCast_mem_map_sup {B : Type*} [CommRing B] [DeltaRing p B] {f : A →+* B}
    (hf : IsDeltaMap p f) {J : Ideal A} (hJ : (p : A) ∈ J ⊔ J.map (frobenius p A)) :
    (p : B) ∈ J.map f ⊔ (J.map f).map (frobenius p B) := by
  have := Ideal.mem_map_of_mem f hJ
  rwa [map_natCast, Ideal.map_sup, Ideal.map_map, hf.comp_frobenius, ← Ideal.map_map] at this

/-- If `p` is a nonzerodivisor on `B`, a ring homomorphism `f : A →+* B` of `δ`-rings is a
`δ`-map if and only if it intertwines the Frobenius lifts (Bhatt and Scholze, *Prisms and
prismatic cohomology*, Remark 2.2). No hypothesis on `A` is needed. -/
theorem isDeltaMap_iff_comp_frobenius {B : Type*} [CommRing B] [DeltaRing p B]
    (hB : IsRegular (p : B)) (f : A →+* B) :
    IsDeltaMap p f ↔ f.comp (frobenius p A) = (frobenius p B).comp f := by
  refine ⟨IsDeltaMap.comp_frobenius, fun h => ⟨fun x => hB.left ?_⟩⟩
  have hx := congr(f $(frobenius_sub_pow (p := p) x))
  have hfx := frobenius_sub_pow (p := p) (f x)
  have h' := RingHom.congr_fun h x
  simp only [RingHom.comp_apply, map_sub, map_pow, map_mul, map_natCast] at hx h'
  dsimp only
  rw [← hx, ← hfx, h']

omit [DeltaRing p A] in
/-- On a ring in which `p` is a nonzerodivisor, a `δ`-structure is determined by its Frobenius
(Bhatt and Scholze, *Prisms and prismatic cohomology*, Remark 2.2). -/
theorem ext_of_frobenius (hA : IsRegular (p : A)) {δ₁ δ₂ : DeltaRing p A}
    (h : ∀ x, @frobenius p A _ _ δ₁ x = @frobenius p A _ _ δ₂ x) : δ₁ = δ₂ := by
  ext x
  apply hA.left
  dsimp only
  have h₁ := @frobenius_sub_pow p A _ _ δ₁ x
  have h₂ := @frobenius_sub_pow p A _ _ δ₂ x
  rw [← h₁, ← h₂, h x]

variable (p A) in
/-- A `δ`-ring is **perfect** if its Frobenius lift `φ` is bijective (Bhatt and Scholze,
*Prisms and prismatic cohomology*, §2). A prism on a perfect `δ`-ring is a perfect prism. -/
def IsPerfect : Prop :=
  Function.Bijective (frobenius p A)

theorem isPerfect_iff : IsPerfect p A ↔ Function.Bijective (frobenius p A) :=
  Iff.rfl

/-- The Frobenius lift of a perfect `δ`-ring is bijective. -/
theorem IsPerfect.bijective (h : IsPerfect p A) : Function.Bijective (frobenius p A) :=
  h

/-- The Frobenius lift of a perfect `δ`-ring, as a ring automorphism. -/
noncomputable def IsPerfect.frobeniusEquiv (h : IsPerfect p A) : A ≃+* A :=
  RingEquiv.ofBijective (frobenius p A) h.bijective

/-- `IsPerfect.frobeniusEquiv` is the Frobenius lift. -/
@[simp]
theorem IsPerfect.frobeniusEquiv_apply (h : IsPerfect p A) (x : A) :
    h.frobeniusEquiv x = frobenius p A x :=
  RingEquiv.ofBijective_apply _ _ x

/-- `φ (φ⁻¹ x) = x` in a perfect `δ`-ring. -/
@[simp]
theorem IsPerfect.frobenius_frobeniusEquiv_symm (h : IsPerfect p A) (x : A) :
    frobenius p A (h.frobeniusEquiv.symm x) = x :=
  h.frobeniusEquiv.apply_symm_apply x

/-- `φ⁻¹ (φ x) = x` in a perfect `δ`-ring. -/
@[simp]
theorem IsPerfect.frobeniusEquiv_symm_frobenius (h : IsPerfect p A) (x : A) :
    h.frobeniusEquiv.symm (frobenius p A x) = x :=
  h.frobeniusEquiv.symm_apply_apply x

end Frobenius

section OfFrobeniusLift

variable [hp : Fact p.Prime]

/-- The `δ`-structure of a Frobenius lift `φ` on a ring in which `p` is a nonzerodivisor
(Bhatt and Scholze, *Prisms and prismatic cohomology*, Remark 2.2): `δ x` is the unique element
with `p * δ x = φ x - x ^ p`. -/
@[instance_reducible]
noncomputable def ofFrobeniusLift (hA : IsRegular (p : A)) (φ : A →+* A)
    (hφ : IsFrobeniusLift p φ) : DeltaRing p A where
  delta x := (hφ.dvd_sub_pow x).choose
  delta_zero := by
    rw [← hA.left.mul_left_eq_zero_iff, ← (hφ.dvd_sub_pow 0).choose_spec]
    simp [hp.out.ne_zero]
  delta_one := by
    rw [← hA.left.mul_left_eq_zero_iff, ← (hφ.dvd_sub_pow 1).choose_spec]
    simp
  delta_add x y := by
    apply hA.left
    have hx := (hφ.dvd_sub_pow x).choose_spec
    have hy := (hφ.dvd_sub_pow y).choose_spec
    have hxy : φ x + φ y - (x + y) ^ p = p * (hφ.dvd_sub_pow (x + y)).choose := by
      rw [← map_add]
      exact (hφ.dvd_sub_pow (x + y)).choose_spec
    have hc := natCast_mul_addCorrection (p := p) x y
    dsimp only
    linear_combination -hxy + hx + hy - hc
  delta_mul x y := by
    apply hA.left
    have hx := (hφ.dvd_sub_pow x).choose_spec
    have hy := (hφ.dvd_sub_pow y).choose_spec
    have hxy : φ x * φ y - (x * y) ^ p = p * (hφ.dvd_sub_pow (x * y)).choose := by
      rw [← map_mul]
      exact (hφ.dvd_sub_pow (x * y)).choose_spec
    dsimp only
    linear_combination -hxy + φ x * hy + (y ^ p + p * (hφ.dvd_sub_pow y).choose) * hx

/-- Under `ofFrobeniusLift hA φ hφ`, `δ x` is characterised by `p * δ x = φ x - x ^ p`. -/
theorem natCast_mul_delta_ofFrobeniusLift (hA : IsRegular (p : A)) (φ : A →+* A)
    (hφ : IsFrobeniusLift p φ) (x : A) :
    (p : A) * @delta p A _ (ofFrobeniusLift hA φ hφ) x = φ x - x ^ p :=
  ((hφ.dvd_sub_pow x).choose_spec).symm

/-- The Frobenius of `ofFrobeniusLift hA φ hφ` is `φ`. -/
@[simp]
theorem frobenius_ofFrobeniusLift (hA : IsRegular (p : A)) (φ : A →+* A)
    (hφ : IsFrobeniusLift p φ) :
    @frobenius p A _ _ (ofFrobeniusLift hA φ hφ) = φ := by
  ext x
  rw [@frobenius_apply, natCast_mul_delta_ofFrobeniusLift]
  ring

/-- If `p` is a nonzerodivisor on `A`, then `δ`-structures on `A` correspond to Frobenius lifts on
`A`, by `φ x = x ^ p + p * δ x` (Bhatt and Scholze, *Prisms and prismatic cohomology*,
Remark 2.2). -/
noncomputable def equivFrobeniusLift (hA : IsRegular (p : A)) :
    DeltaRing p A ≃ {φ : A →+* A // IsFrobeniusLift p φ} where
  toFun _ := ⟨frobenius p A, isFrobeniusLift_frobenius p A⟩
  invFun φ := ofFrobeniusLift hA φ.val φ.property
  left_inv _ := ext_of_frobenius hA fun x => by rw [frobenius_ofFrobeniusLift]
  right_inv φ := Subtype.ext (frobenius_ofFrobeniusLift hA φ.val φ.property)

/-- The Frobenius lift attached to a `δ`-structure by `equivFrobeniusLift` is its Frobenius. -/
@[simp]
theorem coe_equivFrobeniusLift_apply (hA : IsRegular (p : A)) (δ : DeltaRing p A) :
    (equivFrobeniusLift hA δ : A →+* A) = @frobenius p A _ _ δ :=
  (rfl)

/-- The `δ`-structure attached to a Frobenius lift by `equivFrobeniusLift` is
`ofFrobeniusLift`. -/
@[simp]
theorem equivFrobeniusLift_symm_apply (hA : IsRegular (p : A))
    (φ : {φ : A →+* A // IsFrobeniusLift p φ}) :
    (equivFrobeniusLift hA).symm φ = ofFrobeniusLift hA φ.val φ.property :=
  (rfl)

end OfFrobeniusLift

section Int

variable [hp : Fact p.Prime]

/-- The identity of `ℤ` is a Frobenius lift: `n ≡ n ^ p` modulo the prime `p` for every integer
`n`. -/
theorem isFrobeniusLift_id_int : IsFrobeniusLift p (RingHom.id ℤ) :=
  ⟨fun n => (Int.ModEq.pow_prime_eq_self hp.out n).dvd⟩

/-- The `δ`-structure on `ℤ` whose Frobenius is the identity. It is unique
(`instSubsingletonInt`). Compare Bhatt and Scholze, *Prisms and prismatic cohomology*,
Example 2.6, for the integers localized at `p`. -/
noncomputable instance instInt : DeltaRing p ℤ :=
  ofFrobeniusLift (A := ℤ)
    (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)) (RingHom.id ℤ)
      isFrobeniusLift_id_int

/-- `ℤ` has at most one `δ`-structure, since its Frobenius, a ring endomorphism of `ℤ`, must be
the identity. -/
instance instSubsingletonInt : Subsingleton (DeltaRing p ℤ) :=
  ⟨fun _ _ => ext_of_frobenius (isRegular_iff_ne_zero.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero))
    fun x => DFunLike.congr_fun (Subsingleton.elim _ _) x⟩

/-- The Frobenius of the `δ`-structure on `ℤ` is the identity. This is not `@[simp]`, since
`simp` already proves it by `frobenius_ofFrobeniusLift`. -/
theorem frobenius_int : frobenius p ℤ = RingHom.id ℤ :=
  frobenius_ofFrobeniusLift _ _ _

/-- `ℤ` is a perfect `δ`-ring, since its Frobenius is the identity. -/
theorem isPerfect_int : IsPerfect p ℤ := by
  simpa [isPerfect_iff, frobenius_int] using Function.bijective_id

/-- The `δ`-operation on `ℤ` is `n ↦ (n - n ^ p) / p`; the division is exact since `p` divides
`n - n ^ p`. -/
theorem delta_int (n : ℤ) : delta p n = (n - n ^ p) / p := by
  have h := frobenius_sub_pow (p := p) n
  rw [frobenius_int, RingHom.id_apply] at h
  rw [h, Int.mul_ediv_cancel_left _ (Nat.cast_ne_zero.mpr hp.out.ne_zero)]

/-- For `p = 2`, the `δ`-operation on `ℤ` sends `2` to `-1`. -/
@[simp]
theorem delta_int_two : delta 2 (2 : ℤ) = -1 := by
  rw [delta_int]
  norm_num

end Int

section IntCast

variable [hp : Fact p.Prime] [DeltaRing p A]

/-- The unital ring homomorphism `ℤ →+* A` into a `δ`-ring is a `δ`-map (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Example 2.6). No hypothesis on `p`-torsion in `A` is
needed. -/
@[simp]
theorem isDeltaMap_intCastRingHom : IsDeltaMap p (Int.castRingHom A) := by
  have hc (m : ℤ) : ((addCorrection p m 1 : ℤ) : A) = addCorrection p (m : A) 1 := by
    simpa only [eq_intCast, Int.cast_one] using map_addCorrection (p := p) (Int.castRingHom A) m 1
  -- Both `δ` of the integer and `δ` in `A` satisfy `δ (m + 1) = δ m + addCorrection p m 1`, so
  -- the defect `(δ m : A) - δ (m : A)` is the same at `m + 1` as at `m`.
  have step (m : ℤ) : ((delta p (m + 1) : ℤ) : A) - delta p ((m + 1 : ℤ) : A) =
      ((delta p m : ℤ) : A) - delta p (m : A) := by
    simp only [delta_add, delta_one, Int.cast_add, Int.cast_one, hc]
    ring
  refine ⟨fun n => ?_⟩
  rw [eq_intCast, eq_intCast, ← sub_eq_zero]
  induction n using Int.induction_on with
  | zero => simp
  | succ n ih => rw [step, ih]
  | pred n ih => rw [← ih, ← step, sub_add_cancel]

/-- The structure map `ℤ → A` into a `δ`-ring is a `δ`-map. -/
theorem isDeltaMap_algebraMap_int : IsDeltaMap p (algebraMap ℤ A) := by
  rw [algebraMap_int_eq]
  exact isDeltaMap_intCastRingHom

/-- In a `δ`-ring, `δ` of the integer `n` is the integer `(n - n ^ p) / p` (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Example 2.6). -/
theorem delta_intCast (n : ℤ) : delta p (n : A) = ((n - n ^ p) / p : ℤ) := by
  rw [← delta_int]
  simpa using ((isDeltaMap_intCastRingHom (p := p) (A := A)).map_delta n).symm

/-- In a `δ`-ring, `δ` of the natural number `n` is the integer `(n - n ^ p) / p`. -/
theorem delta_natCast (n : ℕ) : delta p (n : A) = (((n : ℤ) - n ^ p) / p : ℤ) := by
  rw [← delta_intCast, Int.cast_natCast]

/-- In a `δ`-ring, `δ p = 1 - p ^ (p - 1)`. -/
theorem delta_natCast_self : delta p (p : A) = 1 - (p : A) ^ (p - 1) := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have h : (p : ℤ) - (p : ℤ) ^ p = p * (1 - (p : ℤ) ^ (p - 1)) := by
    rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp.out.one_le]
  rw [delta_natCast, h, Int.mul_ediv_cancel_left _ hp0]
  simp

/-- If `p` lies in a radical ideal `m` of a `δ`-ring and `w ∉ m`, then `δ (p w) ∉ m`: modulo `m`,
`δ (p w)` is `w ^ p` (as `δ p = 1 - p ^ (p - 1)`). -/
theorem delta_natCast_mul_notMem {m : Ideal A} (hm : m.IsRadical) (hpm : (p : A) ∈ m)
    {w : A} (hwm : w ∉ m) : delta p ((p : A) * w) ∉ m := by
  intro hδ
  have hp1 : (p : A) ^ (p - 1) ∈ m := m.pow_mem_of_mem hpm _ (Nat.sub_pos_of_lt hp.out.one_lt)
  have hL : delta p ((p : A) * w) - w ^ p ∈ m := by
    have : delta p ((p : A) * w) - w ^ p = (p : A) ^ p * delta p w -
        w ^ p * (p : A) ^ (p - 1) + p * (1 - (p : A) ^ (p - 1)) * delta p w := by
      rw [delta_mul, delta_natCast_self]
      ring
    rw [this]
    exact m.add_mem (m.sub_mem (m.mul_mem_right _ (m.pow_mem_of_mem hpm _ hp.out.pos))
      (m.mul_mem_left _ hp1)) (m.mul_mem_right _ (m.mul_mem_right _ hpm))
  exact hwm (hm ⟨p, by simpa using m.sub_mem hδ hL⟩)

/-- If `p` lies in a radical ideal `m` of a `δ`-ring, then `p w ≠ e c` for `e, c ∈ m` and
`w ∉ m`: applying `δ`, the left side lies outside `m` by `delta_natCast_mul_notMem`, while the
right side lies in `m`. -/
theorem natCast_mul_ne_mul {m : Ideal A} (hm : m.IsRadical) (hpm : (p : A) ∈ m)
    {e c w : A} (hem : e ∈ m) (hcm : c ∈ m) (hwm : w ∉ m) : (p : A) * w ≠ e * c := by
  intro hpw
  refine delta_natCast_mul_notMem hm hpm hwm ?_
  rw [hpw, delta_mul]
  exact m.add_mem (m.add_mem (m.mul_mem_right _ (m.pow_mem_of_mem hem _ hp.out.pos))
    (m.mul_mem_right _ (m.pow_mem_of_mem hcm _ hp.out.pos)))
    (m.mul_mem_right _ (m.mul_mem_right _ hpm))

/-- If `p` lies in a radical ideal `m` of a `δ`-ring, then `p v ≠ e a + φ(e) b` for `e, a, b ∈ m`
and `v ∉ m`: substituting `φ(e) = e ^ p + p δ(e)` turns the equation into
`p (v - δ(e) b) = e (a + e ^ (p - 1) b)`, which `natCast_mul_ne_mul` excludes. -/
theorem natCast_mul_ne_mul_add_frobenius_mul {m : Ideal A} (hm : m.IsRadical)
    (hpm : (p : A) ∈ m) {e a b v : A} (hem : e ∈ m) (ham : a ∈ m) (hbm : b ∈ m) (hvm : v ∉ m) :
    (p : A) * v ≠ e * a + frobenius p A e * b := by
  intro h
  refine natCast_mul_ne_mul hm hpm hem (m.add_mem ham (m.mul_mem_left (e ^ (p - 1)) hbm))
    (w := v - delta p e * b) (fun hw ↦ hvm ?_) ?_
  · simpa using m.add_mem hw (m.mul_mem_left (delta p e) hbm)
  · have hep : e * e ^ (p - 1) = e ^ p := mul_pow_sub_one hp.out.ne_zero e
    linear_combination h + b * frobenius_apply (p := p) e - b * hep

omit [DeltaRing p A] in
/-- A nonzero ring in which `p = 0`, for instance a nonzero ring of characteristic `p`, has no
`δ`-structure: `δ p` would be both `δ 0 = 0` and `1 - p ^ (p - 1) = 1` (Bhatt and Scholze,
*Prisms and prismatic cohomology*, Example 2.6). -/
theorem isEmpty_of_natCast_eq_zero [Nontrivial A] (h : (p : A) = 0) :
    IsEmpty (DeltaRing p A) := by
  refine ⟨fun d => ?_⟩
  have h' := @delta_natCast_self p A _ _ d
  rw [h, @delta_zero p A _ d, zero_pow (Nat.sub_ne_zero_of_lt hp.out.one_lt), sub_zero] at h'
  exact zero_ne_one h'

end IntCast

end DeltaRing

end TauCeti
