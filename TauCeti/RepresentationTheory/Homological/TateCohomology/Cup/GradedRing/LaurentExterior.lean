/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.DualNumber
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.Basic
public import TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.LaurentExterior
import TauCeti.Algebra.Polynomial.Laurent.Coeff

/-!
# The Tate cohomology ring of a cyclic group with coefficients in `ℤ/n`, `n` odd

Let `G` be a finite cyclic group with generator `g`, and let `n` be an odd divisor of its order. The
Tate cohomology ring of `G` with coefficients in `ℤ/n` is

`Ĥ*(G, ℤ/n) ≃+* ℤ/n[t, t⁻¹] ⊗ Λ(e)`, `|t| = -2`, `|e| = -1`

(`TauCeti.TateCohomology.zmodTateRingEquiv`). As `Λ(e)` has basis `1, e` and `e² = 0`, the
right-hand side is the ring `(ZMod n)[T;T⁻¹][ε]` of dual numbers over the Laurent polynomial ring:
`T` is `t`, the inverse of the periodicity class `u ∈ Ĥ²(G, ℤ/n)`, and `ε` is the class
`e ∈ Ĥ⁻¹(G, ℤ/n)` of `1`.

The isomorphism collects the coordinates `TauCeti.TateCohomology.zmodCoeff` of the individual Tate
groups. The coefficient of `t ^ m` in the image of `x` is the coordinate of the component of `x` of
degree `-2m`, and the coefficient of `t ^ m e` is that of the component of degree `-2m - 1`.

For even `n` the statement fails in general: for `n = 2` and `G` of order two `e² = t`, and the ring
is computed in `TauCeti.RepresentationTheory.Homological.TateCohomology.Cup.GradedRing.ModTwo`.

## Main definitions

* `TauCeti.TateCohomology.zmodTateRingEquiv`: the isomorphism `Ĥ*(G, ℤ/n) ≃+* (ZMod n)[T;T⁻¹][ε]`.

## Main results

* `TauCeti.TateCohomology.TateRing.of_zmodMonomial_mul_of_zmodMonomial`: the product of two
  monomials, one of even degree, in the Tate cohomology ring.
* `TauCeti.TateCohomology.coeff_fst_zmodTateRingEquiv`,
  `TauCeti.TateCohomology.coeff_snd_zmodTateRingEquiv`: its coefficients.
* `TauCeti.TateCohomology.zmodTateRingEquiv_zmodPeriodicityClassInv`,
  `TauCeti.TateCohomology.zmodTateRingEquiv_zmodNormKernelClass`: it sends `t` to `T` and `e` to
  `ε`.
* `TauCeti.TateCohomology.zmodTateRingEquiv_zmodCharacterClass`: it sends the class `b ∈ Ĥ¹` of the
  homomorphism `g ↦ 1` to `T⁻¹ ε`.

## References

* J. W. S. Cassels and A. Fröhlich (eds.), *Algebraic Number Theory*, Chapter IV (Atiyah–Wall),
  §8.
* K. S. Brown, *Cohomology of Groups*, Chapter VI, §9.
* T. Nikolaus and P. Scholze, *On topological cyclic homology*, Acta Math. 221 (2018), §IV.1.
-/

public noncomputable section

open DualNumber TrivSqZeroExt
open LaurentPolynomial (C T)
open scoped LaurentPolynomial

namespace TauCeti.TateCohomology

variable {G : Type} [CommGroup G] [Fintype G] {g : G} (hg : ∀ x, x ∈ Subgroup.zpowers g) {n : ℕ}
  (hn : n ∣ Nat.card G)

/-- **The product of two monomials, one of even degree**, in the Tate cohomology ring is the
monomial of the sum of the degrees. -/
theorem TateRing.of_zmodMonomial_mul_of_zmodMonomial {p q r : ℤ} (hpq : Even p ∨ Even q)
    (h : p + q = r) :
    TateRing.of p (zmodMonomial hg hn p) * TateRing.of q (zmodMonomial hg hn q) =
      TateRing.of r (zmodMonomial hg hn r) := by
  rw [← TateRing.of_cupMul h, cupMul_zmodMonomial hg hn hpq]

/-- The component of the isomorphism `TauCeti.TateCohomology.zmodTateRingEquiv` in degree `r`: the
class with coefficient `a` goes to `a t ^ m` if `r = -2m` and to `a t ^ m e` if `r = -2m - 1`. -/
private def zmodTateRingComponent (r : ℤ) :
    tateCohomology (Rep.trivial ℤ G (ZMod n)) r →+ (ZMod n)[T;T⁻¹][ε] where
  toFun x := if Even r then inl (C (zmodCoeff hg hn r x) * T (-((r + 1) / 2)))
    else inr (C (zmodCoeff hg hn r x) * T (-((r + 1) / 2)))
  map_zero' := by split_ifs <;> simp
  map_add' x y := by
    simp only [map_add, add_mul]
    split_ifs
    · exact inl_add _ _ _
    · exact inr_add _ _ _

private theorem zmodTateRingComponent_even {r m : ℤ} (h : r = -2 * m)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) r) :
    zmodTateRingComponent hg hn r x = inl (C (zmodCoeff hg hn r x) * T m) := by
  have : -((r + 1) / 2) = m := by omega
  rw [zmodTateRingComponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ite_eq_left (by subst h; simp), this]

private theorem zmodTateRingComponent_odd {r m : ℤ} (h : r = -2 * m - 1)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) r) :
    zmodTateRingComponent hg hn r x = inr (C (zmodCoeff hg hn r x) * T m) := by
  have : -((r + 1) / 2) = m := by omega
  rw [zmodTateRingComponent, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
    ite_eq_right (Int.not_even_iff_odd.2 ⟨-m - 1, by omega⟩), this]

private theorem zmodTateRingComponent_one :
    zmodTateRingComponent hg hn 0 (GradedMonoid.GOne.one
      (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial ℤ G (ZMod n)) r : Type))) = 1 := by
  rw [trivialGRing_one, zmodTateRingComponent_even hg hn (m := 0) (by simp), zmodCoeff_trivialOne,
    map_one, LaurentPolynomial.T_zero, one_mul, inl_one]

private theorem zmodTateRingComponent_mul (hodd : Odd n) {p q : ℤ}
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) p)
    (y : tateCohomology (Rep.trivial ℤ G (ZMod n)) q) :
    zmodTateRingComponent hg hn (p + q) (GradedMonoid.GMul.mul
      (A := fun r : ℤ ↦ (tateCohomology (Rep.trivial ℤ G (ZMod n)) r : Type)) x y) =
      zmodTateRingComponent hg hn p x * zmodTateRingComponent hg hn q y := by
  rw [trivialGRing_mul]
  obtain ⟨a, ha | ha⟩ := Int.even_or_odd' (-p) <;> obtain ⟨b, hb | hb⟩ := Int.even_or_odd' (-q)
  · rw [zmodTateRingComponent_even hg hn (m := a + b) (by omega),
      zmodTateRingComponent_even hg hn (m := a) (by omega),
      zmodTateRingComponent_even hg hn (m := b) (by omega),
      zmodCoeff_cupMul hg hn (.inl ⟨-a, by omega⟩)]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, ← inl_mul,
      AddMonoidAlgebra.single_mul_single]
  · rw [zmodTateRingComponent_odd hg hn (m := a + b) (by omega),
      zmodTateRingComponent_even hg hn (m := a) (by omega),
      zmodTateRingComponent_odd hg hn (m := b) (by omega),
      zmodCoeff_cupMul hg hn (.inl ⟨-a, by omega⟩)]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, inl_mul_inr, smul_eq_mul,
      AddMonoidAlgebra.single_mul_single]
  · rw [zmodTateRingComponent_odd hg hn (m := a + b) (by omega),
      zmodTateRingComponent_odd hg hn (m := a) (by omega),
      zmodTateRingComponent_even hg hn (m := b) (by omega),
      zmodCoeff_cupMul hg hn (.inr ⟨-b, by omega⟩)]
    simp only [← LaurentPolynomial.single_eq_C_mul_T, inr_mul_inl, op_smul_eq_mul,
      AddMonoidAlgebra.single_mul_single]
  · have : IsCyclic G := ⟨g, hg⟩
    rw [cupMul_eq_zero_of_odd hn hodd ⟨-a - 1, by omega⟩ ⟨-b - 1, by omega⟩, map_zero,
      zmodTateRingComponent_odd hg hn (m := a) (by omega),
      zmodTateRingComponent_odd hg hn (m := b) (by omega), inr_mul_inr]

/-- `zmodTateRingEquiv` as a ring homomorphism. -/
private def zmodTateRingHom (hodd : Odd n) : TateRing ℤ G (ZMod n) →+* (ZMod n)[T;T⁻¹][ε] :=
  DirectSum.toSemiring (zmodTateRingComponent hg hn) (zmodTateRingComponent_one hg hn)
    (zmodTateRingComponent_mul hg hn hodd)

private theorem zmodTateRingHom_of (hodd : Odd n) (r : ℤ)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) r) :
    zmodTateRingHom hg hn hodd (TateRing.of r x) = zmodTateRingComponent hg hn r x := by
  rw [zmodTateRingHom, DirectSum.toSemiring_of]

/-- The coefficient of `t ^ m` in `a t ^ k`, for the coordinate `a` of a class `x` of degree `s`, is
the coordinate of the component of `x` in the degree `r` that corresponds to `m`. -/
private theorem coeff_C_zmodCoeff_mul_T {r s k m : ℤ} (h : k = m ↔ s = r)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) s) :
    (C (zmodCoeff hg hn s x) * T k).coeff m = zmodCoeff hg hn r (TateRing.of s x r) := by
  rw [LaurentPolynomial.coeff_C_mul_T]
  split_ifs with hk
  · obtain rfl := h.1 hk
    rw [DirectSum.of_eq_same]
  · rw [DirectSum.of_eq_of_ne _ _ _ (Ne.symm (mt h.2 hk)), map_zero]

/-- The coefficients of `t ^ m` and `t ^ m e` in the image of `x` are the coefficients of the
components of `x` of degrees `-2m` and `-2m - 1`. -/
private theorem coeff_zmodTateRingHom (hodd : Odd n) (x : TateRing ℤ G (ZMod n)) (m : ℤ) :
    (zmodTateRingHom hg hn hodd x).fst.coeff m = zmodCoeff hg hn (-2 * m) (x (-2 * m)) ∧
      (zmodTateRingHom hg hn hodd x).snd.coeff m =
        zmodCoeff hg hn (-2 * m - 1) (x (-2 * m - 1)) := by
  induction x using DirectSum.induction_on with
  | zero => simp
  | add x y hx hy =>
    simp only [map_add, fst_add, snd_add, AddMonoidAlgebra.coeff_add, _root_.add_apply,
      DirectSum.add_apply, hx, hy, and_self]
  | of s x =>
    rw [zmodTateRingHom_of]
    obtain ⟨a, ha | ha⟩ := Int.even_or_odd' (-s)
    · obtain rfl : s = -2 * a := by omega
      rw [zmodTateRingComponent_even hg hn rfl, fst_inl, snd_inl,
        DirectSum.of_eq_of_ne _ (-2 * m - 1) _ (by omega), map_zero]
      exact ⟨coeff_C_zmodCoeff_mul_T hg hn (by omega) x, by simp⟩
    · obtain rfl : s = -2 * a - 1 := by omega
      rw [zmodTateRingComponent_odd hg hn rfl, fst_inr, snd_inr,
        DirectSum.of_eq_of_ne _ (-2 * m) _ (by omega), map_zero]
      exact ⟨by simp, coeff_C_zmodCoeff_mul_T hg hn (by omega) x⟩

private theorem zmodTateRingHom_injective (hodd : Odd n) :
    Function.Injective (zmodTateRingHom hg hn hodd) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ DFinsupp.ext fun r ↦ ?_
  obtain ⟨m, hm | hm⟩ := Int.even_or_odd' (-r)
  · obtain rfl : r = -2 * m := by omega
    exact (zmodCoeff hg hn _).map_eq_zero_iff.1
      ((coeff_zmodTateRingHom hg hn hodd x m).1.symm.trans (by simp [hx]))
  · obtain rfl : r = -2 * m - 1 := by omega
    exact (zmodCoeff hg hn _).map_eq_zero_iff.1
      ((coeff_zmodTateRingHom hg hn hodd x m).2.symm.trans (by simp [hx]))

private theorem zmodTateRingHom_surjective (hodd : Odd n) :
    Function.Surjective (zmodTateRingHom hg hn hodd) := by
  rw [← RingHom.range_eq_top, Subring.eq_top_iff']
  -- The range contains `f` and `f e` for every Laurent polynomial `f`, as it contains the
  -- monomials.
  have hinl (f : (ZMod n)[T;T⁻¹]) : inl f ∈ (zmodTateRingHom hg hn hodd).range := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [inl_add]; exact add_mem hp hq
    | C_mul_T m a =>
      refine ⟨TateRing.of _ ((zmodCoeff hg hn (-2 * m)).symm a), ?_⟩
      rw [zmodTateRingHom_of, zmodTateRingComponent_even hg hn rfl, LinearEquiv.apply_symm_apply]
  have hinr (f : (ZMod n)[T;T⁻¹]) : inr f ∈ (zmodTateRingHom hg hn hodd).range := by
    induction f using LaurentPolynomial.induction_on' with
    | add p q hp hq => rw [inr_add]; exact add_mem hp hq
    | C_mul_T m a =>
      refine ⟨TateRing.of _ ((zmodCoeff hg hn (-2 * m - 1)).symm a), ?_⟩
      rw [zmodTateRingHom_of, zmodTateRingComponent_odd hg hn rfl, LinearEquiv.apply_symm_apply]
  exact fun z ↦ inl_fst_add_inr_snd_eq z ▸ add_mem (hinl _) (hinr _)

/-- **The Tate cohomology ring of a finite cyclic group with coefficients in `ℤ/n`, for an odd
divisor `n` of its order, is `ℤ/n[t, t⁻¹] ⊗ Λ(e)`**, realized as the dual numbers over the Laurent
polynomials: `T` is the class `t ∈ Ĥ⁻²` inverse to the periodicity class of the generator `g`, and
`ε` is the class `e ∈ Ĥ⁻¹` of `1`. -/
def zmodTateRingEquiv (hodd : Odd n) : TateRing ℤ G (ZMod n) ≃+* (ZMod n)[T;T⁻¹][ε] :=
  RingEquiv.ofBijective (zmodTateRingHom hg hn hodd)
    ⟨zmodTateRingHom_injective hg hn hodd, zmodTateRingHom_surjective hg hn hodd⟩

variable (hodd : Odd n)

private theorem zmodTateRingEquiv_apply (x : TateRing ℤ G (ZMod n)) :
    zmodTateRingEquiv hg hn hodd x = zmodTateRingHom hg hn hodd x :=
  RingEquiv.ofBijective_apply _ _ _

/-- The coefficient of `t ^ m` is the coordinate of the component of degree `-2m`. -/
@[simp]
theorem coeff_fst_zmodTateRingEquiv (x : TateRing ℤ G (ZMod n)) (m : ℤ) :
    (zmodTateRingEquiv hg hn hodd x).fst.coeff m = zmodCoeff hg hn (-2 * m) (x (-2 * m)) := by
  rw [zmodTateRingEquiv_apply, (coeff_zmodTateRingHom hg hn hodd x m).1]

/-- The coefficient of `t ^ m e` is the coordinate of the component of degree `-2m - 1`. -/
@[simp]
theorem coeff_snd_zmodTateRingEquiv (x : TateRing ℤ G (ZMod n)) (m : ℤ) :
    (zmodTateRingEquiv hg hn hodd x).snd.coeff m =
      zmodCoeff hg hn (-2 * m - 1) (x (-2 * m - 1)) := by
  rw [zmodTateRingEquiv_apply, (coeff_zmodTateRingHom hg hn hodd x m).2]

/-- A class of degree `-2m` with coordinate `a` corresponds to `a t ^ m`. -/
theorem zmodTateRingEquiv_of_even {r m : ℤ} (h : r = -2 * m)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) r) :
    zmodTateRingEquiv hg hn hodd (TateRing.of r x) = inl (C (zmodCoeff hg hn r x) * T m) := by
  rw [zmodTateRingEquiv_apply, zmodTateRingHom_of, zmodTateRingComponent_even hg hn h]

/-- A class of degree `-2m - 1` with coordinate `a` corresponds to `a t ^ m e`. -/
theorem zmodTateRingEquiv_of_odd {r m : ℤ} (h : r = -2 * m - 1)
    (x : tateCohomology (Rep.trivial ℤ G (ZMod n)) r) :
    zmodTateRingEquiv hg hn hodd (TateRing.of r x) = inr (C (zmodCoeff hg hn r x) * T m) := by
  rw [zmodTateRingEquiv_apply, zmodTateRingHom_of, zmodTateRingComponent_odd hg hn h]

/-- The inverse `t ∈ Ĥ⁻²` of the periodicity class corresponds to the Laurent variable. -/
@[simp]
theorem zmodTateRingEquiv_zmodPeriodicityClassInv :
    zmodTateRingEquiv hg hn hodd (TateRing.of (-2) (zmodPeriodicityClassInv hg)) = inl (T 1) := by
  rw [zmodTateRingEquiv_of_even hg hn hodd (m := 1) (by norm_num),
    zmodCoeff_zmodPeriodicityClassInv, map_one, one_mul]

/-- The periodicity class `u ∈ Ĥ²` corresponds to the inverse of the Laurent variable. -/
@[simp]
theorem zmodTateRingEquiv_zmodPeriodicityClass :
    zmodTateRingEquiv hg hn hodd (TateRing.of 2 (zmodPeriodicityClass hg)) = inl (T (-1)) := by
  rw [zmodTateRingEquiv_of_even hg hn hodd (m := -1) (by norm_num),
    zmodCoeff_zmodPeriodicityClass, map_one, one_mul]

/-- The class `e ∈ Ĥ⁻¹` of `1` corresponds to `ε`. -/
@[simp]
theorem zmodTateRingEquiv_zmodNormKernelClass :
    zmodTateRingEquiv hg hn hodd (TateRing.of (-1) (zmodNormKernelClass hn)) = ε := by
  rw [zmodTateRingEquiv_of_odd hg hn hodd (m := 0) (by norm_num),
    zmodCoeff_zmodNormKernelClass, map_one, one_mul, LaurentPolynomial.T_zero, inr_eq_smul_eps,
    one_smul]

/-- The class `b ∈ Ĥ¹` of the homomorphism `g ↦ 1` corresponds to `t⁻¹ e`. -/
@[simp]
theorem zmodTateRingEquiv_zmodCharacterClass :
    zmodTateRingEquiv hg hn hodd (TateRing.of 1 (zmodCharacterClass hg hn)) = inr (T (-1)) := by
  rw [zmodTateRingEquiv_of_odd hg hn hodd (m := -1) (by norm_num),
    zmodCoeff_zmodCharacterClass, map_one, one_mul]

/-- The inverse isomorphism sends `a t ^ m` to the class of degree `-2m` with coordinate `a`. -/
-- Not `@[simp]`: `TrivSqZeroExt.inl_mul` rewrites the left-hand side.
theorem zmodTateRingEquiv_symm_inl_C_mul_T (a : ZMod n) (m : ℤ) :
    (zmodTateRingEquiv hg hn hodd).symm (inl (C a * T m)) =
      TateRing.of (-2 * m) ((zmodCoeff hg hn (-2 * m)).symm a) := by
  rw [RingEquiv.symm_apply_eq, zmodTateRingEquiv_of_even hg hn hodd rfl,
    LinearEquiv.apply_symm_apply]

/-- The inverse isomorphism sends `a t ^ m e` to the class of degree `-2m - 1` with coordinate
`a`. -/
-- Not `@[simp]`: `DualNumber.inr_eq_smul_eps` rewrites the left-hand side.
theorem zmodTateRingEquiv_symm_inr_C_mul_T (a : ZMod n) (m : ℤ) :
    (zmodTateRingEquiv hg hn hodd).symm (inr (C a * T m)) =
      TateRing.of (-2 * m - 1) ((zmodCoeff hg hn (-2 * m - 1)).symm a) := by
  rw [RingEquiv.symm_apply_eq, zmodTateRingEquiv_of_odd hg hn hodd rfl,
    LinearEquiv.apply_symm_apply]

end TauCeti.TateCohomology
