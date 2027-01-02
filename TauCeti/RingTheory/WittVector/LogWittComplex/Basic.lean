/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Homology.DG.Algebra.Hom.Basic
public import TauCeti.RingTheory.WittVector.Truncated.Teichmuller

import TauCeti.RingTheory.GradedAlgebra.Supercommutativity.Basic
import TauCeti.RingTheory.WittVector.Truncated.Units

/-!
# Logarithmic Witt complexes

Let `p` be a prime and `α : M →* R` a prelog ring: a commutative ring `R` with a homomorphism from
a commutative monoid to the multiplicative monoid of `R`. The commutativity of `M` is never used, so
`M` is an arbitrary monoid below. A *logarithmic Witt complex* over `(R, M)` is a tower
`⋯ → E₂ → E₁ → E₀` of graded commutative differential graded rings in nonnegative degrees, with

* ring homomorphisms `λ : W_n(R) → E_n⁰` and homomorphisms `dlog : M → E_n¹` with `d ∘ dlog = 0`
  and `d λ[α m] = λ[α m] dlog m`, where `[a]` is the Teichmüller representative;
* a *Frobenius* `F : E_{n+1} → E_n`, a homomorphism of graded rings, and a *Verschiebung*
  `V : E_n → E_{n+1}`, additive of degree zero, with the projection formula `V (x F(y)) = V(x) y`.

The maps `F`, `V` and the transition maps `R : E_{n+1} → E_n` are compatible with each other, with
`λ` and with `dlog`, and

`F V = p`, `F d V = d`, `F d λ[a] = λ[a] ^ (p - 1) d λ[a]`.

The differential is *absolute*: it is not required to vanish on the image of any base ring. The
universal example is the absolute logarithmic de Rham–Witt complex of `(R, M)`. For odd `p`, another
example comes from a complete discrete valuation ring `A` of mixed characteristic `(0, p)` with
fraction field `K`, with the prelog structure given by the inclusion of the nonzero elements of `A`:
the homotopy groups of the fixed points of the *logarithmic* topological Hochschild spectrum
`T(A|K)`. This is how the complexes enter the computation of the `K`-theory of local fields.

These are the relations of Hesselholt and Madsen, in a formulation with a fixed monoid. In their
definition `p` is odd, `R` is a `ℤ_(p)`-algebra, and a complex has a log structure `M_E` of its own,
with a map `M → M_E`. Here `R` is any commutative ring and `M_E` is not part of the data: the
logarithmic differential is taken along the map from the source monoid, so that a complex in their
sense gives one in ours by composing `dlog : M_E → E_n¹` with `M → M_E`. The definition makes sense
for `p = 2`, and the results of this file hold for it, but the notion in use for `p = 2` has the
weaker requirements `d d = dlog[-1] d` and `F d V = d + dlog[-1]`, which are not treated here.

## Main definitions

* `TauCeti.LogWittComplex p α`: logarithmic Witt complexes over the prelog ring `α`.
* `TauCeti.LogWittComplex.degreeZero`: the complex `E_n = W_n(R)` concentrated in degree zero.

## Main results

* `TauCeti.LogWittComplex.ver_mul_ver`: `V(x) V(y) = p V(x y)`.
* `TauCeti.LogWittComplex.d_frob`: `d F = p F d`.
* `TauCeti.LogWittComplex.ver_d`: `V d = p d V`.
* `TauCeti.LogWittComplex.ver_mul_d`: `V(x dy) = V(x) dV(y)`.
* `TauCeti.LogWittComplex.frob_d_witt`: `F d λ(a) = λ[a₀] ^ (p - 1) dλ[a₀] + dλ(b)` if
  `a = [a₀] + V(b)`.
* `TauCeti.LogWittComplex.ver_witt_mul_d_mul` and `TauCeti.LogWittComplex.ver_witt_mul_dlog_mul`:
  the rules which express `V` on products of forms `λ(a)`, `dλ(b)` and `dlog m`.

## References

* L. Hesselholt and I. Madsen, *On the K-theory of local fields*, Ann. of Math. **158** (2003),
  1–113, Definition 3.2.1 and the relations stated after it.
* L. Hesselholt and I. Madsen, *On the de Rham–Witt complex in mixed characteristic*,
  Ann. Sci. École Norm. Sup. **37** (2004), 1–43.
-/

public section

open TruncatedWittVector

namespace TauCeti

universe w v u

variable {p : ℕ} [Fact p.Prime] {R : Type u} [CommRing R] {M : Type v} [Monoid M]

/-- A **logarithmic Witt complex** over the prelog ring `α : M →* R`: a tower of graded commutative
differential graded rings `E_n` in nonnegative degrees, with ring homomorphisms
`W_n(R) → E_n⁰`, logarithmic differentials `M → E_n¹`, a Frobenius `F : E_{n+1} → E_n` and a
Verschiebung `V : E_n → E_{n+1}`, subject to the relations of Hesselholt and Madsen. -/
structure LogWittComplex (p : ℕ) [Fact p.Prime] {R : Type u} [CommRing R] {M : Type v}
    [Monoid M] (α : M →* R) where
  /-- The underlying ring `E_n` of the `n`-th level. -/
  carrier : ℕ → Type w
  /-- Each level is a ring. -/
  [instRing (n : ℕ) : Ring (carrier n)]
  /-- The homogeneous pieces of the `n`-th level. -/
  grading (n : ℕ) : ℤ → Submodule ℤ (carrier n)
  /-- Each level is a graded ring. -/
  [instGradedAlgebra (n : ℕ) : GradedAlgebra (grading n)]
  /-- There are no forms of negative degree. -/
  grading_of_neg (n : ℕ) {i : ℤ} (hi : i < 0) : grading n i = ⊥
  /-- Each level is graded commutative. -/
  mul_comm_of_mem {n : ℕ} {i j : ℤ} {x y : carrier n} (hx : x ∈ grading n i)
    (hy : y ∈ grading n j) : x * y = (i * j).negOnePow • (y * x)
  /-- The differential `d : E_n → E_n`. -/
  d (n : ℕ) : carrier n →ₗ[ℤ] carrier n
  /-- Each level is a differential graded ring. -/
  isDGAlgebra (n : ℕ) : IsDGAlgebra (grading n) (d n)
  /-- The restriction `E_{n+1} → E_n`, the transition map of the tower. -/
  res (n : ℕ) : DGAlgHom (isDGAlgebra (n + 1)) (isDGAlgebra n)
  /-- The Frobenius `F : E_{n+1} → E_n`. -/
  frob (n : ℕ) : grading (n + 1) →ₐᵍ[ℤ] grading n
  /-- The Verschiebung `V : E_n → E_{n+1}`. -/
  ver (n : ℕ) : carrier n →ₗ[ℤ] carrier (n + 1)
  /-- The Verschiebung preserves the degree. -/
  ver_mem {n : ℕ} {i : ℤ} {x : carrier n} (hx : x ∈ grading n i) : ver n x ∈ grading (n + 1) i
  /-- The structure map `λ : W_n(R) → E_n`. -/
  witt (n : ℕ) : TruncatedWittVector p n R →+* carrier n
  /-- The structure map `λ` takes values in degree zero. -/
  witt_mem (n : ℕ) (a : TruncatedWittVector p n R) : witt n a ∈ grading n 0
  /-- The logarithmic differential `dlog : M → E_n`. -/
  dlog (n : ℕ) : Additive M →+ carrier n
  /-- Logarithmic differentials have degree one. -/
  dlog_mem (n : ℕ) (m : Additive M) : dlog n m ∈ grading n 1
  /-- Logarithmic differentials are closed. -/
  d_dlog (n : ℕ) (m : Additive M) : d n (dlog n m) = 0
  /-- The relation `d λ[α m] = λ[α m] dlog m`. -/
  d_witt_teichmuller (n : ℕ) (m : M) :
    d n (witt n (teichmuller p n (α m))) = witt n (teichmuller p n (α m)) * dlog n (.ofMul m)
  /-- Restriction is compatible with restriction of Witt vectors. -/
  res_witt (n : ℕ) (a : TruncatedWittVector p (n + 1) R) :
    res n (witt (n + 1) a) = witt n (truncate n.le_succ a)
  /-- Restriction is compatible with logarithmic differentials. -/
  res_dlog (n : ℕ) (m : Additive M) : res n (dlog (n + 1) m) = dlog n m
  /-- Restriction commutes with the Frobenius. -/
  res_frob (n : ℕ) (x : carrier (n + 2)) : res n (frob (n + 1) x) = frob n (res (n + 1) x)
  /-- Restriction commutes with the Verschiebung. -/
  res_ver (n : ℕ) (x : carrier (n + 1)) : res (n + 1) (ver (n + 1) x) = ver n (res n x)
  /-- The Frobenius is compatible with the Frobenius of Witt vectors. -/
  frob_witt (n : ℕ) (a : TruncatedWittVector p (n + 1) R) :
    frob n (witt (n + 1) a) = witt n (frobenius n a)
  /-- The Frobenius fixes logarithmic differentials. -/
  frob_dlog (n : ℕ) (m : Additive M) : frob n (dlog (n + 1) m) = dlog n m
  /-- The relation `F d λ[a] = λ[a] ^ (p - 1) d λ[a]`. -/
  frob_d_witt_teichmuller (n : ℕ) (a : R) :
    frob n (d (n + 1) (witt (n + 1) (teichmuller p (n + 1) a))) =
      witt n (teichmuller p n a) ^ (p - 1) * d n (witt n (teichmuller p n a))
  /-- The Verschiebung is compatible with the Verschiebung of Witt vectors. -/
  ver_witt (n : ℕ) (a : TruncatedWittVector p n R) :
    ver n (witt n a) = witt (n + 1) (verschiebung n a)
  /-- The projection formula `V (x F(y)) = V(x) y`. -/
  ver_mul_frob (n : ℕ) (x : carrier n) (y : carrier (n + 1)) :
    ver n (x * frob n y) = ver n x * y
  /-- The relation `F V = p`. -/
  frob_ver (n : ℕ) (x : carrier n) : frob n (ver n x) = p * x
  /-- The relation `F d V = d`. -/
  frob_d_ver (n : ℕ) (x : carrier n) : frob n (d (n + 1) (ver n x)) = d n x

namespace LogWittComplex

attribute [instance] instRing instGradedAlgebra

attribute [simp] d_dlog res_witt res_dlog frob_witt frob_dlog frob_d_witt_teichmuller ver_witt
  frob_ver frob_d_ver witt_mem dlog_mem res_frob res_ver

variable {α : M →* R} (E : LogWittComplex.{w} p α)

/-- The level `E_0` is the zero ring, since `W_0(R)` is. -/
instance subsingleton_carrier_zero : Subsingleton (E.carrier 0) :=
  subsingleton_of_zero_eq_one <| by
    rw [← map_zero (E.witt 0), ← map_one (E.witt 0),
      Subsingleton.elim (0 : TruncatedWittVector p 0 R)]

/-! ### Graded commutativity -/

/-- Elements of degree zero are central. -/
theorem commute_of_mem_zero {n : ℕ} {x : E.carrier n} (hx : x ∈ E.grading n 0)
    (y : E.carrier n) : Commute x y :=
  commute_of_mul_eq_uzpow_smul_mul_of_mem_zero (ℬ := E.grading n)
    (fun ha hb ↦ by rw [← Int.negOnePow_def]; exact E.mul_comm_of_mem ha hb) hx y

/-- The values of the structure map `λ` are central. -/
theorem commute_witt {n : ℕ} (a : TruncatedWittVector p n R) (y : E.carrier n) :
    Commute (E.witt n a) y :=
  E.commute_of_mem_zero (E.witt_mem n a) y

/-- If `2` is invertible in `R`, elements of odd degree square to zero. This applies to
`ℤ_(p)`-algebras for odd `p`. -/
theorem mul_self_eq_zero_of_odd (h2 : IsUnit (2 : R)) {n : ℕ} {i : ℤ} (hi : Odd i)
    {x : E.carrier n} (hx : x ∈ E.grading n i) : x * x = 0 := by
  have h : IsUnit (2 : E.carrier n) := by
    rw [← map_ofNat (E.witt n) 2]
    exact (isUnit_natCast (m := 2) (by simpa using h2) n).map (E.witt n)
  let _ := h.invertible
  exact mul_self_eq_zero_of_negOnePow_odd (K := E.carrier n) hi (E.mul_comm_of_mem hx hx)

/-- The differential of `λ(a)` has degree one. -/
@[simp]
theorem d_witt_mem (n : ℕ) (a : TruncatedWittVector p n R) :
    E.d n (E.witt n a) ∈ E.grading n 1 := by
  simpa using (E.isDGAlgebra n).map_mem (E.witt_mem n a)

/-- The Leibniz rule `d (x y) = d x y + x d y` for `x` of degree zero. -/
theorem d_mul_of_mem_zero {n : ℕ} {x : E.carrier n} (hx : x ∈ E.grading n 0) (y : E.carrier n) :
    E.d n (x * y) = E.d n x * y + x * E.d n y :=
  (E.isDGAlgebra n).toIsNonUnitalDGAlgebra.leibniz_of_mem_zero hx y

/-- The Leibniz rule `d (x y) = d x y - x d y` for `x` of degree one. -/
theorem d_mul_of_mem_one {n : ℕ} {x : E.carrier n} (hx : x ∈ E.grading n 1) (y : E.carrier n) :
    E.d n (x * y) = E.d n x * y - x * E.d n y := by
  rw [(E.isDGAlgebra n).leibniz hx, Int.negOnePow_one, Units.neg_smul, one_smul, sub_eq_add_neg]

/-! ### Consequences of the relations -/

/-- Restriction sends `dλ(a)` to `dλ(R a)`. -/
@[simp]
theorem res_d_witt (n : ℕ) (a : TruncatedWittVector p (n + 1) R) :
    E.res n (E.d (n + 1) (E.witt (n + 1) a)) = E.d n (E.witt n (truncate n.le_succ a)) := by
  rw [← DGAlgHom.map_d, res_witt]

/-- The relation `F d V = d` on Witt vectors: `F dλ(V a) = dλ(a)`. -/
@[simp]
theorem frob_d_witt_verschiebung (n : ℕ) (a : TruncatedWittVector p n R) :
    E.frob n (E.d (n + 1) (E.witt (n + 1) (verschiebung n a))) = E.d n (E.witt n a) := by
  rw [← ver_witt, frob_d_ver]

/-- The projection formula with the Frobenius on the left: `V (F(x) y) = x V(y)`. -/
theorem ver_frob_mul (n : ℕ) (x : E.carrier (n + 1)) (y : E.carrier n) :
    E.ver n (E.frob n x * y) = x * E.ver n y := by
  induction x using DirectSum.Decomposition.inductionOn (E.grading (n + 1)) with
  | zero => simp
  | add x x' hx hx' => simp only [map_add, add_mul, hx, hx']
  | @homogeneous i x =>
    induction y using DirectSum.Decomposition.inductionOn (E.grading n) with
    | zero => simp
    | add y y' hy hy' => simp only [map_add, mul_add, hy, hy']
    | @homogeneous j y =>
      rw [E.mul_comm_of_mem (GradedFunLike.map_mem (E.frob n) x.property) y.property,
        E.mul_comm_of_mem x.property (E.ver_mem y.property), Units.smul_def, Units.smul_def,
        map_zsmul, ver_mul_frob]

/-- `V(x) V(y) = p V(x y)`. -/
theorem ver_mul_ver (n : ℕ) (x y : E.carrier n) :
    E.ver n x * E.ver n y = p * E.ver n (x * y) := by
  rw [← ver_mul_frob, frob_ver, (Nat.cast_commute p x).symm.left_comm]
  exact map_natCast_smul (E.ver n) (E.carrier n) (E.carrier (n + 1)) p (x * y)

/-- `V(F(x)) = V(1) x`. -/
theorem ver_frob (n : ℕ) (x : E.carrier (n + 1)) : E.ver n (E.frob n x) = E.ver n 1 * x := by
  rw [← ver_mul_frob, one_mul]

/-- `V(x dy) = V(x) dV(y)`. -/
theorem ver_mul_d (n : ℕ) (x y : E.carrier n) :
    E.ver n (x * E.d n y) = E.ver n x * E.d (n + 1) (E.ver n y) := by
  rw [← ver_mul_frob, frob_d_ver]

/-- `V(dx y) = dV(x) V(y)`. -/
theorem ver_d_mul (n : ℕ) (x y : E.carrier n) :
    E.ver n (E.d n x * y) = E.d (n + 1) (E.ver n x) * E.ver n y := by
  rw [← ver_frob_mul, frob_d_ver]

private theorem ver_one_mem (n : ℕ) : E.ver n 1 ∈ E.grading (n + 1) 0 :=
  E.ver_mem (SetLike.one_mem_graded _)

/-- `d F = p F d`. -/
theorem d_frob (n : ℕ) (x : E.carrier (n + 1)) :
    E.d n (E.frob n x) = p * E.frob n (E.d (n + 1) x) := by
  rw [← E.frob_d_ver n (E.frob n x), ver_frob, E.d_mul_of_mem_zero (E.ver_one_mem n)]
  simp [(E.isDGAlgebra n).map_one_eq_zero]

/-- `V d = p d V`. -/
theorem ver_d (n : ℕ) (x : E.carrier n) :
    E.ver n (E.d n x) = p * E.d (n + 1) (E.ver n x) := by
  have h : E.d (n + 1) (E.ver n 1 * E.ver n x) = E.ver n 1 * E.d (n + 1) (E.ver n x) := by
    rw [E.d_mul_of_mem_zero (E.ver_one_mem n), ← E.ver_d_mul]
    simp [(E.isDGAlgebra n).map_one_eq_zero]
  rw [← one_mul (E.d n x), ver_mul_d, ← h, ver_mul_ver, one_mul]
  exact map_natCast_smul (E.d (n + 1)) (E.carrier (n + 1)) (E.carrier (n + 1)) p (E.ver n x)

/-- The Frobenius of `dλ(a)`, for `a = [a₀] + V(b)`. -/
theorem frob_d_witt (n : ℕ) (a : R) (b : TruncatedWittVector p n R) :
    E.frob n (E.d (n + 1) (E.witt (n + 1) (teichmuller p (n + 1) a + verschiebung n b))) =
      E.witt n (teichmuller p n a) ^ (p - 1) * E.d n (E.witt n (teichmuller p n a)) +
        E.d n (E.witt n b) := by
  simp only [map_add, frob_d_witt_teichmuller, frob_d_witt_verschiebung]

/-- `V(λ(a) dλ(b) x) = dλ(V b) V(λ(a) x)`. -/
theorem ver_witt_mul_d_mul (n : ℕ) (a b : TruncatedWittVector p n R) (x : E.carrier n) :
    E.ver n (E.witt n a * (E.d n (E.witt n b) * x)) =
      E.d (n + 1) (E.witt (n + 1) (verschiebung n b)) * E.ver n (E.witt n a * x) := by
  rw [(E.commute_witt a _).left_comm, ver_d_mul, ver_witt]

/-- `V(λ(a) dlog m x) = dlog m V(λ(a) x)`. -/
theorem ver_witt_mul_dlog_mul (n : ℕ) (a : TruncatedWittVector p n R) (m : Additive M)
    (x : E.carrier n) :
    E.ver n (E.witt n a * (E.dlog n m * x)) = E.dlog (n + 1) m * E.ver n (E.witt n a * x) := by
  rw [(E.commute_witt a _).left_comm, ← E.frob_dlog, ver_frob_mul]

/-! ### The complex concentrated in degree zero -/

variable (p α) in
/-- The logarithmic Witt complex `E_n = W_n(R)` concentrated in degree zero, with zero differential
and zero logarithmic differentials. -/
noncomputable def degreeZero : LogWittComplex.{u} p α where
  carrier n := TruncatedWittVector p n R
  grading n := trivialGrading ℤ (TruncatedWittVector p n R)
  grading_of_neg _ _ hi := trivialGrading_eq_bot _ _ hi.ne
  mul_comm_of_mem {n i j x y} hx _ := by
    rcases (mem_trivialGrading_iff _ _).mp hx with rfl | rfl
    · rw [zero_mul, Int.negOnePow_zero, one_smul, mul_comm]
    · simp
  d _ := 0
  isDGAlgebra _ := isDGAlgebra_zero _
  res n := (truncate n.le_succ).toIntAlgHom.toTriviallyGradedDGAlgHom
  frob n := ((frobenius n).toIntAlgHom.toTriviallyGradedDGAlgHom).toGradedAlgHom
  ver n := (verschiebung n).toIntLinearMap
  ver_mem {n i x} hx := by
    rcases (mem_trivialGrading_iff _ _).mp hx with rfl | rfl <;> simp
  witt _ := RingHom.id _
  witt_mem _ _ := by simp
  dlog _ := 0
  dlog_mem _ _ := by simp
  d_dlog _ _ := by simp
  d_witt_teichmuller _ _ := by simp
  res_witt _ _ := by simp
  res_dlog _ _ := by simp
  res_frob n x := by simp
  res_ver n x := by simp
  frob_witt _ _ := by simp
  frob_dlog _ _ := by simp
  frob_d_witt_teichmuller _ _ := by simp
  ver_witt _ _ := by simp
  ver_mul_frob n x y := by simpa using verschiebung_mul_frobenius n x y
  frob_ver n x := by simp [mul_comm]
  frob_d_ver _ _ := by simp

/-- The structure map of the complex concentrated in degree zero identifies `W_n(R)` with its
`n`-th level. Together with the compatibilities `res_witt`, `frob_witt` and `ver_witt` this
determines the restriction maps, the Frobenius and the Verschiebung. -/
theorem bijective_witt_degreeZero (n : ℕ) : Function.Bijective ((degreeZero p α).witt n) :=
  Function.bijective_id

/-- The complex concentrated in degree zero has the trivial grading. -/
@[simp]
theorem grading_degreeZero (n : ℕ) :
    (degreeZero p α).grading n = trivialGrading ℤ ((degreeZero p α).carrier n) := (rfl)

/-- The complex concentrated in degree zero has zero differential. -/
@[simp]
theorem d_degreeZero (n : ℕ) : (degreeZero p α).d n = 0 := (rfl)

/-- The complex concentrated in degree zero has zero logarithmic differentials. -/
@[simp]
theorem dlog_degreeZero (n : ℕ) : (degreeZero p α).dlog n = 0 := (rfl)

end LogWittComplex

end TauCeti
