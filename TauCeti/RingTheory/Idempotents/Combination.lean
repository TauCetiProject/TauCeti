/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Idempotents
import Mathlib.Algebra.Group.Pi.Units
import TauCeti.Algebra.Ring.Idempotent.Basic

/-!
# Linear combinations of orthogonal idempotents

For a family of orthogonal idempotents `e`, multiplying a combination `∑ i, a i * e i` by `e j`
extracts the coefficient `a j`. If the family is moreover complete and the ring is commutative,
powers of such a combination are computed coefficientwise. This is how powers are taken of an
element with a known decomposition along idempotents, such as a locally constant function on a
disconnected spectrum.

In an algebra `A` over a commutative semiring `R`, a complete orthogonal family `e` maps the algebra
of `R`-valued functions on its index type into `A`: the map `f ↦ ∑ i, f i • e i` is a unital algebra
homomorphism (`CompleteOrthogonalIdempotents.linearCombinationAlgHom`). For an operator with a
finite spectral decomposition `T = ∑ i, c i • e i` this is the functional calculus on its finitely
many spectral values, and it computes polynomials in `T` coefficientwise. Conversely, every
`R`-algebra map out of `ι → R` arises in this way from its values on the standard basis vectors, so
such maps are the same as complete orthogonal families of idempotents
(`TauCeti.algHomPiEquivCompleteOrthogonalIdempotents`). For example, a point of a finite constant
group scheme over an algebra `A` is such a family of `A`. Grouping the members of the family along
the fibres of a map, or multiplying two commuting families pairwise, again gives complete orthogonal
families; the latter puts two commuting decompositions over a common refinement.

## Main results

* `OrthogonalIdempotents.sum_mul_mul`: `(∑ i, a i * e i) * e j = a j * e j`.
* `OrthogonalIdempotents.sum_smul_mul_sum_smul`: combinations `∑ i ∈ s, a i • e i` are multiplied
  coefficientwise.
* `OrthogonalIdempotents.smul_sum_smul`: `e i • ∑ j, e j • m j = e i • m i` in a module.
* `CompleteOrthogonalIdempotents.sum_sub_mul`: `∑ i, (a i - c) * e i = ∑ i, a i * e i - c`.
* `CompleteOrthogonalIdempotents.sum_mul_pow`: `(∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i`.
* `CompleteOrthogonalIdempotents.sum_fiberwise`: the sums `∑ i with g i = k, e i` over the fibres
  of `g` form a complete orthogonal family.
* `CompleteOrthogonalIdempotents.sum_fiberwise_of_maps_to`: the same, indexed by any finite set `t`
  containing the values of `g`.
* `OrthogonalIdempotents.sum_mul_sum_eq_zero_iff`: `(∑ i ∈ s, e i) * (∑ j ∈ t, f j) = 0` exactly
  when `e i * f j = 0` for all `i ∈ s` and `j ∈ t`.
* `OrthogonalIdempotents.sumElim`: two orthogonal families that annihilate each other on both sides
  form together an orthogonal family.
* `CompleteOrthogonalIdempotents.mul_of_commute`: the products `e i * f j` of two commuting
  complete orthogonal families form a complete orthogonal family.
* `TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul`: if `∑ i, e i = 1` and `∑ j, f j = 1`, two
  combinations of `e` and of `f` are simultaneously combinations of the products `e i * f j`.
* `CompleteOrthogonalIdempotents.linearCombinationAlgHom`: the algebra homomorphism
  `(ι → R) →ₐ[R] A`, `f ↦ ∑ i, f i • e i`.
* `TauCeti.algHomPiEquivCompleteOrthogonalIdempotents`: the equivalence between algebra maps
  `(ι → R) →ₐ[R] A` and complete orthogonal families of idempotents of `A`, with its simp lemmas
  and naturality in `A`.
* `CompleteOrthogonalIdempotents.aeval_sum_smul`: `p (∑ i, c i • e i) = ∑ i, p (c i) • e i`.
* `CompleteOrthogonalIdempotents.isUnit_sum_smul`: `∑ i, c i • e i` is a unit when `c i` is a
  unit whenever `e i ≠ 0`.
* `CompleteOrthogonalIdempotents.isUnit_sum_smul_iff`: over a field, `∑ i, c i • e i` is a unit
  exactly when `c i ≠ 0` whenever `e i ≠ 0`.
-/

public section

open Polynomial

namespace OrthogonalIdempotents

variable {R ι κ : Type*} [Semiring R] [Fintype ι] {e : ι → R}

/-- Multiplying a combination `∑ i, a i * e i` of orthogonal idempotents by `e j` extracts the
coefficient `a j`. -/
theorem sum_mul_mul (he : OrthogonalIdempotents e) (a : ι → R) (j : ι) :
    (∑ i, a i * e i) * e j = a j * e j := by
  classical
  simp [Finset.sum_mul, mul_assoc, he.mul_eq]

omit [Fintype ι] in
/-- Combinations of orthogonal idempotents over a finite set `s` are multiplied coefficientwise:
`(∑ i ∈ s, a i • e i) * (∑ i ∈ s, b i • e i) = ∑ i ∈ s, (a i * b i) • e i`. -/
theorem sum_smul_mul_sum_smul {K : Type*} [Mul K] [SMul K R] [IsScalarTower K R R]
    [IsScalarTower K K R] [SMulCommClass K R R] (he : OrthogonalIdempotents e) (s : Finset ι)
    (a b : ι → K) :
    (∑ i ∈ s, a i • e i) * ∑ i ∈ s, b i • e i = ∑ i ∈ s, (a i * b i) • e i := by
  classical
  have hzero (c : K) : c • (0 : R) = 0 := by simpa using (smul_mul_assoc c (0 : R) 0).symm
  rw [Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  simp [smul_mul_smul_comm, he.mul_eq, hi, hzero]

/-- Multiplying a combination `∑ j, e j • m j` of elements of a module with orthogonal idempotent
coefficients by `e i` gives `e i • m i`. -/
theorem smul_sum_smul {M : Type*} [AddCommMonoid M] [Module R M] (he : OrthogonalIdempotents e)
    (m : ι → M) (i : ι) : e i • ∑ j, e j • m j = e i • m i := by
  rw [Finset.smul_sum, Finset.sum_eq_single i, smul_smul, (he.idem i).eq]
  · intro j _ hj
    rw [smul_smul, he.ortho hj.symm, zero_smul]
  · simp

/-- Summing an orthogonal family of idempotents over the fibres of a map `g` gives an orthogonal
family of idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : OrthogonalIdempotents e) (g : ι → κ) :
    OrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  idem _ := he.isIdempotentElem_sum
  ortho k l hkl := by
    dsimp only
    rw [Finset.sum_mul_sum]
    refine Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ he.ortho ?_
    rintro rfl
    exact hkl ((Finset.mem_filter.1 hi).2.symm.trans (Finset.mem_filter.1 hj).2)

omit [Fintype ι] in
/-- Right multiplication form of `OrthogonalIdempotents.mul_sum_of_mem`. -/
theorem sum_mul_of_mem (he : OrthogonalIdempotents e) {i : ι} {s : Finset ι} (h : i ∈ s) :
    (∑ j ∈ s, e j) * e i = e i := by
  classical
  simp [Finset.sum_mul, he.mul_eq, h]

omit [Fintype ι] in
/-- For two families of orthogonal idempotents, a product of partial sums `∑ i ∈ s, e i` and
`∑ j ∈ t, f j` vanishes exactly when every product `e i * f j` with `i ∈ s` and `j ∈ t` does. -/
theorem sum_mul_sum_eq_zero_iff {f : κ → R} (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) {s : Finset ι} {t : Finset κ} :
    (∑ i ∈ s, e i) * (∑ j ∈ t, f j) = 0 ↔ ∀ i ∈ s, ∀ j ∈ t, e i * f j = 0 := by
  refine ⟨fun h i hi j hj ↦ ?_, fun h ↦ ?_⟩
  · calc e i * f j = e i * ((∑ i ∈ s, e i) * (∑ j ∈ t, f j)) * f j := by
          rw [mul_assoc, mul_assoc, hf.sum_mul_of_mem hj, ← mul_assoc, he.mul_sum_of_mem hi]
      _ = 0 := by simp [h]
  · rw [Finset.sum_mul_sum]
    exact Finset.sum_eq_zero fun i hi ↦ Finset.sum_eq_zero fun j hj ↦ h i hi j hj

omit [Fintype ι] in
/-- Two families of orthogonal idempotents that annihilate each other on both sides form together a
family of orthogonal idempotents. -/
theorem sumElim {f : κ → R} (he : OrthogonalIdempotents e)
    (hf : OrthogonalIdempotents f) (hef : ∀ i j, e i * f j = 0) (hfe : ∀ j i, f j * e i = 0) :
    OrthogonalIdempotents (Sum.elim e f) where
  idem := Sum.rec he.idem hf.idem
  ortho
    | .inl _, .inl _, h => he.ortho fun h' ↦ h (congrArg _ h')
    | .inl i, .inr j, _ => hef i j
    | .inr j, .inl i, _ => hfe j i
    | .inr _, .inr _, h => hf.ortho fun h' ↦ h (congrArg _ h')

omit [Fintype ι] in
/-- The pairwise products `e i * f j` of two families of orthogonal idempotents which commute with
each other form a family of orthogonal idempotents indexed by pairs. -/
theorem mul_of_commute {f : κ → R} (he : OrthogonalIdempotents e) (hf : OrthogonalIdempotents f)
    (hef : ∀ i j, Commute (e i) (f j)) :
    OrthogonalIdempotents fun x : ι × κ ↦ e x.1 * f x.2 where
  idem x := (he.idem x.1).mul_of_commute (hef x.1 x.2) (hf.idem x.2)
  ortho x y hxy := by
    dsimp only
    rw [(hef y.1 x.2).symm.mul_mul_mul_comm]
    by_cases h₁ : x.1 = y.1
    · rw [hf.ortho fun h₂ ↦ hxy (Prod.ext h₁ h₂), mul_zero]
    · rw [he.ortho h₁, zero_mul]

end OrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

section Semiring

variable {R ι κ : Type*} [Semiring R] [Fintype ι] [Fintype κ] {e : ι → R} {f : κ → R}

/-- Summing a complete orthogonal family of idempotents over the fibres of a map `g` into a finite
type gives a complete orthogonal family of idempotents. -/
theorem sum_fiberwise [DecidableEq κ] (he : CompleteOrthogonalIdempotents e) (g : ι → κ) :
    CompleteOrthogonalIdempotents fun k ↦ ∑ i with g i = k, e i where
  __ := he.toOrthogonalIdempotents.sum_fiberwise g
  complete := by rw [Finset.sum_fiberwise, he.complete]

omit [Fintype κ] in
/-- Summing a complete orthogonal family of idempotents over the fibres of a map `g` which takes
values in a finite set `t` gives a complete orthogonal family of idempotents indexed by `t`. -/
theorem sum_fiberwise_of_maps_to [DecidableEq κ] (he : CompleteOrthogonalIdempotents e)
    {g : ι → κ} {t : Finset κ} (h : ∀ i, g i ∈ t) :
    CompleteOrthogonalIdempotents fun k : t ↦ ∑ i with g i = k, e i where
  __ := (he.toOrthogonalIdempotents.sum_fiberwise g).embedding (.subtype _)
  complete := by
    rw [Finset.sum_coe_sort t fun k ↦ ∑ i with g i = k, e i,
      Finset.sum_fiberwise_of_maps_to fun i _ ↦ h i, he.complete]

/-- The pairwise products `e i * f j` of two complete orthogonal families of idempotents which
commute with each other form a complete orthogonal family of idempotents indexed by pairs. -/
theorem mul_of_commute (he : CompleteOrthogonalIdempotents e)
    (hf : CompleteOrthogonalIdempotents f) (hef : ∀ i j, Commute (e i) (f j)) :
    CompleteOrthogonalIdempotents fun x : ι × κ ↦ e x.1 * f x.2 where
  __ := he.toOrthogonalIdempotents.mul_of_commute hf.toOrthogonalIdempotents hef
  complete := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, hf.complete, mul_one, he.complete]

end Semiring

/-- Shifting every coefficient of a combination of a complete family of orthogonal idempotents by
`c` shifts the combination by `c`: `∑ i, (a i - c) * e i = ∑ i, a i * e i - c`. -/
theorem sum_sub_mul {R ι : Type*} [Ring R] [Fintype ι] {e : ι → R}
    (he : CompleteOrthogonalIdempotents e) (a : ι → R) (c : R) :
    ∑ i, (a i - c) * e i = ∑ i, a i * e i - c := by
  simp [sub_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, he.complete]

variable {R ι : Type*} [CommSemiring R] [Fintype ι] {e : ι → R}

/-- Powers of a combination of a complete family of orthogonal idempotents are computed
coefficientwise: `(∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i`. At `n = 0` this is completeness. -/
theorem sum_mul_pow (he : CompleteOrthogonalIdempotents e) (a : ι → R) (n : ℕ) :
    (∑ i, a i * e i) ^ n = ∑ i, a i ^ n * e i := by
  induction n with
  | zero => simp [he.complete]
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_assoc, mul_comm (e j), he.toOrthogonalIdempotents.sum_mul_mul, ← mul_assoc, ← pow_succ]

section Algebra

variable {A κ : Type*} [Semiring A] [Algebra R A] [Fintype κ] {P : ι → A} {Q : κ → A}

/-- **Simultaneous diagonalization.** If `∑ i, P i = 1` and `∑ j, Q j = 1`, two combinations of
`P` and of `Q` are combinations of the products `P i * Q j`:
`∑ i, c i • P i + ∑ j, d j • Q j = ∑ (i, j), (c i + d j) • (P i * Q j)`. For two commuting
complete orthogonal families of idempotents these products form a complete orthogonal family
(`CompleteOrthogonalIdempotents.mul_of_commute`). -/
theorem _root_.TauCeti.sum_smul_add_sum_smul_eq_sum_smul_mul (hP : ∑ i, P i = 1)
    (hQ : ∑ j, Q j = 1) (c : ι → R) (d : κ → R) :
    ∑ i, c i • P i + ∑ j, d j • Q j = ∑ x : ι × κ, (c x.1 + d x.2) • (P x.1 * Q x.2) := by
  simp_rw [add_smul, Finset.sum_add_distrib]
  congr 1
  · simp_rw [Fintype.sum_prod_type, ← Finset.smul_sum, ← Finset.mul_sum, hQ, mul_one]
  · simp_rw [Fintype.sum_prod_type_right, ← Finset.smul_sum, ← Finset.sum_mul, hP, one_mul]

/-- A complete orthogonal family of idempotents `P` of an `R`-algebra `A` gives the unital algebra
homomorphism `f ↦ ∑ i, f i • P i` from the algebra of `R`-valued functions on its index type. -/
noncomputable def linearCombinationAlgHom (hP : CompleteOrthogonalIdempotents P) :
    (ι → R) →ₐ[R] A :=
  AlgHom.ofLinearMap (Fintype.linearCombination R P)
    (by simp [Fintype.linearCombination_apply, hP.complete]) fun f g ↦ by
      classical
      simp [Fintype.linearCombination_apply, Finset.sum_mul, Finset.mul_sum, hP.mul_eq, smul_smul,
        mul_comm (g _)]

@[simp]
theorem linearCombinationAlgHom_apply (hP : CompleteOrthogonalIdempotents P) (f : ι → R) :
    hP.linearCombinationAlgHom f = ∑ i, f i • P i :=
  (rfl)

variable (R ι A) [DecidableEq ι] in
/-- Algebra maps `(ι → R) →ₐ[R] A` out of a finite product of copies of `R` correspond to complete
orthogonal families of idempotents of `A`. The family of `f` is `fun i => f (Pi.single i 1)`, and
the inverse is `CompleteOrthogonalIdempotents.linearCombinationAlgHom`. -/
noncomputable def _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents :
    ((ι → R) →ₐ[R] A) ≃ {e : ι → A // CompleteOrthogonalIdempotents e} where
  toFun f := ⟨fun i => f (Pi.single i 1),
    (CompleteOrthogonalIdempotents.single fun _ : ι => R).map f.toRingHom⟩
  invFun e := e.property.linearCombinationAlgHom
  left_inv f := AlgHom.ext fun a => by
    have h (i : ι) : (Pi.single i 1 : ι → R) = fun j ↦ if i = j then 1 else 0 :=
      funext fun j ↦ by simp [Pi.single_apply, eq_comm]
    simpa [linearCombinationAlgHom_apply, h] using
      (LinearMap.pi_apply_eq_sum_univ f.toLinearMap a).symm
  right_inv e := by
    refine Subtype.ext (funext fun i => ?_)
    simp [linearCombinationAlgHom_apply, Pi.single_apply]

/-- The idempotent of `algHomPiEquivCompleteOrthogonalIdempotents` at `i` is the image of
`Pi.single i 1`. -/
@[simp]
theorem _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents_apply_coe [DecidableEq ι]
    (f : (ι → R) →ₐ[R] A) (i : ι) :
    (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι A f).val i = f (Pi.single i 1) :=
  (rfl)

/-- The inverse of `algHomPiEquivCompleteOrthogonalIdempotents` is `linearCombinationAlgHom`. -/
@[simp]
theorem _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents_symm_apply [DecidableEq ι]
    (e : {e : ι → A // CompleteOrthogonalIdempotents e}) :
    (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι A).symm e =
      e.property.linearCombinationAlgHom :=
  (rfl)

/-- Naturality of `algHomPiEquivCompleteOrthogonalIdempotents`: composing with an algebra map
`g : A →ₐ[R] B` applies `g` to each idempotent. -/
theorem _root_.TauCeti.algHomPiEquivCompleteOrthogonalIdempotents_comp_coe [DecidableEq ι]
    {B : Type*} [Semiring B] [Algebra R B] (g : A →ₐ[R] B) (f : (ι → R) →ₐ[R] A) :
    (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι B (g.comp f)).val =
      g ∘ (TauCeti.algHomPiEquivCompleteOrthogonalIdempotents R ι A f).val :=
  funext fun i => by simp

theorem toLinearMap_linearCombinationAlgHom (hP : CompleteOrthogonalIdempotents P) :
    hP.linearCombinationAlgHom.toLinearMap = Fintype.linearCombination R P :=
  (rfl)

/-- Polynomials act coefficientwise on a combination of a complete orthogonal family of
idempotents: `p (∑ i, c i • P i) = ∑ i, p (c i) • P i`. -/
theorem aeval_sum_smul (hP : CompleteOrthogonalIdempotents P) (c : ι → R) (p : R[X]) :
    aeval (∑ i, c i • P i) p = ∑ i, p.eval (c i) • P i := by
  rw [← hP.linearCombinationAlgHom_apply, aeval_algHom_apply, linearCombinationAlgHom_apply]
  simp

/-- A combination `∑ i, c i • P i` of a complete orthogonal family of idempotents is a unit when
the coefficient of every nonzero member of the family is a unit. -/
theorem isUnit_sum_smul (hP : CompleteOrthogonalIdempotents P) {c : ι → R}
    (hc : ∀ i, P i ≠ 0 → IsUnit (c i)) : IsUnit (∑ i, c i • P i) := by
  classical
  -- Replacing the coefficients of the zero members by `1` does not change the combination.
  have h : ∑ i, c i • P i = hP.linearCombinationAlgHom fun i ↦ if P i = 0 then 1 else c i := by
    refine (hP.linearCombinationAlgHom_apply _).trans (Finset.sum_congr rfl fun i _ ↦ ?_) |>.symm
    split_ifs with hi <;> simp [hi]
  rw [h]
  refine (Pi.isUnit_iff.2 fun i ↦ ?_).map _
  split_ifs with hi
  exacts [isUnit_one, hc i hi]

end Algebra

end CompleteOrthogonalIdempotents

namespace CompleteOrthogonalIdempotents

variable {𝕜 A ι : Type*} [Semifield 𝕜] [Semiring A] [Algebra 𝕜 A] [Fintype ι] {P : ι → A}

/-- Over a field, a combination `∑ i, c i • P i` of a complete orthogonal family of idempotents is
a unit exactly when the coefficient of every nonzero member of the family is nonzero. -/
theorem isUnit_sum_smul_iff (hP : CompleteOrthogonalIdempotents P) {c : ι → 𝕜} :
    IsUnit (∑ i, c i • P i) ↔ ∀ i, P i ≠ 0 → c i ≠ 0 := by
  refine ⟨fun h i hi hci ↦ hi ?_, fun h ↦ hP.isUnit_sum_smul fun i hi ↦ (h i hi).isUnit⟩
  rw [← h.mul_right_eq_zero, TauCeti.sum_smul_mul_eq_smul_of_pairwise_mul_eq_zero_of_sum_eq_one
    (fun _ _ _ _ hab ↦ hP.ortho hab) hP.complete c (Finset.mem_univ i), hci, zero_smul]

end CompleteOrthogonalIdempotents
