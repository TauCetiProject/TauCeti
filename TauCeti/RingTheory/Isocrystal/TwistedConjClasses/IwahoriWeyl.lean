/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Root.ExtendedAffine
public import TauCeti.RingTheory.Isocrystal.TwistedConjClasses.Newton.Slopes
import TauCeti.Logic.Equiv.Fin.Rotate
import TauCeti.RingTheory.Isocrystal.NewtonVector

/-!
# Newton slopes of monomial matrices

Let `σ` be an endomorphism of a field `L` and let `π ≠ 0` be an element of `L` fixed by `σ`. An
element `w` of `ℤ ^ ι ⋊ Perm ι` has a monomial lift to `GL_ι(L)`
(`TauCeti.GeneralLinear.iwahoriWeylLift`), for which the translation by `x` is the diagonal matrix
with entries `π ^ (-x i)`. The lift is fixed by `σ`, so its twisted norms are its powers. This file
computes the Newton slopes of its `σ`-conjugacy class from a nonzero power of `w` which is a
translation. It also shows that every tuple of slopes with integral multiplicities occurs.

## Main results

* `MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl`: if `w ^ m` is the
  translation by `x`, the class of the lift of `w` has the Newton slopes `-x i / m`.
* `MonoidHom.TwistedConjClasses.hasNewtonSlopes_mk_iwahoriWeylLift_of_forall_eq`: if `w y = y - ν`
  for some `y : ι → ℚ` and an invariant `ν`, the class of the lift of `w` has the Newton slopes `ν`.
* `MonoidHom.TwistedConjClasses.exists_hasNewtonSlopes_mk_iwahoriWeylLift`: every tuple of rationals
  in which each slope `λ` of multiplicity `m` has `m λ ∈ ℤ` consists of the Newton slopes of a lift.
* `MonoidHom.TwistedConjClasses.isBasic_mk_iwahoriWeylLift_of_pow_eq_inl`: if a nonzero power
  of `w` is the translation by a constant vector, the class of the lift of `w` is basic.
* `MonoidHom.TwistedConjClasses.kottwitzInvariant_mk_iwahoriWeylLift`: if `π` is a
  uniformizer, the Kottwitz invariant of the lift of `w` is minus the sum of the entries of the
  translation part of `w`.

## References

* X. He, *Geometric and homological properties of affine Deligne–Lusztig varieties*, Ann. of Math.
  179 (2014), 367–404.
-/

public section

open Equiv Finset Matrix TauCeti TauCeti.GeneralLinear
open scoped WithZero

namespace MonoidHom.TwistedConjClasses

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {L : Type*} [Field L] {σ : L →+* L} {π : L}
  {u : Lˣ} {w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι} {m : ℕ}

/-- If `m ≠ 0` and `w ^ m` is the translation by `x`, the class of the lift of `w` for a unit `π`
fixed by `σ` has the Newton slopes `-x i / m`. -/
theorem hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl (hu : (u : L) = π) (hπ : σ π = π)
    (hm : m ≠ 0) {x : ι → Multiplicative ℤ} (h : w ^ m = SemidirectProduct.inl x) :
    (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes π
      fun i ↦ ((-(x i).toAdd : ℤ) / m : ℚ) := by
  have hσ : GeneralLinearGroup.map σ (iwahoriWeylLift u w) = iwahoriWeylLift u w := by
    rw [map_iwahoriWeylLift]
    exact congrArg (iwahoriWeylLift · w) (Units.ext (by simp [hu, hπ]))
  refine hasNewtonSlopes_mk_of_twistedNorm_eq_diagonal hm ?_
  rw [twistedNorm_eq_pow_of_apply_eq_self _ hσ, ← map_pow, h, iwahoriWeylLift_inl,
    GeneralLinearGroup.coe_diagonal_apply]
  simp only [Units.val_zpow_eq_zpow_val, hu]

/-- If a nonzero power of `w` is the translation by a constant vector, the class of the lift of `w`
for a unit `π` fixed by `σ` is basic. -/
theorem isBasic_mk_iwahoriWeylLift_of_pow_eq_inl (hu : (u : L) = π) (hπ : σ π = π) (hm : m ≠ 0)
    {d : ℤ} (h : w ^ m = SemidirectProduct.inl fun _ ↦ .ofAdd d) :
    (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).IsBasic π :=
  isBasic_iff.2 ⟨_, hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl hu hπ hm h⟩

/-- **Newton slopes from an axis.** The slopes of the lift of `w`, for a unit `π` fixed by `σ`, are
the numbers `ν i` if `ν` is invariant under the permutation of `w` and some `y : ι → ℚ` satisfies
`w y = y - ν`, for the affine action of `w` on `ι → ℚ`. No power of `w` needs to be computed. -/
theorem hasNewtonSlopes_mk_iwahoriWeylLift_of_forall_eq (hu : (u : L) = π) (hπ : σ π = π)
    {y ν : ι → ℚ} (hν : ∀ i, ν (w.right i) = ν i)
    (hy : ∀ i, y i + (w.left (w.right i)).toAdd = y (w.right i) - ν i) :
    (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes π ν := by
  -- By induction, `w ^ r y = y - r ν`
  have key (r : ℕ) (i) : y i + ((w ^ r).left ((w ^ r).right i)).toAdd =
      y ((w ^ r).right i) - r * ν i := by
    induction r generalizing i with
    | zero => simp
    | succ r ih =>
      have h := ih (w.right i)
      have hr : (w ^ (r + 1)).right i = (w ^ r).right (w.right i) := by rw [pow_succ]; simp
      have hl : ((w ^ (r + 1)).left ((w ^ (r + 1)).right i)).toAdd =
          ((w ^ r).left ((w ^ r).right (w.right i))).toAdd + (w.left (w.right i)).toAdd := by
        rw [hr, pow_succ]; simp
      rw [hl, hr]
      rw [hν] at h
      push_cast
      linarith [hy i]
  have hr : w.right ^ orderOf w.right = 1 := pow_orderOf_eq_one _
  have hr0 : orderOf w.right ≠ 0 := (orderOf_pos _).ne'
  have hw : (w ^ orderOf w.right).right = 1 := by
    rw [← hr]; exact map_pow SemidirectProduct.rightHom w _
  have h := hasNewtonSlopes_mk_iwahoriWeylLift_of_pow_eq_inl hu hπ hr0
    (x := (w ^ orderOf w.right).left) (w := w) (SemidirectProduct.ext rfl hw)
  convert h using 2 with i
  have := key (orderOf w.right) i
  rw [hw, Perm.one_apply] at this
  rw [eq_div_iff (Nat.cast_ne_zero.mpr hr0)]
  push_cast
  linarith

/-- **Monomial matrices realize all slope tuples with integral multiplicities.** Let `σ` fix the
unit `π`. If each slope `λ` in the tuple `s`, occurring with multiplicity `m`, has `m λ ∈ ℤ`, then
the lift of some element of `ℤ ^ ι ⋊ Perm ι` has the Newton slopes `s`. -/
theorem exists_hasNewtonSlopes_mk_iwahoriWeylLift (hu : (u : L) = π) (hπ : σ π = π) {s : ι → ℚ}
    (hs : ∀ i, ∃ z : ℤ, (#{j | s j = s i} : ℚ) * s i = z) :
    ∃ w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι,
      (mk (GeneralLinearGroup.map σ) (iwahoriWeylLift u w)).HasNewtonSlopes π s := by
  obtain ⟨k, m, ε, hk, hs, hε⟩ := exists_equiv_sigma_fin_and_eq_div hs
  -- the permutation has one cycle for each slope
  let ρ : Perm (Σ q, Fin (k q)) := Equiv.sigmaCongrRight fun q ↦ finRotate (k q)
  refine ⟨⟨fun i ↦ .ofAdd (if ((ε i).2 : ℕ) = 0 then -m (ε i).1 else 0),
    ε.trans (ρ.trans ε.symm)⟩, hasNewtonSlopes_mk_iwahoriWeylLift_of_forall_eq hu hπ
      (y := fun i ↦ (ε i).2 * s i) (fun i ↦ ?_) fun i ↦ ?_⟩
  · simp [← hε, ρ]
  · have h1 : s i = m (ε i).1 / k (ε i).1 := (hε i).symm.trans (hs _)
    have h2 : s (ε.symm (ρ (ε i))) = s i := by simp [← hε, ρ]
    have hk' : (k (ε i).1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hk _)
    have h3 : (ρ (ε i)).1 = (ε i).1 := rfl
    have h4 : ((ε (ε.symm (ρ (ε i)))).2 : ℕ) =
        if ((ε i).2 : ℕ) + 1 = k (ε i).1 then 0 else ((ε i).2 : ℕ) + 1 := by
      rw [Equiv.apply_symm_apply]
      exact Fin.coe_finRotate_eq_ite _
    simp only [Equiv.trans_apply, h2, h4, Equiv.apply_symm_apply, h3, toAdd_ofAdd]
    split_ifs with h h' h'
    · have h' : (((ε i).2 : ℕ) : ℚ) + 1 = k (ε i).1 := by exact_mod_cast h
      rw [← h'] at hk'
      rw [h1, ← h']
      push_cast
      field_simp
      ring
    · exact absurd rfl h'
    · simp at h'
    · push_cast
      ring

/-- **The Kottwitz invariant of a lift.** The class of the lift of `w` for a uniformizer has the
Kottwitz invariant `-∑ i, xᵢ`, where `x` is the translation part of `w`. -/
theorem kottwitzInvariant_mk_iwahoriWeylLift {R : Type*} [CommRing R] {σ : R →+* R}
    {v : Valuation R ℤᵐ⁰} {u : Rˣ} (hv : ∀ x, v (σ x) = v x)
    (hvu : v u = WithZero.exp (-1))
    (w : PermutationWreathProduct (Multiplicative ℤ) (Perm ι) ι) :
    kottwitzInvariant hv (.mk _ (iwahoriWeylLift u w)) = -∑ i, (w.left i).toAdd := by
  rw [kottwitzInvariant_mk, ord_det_iwahoriWeylLift, Valuation.ord_def, hvu]
  simp

end MonoidHom.TwistedConjClasses
