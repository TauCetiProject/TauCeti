/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Finsupp.Span
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Traces generate the invariant polynomials in matrix entries

Let `Y` be a multiplicative family of `n × n` matrices over a field `k` of characteristic zero,
parametrized by the points of a type `X`, and let the invertible rational matrices act on `X` by
conjugation of `Y`. This file proves the first fundamental theorem for matrix invariants of
Procesi and Razmyslov in this form: each subalgebra of functions `X → k` that contains the traces
of the members of `Y` contains every invariant polynomial in the entries of `Y`.

## Main results

* `Matrix.mem_span_permMatrixHom_piCongrLeft'`: over an infinite field in which `d !` is nonzero,
  a matrix that commutes with the Kronecker power of every invertible matrix is a linear
  combination of the factor-permutation matrices.
* `TauCeti.mem_of_forall_trace_mem`: the traces of a multiplicative matrix family generate the
  invariant polynomials in its entries.

## Implementation notes

A polynomial in the entries is a finite sum of coefficients `x ↦ c * tr (A * ⨂ l, Y (w l) x)` with
rational matrices `A`. The orthogonal projection for the trace pairing,
`TauCeti.exists_equivariant_projection`, replaces a coefficient matrix that is fixed modulo the
other summands by a fixed matrix. Schur–Weyl duality,
`Matrix.mem_span_permMatrixHom_piCongrLeft'`, writes a fixed matrix as a linear combination of
factor-permutation matrices. Each cycle of a permutation contributes one trace of a word, by
`TauCeti.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem`.

## References

* C. Procesi, *The invariant theory of n×n matrices*, Adv. Math. 19 (1976).
-/

public section

open Equiv Module

open scoped Nat

noncomputable section

namespace Matrix

variable {k : Type*} [Field k] [Infinite k] {n d : ℕ} [NeZero (d ! : k)]

/-- **Schur–Weyl duality for matrices.** Over an infinite field in which `d !` is nonzero, a
matrix that commutes with the Kronecker power `g^{⊗d}` of every invertible matrix `g` is a linear
combination of the factor-permutation matrices. -/
theorem mem_span_permMatrixHom_piCongrLeft' (A : Matrix (Fin d → Fin n) (Fin d → Fin n) k)
    (ha : ∀ g : GL (Fin n) k, A * g.val.kroneckerPower (Fin d) =
      g.val.kroneckerPower (Fin d) * A) :
    A ∈ Submodule.span k (Set.range fun σ : Perm (Fin d) ↦
      permMatrixHom (R := k) (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ)) := by
  -- Schur–Weyl duality applies to the endomorphism with matrix `A` in the monomial basis.
  obtain ⟨a, ha'⟩ := (AlgHom.mem_range _).mp <|
    (TauCeti.mem_range_permTensorActionAlgHom_iff_forall_commute_tensorPowerRep
      ((LinearMap.toMatrix (TauCeti.tensorPowerBasis k n d)
        (TauCeti.tensorPowerBasis k n d)).symm A)).mpr
      fun g ↦ (commute_iff_eq _ _).mpr <|
        (LinearMap.toMatrix (TauCeti.tensorPowerBasis k n d)
          (TauCeti.tensorPowerBasis k n d)).injective <| by
          rw [LinearMap.toMatrix_mul, LinearMap.toMatrix_mul, LinearEquiv.apply_symm_apply,
            TauCeti.toMatrix_tensorPowerRep]
          exact ha g
  rw [← LinearEquiv.apply_symm_apply (LinearMap.toMatrix (TauCeti.tensorPowerBasis k n d)
    (TauCeti.tensorPowerBasis k n d)) A, ← ha', TauCeti.permTensorActionAlgHom_eq_sum, map_sum]
  refine Submodule.sum_mem _ fun σ _ ↦ ?_
  rw [map_smul, TauCeti.toMatrix_permTensorAction]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨σ, rfl⟩)

end Matrix

namespace TauCeti

open Matrix

variable {n d : ℕ}

local notation "M" => Matrix (Fin d → Fin n) (Fin d → Fin n) ℚ

/-- Conjugation of a rational coefficient matrix by the Kronecker power of `g`. -/
private def conjugateTensor (g : GL (Fin n) ℚ) (A : M) : M :=
  g.val.kroneckerPower (Fin d) * A * (g⁻¹).val.kroneckerPower (Fin d)

/-- Conjugation by `g` preserves subtraction. -/
private theorem conjugateTensor_sub (g : GL (Fin n) ℚ) (X Y : M) :
    conjugateTensor g (X - Y) = conjugateTensor g X - conjugateTensor g Y := by
  simp only [conjugateTensor, Matrix.mul_sub, Matrix.sub_mul]

/-- Conjugation by the transpose of `g` is adjoint to conjugation by `g` for the trace
pairing. -/
private theorem trace_transpose_mul_conjugateTensor (g : GL (Fin n) ℚ) (X Y : M) :
    trace (Xᵀ * conjugateTensor g Y) =
      trace ((conjugateTensor (GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop X)ᵀ * Y) := by
  have hinv : (((GeneralLinearGroup.transposeMulEquiv (Fin n) g).unop)⁻¹ : GL (Fin n) ℚ).val =
      (g⁻¹).valᵀ := by
    rw [← MulOpposite.unop_inv, ← map_inv, GeneralLinearGroup.coe_unop_transposeMulEquiv]
  rw [conjugateTensor, conjugateTensor, hinv, GeneralLinearGroup.coe_unop_transposeMulEquiv,
    transpose_mul, transpose_mul, transpose_kroneckerPower, transpose_kroneckerPower,
    transpose_transpose, transpose_transpose]
  simp only [Matrix.mul_assoc]
  rw [trace_mul_comm ((g⁻¹).val.kroneckerPower (Fin d))]
  simp only [Matrix.mul_assoc]

/-- Suppose that conjugation preserves a subspace `U` of rational coefficient matrices, and that
conjugation fixes `A` modulo `U`. Then `A` is congruent modulo `U` to a linear combination of
factor-permutation matrices that conjugation fixes. -/
private theorem lift_fixed (U : Submodule ℚ M)
    (hu : ∀ g : GL (Fin n) ℚ, ∀ A ∈ U, conjugateTensor g A ∈ U)
    (A : M) (ha : ∀ g : GL (Fin n) ℚ, conjugateTensor g A - A ∈ U) :
    ∃ B ∈ Submodule.span ℚ (Set.range fun σ : Perm (Fin d) ↦
        permMatrixHom (R := ℚ) (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ)),
      A - B ∈ U ∧ ∀ g, conjugateTensor g B = B := by
  obtain ⟨P, hp, hfix, hc⟩ := exists_equivariant_projection U
  have fixed (g : GL (Fin n) ℚ) : conjugateTensor g (A - P A) = A - P A := by
    have he : P (conjugateTensor g A) = conjugateTensor g (P A) :=
      hc _ _ (trace_transpose_mul_conjugateTensor g) (hu g) (hu _) A
    have h := hfix _ (ha g)
    rw [map_sub, he] at h
    rw [conjugateTensor_sub]
    exact sub_eq_sub_iff_sub_eq_sub.mpr h.symm
  have : NeZero (d ! : ℚ) := ⟨Nat.cast_ne_zero.mpr d.factorial_ne_zero⟩
  refine ⟨A - P A, mem_span_permMatrixHom_piCongrLeft' _ fun g ↦ ?_, by simpa using hp A, fixed⟩
  calc
    (A - P A) * g.val.kroneckerPower (Fin d) =
        conjugateTensor g (A - P A) * g.val.kroneckerPower (Fin d) := by rw [fixed]
    _ = g.val.kroneckerPower (Fin d) * (A - P A) := by
      rw [conjugateTensor, Matrix.mul_assoc, ← kroneckerPower_mul, Units.inv_mul,
        kroneckerPower_one, Matrix.mul_one]

variable {k X H : Type*} [Field k] [CharZero k]

/-- The coefficient `x ↦ c * tr (A * ⨂ l, Y (w l) x)` of a rational matrix `A`, as a `ℚ`-linear
map. The scalar `c` gives arbitrary coefficients in `k`. -/
private def coeffFamily (Y : H → X → Matrix (Fin n) (Fin n) k) (c : k) (w : Fin d → H) :
    M →ₗ[ℚ] (X → k) where
  toFun A x := c * trace ((algebraMap ℚ k).mapMatrix A * kroneckerPi (fun l => Y (w l) x))
  map_add' A B := by
    funext x
    simp only [map_add, Matrix.add_mul, trace_add, mul_add, Pi.add_apply]
  map_smul' q A := by
    funext x
    have e : (algebraMap ℚ k).mapMatrix (q • A) =
        (q : k) • (algebraMap ℚ k).mapMatrix A := by
      ext i j
      simp [RingHom.mapMatrix_apply]
    simp [e, Rat.smul_def, mul_left_comm]

variable (Y : H → X → Matrix (Fin n) (Fin n) k) (act : GL (Fin n) ℚ → X → X)
    (hy : ∀ g w x, Y w (act g x) = (algebraMap ℚ k).mapMatrix (g⁻¹).val *
      Y w x * (algebraMap ℚ k).mapMatrix g.val)

include hy in
/-- Conjugation of the coefficient matrix corresponds to precomposition by `act g`. -/
private theorem coeff_action (c : k) (w : Fin d → H) (g : GL (Fin n) ℚ) (A : M) :
    coeffFamily Y c w (conjugateTensor g A) = coeffFamily Y c w A ∘ act g := by
  funext x
  simp only [Function.comp_apply, coeffFamily, LinearMap.coe_mk, AddHom.coe_mk,
    conjugateTensor, RingHom.mapMatrix_apply, Matrix.map_mul, kroneckerPower_map, hy,
    kroneckerPi_mul]
  simp only [kroneckerPower_eq_kroneckerPi]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Every polynomial in the entries of `Y` is a finite sum of scaled tensor coefficients
`coeffFamily Y c w A`. -/
private theorem entries_mem (f : X → k)
    (hf : f ∈ Algebra.adjoin k (Set.range fun t : H × Fin n × Fin n =>
      fun x => Y t.1 x t.2.1 t.2.2)) :
    f ∈ ⨆ b : Σ d : ℕ, k × (Fin d → H), (coeffFamily Y b.2.1 b.2.2).range := by
  let S := ⨆ b : Σ d : ℕ, k × (Fin d → H), (coeffFamily Y b.2.1 b.2.2).range
  let E := Set.range fun t : H × Fin n × Fin n => fun x => Y t.1 x t.2.1 t.2.2
  have prod (v : X → k) (hv : v ∈ Submonoid.closure E) :
      ∃ (d : ℕ) (w : Fin d → H) (i j : Fin d → Fin n),
        v = fun x => ∏ l, Y (w l) x (i l) (j l) := by
    induction hv using Submonoid.closure_induction_left with
    | one => exact ⟨0, Fin.elim0, Fin.elim0, Fin.elim0, by ext; simp⟩
    | mul_left u hu v _ ih =>
      obtain ⟨⟨a, i, j⟩, rfl⟩ := hu
      rcases ih with ⟨d, w, p, q, rfl⟩
      exact ⟨d + 1, Fin.cons a w, Fin.cons i p, Fin.cons j q, by ext; simp [Fin.prod_univ_succ]⟩
  have h : f ∈ Submodule.span k (Submonoid.closure E : Set (X → k)) := by
    rw [← Algebra.adjoin_eq_span]
    exact hf
  clear hf
  suffices ∀ c : k, c • f ∈ S by simpa using this 1
  induction h using Submodule.span_induction with
  | mem v hv =>
    intro c
    obtain ⟨d, w, i, j, rfl⟩ := prod v hv
    refine Submodule.mem_iSup_of_mem ⟨d, c, w⟩ ⟨single j i 1, ?_⟩
    funext x
    simp [coeffFamily, RingHom.mapMatrix_apply, Matrix.map_single, trace_single_mul,
      kroneckerPi_apply]
  | zero => intro c; simp
  | add v u _ _ hv hu => intro c; rw [smul_add]; exact S.add_mem (hv c) (hu c)
  | smul a v _ hv => intro c; rw [smul_smul]; exact hv _

include hy in
/-- Precomposition by `act g` preserves each finite sum of coefficient spaces. -/
private theorem comp_act_mem (s : Finset (Σ d : ℕ, k × (Fin d → H))) (g : GL (Fin n) ℚ)
    (v : X → k) (hv : v ∈ ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range) :
    v ∘ act g ∈ ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range := by
  classical
  refine Submodule.iSup_induction (fun b => ⨆ _ : b ∈ s, (coeffFamily Y b.2.1 b.2.2).range)
    (motive := fun v => v ∘ act g ∈ ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range) hv ?_
    (Submodule.zero_mem _) (fun _ _ => Submodule.add_mem _)
  intro b v hv
  by_cases hb : b ∈ s
  · rw [iSup_pos hb] at hv
    obtain ⟨A, rfl⟩ := hv
    rw [← coeff_action Y act hy]
    exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨_, rfl⟩)
  · have hv0 : v = 0 := by simpa [hb] using hv
    rw [hv0]
    exact Submodule.zero_mem _

/-- The coefficient of a linear combination of factor-permutation matrices belongs to `S`. -/
private theorem coeff_mem [Mul H]
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (S : Subalgebra k (X → k))
    (ht : ∀ a, (fun x => (Y a x).trace) ∈ S) (c : k) (w : Fin d → H)
    (B : M) (hb : B ∈ Submodule.span ℚ (Set.range fun σ : Perm (Fin d) ↦
        permMatrixHom (R := ℚ) (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ))) :
    coeffFamily Y c w B ∈ S := by
  induction hb using Submodule.span_induction with
  | zero => simp
  | add a b _ _ ha hb => rw [map_add]; exact S.add_mem ha hb
  | smul q a _ ha => rw [map_smul]; exact (S.toSubmodule.restrictScalars ℚ).smul_mem q ha
  | mem p hp =>
    obtain ⟨σ, rfl⟩ := hp
    have h := trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem Y hm S ht σ.symm w
    rw [Equiv.symm_symm] at h
    -- The entries of a permutation matrix are `0` and `1`, so `algebraMap ℚ k` fixes it.
    have e : coeffFamily Y c w (permMatrixHom (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ)) =
        c • fun x ↦ (permMatrixHom (R := k) (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ) *
          kroneckerPi fun l ↦ Y (w l) x).trace := by
      funext x
      simp only [coeffFamily, LinearMap.coe_mk, AddHom.coe_mk, RingHom.mapMatrix_apply,
        Pi.smul_apply, smul_eq_mul, permMatrixHom_apply, Perm.permMatrix, PEquiv.map_toMatrix]
    rw [e]
    exact S.smul_mem h c

/-- **Procesi–Razmyslov first fundamental theorem for simultaneous conjugation.**
Let `k` be a field of characteristic zero, and let `S` be a subalgebra of the functions `X → k`
that contains the trace of each member of the multiplicative matrix family `Y`. Then `S` contains
each polynomial in the entries of `Y` that is invariant under the maps `act g` for the invertible
rational matrices `g`. The maps `act g` must implement conjugation on `Y` as `hy` states; they need
not satisfy the laws of an action. -/
theorem mem_of_forall_trace_mem [Mul H] (Y : H → X → Matrix (Fin n) (Fin n) k)
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (act : GL (Fin n) ℚ → X → X)
    (hy : ∀ g w x, Y w (act g x) = (algebraMap ℚ k).mapMatrix (g⁻¹).val *
      Y w x * (algebraMap ℚ k).mapMatrix g.val)
    (S : Subalgebra k (X → k)) (ht : ∀ a, (fun x => (Y a x).trace) ∈ S)
    (f : X → k) (hf : f ∈ Algebra.adjoin k (Set.range fun t : H × Fin n × Fin n =>
      fun x => Y t.1 x t.2.1 t.2.2)) (hfix : ∀ g, f ∘ act g = f) : f ∈ S := by
  classical
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (entries_mem Y f hf)
  clear hf
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hf0 : f = 0 := by simpa using hs
    exact hf0 ▸ S.zero_mem
  | @insert b s _ ih =>
    rw [Finset.iSup_insert] at hs
    obtain ⟨_, ⟨A, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    set U := ⨆ i ∈ s, (coeffFamily Y i.2.1 i.2.2).range
    let L := coeffFamily Y b.2.1 b.2.2
    have hu (g : GL (Fin n) ℚ) : ∀ C ∈ U.comap L, conjugateTensor g C ∈ U.comap L := by
      intro C hc
      rw [Submodule.mem_comap, show L (conjugateTensor g C) = L C ∘ act g from
        coeff_action Y act hy _ _ _ _]
      exact comp_act_mem Y act hy s g _ hc
    have ha (g : GL (Fin n) ℚ) : conjugateTensor g A - A ∈ U.comap L := by
      rw [Submodule.mem_comap, map_sub, show L (conjugateTensor g A) = L A ∘ act g from
        coeff_action Y act hy _ _ _ _]
      have e : L A ∘ act g - L A = v - v ∘ act g := by
        apply sub_eq_sub_iff_add_eq_add.mpr
        rw [add_comm v]
        exact hfix g
      rw [e]
      exact U.sub_mem hv (comp_act_mem Y act hy s g _ hv)
    obtain ⟨B, hb, hab, fixed⟩ := lift_fixed _ hu A ha
    have hg (g : GL (Fin n) ℚ) : L B ∘ act g = L B := by
      rw [show L B ∘ act g = L (conjugateTensor g B) from
        (coeff_action Y act hy _ _ _ _).symm, fixed]
    have good : L B ∈ S := coeff_mem Y hm S ht b.2.1 b.2.2 B hb
    have hr : L A + v - L B ∈ U := by
      rw [add_sub_right_comm, ← map_sub]
      exact U.add_mem hab hv
    have hr' := ih _ (fun g => congrArg₂ (· - ·) (hfix g) (hg g)) hr
    simpa using S.add_mem hr' good

end TauCeti

end
