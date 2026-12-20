/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.RingTheory.Adjoin.Basic
public import TauCeti.LinearAlgebra.Matrix.Kronecker.Power
public import TauCeti.RepresentationTheory.Symmetric.TensorAction.GeneralLinear
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.LinearAlgebra.Finsupp.Span
import TauCeti.Algebra.Algebra.Pi
import TauCeti.Algebra.Group.Hom.Conj
import TauCeti.LinearAlgebra.Matrix.Congruence
import TauCeti.LinearAlgebra.Matrix.Kronecker.CyclicTrace
import TauCeti.LinearAlgebra.Matrix.Trace.TransposeMul

/-!
# Traces generate the invariant polynomials in matrix entries

Let `Y` be a multiplicative family of `n × n` matrices over a commutative algebra `A`, whose base
ring `R` is a `ℚ`-algebra. For each invertible rational matrix `g`, let `θ g` be an endomorphism of
`A` that conjugates `Y` by `g`. This file proves the first fundamental theorem for matrix invariants
of Procesi and Razmyslov in this form: each subalgebra of `A` that contains the traces of the
members of `Y` contains every polynomial in the entries of `Y` that all `θ g` fix. An example is the
algebra of functions on a set on which the invertible rational matrices act.

## Main results

* `TauCeti.mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq`: the traces of a multiplicative
  matrix family over a commutative algebra generate the invariant polynomials in its entries.
* `TauCeti.mem_of_forall_trace_mem_of_mem_adjoin_of_comp_eq`: the case of the algebra of functions
  on a set.
* `Matrix.mem_adjoin_trace_of_map_eq`: the statement for invariance under rational matrices.
* `Matrix.mem_adjoin_trace_of_smul_eq`: the statement for an action of `GL n k`.
* `Matrix.mem_adjoin_trace_monoidHom_of_smul_eq`: the invariants of a representation of a monoid
  are polynomials in the values of its character.
* `Matrix.mem_adjoin_trace_freeGroup_of_smul_eq`: the invariants of a tuple of invertible matrices
  and their inverses are polynomials in the traces of words.

The last four theorems are about any matrices `Y h`, which need not form a multiplicative family.
Their products are such a family, indexed by the free monoid. So each invariant polynomial in the
entries of the `Y h` is a polynomial in the traces of their products.

## Implementation notes

A polynomial in the entries is a finite sum of coefficients `c • tr (B * ⨂ l, Y (w l))` with
rational matrices `B`. The orthogonal projection for the trace pairing,
`Matrix.exists_trace_transpose_mul_orthogonal_projection_commute`, replaces a coefficient matrix
that is fixed modulo the other summands by a fixed matrix. Schur–Weyl duality in matrix form,
`Matrix.mem_span_permMatrixHom_piCongrLeft'`, writes a fixed matrix as a linear combination of
factor-permutation matrices. Each cycle of a permutation contributes one trace of a word, by
`TauCeti.trace_permMatrixHom_piCongrLeft'_mul_kroneckerPi_mem`.

## References

* C. Procesi, *The invariant theory of `n × n` matrices*, Advances in Mathematics 19 (1976).
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), 719–891, Remark 11.8.
-/

public section

open Equiv Module

noncomputable section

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
  rw [conjugateTensor, conjugateTensor, hinv, GeneralLinearGroup.coe_unop_transposeMulEquiv]
  simp only [transpose_mul, transpose_kroneckerPower, transpose_transpose, Matrix.mul_assoc]
  rw [trace_mul_comm ((g⁻¹).val.kroneckerPower (Fin d)), Matrix.mul_assoc, Matrix.mul_assoc]

open scoped Nat in
/-- Suppose that conjugation preserves a subspace `U` of rational coefficient matrices, and that
conjugation fixes `A` modulo `U`. Then `A` is congruent modulo `U` to a linear combination of
factor-permutation matrices that conjugation fixes. -/
private theorem lift_fixed (U : Submodule ℚ M)
    (hu : ∀ g : GL (Fin n) ℚ, ∀ A ∈ U, conjugateTensor g A ∈ U)
    (A : M) (ha : ∀ g : GL (Fin n) ℚ, conjugateTensor g A - A ∈ U) :
    ∃ B ∈ Submodule.span ℚ (Set.range fun σ : Perm (Fin d) ↦
        permMatrixHom (R := ℚ) (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ)),
      A - B ∈ U ∧ ∀ g, conjugateTensor g B = B := by
  obtain ⟨P, hp, hfix, -, hc⟩ := exists_trace_transpose_mul_orthogonal_projection_commute U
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

section Algebra

variable {R A H : Type*} [CommRing R] [CommRing A] [Algebra R A] [Algebra ℚ A]

/-- The coefficient `c • tr (B * ⨂ l, Y (w l))` of a rational matrix `B`, as a `ℚ`-linear map. The
scalar `c` gives arbitrary coefficients in `R`. -/
private def coeffFamily (Y : H → Matrix (Fin n) (Fin n) A) (c : R) (w : Fin d → H) :
    M →ₗ[ℚ] A :=
  c • ((traceLinearMap _ ℚ A).comp (LinearMap.mulRight ℚ (kroneckerPi fun l ↦ Y (w l)))).comp
    (Algebra.linearMap ℚ A).mapMatrix

private theorem coeffFamily_apply (Y : H → Matrix (Fin n) (Fin n) A) (c : R) (w : Fin d → H)
    (B : M) : coeffFamily Y c w B =
      c • trace ((algebraMap ℚ A).mapMatrix B * kroneckerPi fun l ↦ Y (w l)) :=
  rfl

variable (Y : H → Matrix (Fin n) (Fin n) A) (θ : GL (Fin n) ℚ → A →ₐ[R] A)
    (hθ : ∀ g h, (Y h).map (θ g) =
      (g⁻¹).val.map (algebraMap ℚ A) * Y h * g.val.map (algebraMap ℚ A))

include hθ in
/-- Conjugation of the coefficient matrix corresponds to the endomorphism `θ g`. -/
private theorem coeff_action (c : R) (w : Fin d → H) (g : GL (Fin n) ℚ) (B : M) :
    coeffFamily Y c w (conjugateTensor g B) = θ g (coeffFamily Y c w B) := by
  have hB : ((algebraMap ℚ A).mapMatrix B).map (θ g) = (algebraMap ℚ A).mapMatrix B := by
    ext i j
    exact RingHom.congr_fun (RingHom.ext_rat ((θ g : A →+* A).comp (algebraMap ℚ A))
      (algebraMap ℚ A)) (B i j)
  rw [coeffFamily_apply, coeffFamily_apply, map_smul, AddMonoidHom.map_trace (θ g), Matrix.map_mul,
    map_kroneckerPi, hB]
  simp only [conjugateTensor, hθ, RingHom.mapMatrix_apply, Matrix.map_mul, map_kroneckerPower,
    kroneckerPi_mul]
  simp only [kroneckerPower_eq_kroneckerPi]
  congr 1
  rw [Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm]
  simp only [Matrix.mul_assoc]

/-- Every polynomial in the entries of `Y` is a finite sum of scaled tensor coefficients
`coeffFamily Y c w B`. -/
private theorem entries_mem (f : A)
    (hf : f ∈ Algebra.adjoin R {a | ∃ h i j, a = Y h i j}) :
    f ∈ ⨆ b : Σ d : ℕ, R × (Fin d → H), (coeffFamily Y b.2.1 b.2.2).range := by
  let S := ⨆ b : Σ d : ℕ, R × (Fin d → H), (coeffFamily Y b.2.1 b.2.2).range
  let E := Set.range fun t : H × Fin n × Fin n ↦ Y t.1 t.2.1 t.2.2
  have hE : {a | ∃ h i j, a = Y h i j} = E :=
    Set.ext fun a ↦ by simp [E, Prod.exists, eq_comm]
  rw [hE] at hf
  have prod (v : A) (hv : v ∈ Submonoid.closure E) :
      ∃ (d : ℕ) (w : Fin d → H) (i j : Fin d → Fin n), v = ∏ l, Y (w l) (i l) (j l) := by
    rw [← FreeMonoid.mrange_lift] at hv
    obtain ⟨l, rfl⟩ := hv
    refine ⟨l.toList.length, fun a ↦ l.toList[a].1, fun a ↦ l.toList[a].2.1,
      fun a ↦ l.toList[a].2.2, ?_⟩
    rw [FreeMonoid.lift_apply]
    exact (Fin.prod_univ_fun_getElem l.toList fun t ↦ Y t.1 t.2.1 t.2.2).symm
  have h : f ∈ Submodule.span R (Submonoid.closure E : Set A) := by
    rw [← Algebra.adjoin_eq_span]
    exact hf
  clear hf
  suffices ∀ c : R, c • f ∈ S by simpa using this 1
  induction h using Submodule.span_induction with
  | mem v hv =>
    intro c
    obtain ⟨d, w, i, j, rfl⟩ := prod v hv
    refine Submodule.mem_iSup_of_mem ⟨d, c, w⟩ ⟨single j i 1, ?_⟩
    simp [coeffFamily_apply, RingHom.mapMatrix_apply, Matrix.map_single, trace_single_mul,
      kroneckerPi_apply]
  | zero => intro c; simp
  | add v u _ _ hv hu => intro c; rw [smul_add]; exact S.add_mem (hv c) (hu c)
  | smul a v _ hv => intro c; rw [smul_smul]; exact hv _

include hθ in
/-- The endomorphism `θ g` preserves each finite sum of coefficient spaces. -/
private theorem map_mem (s : Finset (Σ d : ℕ, R × (Fin d → H))) (g : GL (Fin n) ℚ)
    (v : A) (hv : v ∈ ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range) :
    θ g v ∈ ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range := by
  classical
  refine Submodule.iSup_induction (fun b ↦ ⨆ _ : b ∈ s, (coeffFamily Y b.2.1 b.2.2).range)
    (motive := fun v ↦ θ g v ∈ ⨆ b ∈ s, (coeffFamily Y b.2.1 b.2.2).range) hv ?_
    (by rw [map_zero]; exact Submodule.zero_mem _)
    (fun _ _ ha hb ↦ by rw [map_add]; exact Submodule.add_mem _ ha hb)
  intro b v hv
  by_cases hb : b ∈ s
  · rw [iSup_pos hb] at hv
    obtain ⟨B, rfl⟩ := hv
    rw [← coeff_action Y θ hθ]
    exact Submodule.mem_iSup_of_mem b (Submodule.mem_iSup_of_mem hb ⟨_, rfl⟩)
  · have hv0 : v = 0 := by simpa [hb] using hv
    rw [hv0, map_zero]
    exact Submodule.zero_mem _

variable [Algebra ℚ R] [IsScalarTower ℚ R A]

/-- The coefficient of a linear combination of factor-permutation matrices belongs to `S`. -/
private theorem coeff_mem [Mul H] (hm : ∀ a b, Y (a * b) = Y a * Y b) (S : Subalgebra R A)
    (ht : ∀ a, (Y a).trace ∈ S) (c : R) (w : Fin d → H)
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
    -- The entries of a permutation matrix are `0` and `1`, so `algebraMap ℚ A` fixes it.
    have e : (algebraMap ℚ A).mapMatrix (permMatrixHom (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ)) =
        permMatrixHom (R := A) (Equiv.piCongrLeft' (fun _ ↦ Fin n) σ) := by
      simp only [RingHom.mapMatrix_apply, permMatrixHom_apply, Perm.permMatrix,
        PEquiv.map_toMatrix]
    rw [coeffFamily_apply, e]
    exact S.smul_mem h c

/-- **Procesi–Razmyslov first fundamental theorem for simultaneous conjugation.**
Let `R` be a commutative `ℚ`-algebra, `A` a commutative `R`-algebra, and `S` a subalgebra of `A`
that contains the trace of each member of the multiplicative matrix family `Y` over `A`. Then `S`
contains each polynomial in the entries of `Y` that is fixed by the endomorphisms `θ g` for the
invertible rational matrices `g`. The maps `θ g` must implement conjugation on `Y` as `hθ` states;
they need not satisfy the laws of an action. -/
theorem mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq [Mul H]
    (Y : H → Matrix (Fin n) (Fin n) A) (hm : ∀ a b, Y (a * b) = Y a * Y b)
    (θ : GL (Fin n) ℚ → A →ₐ[R] A)
    (hθ : ∀ g h, (Y h).map (θ g) =
      (g⁻¹).val.map (algebraMap ℚ A) * Y h * g.val.map (algebraMap ℚ A))
    (S : Subalgebra R A) (ht : ∀ a, (Y a).trace ∈ S)
    (f : A) (hf : f ∈ Algebra.adjoin R {a | ∃ h i j, a = Y h i j})
    (hfix : ∀ g, θ g f = f) : f ∈ S := by
  classical
  obtain ⟨s, hs⟩ := Submodule.mem_iSup_iff_exists_finset.mp (entries_mem Y f hf)
  clear hf
  induction s using Finset.induction_on generalizing f with
  | empty =>
    have hf0 : f = 0 := by simpa using hs
    exact hf0 ▸ S.zero_mem
  | @insert b s _ ih =>
    rw [Finset.iSup_insert] at hs
    obtain ⟨_, ⟨B, rfl⟩, v, hv, rfl⟩ := Submodule.mem_sup.mp hs
    set U := ⨆ i ∈ s, (coeffFamily Y i.2.1 i.2.2).range
    set L := coeffFamily Y b.2.1 b.2.2 with hLdef
    have hL (g : GL (Fin n) ℚ) (C : Matrix (Fin b.1 → Fin n) (Fin b.1 → Fin n) ℚ) :
        L (conjugateTensor g C) = θ g (L C) := by
      rw [hLdef]
      exact coeff_action Y θ hθ _ _ _ _
    have hu (g : GL (Fin n) ℚ) : ∀ C ∈ U.comap L, conjugateTensor g C ∈ U.comap L := by
      intro C hc
      rw [Submodule.mem_comap, hL]
      exact map_mem Y θ hθ s g _ hc
    have ha (g : GL (Fin n) ℚ) : conjugateTensor g B - B ∈ U.comap L := by
      have e : θ g (L B) - L B = v - θ g v := by
        rw [sub_eq_sub_iff_add_eq_add, ← map_add, hfix g, add_comm]
      rw [Submodule.mem_comap, map_sub, hL, e]
      exact U.sub_mem hv (map_mem Y θ hθ s g _ hv)
    obtain ⟨C, hc, hbc, fixed⟩ := lift_fixed _ hu B ha
    have hg (g : GL (Fin n) ℚ) : θ g (L C) = L C := by rw [← hL, fixed]
    have hr : L B + v - L C ∈ U := by
      rw [add_sub_right_comm, ← map_sub]
      exact U.add_mem hbc hv
    have h := S.add_mem (ih _ (fun g ↦ by rw [map_sub, hfix g, hg g]) hr)
      (coeff_mem Y hm S ht b.2.1 b.2.2 C hc)
    rwa [sub_add_cancel] at h

end Algebra

/-- **The first fundamental theorem for functions.**
Let `k` be a commutative `ℚ`-algebra, and let `S` be a subalgebra of the functions `X → k`
that contains the trace of each member of the multiplicative matrix family `Y`. Then `S` contains
each polynomial in the entries of `Y` that is invariant under the maps `act g` for the invertible
rational matrices `g`. The maps `act g` must implement conjugation on `Y` as `hy` states; they need
not satisfy the laws of an action. -/
theorem mem_of_forall_trace_mem_of_mem_adjoin_of_comp_eq {k X H : Type*} [CommRing k] [Algebra ℚ k]
    [Mul H] (Y : H → X → Matrix (Fin n) (Fin n) k)
    (hm : ∀ a b x, Y (a * b) x = Y a x * Y b x) (act : GL (Fin n) ℚ → X → X)
    (hy : ∀ g w x, Y w (act g x) =
      (g⁻¹).val.map (algebraMap ℚ k) * Y w x * g.val.map (algebraMap ℚ k))
    (S : Subalgebra k (X → k)) (ht : ∀ a, (fun x ↦ (Y a x).trace) ∈ S)
    (f : X → k) (hf : f ∈ Algebra.adjoin k {a | ∃ h i j, a = fun x ↦ Y h x i j})
    (hfix : ∀ g, f ∘ act g = f) : f ∈ S := by
  refine mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq (fun h ↦ piRingEquiv.symm (Y h))
    (fun a b ↦ ?_) (fun g ↦ AlgHom.funLeft k (fun _ ↦ k) (act g)) (fun g h ↦ ?_) S (fun a ↦ ?_)
    f hf fun g ↦ funext fun x ↦ (AlgHom.funLeft_apply _ _ _).trans (congrFun (hfix g) x)
  · rw [← map_mul]
    exact congrArg _ (funext (hm a b))
  · ext i j x
    simpa [Matrix.mul_apply, Finset.sum_apply] using congr_fun₂ (hy g h x) i j
  · convert ht a using 1
    ext x
    simp [trace, Finset.sum_apply]

end TauCeti

namespace Matrix

variable {n : ℕ} {H : Type*}

/-- The matrix of `GeneralLinearGroup.map f g` is the image of the matrix `g` under `f`. -/
private theorem val_map_eq_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (g : GL (Fin n) R) : (GeneralLinearGroup.map f g).val = g.val.map f := by
  ext i j
  rw [GeneralLinearGroup.map_apply, map_apply]

/-- Let `σ` be a ring endomorphism that conjugates the matrices `ρ (of i)` by `c`. If homomorphisms
from `F` are determined by their values on the elements `of i`, then `σ` conjugates each `ρ x`. -/
private theorem map_eq_conj_of_forall_of {A F I : Type*} [CommRing A] [Monoid F] (of : I → F)
    (hof : ∀ f f' : F →* Matrix (Fin n) (Fin n) A, (∀ i, f (of i) = f' (of i)) → f = f')
    (ρ : F →* Matrix (Fin n) (Fin n) A) (σ : A →+* A) (c : GL (Fin n) A)
    (h : ∀ i, (ρ (of i)).map σ = (c⁻¹).val * ρ (of i) * c.val) (x : F) :
    (ρ x).map σ = (c⁻¹).val * ρ x * c.val := by
  have e : (σ.mapMatrix (m := Fin n)).toMonoidHom.comp ρ = ρ.conj c⁻¹ := hof _ _ fun i ↦
    (h i).trans (ρ.conj_inv_apply c (of i)).symm
  exact (DFunLike.congr_fun e x).trans (ρ.conj_inv_apply c x)

/-- **The first fundamental theorem for matrix invariants.** Let `Y h` be matrices
over a commutative `R`-algebra `A`, where `R` is a commutative `ℚ`-algebra. For each invertible
rational matrix `g` let `φ g` be an endomorphism of `A` that conjugates all `Y h` by `g`. If a
polynomial in the entries of the `Y h` is fixed by all `φ g`, then it is a polynomial over
`R` in the traces of the products of the matrices `Y h`. No compatibility of the maps
`φ g` with products of matrices is assumed. -/
theorem mem_adjoin_trace_of_map_eq {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    [Algebra ℚ R] [Algebra ℚ A] [IsScalarTower ℚ R A]
    (Y : H → Matrix (Fin n) (Fin n) A) (φ : GL (Fin n) ℚ → A →ₐ[R] A)
    (hφ : ∀ g h, (Y h).map (φ g) =
      (g⁻¹).val.map (algebraMap ℚ A) * Y h * g.val.map (algebraMap ℚ A))
    {f : A} (hf : f ∈ Algebra.adjoin R {a | ∃ h i j, a = Y h i j}) (hfix : ∀ g, φ g f = f) :
    f ∈ Algebra.adjoin R {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  -- The products of the `Y h` are a multiplicative family, indexed by the free monoid.
  refine TauCeti.mem_of_forall_trace_mem_of_mem_adjoin_of_map_eq (FreeMonoid.lift Y)
    (map_mul _) φ (fun g w ↦ ?_) _ (fun w ↦ ?_) f (Algebra.adjoin_mono ?_ hf) hfix
  · rw [← val_map_eq_map, ← val_map_eq_map, map_inv]
    refine map_eq_conj_of_forall_of FreeMonoid.of (fun _ _ h ↦ FreeMonoid.hom_eq h)
      (FreeMonoid.lift Y) (φ g) _ (fun h ↦ ?_) w
    rw [FreeMonoid.lift_eval_of, ← map_inv, val_map_eq_map, val_map_eq_map]
    exact hφ g h
  · exact Algebra.subset_adjoin ⟨w.toList, congrArg trace (FreeMonoid.lift_apply Y w)⟩
  · rintro _ ⟨h, i, j, rfl⟩
    exact ⟨.of h, i, j, by rw [FreeMonoid.lift_eval_of]⟩

/-- **The first fundamental theorem for matrix invariants** over a commutative `ℚ`-algebra `k`:
the case of an action of `GL n k` by algebra automorphisms that conjugates the matrices `Y h`. -/
theorem mem_adjoin_trace_of_smul_eq {k A : Type*} [CommRing k] [Algebra ℚ k] [CommRing A]
    [Algebra k A] [MulSemiringAction (GL (Fin n) k) A] [SMulCommClass (GL (Fin n) k) k A]
    (Y : H → Matrix (Fin n) (Fin n) A)
    (hY : ∀ (g : GL (Fin n) k) h, (Y h).map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * Y h * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k {a | ∃ h i j, a = Y h i j})
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k {a | ∃ l : List H, a = trace (l.map Y).prod} := by
  let : Algebra ℚ A := Algebra.compHom A (algebraMap ℚ k)
  have : IsScalarTower ℚ k A := .of_algebraMap_eq fun _ ↦ rfl
  let ψ := GeneralLinearGroup.map (n := Fin n) (algebraMap ℚ k)
  refine mem_adjoin_trace_of_map_eq Y (fun g ↦ MulSemiringAction.toAlgHom k A (ψ g))
    (fun g h ↦ ?_) hf fun g ↦ hfix (ψ g)
  have e (g : GL (Fin n) ℚ) : (ψ g).val.map (algebraMap k A) = g.val.map (algebraMap ℚ A) := by
    rw [val_map_eq_map]
    ext i j
    exact (IsScalarTower.algebraMap_apply ℚ k A _).symm
  rw [← e, ← e, map_inv]
  exact hY (ψ g) h

/-- **Invariants of a representation are polynomials in its character.** Let `ρ` be a homomorphism
from a monoid to the matrices over a `k`-algebra `A`, and let `GL n k` act on `A` such
that it conjugates all `ρ γ`. Then each invariant polynomial in the entries of the `ρ γ` is a
polynomial in the traces of the `ρ γ`. -/
theorem mem_adjoin_trace_monoidHom_of_smul_eq {k A Γ : Type*} [CommRing k] [Algebra ℚ k]
    [CommRing A] [Algebra k A] [MulSemiringAction (GL (Fin n) k) A]
    [SMulCommClass (GL (Fin n) k) k A] [Monoid Γ] (ρ : Γ →* Matrix (Fin n) (Fin n) A)
    (hρ : ∀ (g : GL (Fin n) k) γ, (ρ γ).map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * ρ γ * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k {a | ∃ γ i j, a = ρ γ i j})
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k (Set.range fun γ ↦ trace (ρ γ)) := by
  refine Algebra.adjoin_mono ?_ (mem_adjoin_trace_of_smul_eq ρ hρ hf hfix)
  rintro _ ⟨l, rfl⟩
  refine ⟨l.prod, congrArg trace ?_⟩
  simpa [Function.comp_def] using map_list_prod ρ l

/-- **The first fundamental theorem for tuples of invertible matrices** over a commutative
`ℚ`-algebra `k`. If `GL n k` acts on `A` and conjugates the invertible matrices `X i`, then each
invariant polynomial in the entries of the `X i` and of their inverses is a polynomial in the traces
of the words in the `X i` and their inverses. -/
theorem mem_adjoin_trace_freeGroup_of_smul_eq {k A I : Type*} [CommRing k] [Algebra ℚ k]
    [CommRing A] [Algebra k A] [MulSemiringAction (GL (Fin n) k) A]
    [SMulCommClass (GL (Fin n) k) k A] (X : I → GL (Fin n) A)
    (hX : ∀ (g : GL (Fin n) k) i, (X i).val.map (g • ·) =
      (g⁻¹).val.map (algebraMap k A) * (X i).val * g.val.map (algebraMap k A))
    {f : A} (hf : f ∈ Algebra.adjoin k
      ({a | ∃ l i j, a = (X l).val i j} ∪ {a | ∃ l i j, a = (X l)⁻¹.val i j}))
    (hfix : ∀ g : GL (Fin n) k, g • f = f) :
    f ∈ Algebra.adjoin k (Set.range fun w : FreeGroup I ↦ trace (FreeGroup.lift X w).val) := by
  refine mem_adjoin_trace_monoidHom_of_smul_eq ((Units.coeHom _).comp (FreeGroup.lift X))
    (fun g w ↦ ?_) (Algebra.adjoin_mono ?_ hf) hfix
  · rw [← val_map_eq_map, ← val_map_eq_map, map_inv]
    refine map_eq_conj_of_forall_of FreeGroup.of FreeGroup.ext_hom _
      (MulSemiringAction.toRingHom (GL (Fin n) k) A g) _ (fun i ↦ ?_) w
    rw [MonoidHom.comp_apply, FreeGroup.lift_apply_of, Units.coeHom_apply, ← map_inv,
      val_map_eq_map, val_map_eq_map]
    exact hX g i
  · rintro _ (⟨l, i, j, rfl⟩ | ⟨l, i, j, rfl⟩)
    · exact ⟨FreeGroup.of l, i, j, by simp⟩
    · exact ⟨(FreeGroup.of l)⁻¹, i, j, by
        rw [MonoidHom.comp_apply, map_inv, FreeGroup.lift_apply_of, Units.coeHom_apply]⟩

end Matrix

end
