/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.IntegralOrder.Maximal
-- `Matrix.GeneralLinearGroup.innerAut` is the conjugation in the statements below.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.InnerAut
-- `Matrix.GeneralLinearGroup.coefficientLattice g` is the column lattice `g Rⁿ`.
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.CoefficientLattice
-- Non-public: a full lattice over a principal ideal domain is free.
import Mathlib.Algebra.Module.Lattice.Full

/-!
# Maximal orders in matrix algebras

Let `R` be a domain with fraction field `F`. The matrices with entries in `R` form an `R`-order
`M_n(R)` in `M_n(F)` (`TauCeti.IntegralOrder.IsOrder.matrix`). This file shows that it is a
maximal order when `R` is integrally closed, and that over a principal ideal domain the maximal
orders of `M_n(F)` are exactly its conjugates `g M_n(R) g⁻¹` for `g ∈ GL_n(F)`.

**Maximality.** If `Γ ⊇ M_n(R)` is an order and `x ∈ Γ`, the matrix units of `M_n(R)` pick out
the entries of `x`: `∑ₖ Eₖᵢ x Eⱼₖ` is the scalar matrix `x i j • 1`, which lies in `Γ` and is
therefore integral over `R`. So `x i j` is integral over `R`, hence lies in `R`. The argument
works verbatim for the matrices over the integral closure of `R` in any commutative `F`-algebra
`E` in which that integral closure is an order, for instance a number field.

**Conjugacy.** The conjugate `g M_n(R) g⁻¹` is the order of matrices preserving the column
lattice `g Rⁿ` (`Matrix.GeneralLinearGroup.mem_map_innerAut_bot_matrix_iff`). Conversely, given
any order `Λ`, the `R`-module spanned by the columns of its elements is a finitely generated
`Λ`-stable `R`-submodule `L` of `Fⁿ` containing `Rⁿ`. Over a principal ideal domain `L` is free
of rank `n`, so `L = g Rⁿ` for the matrix `g` whose columns are a basis of `L`, and then
`Λ ⊆ g M_n(R) g⁻¹`. Maximality of the conjugates, which follows from that of `M_n(R)`, turns this
into the classification of maximal orders.

## Main results

* `TauCeti.IntegralOrder.isMaximalOrder_integralClosure_matrix`: if the integral closure of `R`
  in a commutative `F`-algebra `E` is an order, the matrices over it form a maximal order in
  `M_n(E)`.
* `TauCeti.IntegralOrder.isMaximalOrder_bot_matrix`: for an integrally closed domain `R`, `M_n(R)`
  is a maximal `R`-order in `M_n(F)`.
* `TauCeti.IntegralOrder.IsOrder.exists_le_map_innerAut_bot_matrix`: over a principal ideal
  domain, every order in `M_n(F)` lies in some `g M_n(R) g⁻¹`.
* `TauCeti.IntegralOrder.isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix`: over a principal
  ideal domain, the maximal orders of `M_n(F)` are exactly the `g M_n(R) g⁻¹`.

## References

* J. Voight, *Quaternion algebras*, GTM 288, Lemma 10.5.3 and Corollary 10.5.5.
-/

public section

open Matrix Matrix.GeneralLinearGroup Module

namespace TauCeti.IntegralOrder

variable {n : Type*} [Fintype n] [DecidableEq n]

section Maximal

variable {R E : Type*} [CommRing R] [CommRing E] [Algebra R E]

/-- **Integral overrings of `M_n(R)`.** A subalgebra `Γ` of `M_n(E)` which contains the matrices
with entries in the image of `R`, and all of whose elements are integral over `R`, consists of
matrices with entries in the integral closure of `R` in `E`. -/
theorem le_integralClosure_matrix_of_forall_isIntegral {Γ : Subalgebra R (Matrix n n E)}
    (hle : (⊥ : Subalgebra R E).matrix ≤ Γ) (hΓ : ∀ x ∈ Γ, IsIntegral R x) :
    Γ ≤ (integralClosure R E).matrix := by
  intro x hx i j
  have hunit (k l : n) : single k l (1 : E) ∈ Γ :=
    hle ((single_mem_matrix (⊥ : Subalgebra R E).zero_mem).2 (⊥ : Subalgebra R E).one_mem)
  -- the matrix units pick out the scalar matrix `x i j • 1 = ∑ₖ Eₖᵢ x Eⱼₖ`, which lies in `Γ`
  have hscalar : algebraMap E (Matrix n n E) (x i j) ∈ Γ := by
    have : algebraMap E (Matrix n n E) (x i j) = ∑ k, single k i 1 * x * single j k 1 := by
      simp only [single_mul_mul_single, one_mul, mul_one, sum_single_eq_diagonal,
        algebraMap_eq_diagonal, Pi.algebraMap_def, Algebra.algebraMap_self, RingHom.id_apply]
    rw [this]
    exact Subalgebra.sum_mem _ fun k _ => Γ.mul_mem (Γ.mul_mem (hunit k i) hx) (hunit j k)
  have : Nonempty n := ⟨i⟩
  refine (isIntegral_algHom_iff ((Algebra.ofId E (Matrix n n E)).restrictScalars R)
    fun a b hab => ?_).1 (hΓ _ hscalar)
  simpa [algebraMap_eq_diagonal] using congrFun (congrFun hab i) i

variable {F : Type*} [CommRing F] [Algebra F E]

/-- **Matrices over the integral closure form a maximal order.** If the integral closure of `R`
in a commutative `F`-algebra `E` is an `R`-order, then the matrices with entries in it form a
maximal `R`-order in `M_n(E)`. -/
theorem isMaximalOrder_integralClosure_matrix (h : IsOrder F (integralClosure R E)) :
    IsMaximalOrder F ((integralClosure R E).matrix : Subalgebra R (Matrix n n E)) :=
  ⟨h.matrix, fun _ hΓ hle => le_integralClosure_matrix_of_forall_isIntegral
    (le_trans (b := (integralClosure R E).matrix)
      (fun _ hx i j => (bot_le : ⊥ ≤ integralClosure R E) (hx i j)) hle)
    fun _ hx => hΓ.isIntegral hx⟩

end Maximal

section Field

variable {R F : Type*} [CommRing R] [Field F] [Algebra R F] [IsFractionRing R F]

/-- **`M_n(R)` is a maximal order.** For an integrally closed domain `R` with fraction field `F`,
the matrices with entries in `R` form a maximal `R`-order in `M_n(F)`. -/
theorem isMaximalOrder_bot_matrix [IsIntegrallyClosed R] :
    IsMaximalOrder F ((⊥ : Subalgebra R F).matrix : Subalgebra R (Matrix n n F)) := by
  rw [← IsIntegrallyClosed.integralClosure_eq_bot R F]
  refine isMaximalOrder_integralClosure_matrix ?_
  rw [IsIntegrallyClosed.integralClosure_eq_bot]
  exact isOrder_bot

end Field

section PrincipalIdealRing

variable {R F : Type*} [CommRing R] [IsPrincipalIdealRing R] [Field F] [Algebra R F]
  [IsFractionRing R F]

/-- **Orders in `M_n(F)` over a principal ideal domain.** Every `R`-order `Λ` in `M_n(F)` lies in a
conjugate `g M_n(R) g⁻¹` of the matrices over `R`, for some `g ∈ GL_n(F)`. -/
theorem IsOrder.exists_le_map_innerAut_bot_matrix {Λ : Subalgebra R (Matrix n n F)}
    (hΛ : IsOrder F Λ) : ∃ g : GL n F, Λ ≤ (⊥ : Subalgebra R F).matrix.map
      ((innerAut g).restrictScalars R : Matrix n n F →ₐ[R] Matrix n n F) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  -- the lattice spanned by the columns of the elements of `Λ`
  let col (j : n) : Matrix n n F →ₗ[R] n → F := (mulVecBilin R F).flip (Pi.single j 1)
  let L : Submodule R (n → F) := ⨆ j, (Subalgebra.toSubmodule Λ).map (col j)
  have hcol (j : n) {x : Matrix n n F} (hx : x ∈ Λ) : x *ᵥ Pi.single j 1 ∈ L :=
    Submodule.mem_iSup_of_mem j ⟨x, hx, rfl⟩
  have hstab {y : Matrix n n F} (hy : y ∈ Λ) {v : n → F} (hv : v ∈ L) : y *ᵥ v ∈ L := by
    refine Submodule.iSup_induction _ (motive := fun v => y *ᵥ v ∈ L) hv (fun j v hv => ?_)
      (by simp) fun v w hv hw => by simpa [mulVec_add] using L.add_mem hv hw
    obtain ⟨x, hx, rfl⟩ := hv
    have := hcol j (Λ.mul_mem hy hx)
    rwa [← mulVec_mulVec] at this
  have hfg : L.FG := Submodule.fg_iSup _ fun j => (Module.Finite.iff_fg.1 hΛ.finite).map _
  -- `L` contains `Rⁿ`, so it is a full lattice, and free of rank `n` over `R`
  have : L.IsFullLattice F :=
    Submodule.IsFullLattice.of_le_of_fg F (M := Submodule.span R (Set.range (Pi.basisFun F n)))
      (Submodule.span_le.2 <| Set.range_subset_iff.2 fun j => by
        rw [Pi.basisFun_apply, SetLike.mem_coe]
        simpa only [one_mulVec] using hcol j Λ.one_mem) hfg
  have := Submodule.IsLattice.free F L
  have := Submodule.IsLattice.finite F L
  have hrank : finrank R L = Fintype.card n := by
    rw [Submodule.IsFullLattice.finrank_eq F L, finrank_fintype_fun_eq_card]
  let b : Basis n R L := (finBasisOfFinrankEq R L hrank).reindex (Fintype.equivFin n).symm
  let B : Basis n F (n → F) := b.extendOfIsFullLattice F
  -- `g` is the matrix whose columns are the basis vectors `b j`
  let g : GL n F := @unitOfInvertible _ _ _ ((Pi.basisFun F n).invertibleToMatrix B)
  have hg (c : n → R) : (g : Matrix n n F) *ᵥ (algebraMap R F ∘ c) = ↑(∑ j, c j • b j) := by
    ext i
    simp [g, mulVec, dotProduct, Basis.toMatrix_apply, B, Finset.sum_apply,
      Algebra.smul_def, mul_comm]
  have hL : (coefficientLattice g : Submodule R (n → F)) = L := by
    ext v
    rw [mem_coefficientLattice_iff]
    refine ⟨fun ⟨c, hc⟩ => hc ▸ hg c ▸ Subtype.prop _, fun hv => ⟨b.repr ⟨v, hv⟩, ?_⟩⟩
    rw [hg, b.sum_repr]
  refine ⟨g, fun x hx => (mem_map_innerAut_bot_matrix_iff g).2 fun v hv => ?_⟩
  rw [hL] at hv ⊢
  exact hstab hx hv

/-- **Maximal orders in `M_n(F)` over a principal ideal domain.** An `R`-order in `M_n(F)` is
maximal exactly when it is a conjugate `g M_n(R) g⁻¹` of the matrices over `R`, for some
`g ∈ GL_n(F)`. -/
theorem isMaximalOrder_iff_exists_eq_map_innerAut_bot_matrix {Λ : Subalgebra R (Matrix n n F)} :
    IsMaximalOrder F Λ ↔ ∃ g : GL n F, Λ = (⊥ : Subalgebra R F).matrix.map
      ((innerAut g).restrictScalars R : Matrix n n F →ₐ[R] Matrix n n F) := by
  have : IsDomain R := (IsFractionRing.isDomain_iff_isField (K := F)).2 (Field.toIsField F)
  have hmax (g : GL n F) : IsMaximalOrder F ((⊥ : Subalgebra R F).matrix.map
      ((innerAut g).restrictScalars R : Matrix n n F →ₐ[R] Matrix n n F)) :=
    (isMaximalOrder_map_iff _).2 isMaximalOrder_bot_matrix
  refine ⟨fun h => ?_, fun ⟨g, hg⟩ => hg ▸ hmax g⟩
  obtain ⟨g, hle⟩ := h.isOrder.exists_le_map_innerAut_bot_matrix
  exact ⟨g, h.eq_of_le (hmax g).isOrder hle⟩

end PrincipalIdealRing

end TauCeti.IntegralOrder
