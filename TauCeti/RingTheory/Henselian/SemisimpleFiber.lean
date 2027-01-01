/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.RingTheory.Etale.ClosedFiber
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Idempotents.Lifting.MatrixUnits
import TauCeti.RingTheory.Idempotents.Corner.MatrixUnits
import TauCeti.RingTheory.Idempotents.Corner.Projective
import TauCeti.RingTheory.Idempotents.Corner.SMulTop
import TauCeti.RingTheory.Idempotents.Lifting.Central
import TauCeti.RingTheory.Idempotents.Lifting.Jacobson
import TauCeti.RingTheory.Jacobson.FiniteDivisionRing
import TauCeti.RingTheory.Jacobson.Integral

/-!
# Algebras with semisimple closed fibre over a Henselian local ring

Let `R` be a Henselian local ring with finite residue field `k`, and `Λ` an `R`-algebra, not
necessarily commutative, finitely generated and flat as an `R`-module. If `k ⊗[R] Λ` is semisimple,
then `Λ` is a finite product of matrix algebras `M_{n_i}(S_i)` over finite étale local `R`-algebras
`S_i` (`TauCeti.exists_algEquiv_pi_matrix_etale_of_isSemisimpleRing`).

The closed fibre is a product of matrix algebras over finite division rings, by the
Wedderburn–Artin theorem. Its central idempotents lift to idempotents of `Λ`, which are again
central, so `Λ` decomposes in the same way; then the matrix units of each factor lift, and present
the factor as a matrix algebra over a corner `S_i`. The closed fibre of `S_i` is a finite division
ring, so `S_i` is commutative, local and étale.

The closed fibre of an order at a prime not dividing its discriminant is semisimple, so this is the
structure theorem for such orders over the `p`-adic integers; see
`TauCeti.RingTheory.IntegralOrder.Discriminant.SemisimpleFiber`.

## References

* I. Reiner, *Maximal Orders*, §6 for the lifting of idempotents and §22 for the structure of
  separable orders over complete discrete valuation rings.
-/

public section

open IsLocalRing Matrix
open scoped TensorProduct

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]

section Lifting

variable {A B : Type*} [Ring A] [Algebra R A] [Module.Finite R A] [Ring B] {f : A →+* B}

omit [HenselianRing R (maximalIdeal R)] in
/-- The kernel of a map that is zero exactly on `𝔪 A` lies in the radical. -/
private theorem ker_le_jacobson (hker : ∀ x, f x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R A)) :
    RingHom.ker f ≤ Ring.jacobson A := by
  intro x hx
  refine Submodule.smul_induction_on ((hker x).mp hx) (fun r hr a _ ↦ ?_) fun _ _ ↦ add_mem
  rw [Algebra.smul_def, Algebra.commutes]
  exact Ideal.mul_mem_left _ a
    (Ring.algebraMap_mem_jacobson ((ringJacobson_eq_maximalIdeal R).ge hr))

/-- Idempotents lift along a surjective ring homomorphism that is zero exactly on `𝔪 A`. -/
private theorem surjOn_isIdempotentElem (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R A)) :
    Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} := by
  let : Algebra R B := (f.comp (algebraMap R A)).toAlgebra' fun r b ↦ by
    obtain ⟨a, rfl⟩ := hf b
    rw [RingHom.comp_apply, ← map_mul, Algebra.commutes, map_mul]
  let g : A →ₐ[R] B := { f with commutes' := fun _ ↦ rfl }
  refine Function.Surjective.surjOn_isIdempotentElem_of_henselianRing (R := R) (π := g)
    (fun r hr ↦ (hker _).mpr ?_) hf
  rw [Algebra.algebraMap_eq_smul_one]
  exact Submodule.smul_mem_smul hr Submodule.mem_top

end Lifting

/-- The case of a single matrix algebra in
`TauCeti.exists_algEquiv_pi_matrix_etale_of_isSemisimpleRing`. -/
private theorem exists_algEquiv_matrix_etale [Finite (ResidueField R)] {C : Type v} [Ring C]
    [Algebra R C] [Module.Finite R C] [Module.Projective R C] {D : Type*} [DivisionRing D]
    [Finite D] {n : ℕ} [NeZero n] {f : C →+* Matrix (Fin n) (Fin n) D}
    (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R C)) :
    ∃ (S : Type v) (_ : CommRing S) (_ : Algebra R S), IsLocalRing S ∧ Module.Finite R S ∧
      Algebra.Etale R S ∧ Nonempty (C ≃ₐ[R] Matrix (Fin n) (Fin n) S) := by
  obtain ⟨E, hE, hfE⟩ := (isMatrixUnits_single_one (n := Fin n) (R := D)).lift_of_ker_le_jacobson
    (ker_le_jacobson hker) (surjOn_isIdempotentElem hf hker)
  have he : IsIdempotentElem (E 0 0) := hE.isIdempotentElem 0
  -- The upper left entry identifies the closed fibre of the corner of `E 0 0` with `D`.
  have hfc (x : he.Corner) : f x.val = single 0 0 (f x.val 0 0) := by
    rw [← he.mul_corner_val x, ← he.corner_val_mul x, map_mul, map_mul, hfE]
    ext i j
    simp [single_mul_apply, mul_single_apply, single_apply, ite_and, eq_comm (a := (0 : Fin n))]
  let g : he.Corner →+* D :=
    { toFun x := f x.val 0 0
      map_one' := by rw [IsIdempotentElem.Corner.val_one, hfE, single_apply_same]
      map_mul' x y := by
        rw [IsIdempotentElem.Corner.val_mul, map_mul, hfc x, hfc y, single_mul_single_same]
        simp only [single_apply_same]
      map_zero' := by rw [IsIdempotentElem.Corner.val_zero, map_zero, Matrix.zero_apply]
      map_add' x y := by rw [IsIdempotentElem.Corner.val_add, map_add, Matrix.add_apply] }
  have hg : Function.Surjective g := fun d ↦ by
    obtain ⟨x, hx⟩ := hf (single 0 0 d)
    exact ⟨he.compress x, by simp [g, hx, hfE]⟩
  have hgker (x : he.Corner) :
      g x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R he.Corner) := by
    rw [IsIdempotentElem.Corner.mem_smul_top_iff, ← hker, hfc x]
    exact ⟨fun h ↦ (congrArg (single 0 0) h).trans (single_zero ..), fun h ↦ by
      simpa [g] using congrFun₂ h 0 0⟩
  let : CommRing he.Corner :=
    { mul_comm x y := commute_of_surjective_finite_divisionRing
        (ringJacobson_eq_maximalIdeal R).ge hg (fun z ↦ (hgker z).mp) x y }
  let : Field D := littleWedderburn D
  have hkerg : RingHom.ker g = (maximalIdeal R).map (algebraMap R he.Corner) := by
    ext x
    rw [RingHom.mem_ker, hgker, Ideal.smul_top_eq_map, Submodule.restrictScalars_mem]
  exact ⟨he.Corner, inferInstance, inferInstance, isLocalRing_of_ker_eq_map_maximalIdeal hg hkerg,
    inferInstance, etale_of_ker_eq_map_maximalIdeal hg hkerg,
    ⟨he.algEquivMatrixCorner R (hE.mul_eq 0 · · 0) (hE.sum_mul_eq_one 0)⟩⟩

/-- **Algebras with semisimple closed fibre over a Henselian local ring.** Let `R` be a Henselian
local ring with finite residue field `k` and `Λ` an `R`-algebra, finitely generated and flat as an
`R`-module. If `k ⊗[R] Λ` is a semisimple ring, then `Λ` is isomorphic to a finite product of matrix
algebras over finite étale local `R`-algebras. -/
theorem exists_algEquiv_pi_matrix_etale_of_isSemisimpleRing [Finite (ResidueField R)]
    (Λ : Type v) [Ring Λ] [Algebra R Λ] [Module.Finite R Λ] [Module.Flat R Λ]
    [IsSemisimpleRing (ResidueField R ⊗[R] Λ)] :
    ∃ (r : ℕ) (n : Fin r → ℕ) (S : Fin r → Type v) (_ : ∀ i, CommRing (S i))
      (_ : ∀ i, Algebra R (S i)),
      (∀ i, NeZero (n i)) ∧ (∀ i, IsLocalRing (S i)) ∧ (∀ i, Module.Finite R (S i)) ∧
        (∀ i, Algebra.Etale R (S i)) ∧
        Nonempty (Λ ≃ₐ[R] ∀ i, Matrix (Fin (n i)) (Fin (n i)) (S i)) := by
  have : Module.Free R Λ := Module.free_of_flat_of_isLocalRing
  obtain ⟨r, D, n, _, _, _, _, ⟨φ⟩⟩ :=
    IsSemisimpleRing.exists_algEquiv_pi_matrix_divisionRing_finite (ResidueField R)
      (ResidueField R ⊗[R] Λ)
  have (i : Fin r) : Finite (D i) := Module.finite_of_finite (ResidueField R)
  -- The closed fibre as a ring homomorphism from `Λ` to a product of matrix algebras.
  let q : Λ →ₐ[R] ResidueField R ⊗[R] Λ := Algebra.TensorProduct.includeRight
  let f : Λ →+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) (D i) :=
    (φ : ResidueField R ⊗[R] Λ →+* _).comp (q : Λ →+* _)
  have hf : Function.Surjective f := φ.surjective.comp
    (TensorProduct.mk_surjective R Λ (ResidueField R) residue_surjective)
  have hker (x : Λ) : f x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R Λ) := by
    rw [← LinearMap.ker_tensorProductMk, LinearMap.mem_ker]
    exact map_eq_zero_iff φ φ.injective
  -- The idempotents of the factors lift to central idempotents of `Λ`.
  obtain ⟨e, he, hfe⟩ :=
    (CompleteOrthogonalIdempotents.single fun i ↦ Matrix (Fin (n i)) (Fin (n i)) (D i))
      |>.lift_of_ker_le_jacobson_of_surjOn (ker_le_jacobson hker) (surjOn_isIdempotentElem hf hker)
  replace hfe (i : Fin r) : f (e i) = Pi.single i 1 := congrFun hfe i
  have hc (i : Fin r) : IsMulCentral (e i) :=
    (he.idem i).isMulCentral_of_map (ringJacobson_eq_maximalIdeal R).ge f (fun x ↦ (hker x).mp)
      fun x ↦ by
      rw [hfe, commute_iff_eq]
      ext j : 1
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
  have key (i : Fin r) := by
    let g : (he.idem i).Corner →+* Matrix (Fin (n i)) (Fin (n i)) (D i) :=
      { toFun x := f x.val i
        map_one' := by rw [IsIdempotentElem.Corner.val_one, hfe, Pi.single_eq_same]
        map_mul' x y := by rw [IsIdempotentElem.Corner.val_mul, map_mul, Pi.mul_apply]
        map_zero' := by rw [IsIdempotentElem.Corner.val_zero, map_zero, Pi.zero_apply]
        map_add' x y := by rw [IsIdempotentElem.Corner.val_add, map_add, Pi.add_apply] }
    have hg : Function.Surjective g := fun m ↦ by
      obtain ⟨x, hx⟩ := hf (Pi.single i m)
      exact ⟨(he.idem i).compress x, by simp [g, hx, hfe]⟩
    refine exists_algEquiv_matrix_etale (R := R) hg fun x ↦ ?_
    rw [IsIdempotentElem.Corner.mem_smul_top_iff, ← hker]
    refine ⟨fun h ↦ ?_, fun h ↦ congrFun h i⟩
    rw [← (he.idem i).mul_corner_val x, map_mul, hfe]
    ext j : 1
    obtain rfl | hj := eq_or_ne j i
    · simpa [g] using h
    · simp [hj]
  choose S hS₁ hS₂ hS₃ hS₄ hS₅ hS₆ using key
  exact ⟨r, n, S, hS₁, hS₂, inferInstance, hS₃, hS₄, hS₅,
    ⟨(he.algEquivOfIsMulCentral hc).trans (AlgEquiv.piCongrRight fun i ↦ (hS₆ i).some)⟩⟩

end TauCeti
