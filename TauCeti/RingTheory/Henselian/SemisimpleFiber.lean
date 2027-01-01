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
import Mathlib.RingTheory.LittleWedderburn
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.SimpleModule.WedderburnArtin
import TauCeti.LinearAlgebra.TensorProduct.Quotient
import TauCeti.RingTheory.Etale.ClosedFiber
import TauCeti.RingTheory.Henselian.Integral
import TauCeti.RingTheory.Idempotents.Lifting.MatrixUnits
import TauCeti.RingTheory.Idempotents.Corner.MatrixUnits
import TauCeti.RingTheory.Idempotents.Corner.Projective
import TauCeti.RingTheory.Idempotents.Corner.SMulTop
import TauCeti.RingTheory.Idempotents.Lifting.Central
import TauCeti.RingTheory.Idempotents.Lifting.Jacobson
import TauCeti.RingTheory.Ideal.Extended
import TauCeti.RingTheory.Ideal.GoingUp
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

* I. Reiner, *Maximal Orders*, §6 for the lifting of idempotents.
-/

public section

open IsLocalRing Matrix
open scoped TensorProduct

universe u v

namespace TauCeti

variable {R : Type u} [CommRing R] [IsLocalRing R] [HenselianRing R (maximalIdeal R)]

/-- The case of a single matrix algebra in
`TauCeti.exists_algEquiv_pi_matrix_etale_of_isSemisimpleRing`. -/
private theorem exists_algEquiv_matrix_etale [Finite (ResidueField R)] {C : Type v} [Ring C]
    [Algebra R C] [Module.Finite R C] [Module.Projective R C] {D : Type*} [DivisionRing D]
    [Finite D] {n : ℕ} [NeZero n] {f : C →+* Matrix (Fin n) (Fin n) D}
    (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R C)) :
    ∃ (S : Type v) (_ : CommRing S) (_ : Algebra R S), IsLocalRing S ∧ Module.Finite R S ∧
      Algebra.Etale R S ∧ Nonempty (C ≃ₐ[R] Matrix (Fin n) (Fin n) S) := by
  -- The kernel `𝔪 C` lies in the radical, and idempotents lift.
  have hJ : RingHom.ker f ≤ Ring.jacobson C :=
    f.ker_le_jacobson_of_forall_mem_smul_top (ringJacobson_eq_maximalIdeal R).ge fun x ↦ (hker x).mp
  have hlift : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} :=
    hf.surjOn_isIdempotentElem_ringHom_of_henselianRing fun r hr ↦
      (hker _).mpr ((Ideal.mem_map_algebraMap_iff _).mp (Ideal.mem_map_of_mem _ hr))
  obtain ⟨E, hE, hfE⟩ :=
    (isMatrixUnits_single_one (n := Fin n) (R := D)).lift_of_ker_le_jacobson hJ hlift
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
  have hmax : ((maximalIdeal R).map (algebraMap R he.Corner)).IsMaximal :=
    hkerg ▸ RingHom.ker_isMaximal_of_surjective g hg
  have : IsLocalRing he.Corner := isLocalRing_iff_isMaximal_radical_map_maximalIdeal.mpr <| by
    rwa [hmax.isPrime.radical]
  exact ⟨he.Corner, inferInstance, inferInstance, inferInstance, inferInstance,
    etale_of_isMaximal_map_maximalIdeal hmax,
    ⟨he.algEquivMatrixCorner R (hE.mul_eq 0 · · 0) (hE.sum_mul_eq_one 0)⟩⟩

/-- The case of one factor in `TauCeti.exists_algEquiv_pi_matrix_etale_of_isSemisimpleRing`: the
corner of an idempotent of `C` which lifts the identity of a factor `M_{n_i}(D_i)` of the closed
fibre is a matrix algebra. -/
private theorem exists_corner_algEquiv_matrix_etale [Finite (ResidueField R)] {C : Type v} [Ring C]
    [Algebra R C] [Module.Finite R C] [Module.Projective R C] {ι : Type*} [DecidableEq ι]
    {D : ι → Type*} [∀ i, DivisionRing (D i)] {n : ι → ℕ}
    {f : C →+* ∀ i, Matrix (Fin (n i)) (Fin (n i)) (D i)} (hf : Function.Surjective f)
    (hker : ∀ x, f x = 0 ↔ x ∈ maximalIdeal R • (⊤ : Submodule R C)) {e : C}
    (he : IsIdempotentElem e) {i : ι} [Finite (D i)] [NeZero (n i)] (hfe : f e = Pi.single i 1) :
    ∃ (S : Type v) (_ : CommRing S) (_ : Algebra R S), IsLocalRing S ∧ Module.Finite R S ∧
      Algebra.Etale R S ∧ Nonempty (he.Corner ≃ₐ[R] Matrix (Fin (n i)) (Fin (n i)) S) := by
  let g : he.Corner →+* Matrix (Fin (n i)) (Fin (n i)) (D i) :=
    { toFun x := f x.val i
      map_one' := by rw [IsIdempotentElem.Corner.val_one, hfe, Pi.single_eq_same]
      map_mul' x y := by rw [IsIdempotentElem.Corner.val_mul, map_mul, Pi.mul_apply]
      map_zero' := by rw [IsIdempotentElem.Corner.val_zero, map_zero, Pi.zero_apply]
      map_add' x y := by rw [IsIdempotentElem.Corner.val_add, map_add, Pi.add_apply] }
  have hg : Function.Surjective g := fun m ↦ by
    obtain ⟨x, hx⟩ := hf (Pi.single i m)
    exact ⟨he.compress x, by simp [g, hx, hfe]⟩
  refine exists_algEquiv_matrix_etale (R := R) hg fun x ↦ ?_
  rw [IsIdempotentElem.Corner.mem_smul_top_iff, ← hker]
  refine ⟨fun h ↦ ?_, fun h ↦ congrFun h i⟩
  rw [← he.mul_corner_val x, map_mul, hfe]
  ext j : 1
  obtain rfl | hj := eq_or_ne j i
  · simpa [g] using h
  · simp [hj]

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
    -- This is the definition of `f`.
    have hfx : f x = φ (1 ⊗ₜ[R] x) := rfl
    have hk : RingHom.ker (algebraMap R (ResidueField R)) = maximalIdeal R := by
      rw [ResidueField.algebraMap_eq, ker_residue]
    rw [hfx, map_eq_zero_iff φ φ.injective, ← hk,
      ← TensorProduct.ker_mk_one_of_surjective residue_surjective, LinearMap.mem_ker,
      TensorProduct.mk_apply]
  -- The kernel `𝔪 Λ` lies in the radical, and idempotents lift.
  have hJ : RingHom.ker f ≤ Ring.jacobson Λ :=
    f.ker_le_jacobson_of_forall_mem_smul_top (ringJacobson_eq_maximalIdeal R).ge fun x ↦ (hker x).mp
  have hlift : Set.SurjOn f {e | IsIdempotentElem e} {e | IsIdempotentElem e} :=
    hf.surjOn_isIdempotentElem_ringHom_of_henselianRing fun r hr ↦
      (hker _).mpr ((Ideal.mem_map_algebraMap_iff _).mp (Ideal.mem_map_of_mem _ hr))
  -- The idempotents of the factors lift to central idempotents of `Λ`.
  obtain ⟨e, he, hfe⟩ :=
    (CompleteOrthogonalIdempotents.single fun i ↦ Matrix (Fin (n i)) (Fin (n i)) (D i))
      |>.lift_of_ker_le_jacobson_of_surjOn hJ hlift
  replace hfe (i : Fin r) : f (e i) = Pi.single i 1 := congrFun hfe i
  have hc (i : Fin r) : IsMulCentral (e i) :=
    (he.idem i).isMulCentral_of_map (ringJacobson_eq_maximalIdeal R).ge f (fun x ↦ (hker x).mp)
      fun x ↦ by
      rw [hfe, commute_iff_eq]
      ext j : 1
      obtain rfl | hj := eq_or_ne j i <;> simp [*]
  have key (i : Fin r) : ∃ (S : Type v) (_ : CommRing S) (_ : Algebra R S), IsLocalRing S ∧
      Module.Finite R S ∧ Algebra.Etale R S ∧
        Nonempty ((he.idem i).Corner ≃ₐ[R] Matrix (Fin (n i)) (Fin (n i)) S) :=
    exists_corner_algEquiv_matrix_etale hf hker (he.idem i) (hfe i)
  choose S hS₁ hS₂ hS₃ hS₄ hS₅ hS₆ using key
  exact ⟨r, n, S, hS₁, hS₂, inferInstance, hS₃, hS₄, hS₅,
    ⟨(he.algEquivOfIsMulCentral hc).trans (AlgEquiv.piCongrRight fun i ↦ (hS₆ i).some)⟩⟩

end TauCeti
