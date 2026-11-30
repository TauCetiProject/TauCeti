/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.CyclicCohomology.Normalized.HKR.Antisymmetrization
public import TauCeti.RingTheory.DeRham.Differential
import Mathlib.GroupTheory.Perm.Fin
import TauCeti.Algebra.Homology.ModuleCat.Basic
import TauCeti.Data.Fin.Basic

/-!
# Connes' operator is the de Rham differential under HKR

Connes' boundary `B` on normalized Hochschild chains anticommutes with the Hochschild boundary,
so it induces a map `B : HH_n(A/R) → HH_{n+1}(A/R)` on normalized Hochschild homology.

On antisymmetrized chains `B` acts by inserting the coefficient as a new first entry:
`B (∑_σ sgn(σ) a₀ ⊗ a_σ(1) ⊗ ⋯ ⊗ a_σ(n))` is the antisymmetrization of `1 ⊗ a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`.
Indeed, the cyclic rotations of the words `a₀ a_σ(1) ⋯ a_σ(n)` run once through all orderings of
`a₀, …, aₙ`, and the sign `(-1)^(nk)` of the `k`-th rotation is the sign of the `k`-th power of
the cyclic permutation of `n + 1` letters. This is an identity of chains built from tuples of
algebra elements; it does not make antisymmetrization a map of mixed complexes on forms.

For a commutative algebra this gives `B ∘ ε_n = ε_{n+1} ∘ d` on Hochschild homology, where
`ε` is the antisymmetrization map and `d` the de Rham differential. Dually, on chains,
`π_{n+1} ∘ B = (n + 1) • d ∘ π_n` for the HKR projection `π`.

## Main results

* `TauCeti.normalizedHochschildChains.B_antisymmetrizedChain`: `B` of an antisymmetrized chain.
* `TauCeti.normalizedHochschildChains.homologyB`: Connes' operator on normalized Hochschild
  homology.
* `TauCeti.normalizedHochschildChains.homologyB_hkrAntisymmetrization`: `B ∘ ε_n = ε_{n+1} ∘ d`.
* `TauCeti.normalizedHochschildChains.hkrProjection_B`: `π_{n+1} ∘ B = (n + 1) • d ∘ π_n`.

## References

* J.-L. Loday and D. Quillen, *Cyclic homology and the Lie algebra homology of matrices*,
  Comment. Math. Helv. 59 (1984) 565–591, Proposition 2.2 and its proof, pp. 572–573.
-/

public section

open CategoryTheory CategoryTheory.Limits Equiv Function
open scoped KaehlerDifferential

noncomputable section

namespace TauCeti.normalizedHochschildChains

section Chain

/-- The permutation of `Fin (n + 1)` fixing `0` and acting by `σ` on the remaining entries,
followed by the inverse of the `k`-th power of the cyclic rotation. -/
private def rotatedLift (n : ℕ) (p : Fin (n + 1) × Perm (Fin n)) : Perm (Fin (n + 1)) :=
  Perm.decomposeFin.symm (0, p.2) * (finRotate (n + 1) ^ (p.1 : ℕ)).symm

private theorem finRotate_pow_zero_eq (n : ℕ) (k : Fin (n + 1)) :
    (finRotate (n + 1) ^ (k : ℕ)) 0 = k := by
  ext
  rw [Fin.coe_finRotate_pow, Fin.val_zero, zero_add, Nat.mod_eq_of_lt k.isLt]

private theorem rotatedLift_apply_self (n : ℕ) (p : Fin (n + 1) × Perm (Fin n)) :
    rotatedLift n p p.1 = 0 := by
  have h : (finRotate (n + 1) ^ (p.1 : ℕ)).symm p.1 = 0 :=
    (Equiv.symm_apply_eq _).2 (finRotate_pow_zero_eq n p.1).symm
  rw [rotatedLift, Perm.mul_apply, h]
  simp

private theorem rotatedLift_bijective (n : ℕ) : Bijective (rotatedLift n) := by
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨fun p q h ↦ ?_, ?_⟩
  · have hk : p.1 = q.1 := by
      apply (rotatedLift n q).injective
      rw [rotatedLift_apply_self, ← h, rotatedLift_apply_self]
    have hσ : Perm.decomposeFin.symm ((0 : Fin (n + 1)), p.2) =
        Perm.decomposeFin.symm (0, q.2) := by
      have h' := h
      rw [rotatedLift, rotatedLift, hk] at h'
      exact mul_right_cancel h'
    exact Prod.ext hk (Prod.ext_iff.mp (Perm.decomposeFin.symm.injective hσ)).2
  · simp [Fintype.card_perm, Nat.factorial_succ]

private theorem sign_rotatedLift (n : ℕ) (p : Fin (n + 1) × Perm (Fin n)) :
    ((Perm.sign (rotatedLift n p) : ℤˣ) : ℤ) =
      (Perm.sign p.2 : ℤ) * (-1 : ℤ) ^ (n * (p.1 : ℕ)) := by
  rw [rotatedLift, Perm.sign_mul, Perm.sign_symm, map_pow, sign_finRotate,
    Perm.decomposeFin.symm_sign]
  simp [pow_mul]

private theorem cons_comp_rotatedLift {A : Type*} (n : ℕ) (a₀ : A) (a : Fin n → A)
    (p : Fin (n + 1) × Perm (Fin n)) :
    Fin.cons a₀ a ∘ rotatedLift n p =
      Fin.cons a₀ (a ∘ p.2) ∘ (finRotate (n + 1) ^ (p.1 : ℕ)).symm := by
  have h : Fin.cons a₀ a ∘ Perm.decomposeFin.symm ((0 : Fin (n + 1)), p.2) =
      Fin.cons a₀ (a ∘ p.2) := by
    funext i
    refine Fin.cases ?_ (fun j ↦ ?_) i
    · simp
    · simp [Perm.decomposeFin_symm_apply_succ]
  rw [rotatedLift, Perm.coe_mul, ← comp_assoc, h]

variable (R A : Type*) [CommRing R] [AddCommGroup A] [Module R A] [One A]

/-- **Connes' boundary of an antisymmetrized chain**: `B` sends the antisymmetrization of
`a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ` to the antisymmetrization of `1 ⊗ a₀ ⊗ a₁ ⊗ ⋯ ⊗ aₙ`. -/
theorem B_antisymmetrizedChain (n : ℕ) (a₀ : A) (a : Fin n → A) :
    B R A n (antisymmetrizedChain R A n a₀ a) =
      antisymmetrizedChain R A (n + 1) 1 (Fin.cons a₀ a) := by
  rw [antisymmetrizedChain_apply, antisymmetrizedChain_apply, map_sum,
    ← Fintype.sum_bijective _ (rotatedLift_bijective n) _ _ fun _ ↦ rfl,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [Units.smul_def, map_zsmul, B_tensor, ← Fin.sum_univ_eq_sum_range]
  rw [← Finset.sum_zsmul]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Units.smul_def, sign_rotatedLift, cons_comp_rotatedLift, mul_smul]

end Chain

section Homology

variable (R A : Type*) [CommRing R] [Ring A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private theorem xiso_d_apply (n : ℕ) (x : (chainComplex R A).X (n + 1)) :
    (chainComplexXIso R A n).hom ((chainComplex R A).d (n + 1) n x) =
      b R A n ((chainComplexXIso R A (n + 1)).hom x) := by
  simpa using ConcreteCategory.congr_hom (chainComplex_d R A n) x

private theorem cyclesB_cond (n : ℕ) :
    ((chainComplex R A).iCycles n ≫ (chainComplexXIso R A n).hom ≫
      ModuleCat.ofHom (B R A n) ≫ (chainComplexXIso R A (n + 1)).inv) ≫
        (chainComplex R A).d (n + 1) n = 0 := by
  rw [← cancel_mono (chainComplexXIso R A n).hom, zero_comp]
  ext z
  simp only [Category.assoc, ConcreteCategory.comp_apply, ModuleCat.hom_ofHom,
    ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [xiso_d_apply, Iso.inv_hom_id_apply]
  cases n with
  | zero => exact LinearMap.congr_fun (b_B_zero R A) _
  | succ m =>
    have hz := congrArg (chainComplexXIso R A m).hom
      ((chainComplex R A).moduleCat_d_iCycles_apply (m + 1) m z)
    rw [xiso_d_apply, map_zero] at hz
    have h := LinearMap.congr_fun (b_B_add_B_b R A m)
      ((chainComplexXIso R A (m + 1)).hom ((chainComplex R A).iCycles (m + 1) z))
    rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, hz, map_zero,
      add_zero] at h
    simpa using h

/-- Connes' boundary sends normalized Hochschild cycles to cycles. -/
private def cyclesB (n : ℕ) : (chainComplex R A).cycles n ⟶ (chainComplex R A).cycles (n + 1) :=
  (chainComplex R A).liftCycles ((chainComplex R A).iCycles n ≫ (chainComplexXIso R A n).hom ≫
      ModuleCat.ofHom (B R A n) ≫ (chainComplexXIso R A (n + 1)).inv) n
    (ChainComplex.next_nat_succ n) (cyclesB_cond R A n)

private theorem iCycles_cyclesB (n : ℕ) (z : (chainComplex R A).cycles n) :
    (chainComplexXIso R A (n + 1)).hom ((chainComplex R A).iCycles (n + 1) (cyclesB R A n z)) =
      B R A n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z)) := by
  have h := ConcreteCategory.congr_hom ((chainComplex R A).liftCycles_i
    ((chainComplex R A).iCycles n ≫ (chainComplexXIso R A n).hom ≫
      ModuleCat.ofHom (B R A n) ≫ (chainComplexXIso R A (n + 1)).inv) n
    (ChainComplex.next_nat_succ n) (cyclesB_cond R A n)) z
  simp only [ConcreteCategory.comp_apply] at h
  rw [cyclesB, h]
  simp

private theorem toCycles_cyclesB (n : ℕ) :
    (chainComplex R A).toCycles (n + 1) n ≫ cyclesB R A n =
      ((chainComplexXIso R A (n + 1)).hom ≫ ModuleCat.ofHom (-B R A (n + 1)) ≫
        (chainComplexXIso R A (n + 2)).inv) ≫ (chainComplex R A).toCycles (n + 2) (n + 1) := by
  rw [← cancel_mono ((chainComplex R A).iCycles (n + 1)),
    ← cancel_mono (chainComplexXIso R A (n + 1)).hom]
  ext y
  simp only [Category.assoc, ConcreteCategory.comp_apply]
  rw [iCycles_cyclesB, (chainComplex R A).moduleCat_iCycles_toCycles_apply,
    (chainComplex R A).moduleCat_iCycles_toCycles_apply, xiso_d_apply, xiso_d_apply,
    Iso.inv_hom_id_apply]
  have h := LinearMap.congr_fun (b_B_add_B_b R A n) ((chainComplexXIso R A (n + 1)).hom y)
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply,
    LinearMap.zero_apply, add_eq_zero_iff_neg_eq] at h
  simp only [ModuleCat.hom_ofHom, LinearMap.neg_apply, map_neg]
  exact h.symm

/-- **Connes' operator on normalized Hochschild homology**, `B : HH_n(A/R) → HH_{n+1}(A/R)`,
induced by Connes' boundary on normalized chains. -/
def homologyB (n : ℕ) :
    (chainComplex R A).homology n →ₗ[R] (chainComplex R A).homology (n + 1) :=
  (CokernelCofork.IsColimit.desc' ((chainComplex R A).homologyIsCokernel (n + 1) n
    (ChainComplex.prev ℕ n)) (cyclesB R A n ≫ (chainComplex R A).homologyπ (n + 1)) (by
      rw [← Category.assoc, toCycles_cyclesB, Category.assoc,
        HomologicalComplex.toCycles_comp_homologyπ, comp_zero])).val.hom

private theorem homologyB_homologyπ (n : ℕ) (z : (chainComplex R A).cycles n) :
    homologyB R A n ((chainComplex R A).homologyπ n z) =
      (chainComplex R A).homologyπ (n + 1) (cyclesB R A n z) :=
  ConcreteCategory.congr_hom (CokernelCofork.IsColimit.desc' ((chainComplex R A).homologyIsCokernel
    (n + 1) n (ChainComplex.prev ℕ n)) (cyclesB R A n ≫ (chainComplex R A).homologyπ (n + 1))
    _).property z

/-- Connes' operator on homology is computed by `B` on any representing cycles. -/
theorem homologyB_homologyπ_of_chain {n : ℕ} {z : (chainComplex R A).cycles n}
    {w : (chainComplex R A).cycles (n + 1)}
    (h : (chainComplexXIso R A (n + 1)).hom ((chainComplex R A).iCycles (n + 1) w) =
      B R A n ((chainComplexXIso R A n).hom ((chainComplex R A).iCycles n z))) :
    homologyB R A n ((chainComplex R A).homologyπ n z) =
      (chainComplex R A).homologyπ (n + 1) w := by
  rw [homologyB_homologyπ]
  congr 1
  exact cycles_ext R A (by rw [iCycles_cyclesB, h])

end Homology

section Commutative

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A]

/-- Connes' operator sends the antisymmetrized class `ε(a₀; a₁, …, aₙ)` to
`ε(1; a₀, a₁, …, aₙ)`. -/
theorem homologyB_antisymmetrizedClass (n : ℕ) (a₀ : A) (a : Fin n → A) :
    homologyB R A n (antisymmetrizedClass R A n a₀ a) =
      antisymmetrizedClass R A (n + 1) 1 (Fin.cons a₀ a) := by
  rw [antisymmetrizedClass_apply, antisymmetrizedClass_apply]
  refine homologyB_homologyπ_of_chain R A ?_
  rw [iCycles_antisymmetrizedCycle, iCycles_antisymmetrizedCycle, B_antisymmetrizedChain]

/-- **Connes' operator is the de Rham differential under HKR**: `B ∘ ε_n = ε_{n+1} ∘ d` on
Hochschild homology, for the antisymmetrization map `ε` and the de Rham differential `d`. -/
theorem homologyB_hkrAntisymmetrization (n : ℕ) (ω : ⋀[A]^n (Ω[A⁄R])) :
    homologyB R A n (hkrAntisymmetrization R A n ω) =
      hkrAntisymmetrization R A (n + 1) (TauCeti.DeRham.d R A n ω) := by
  induction ω using TauCeti.DeRham.induction_elementary with
  | zero => rw [map_zero, map_zero, map_zero, map_zero]
  | add ω η hω hη => rw [map_add, map_add, hω, hη, map_add, map_add]
  | elem a₀ a =>
    have hcons : (Fin.cons (KaehlerDifferential.D R A a₀) fun i ↦ KaehlerDifferential.D R A (a i)) =
        fun i ↦ KaehlerDifferential.D R A ((Fin.cons a₀ a : Fin (n + 1) → A) i) := by
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [TauCeti.DeRham.d_elementary, hcons, hkrAntisymmetrization_ιMulti,
      TauCeti.DeRham.elementary_def, hkrAntisymmetrization_smul_ιMulti,
      homologyB_antisymmetrizedClass]

/-- **The HKR projection intertwines `B` with `(n + 1) • d`**: on normalized chains,
`π_{n+1} ∘ B = (n + 1) • d ∘ π_n`. -/
theorem hkrProjection_B (n : ℕ) (x : normalizedHochschildChains R A n) :
    hkrProjection R A (n + 1) (B R A n x) =
      (n + 1) • TauCeti.DeRham.d R A n (hkrProjection R A n x) := by
  have h : hkrProjection R A (n + 1) ∘ₗ B R A n =
      (n + 1) • (TauCeti.DeRham.d R A n ∘ₗ hkrProjection R A n) := by
    apply hom_ext
    intro a
    have hrot (k : ℕ) : hkrProjection R A (n + 1)
        (tensor R A (n + 1) (Fin.cons 1 (a ∘ (finRotate (n + 1) ^ k).symm))) =
          (-1 : ℤ) ^ (n * k) •
            exteriorPower.ιMulti A (n + 1) (fun i ↦ KaehlerDifferential.D R A (a i)) := by
      rw [hkrProjection_tensor]
      simp only [Fin.cons_zero, Fin.cons_succ, one_smul]
      rw [show (fun i ↦ KaehlerDifferential.D R A ((a ∘ (finRotate (n + 1) ^ k).symm) i)) =
          (fun i ↦ KaehlerDifferential.D R A (a i)) ∘ ⇑(finRotate (n + 1) ^ k).symm from rfl,
        AlternatingMap.map_perm, Perm.sign_symm, map_pow, sign_finRotate]
      simp [Units.smul_def, pow_mul]
    have hd : TauCeti.DeRham.d R A n (hkrProjection R A n (tensor R A n a)) =
        exteriorPower.ιMulti A (n + 1) (fun i ↦ KaehlerDifferential.D R A (a i)) := by
      rw [hkrProjection_tensor, ← TauCeti.DeRham.elementary_def, TauCeti.DeRham.d_elementary]
      congr 1
      funext i
      exact Fin.cases rfl (fun _ ↦ rfl) i
    rw [LinearMap.comp_apply, B_tensor, map_sum, LinearMap.smul_apply, LinearMap.comp_apply, hd]
    simp only [map_zsmul, hrot, ← mul_zsmul, ← mul_pow, neg_one_mul, neg_neg, one_pow,
      one_zsmul, Finset.sum_const, Finset.card_range]
  exact LinearMap.congr_fun h x

end Commutative

end TauCeti.normalizedHochschildChains
