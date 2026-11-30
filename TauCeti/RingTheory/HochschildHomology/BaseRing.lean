/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.PiTensorProduct
public import TauCeti.RingTheory.HochschildHomology.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Ring.GeomSum
import TauCeti.RingTheory.CyclicCohomology.Cochain

/-!
# Hochschild homology of the base ring

For a commutative ring `k`, regarded as an algebra over itself with coefficients in itself, every
Hochschild chain module `k ⊗[k] k^{⊗n}` is `k`, through `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ m a₁ ⋯ aₙ`, and every
face becomes the identity of `k`. The Hochschild boundary `b : Cₙ₊₁(k, k) → Cₙ(k, k)` is therefore
multiplication by `∑_{i ≤ n + 1} (-1)ⁱ`, which is `0` for even `n` and `1` for odd `n`. Hence
`HH₀(k, k) = k` and `HHₙ(k, k) = 0` for `n ≥ 1`. This is the basic sanity check on the faces of
the Hochschild simplicial module: omitting the last face would make the boundary out of degree one
the identity and kill `HH₀(k, k)`.

## Main definitions

* `TauCeti.hochschildChainsBaseRingEquiv`: the identification `Cₙ(k, k) ≃ k`.
* `TauCeti.hochschildHomologyBaseRingZeroIso`: `HH₀(k, k) ≅ k`.

## Main results

* `TauCeti.hochschildChainsBaseRingEquiv_hochschildChainFace`: every face is the identity of `k`.
* `TauCeti.hochschildChainsBaseRingEquiv_hochschildBoundary`: the boundary is multiplication by
  `∑_{i ≤ n + 1} (-1)ⁱ`.
* `TauCeti.isZero_hochschildHomology_baseRing_succ`: `HHₙ₊₁(k, k) = 0`.

## References

* J.-L. Loday, *Cyclic Homology*, §1.1.
-/

public section

open CategoryTheory PiTensorProduct
open scoped TensorProduct

namespace TauCeti

universe u

variable (k : Type u) [CommRing k]

/-- The Hochschild chains of the base ring are the base ring:
`Cₙ(k, k) = k ⊗[k] k^{⊗n} ≃ k`, `m ⊗ a₁ ⊗ ⋯ ⊗ aₙ ↦ m a₁ ⋯ aₙ`. -/
noncomputable def hochschildChainsBaseRingEquiv (n : ℕ) : hochschildChains k k k n ≃ₗ[k] k :=
  LinearEquiv.lTensor k (constantBaseRingEquiv (Fin n) k).toLinearEquiv ≪≫ₗ TensorProduct.lid k k

variable {k}

/-- The identification `Cₙ(k, k) ≃ k` multiplies the entries of a pure tensor. -/
@[simp]
theorem hochschildChainsBaseRingEquiv_tmul_tprod {n : ℕ} (m : k) (a : Fin n → k) :
    hochschildChainsBaseRingEquiv k n (m ⊗ₜ tprod k a) = m * ∏ i, a i := by
  simp [hochschildChainsBaseRingEquiv]

/-- Every face of the Hochschild simplicial module of the base ring is the identity of `k`. -/
theorem hochschildChainsBaseRingEquiv_hochschildChainFace {n : ℕ} (i : Fin (n + 2))
    (x : hochschildChains k k k (n + 1)) :
    hochschildChainsBaseRingEquiv k n (hochschildChainFace k k k n i x) =
      hochschildChainsBaseRingEquiv k (n + 1) x := by
  suffices h : (hochschildChainsBaseRingEquiv k n).toLinearMap ∘ₗ hochschildChainFace k k k n i =
      (hochschildChainsBaseRingEquiv k (n + 1)).toLinearMap from LinearMap.congr_fun h x
  refine hochschildChains_hom_ext fun m a ↦ ?_
  simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
  -- The zeroth and last faces move one entry onto the coefficient, and the inner faces multiply
  -- two adjacent entries; none of them changes the product of all entries.
  induction i using Fin.cases with
  | zero =>
    rw [hochschildChainFace_zero_tmul_tprod, hochschildChainsBaseRingEquiv_tmul_tprod,
      hochschildChainsBaseRingEquiv_tmul_tprod, Fin.prod_univ_succ]
    simp [Fin.tail, mul_assoc]
  | succ i =>
    induction i using Fin.lastCases with
    | last =>
      rw [Fin.succ_last, hochschildChainFace_last_tmul_tprod,
        hochschildChainsBaseRingEquiv_tmul_tprod, hochschildChainsBaseRingEquiv_tmul_tprod,
        Fin.prod_univ_castSucc]
      simp only [Fin.init]
      ring
    | cast j =>
      cases n with
      | zero => exact j.elim0
      | succ n =>
        rw [hochschildChainFace_castSucc_succ_tmul_tprod, hochschildChainsBaseRingEquiv_tmul_tprod,
          hochschildChainsBaseRingEquiv_tmul_tprod, ← hochschildFace_castSucc, prod_hochschildFace]

/-- The Hochschild boundary of the base ring is multiplication by `∑_{i ≤ n + 1} (-1)ⁱ`. -/
theorem hochschildChainsBaseRingEquiv_hochschildBoundary (n : ℕ)
    (x : hochschildChains k k k (n + 1)) :
    hochschildChainsBaseRingEquiv k n (hochschildBoundary k k k n x) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ)) • hochschildChainsBaseRingEquiv k (n + 1) x := by
  rw [hochschildBoundary_apply, map_sum, Finset.sum_smul]
  simp_rw [map_zsmul, hochschildChainsBaseRingEquiv_hochschildChainFace]

/-- For even `n`, the Hochschild boundary `Cₙ₊₁(k, k) → Cₙ(k, k)` vanishes. -/
theorem hochschildBoundary_baseRing_of_even {n : ℕ} (hn : Even n) :
    hochschildBoundary k k k n = 0 := by
  refine LinearMap.ext fun x ↦ (hochschildChainsBaseRingEquiv k n).injective ?_
  rw [hochschildChainsBaseRingEquiv_hochschildBoundary, Fin.sum_univ_eq_sum_range
    (fun i ↦ (-1 : ℤ) ^ i), neg_one_geom_sum]
  simp [Nat.even_add_one, hn]

/-- For odd `n`, the Hochschild boundary `Cₙ₊₁(k, k) → Cₙ(k, k)` is bijective. -/
theorem hochschildBoundary_baseRing_bijective_of_odd {n : ℕ} (hn : Odd n) :
    Function.Bijective (hochschildBoundary k k k n) := by
  have h : ⇑(hochschildBoundary k k k n) =
      (hochschildChainsBaseRingEquiv k n).symm ∘ hochschildChainsBaseRingEquiv k (n + 1) := by
    funext x
    apply (hochschildChainsBaseRingEquiv k n).injective
    rw [hochschildChainsBaseRingEquiv_hochschildBoundary, Fin.sum_univ_eq_sum_range
      (fun i ↦ (-1 : ℤ) ^ i), neg_one_geom_sum]
    simp [Nat.even_add_one, Nat.not_even_iff_odd.2 hn]
  rw [h]
  exact (hochschildChainsBaseRingEquiv k n).symm.bijective.comp
    (hochschildChainsBaseRingEquiv k (n + 1)).bijective

/-- The image of each Hochschild boundary of the base ring is the kernel of the next one: one of
the two vanishes and the other is bijective. -/
theorem range_hochschildBoundary_baseRing_succ_eq_ker (n : ℕ) :
    LinearMap.range (hochschildBoundary k k k (n + 1)) =
      LinearMap.ker (hochschildBoundary k k k n) := by
  rcases Nat.even_or_odd n with hn | hn
  · rw [hochschildBoundary_baseRing_of_even hn, LinearMap.ker_zero, LinearMap.range_eq_top]
    exact (hochschildBoundary_baseRing_bijective_of_odd hn.add_one).2
  · rw [hochschildBoundary_baseRing_of_even hn.add_one, LinearMap.range_zero, eq_comm,
      LinearMap.ker_eq_bot]
    exact (hochschildBoundary_baseRing_bijective_of_odd hn).1

variable (k)

/-- The differential of the Hochschild chain complex of the base ring into degree zero
vanishes. -/
private theorem hochschildChainComplex_baseRing_d_one_zero :
    (hochschildChainComplex k k k).d 1 0 = 0 := by
  rw [hochschildChainComplex_d]
  exact (congrArg ModuleCat.ofHom (hochschildBoundary_baseRing_of_even ⟨0, rfl⟩)).trans
    ModuleCat.ofHom_zero

/-- The Hochschild homology of the base ring in degree zero is the base ring: the boundary into
degree zero vanishes, so every chain of degree zero is a cycle and no nonzero cycle is a
boundary. -/
noncomputable def hochschildHomologyBaseRingZeroIso :
    hochschildHomology k k k 0 ≅ ModuleCat.of k k :=
  ((hochschildChainComplex k k k).isoHomologyπ 1 0 (ChainComplex.prev ℕ 0)
      (hochschildChainComplex_baseRing_d_one_zero k)).symm ≪≫
    (hochschildChainComplex k k k).iCyclesIso 0 0 (by simp)
      ((hochschildChainComplex k k k).shape 0 0 (by simp)) ≪≫
    (hochschildChainsBaseRingEquiv k 0).toModuleIso

variable {k}

/-- The isomorphism `HH₀(k, k) ≅ k` sends the class of a cycle `m ⊗ ()` to `m`. -/
@[simp]
theorem hochschildHomologyBaseRingZeroIso_hom_homologyπ
    (z : (hochschildChainComplex k k k).cycles 0) :
    (hochschildHomologyBaseRingZeroIso k).hom ((hochschildChainComplex k k k).homologyπ 0 z) =
      hochschildChainsBaseRingEquiv k 0 ((hochschildChainComplex k k k).iCycles 0 z) := by
  have h : ((hochschildChainComplex k k k).isoHomologyπ 1 0 (ChainComplex.prev ℕ 0)
      (hochschildChainComplex_baseRing_d_one_zero k)).inv
        ((hochschildChainComplex k k k).homologyπ 0 z) = z := by
    rw [← HomologicalComplex.isoHomologyπ_hom _ 1 0 (ChainComplex.prev ℕ 0)
      (hochschildChainComplex_baseRing_d_one_zero k), Iso.hom_inv_id_apply]
  -- The isomorphism is the inverse of `homologyπ`, followed by `iCycles` and the identification
  -- `C₀(k, k) ≃ k`; the composite of isomorphisms unfolds to the composite of these maps.
  exact congrArg
    (fun y ↦ hochschildChainsBaseRingEquiv k 0 ((hochschildChainComplex k k k).iCycles 0 y)) h

/-- The Hochschild homology of the base ring vanishes in every positive degree. -/
theorem isZero_hochschildHomology_baseRing_succ (n : ℕ) :
    Limits.IsZero (hochschildHomology k k k (n + 1)) := by
  have hd (p : ℕ) : ((hochschildChainComplex k k k).d (p + 1) p).hom = hochschildBoundary k k k p :=
    congrArg ModuleCat.Hom.hom (hochschildChainComplex_d k k k p)
  rw [← HomologicalComplex.exactAt_iff_isZero_homology,
    (hochschildChainComplex k k k).exactAt_iff_range_eq_ker (ChainComplex.prev ℕ (n + 1))
      (ChainComplex.next_nat_succ n), hd, hd]
  exact range_hochschildBoundary_baseRing_succ_eq_ker n

end TauCeti
