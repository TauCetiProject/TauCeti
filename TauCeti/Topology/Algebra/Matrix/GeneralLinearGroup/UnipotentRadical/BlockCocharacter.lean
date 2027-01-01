/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Topology.Algebra.TopologicallyNilpotent
public import Mathlib.Topology.Instances.Matrix
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.PositiveMonoid
public import TauCeti.LinearAlgebra.Matrix.GeneralLinearGroup.Block.Triangular
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical.Contraction

/-!
# Contraction of unipotent radicals by fundamental cocharacters

Over a commutative ring with separately continuous multiplication, let `π` be a topologically
nilpotent unit and `b` a ranking of the indices by a linear order. A rank `i` divides the indices
into the two blocks `{j | b j < i}` and `{j | i ≤ b j}`, and the block upper unitriangular matrices
for these form the unipotent radical of a standard parabolic subgroup with two blocks. The
corresponding fundamental cocharacter takes the value `diag(π, …, π, 1, …, 1)` at `π`. Its powers
contract these matrices to `1`, and they still do so, uniformly, after multiplication by the value
at `π` of any antitone cocharacter.

This is the special case for cocharacters of the contraction by diagonal matrices in
`TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.UnipotentRadical.Contraction`.

## Main results

* `tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup`, in the namespace
  `IsTopologicallyNilpotent`: the uniform contraction.
-/

public section

open Matrix Filter Topology TauCeti

namespace IsTopologicallyNilpotent

/-- Let `π` be a topologically nilpotent unit, `b` a ranking of the indices by a linear order `β`,
and `ω` the fundamental cocharacter with exponent `1` at the ranks before `i` and `0` from `i` on.
As `k → ∞`, conjugation by `ν_a(π) ν_ω(π) ^ k` contracts each block upper unitriangular matrix with
the two blocks `{j | b j < i}` and `{j | i ≤ b j}` to `1`, uniformly in the antitone cocharacter
`a`. -/
theorem tendsto_blockCocharacter_mul_pow_mul_mul_inv_of_mem_unitriangularSubgroup
    {ι β R : Type*} [Fintype ι] [DecidableEq ι] [LinearOrder β] [CommRing R] [TopologicalSpace R]
    [SeparatelyContinuousMul R] {π : Rˣ} (hπ : IsTopologicallyNilpotent (π : R)) (b : ι → β) (i : β)
    {u : GL ι R} (hu : u ∈ unitriangularSubgroup (fun j ↦ decide (i ≤ b j)) R) :
    Tendsto (fun x : ℕ × (β → ℤ) ↦
      blockCocharacter b π x.2 * blockCocharacter b π ((Set.Iio i).indicator 1) ^ x.1 * u *
        (blockCocharacter b π x.2 * blockCocharacter b π ((Set.Iio i).indicator 1) ^ x.1)⁻¹)
      (atTop ×ˢ 𝓟 {a | Antitone a}) (𝓝 1) := by
  have h := hπ.tendsto_diagonal_zpow_mul_mul_inv_of_mem_unitriangularSubgroup
    (l := (atTop : Filter ℕ) ×ˢ 𝓟 {a : β → ℤ | Antitone a})
    (e := fun x ↦ (x.2 + x.1 • (Set.Iio i).indicator 1 : β → ℤ) ∘ b) (fun j j' hj ↦ ?_) hu
  · refine h.congr fun x ↦ ?_
    rw [← blockCocharacter_nsmul, ← blockCocharacter_add, blockCocharacter_def]
    simp only [Function.comp_apply]
  -- For `b j < i ≤ b j'` the difference of the exponents is at least `k`.
  obtain ⟨h₁, h₂⟩ := Bool.lt_iff.1 hj
  have h₁ : b j < i := not_le.1 (of_decide_eq_false h₁)
  have h₂ : i ≤ b j' := of_decide_eq_true h₂
  refine tendsto_atTop_mono' _ (eventually_prod_principal_iff.2 <| .of_forall fun k a ha ↦ ?_)
    (tendsto_natCast_atTop_atTop.comp tendsto_fst)
  have := ha (h₁.trans_le h₂).le
  simp only [Function.comp_apply, Pi.add_apply, Pi.smul_apply, Pi.one_apply, nsmul_one,
    Set.indicator_of_mem (Set.mem_Iio.2 h₁), Set.indicator_of_notMem (Set.notMem_Iio.2 h₂),
    smul_zero, add_zero]
  linarith

end IsTopologicallyNilpotent
