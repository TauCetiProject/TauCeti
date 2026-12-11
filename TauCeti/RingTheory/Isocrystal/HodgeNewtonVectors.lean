/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Dynamics.BirkhoffSum.Basic
public import TauCeti.Algebra.Module.Filtration.Jump
import Mathlib.LinearAlgebra.Prod
import TauCeti.GroupTheory.GroupAction.Hom

/-!
# Vectors satisfying the Newton and Hodge equations

For a semilinear automorphism `Φ`, a filtration `F`, and a positive period `s`, the set
`LinearEquiv.newtonHodgeVectors Φ F π s k` consists of nonzero vectors `v` satisfying
`Φ^[s] v = π ^ k • v` whose filtration jumps along the first `s` orbit points sum to `k`.
Every orbit point in the sum must have a jump. For an exhaustive, separated, decreasing
filtration this follows from `v ≠ 0`.

For a decent element `b`, take `Φ = ρ(b)σ` on `V ⊗ ℚ_{p^s}`, `π = p`, and pull back the Hodge
filtration from the flag field to `V ⊗ ℚ_{p^s}`. The decency equation identifies `Φ^[s]` on this
space with the Newton operator `ρ((sν_b)(p))`, since `σ^[s]` is the identity on `ℚ_{p^s}`.
These vectors give the lines tested in the crystalline monodromy criterion. Multiplication by
a nonzero scalar from the decent field preserves both equations.

## References

* I. Gleason, D. G. Lim and Y. Xu, *The connected components of affine Deligne–Lusztig varieties*,
  [arXiv:2208.07195v3](https://arxiv.org/abs/2208.07195v3), §5.1, equations (5.3)–(5.5).
-/

public section

open Function TauCeti

namespace LinearEquiv

variable {K V : Type*} [Semifield K] [AddCommMonoid V] [Module K V]
  {σ τ : K →+* K} [RingHomInvPair σ τ] [RingHomInvPair τ σ]
  {Φ : V ≃ₛₗ[σ] V} {F : ℤ → Submodule K V} {π : K}
  {s : ℕ+} {k : ℤ} {v : V}

/-- The nonzero vectors with Newton eigenvalue `π ^ k` for `Φ^[s]` and total Hodge jump `k`
along the first `s` points of their `Φ`-orbit. Each of those points must have a filtration jump. -/
def newtonHodgeVectors (Φ : V ≃ₛₗ[σ] V) (F : ℤ → Submodule K V) (π : K) (s : ℕ+)
    (k : ℤ) : Set V :=
  {v | Φ^[↑s] v = π ^ k • v ∧ birkhoffSum Φ (filtrationJump F) s v = k ∧
    ∀ i < (s : ℕ), HasFiltrationJump F (Φ^[i] v) (filtrationJump F (Φ^[i] v))}

/-- Membership records the Newton equation, the full Hodge sum, and its actual jumps. -/
theorem mem_newtonHodgeVectors_iff : v ∈ Φ.newtonHodgeVectors F π s k ↔
    v ≠ 0 ∧ Φ^[↑s] v = π ^ k • v ∧ birkhoffSum Φ (filtrationJump F) s v = k ∧
    ∀ i < (s : ℕ), HasFiltrationJump F (Φ^[i] v) (filtrationJump F (Φ^[i] v)) := by
  simp only [newtonHodgeVectors, Set.mem_ofPred_eq]
  refine ⟨fun h ↦ ⟨?_, h⟩, And.right⟩
  simpa only [iterate_zero_apply] using (h.2.2 0 s.pos).ne_zero

/-- For an exhaustive and separated decreasing filtration, a nonzero vector is tested exactly
when it satisfies the Newton equation and the full Hodge sum equals the Newton exponent. -/
theorem mem_newtonHodgeVectors_iff_of_exhaustive (hF : Antitone F) (hex : ⨆ i, F i = ⊤)
    (hsep : ⨅ i, F i = ⊥) : v ∈ Φ.newtonHodgeVectors F π s k ↔
    v ≠ 0 ∧ Φ^[↑s] v = π ^ k • v ∧ birkhoffSum Φ (filtrationJump F) s v = k := by
  rw [mem_newtonHodgeVectors_iff]
  refine ⟨fun ⟨hv, hN, hH, _⟩ ↦ ⟨hv, hN, hH⟩, fun ⟨hv, hN, hH⟩ ↦
    ⟨hv, hN, hH, fun i _ ↦ hasFiltrationJump_filtrationJump hF hex hsep ?_⟩⟩
  have hzero : Φ^[i] (0 : V) = 0 := iterate_fixed (map_zero Φ) i
  exact fun h ↦ hv ((Φ.injective.iterate i) (h.trans hzero.symm))

/-- The zero vector is excluded even though it satisfies the Newton equation. -/
@[simp]
theorem zero_notMem_newtonHodgeVectors : (0 : V) ∉ Φ.newtonHodgeVectors F π s k :=
  fun h ↦ (mem_newtonHodgeVectors_iff.mp h).1 rfl

/-- A vector satisfying the Newton equation is tested if its prescribed orbit jumps sum to `k`. -/
theorem mem_newtonHodgeVectors_of_hasFiltrationJump (hF : Antitone F)
    {d : ℕ → ℤ} (hj : ∀ i < (s : ℕ), HasFiltrationJump F (Φ^[i] v) (d i))
    (hN : Φ^[↑s] v = π ^ k • v) (hsum : ∑ i ∈ Finset.range (s : ℕ), d i = k) :
    v ∈ Φ.newtonHodgeVectors F π s k := by
  have hv : v ≠ 0 := by simpa using (hj 0 s.pos).ne_zero
  have hdeg i hi := (hj i hi).filtrationJump_eq hF
  refine mem_newtonHodgeVectors_iff.mpr ⟨hv, hN, ?_, fun i hi ↦ hdeg i hi ▸ hj i hi⟩
  rw [birkhoffSum]
  exact (Finset.sum_congr rfl fun i hi ↦ hdeg i (Finset.mem_range.mp hi)).trans hsum

/-- A nonzero scalar fixed by the full-period scalar twist preserves membership. -/
theorem smul_mem_newtonHodgeVectors_iff {a : K} (ha : a ≠ 0) (hfixed : σ^[↑s] a = a) :
    a • v ∈ Φ.newtonHodgeVectors F π s k ↔ v ∈ Φ.newtonHodgeVectors F π s k := by
  have hcancel : Injective (a • · : V → V) := MulAction.injective₀ ha
  have hv : a • v ≠ 0 ↔ v ≠ 0 := by
    simpa only [smul_zero] using not_congr (hcancel.eq_iff (a := v) (b := 0))
  have hσ : LeftInverse τ σ := fun _ ↦ RingHomInvPair.comp_apply_eq
  have hne (i : ℕ) : σ^[i] a ≠ 0 := by
    have hzero : σ^[i] (0 : K) = 0 := iterate_fixed (map_zero σ) i
    exact fun h ↦ ha ((hσ.injective.iterate i) (h.trans hzero.symm))
  have hN : Φ^[↑s] (a • v) = π ^ k • (a • v) ↔ Φ^[↑s] v = π ^ k • v := by
    rw [iterate_map_smulₛₗ, hfixed, smul_comm (π ^ k) a]
    exact hcancel.eq_iff
  have hdeg (i : ℕ) : filtrationJump F (Φ^[i] (a • v)) = filtrationJump F (Φ^[i] v) := by
    rw [iterate_map_smulₛₗ, filtrationJump_smul (hne i)]
  have hsum : birkhoffSum Φ (filtrationJump F) s (a • v) =
      birkhoffSum Φ (filtrationJump F) s v := by
    simp only [birkhoffSum]
    exact Finset.sum_congr rfl fun i _ ↦ hdeg i
  simp only [mem_newtonHodgeVectors_iff, hv, hN, hsum]
  simp_rw [hdeg, iterate_map_smulₛₗ, hasFiltrationJump_smul_iff (hne _)]

end LinearEquiv

/-! ### Examples -/

/-- With identity Frobenius and a single jump `h`, the vector `1` is tested at exponent zero
exactly when `h = 0`. -/
example {K : Type*} [Semifield K] (π : K) (h : ℤ) :
    let F : ℤ → Submodule K K := fun i ↦ if i ≤ h then ⊤ else ⊥
    (1 : K) ∈ (LinearEquiv.refl K K).newtonHodgeVectors F π 1 0 ↔ h = 0 := by
  intro F
  have hF : Antitone F := by
    intro i j hij
    by_cases hj : j ≤ h
    · simp [F, hj, hij.trans hj]
    · simp [F, hj]
  have hjump : HasFiltrationJump F (1 : K) h := by
    simp [hasFiltrationJump_iff, F]
  constructor
  · intro hv
    have hsum := (LinearEquiv.mem_newtonHodgeVectors_iff.mp hv).2.2.1
    simpa [hjump.filtrationJump_eq hF] using hsum
  · rintro rfl
    apply LinearEquiv.mem_newtonHodgeVectors_of_hasFiltrationJump hF (d := fun _ ↦ 0)
    · intro i hi
      have hi' : i = 0 := Nat.lt_one_iff.mp (by simpa using hi)
      simpa only [hi', iterate_zero_apply] using hjump
    · simp
    · simp

/-- On a plane with jumps 1 and −1, the swap has a tested vector at exponent 0 and period 2.
The two jumps along the orbit cancel. -/
example {K : Type*} [Semifield K] (π : K) :
    let F : ℤ → Submodule K (K × K) := fun i ↦
      if i ≤ -1 then ⊤ else if i ≤ 1 then (LinearMap.snd K K K).ker else ⊥
    (1, 0) ∈ (LinearEquiv.prodComm K K K).newtonHodgeVectors F π 2 0 := by
  intro F
  have hF : Antitone F := by
    intro i j hij
    by_cases hi : i ≤ -1
    · simp [F, hi]
    have hj' : ¬j ≤ -1 := fun h ↦ hi (hij.trans h)
    by_cases hj : j ≤ 1
    · simp [F, hi, hj, hj', hij.trans hj]
    · simp [F, hi, hj, hj']
  have hfirst : HasFiltrationJump F (1, 0) 1 := by
    simp [hasFiltrationJump_iff, F]
  have hsecond : HasFiltrationJump F (0, 1) (-1) := by
    simp [hasFiltrationJump_iff, F]
  apply LinearEquiv.mem_newtonHodgeVectors_of_hasFiltrationJump hF
    (d := fun i ↦ if i = 0 then 1 else -1)
  · intro i hi
    simp only [PNat.val_ofNat] at hi
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl
    · simpa using hfirst
    · simpa using hsecond
  · rw [PNat.val_ofNat, zpow_zero, one_smul]
    rfl
  · simp [Finset.sum_range_succ]
