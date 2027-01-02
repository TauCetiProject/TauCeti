/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Smooth.SquareIntegrable.Basic
public import TauCeti.RepresentationTheory.Smooth.UOperator.Basic
import Mathlib.MeasureTheory.Function.L2Space
import TauCeti.GroupTheory.DoubleCoset.Map
import TauCeti.RepresentationTheory.Smooth.UOperator.MatrixCoefficients
import TauCeti.Topology.Algebra.Group.DoubleCoset

/-!
# Growth of eigenvalues from square-integrability

Let `ρ` be a representation of a topological group `G` over a field `E` with an embedding
`ι : E →+* ℂ`. This file bounds the eigenvalues of the operators `U_g = e_K ∘ ρ(g)` on the
invariants `V^K` of a compact open subgroup `K` (`Representation.invariantsUOperator`), when the
matrix coefficients of `ρ` are square-integrable modulo a normal subgroup `Z`.

Let `ρ` be smooth. An eigenvector `u ∈ V^K` of all the operators `U_{g ^ n}`, with eigenvalues
`c ^ n`, has a matrix coefficient with the value `c ^ n` on `K g ^ n K`
(`Representation.exists_forall_mem_doubleCoset_matrixCoefficient_eq`). If the image of `K` in
`G ⧸ Z` has positive finite volume, and the volumes of the images of these double cosets are
`q ^ n` times as large, with `q > 1`, then the square-integrability of this coefficient gives
`|ι c|² q < 1`.

## Main results

* `Representation.norm_sq_mul_lt_one_of_memLp`: the bound `|ι c|² q < 1`.

## References

* W. Casselman, *Introduction to the theory of admissible representations of `p`-adic reductive
  groups* (unpublished notes, 1995), §4.4.
-/

public section

open DoubleCoset MeasureTheory Module QuotientGroup TauCeti

namespace Representation

variable {E G V : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

variable [Field E] [AddCommGroup V] [Module E V] {ρ : Representation E G V} [IsSmooth ρ]
  {ι : E →+* ℂ} {Z : Subgroup G} [Z.Normal] [MeasurableSpace G] [OpensMeasurableSpace (G ⧸ Z)]
  {μ : Measure (G ⧸ Z)}

/-- **Growth of eigenvalues from square-integrability.** Let `u ≠ 0` be a vector of `V^K`, for a
compact open subgroup `K`, with `e_K (ρ(g ^ n) u) = c ^ n u` for all `n`, and let the matrix
coefficients of `u` and the smooth linear forms be square-integrable modulo `Z`. If the image of `K`
in `G ⧸ Z` has positive finite volume, and the volume of the image of `K g ^ n K` is `q ^ n` times
as large, with `q > 1`, then `|ι c|² q < 1`. -/
theorem norm_sq_mul_lt_one_of_memLp (h : HasIotaUnitaryCentralCharacter ι ρ Z.subtype)
    {K : Subgroup G} [CompactSpace K] (hKo : IsOpen (K : Set G)) (hK : HasUnitProOrder E K)
    {u : invariants (ρ.comp K.subtype)} (hu : u ≠ 0)
    (hL : ∀ l ∈ ρ.dual.smoothVectors, MemLp (h.normCoeffMod l u) 2 μ) {g : G} {c : E}
    (hc : ∀ n : ℕ, ρ.invariantsUOperator K hK (g ^ n) u = c ^ n • u) {q : ℝ} (hq : 1 < q)
    (h0 : 0 < μ.real (mk '' (K : Set G)))
    (hμ : ∀ n : ℕ, μ.real (mk '' doubleCoset (g ^ n) K K) = q ^ n * μ.real (mk '' (K : Set G))) :
    ‖ι c‖ ^ 2 * q < 1 := by
  obtain ⟨l, hl, hlc⟩ := exists_forall_mem_doubleCoset_matrixCoefficient_eq ρ hKo hK hu
  have hopen (n : ℕ) : IsOpen (mk '' doubleCoset (g ^ n) (K : Set G) K : Set (G ⧸ Z)) :=
    isOpenMap_coe _ (hKo.doubleCoset _ _)
  have hd : Pairwise (Function.onFun Disjoint fun n : ℕ ↦
      (mk '' doubleCoset (g ^ n) (K : Set G) K : Set (G ⧸ Z))) := fun n n' hn ↦ by
    refine disjoint_image_doubleCoset (mk' Z) fun he ↦ hn ?_
    have h1 := congrArg μ.real he
    rw [coe_mk', hμ, hμ] at h1
    exact pow_right_injective₀ (zero_lt_one.trans hq) hq.ne' (mul_right_cancel₀ h0.ne' h1)
  have hs := (hasSum_integral_iUnion (fun n ↦ (hopen n).measurableSet) hd
    (hL l hl).integrable_sq.integrableOn).summable
  have hint (n : ℕ) : ∫ x in mk '' doubleCoset (g ^ n) (K : Set G) K, h.normCoeffMod l u x ^ 2 ∂μ =
      μ.real (mk '' (K : Set G)) * (‖ι c‖ ^ 2 * q) ^ n := by
    rw [setIntegral_congr_fun (g := fun _ ↦ (‖ι c‖ ^ n) ^ 2) (hopen n).measurableSet,
      setIntegral_const, hμ, smul_eq_mul]
    · ring
    · rintro _ ⟨x, hx, rfl⟩
      simp [hlc _ x hx _ (hc n)]
  simp only [hint] at hs
  have h1 := summable_geometric_iff_norm_lt_one.1 ((summable_mul_left_iff h0.ne').1 hs)
  rwa [Real.norm_of_nonneg (by positivity)] at h1

end Representation
