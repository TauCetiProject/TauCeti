/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.GroupTheory.Complement
public import Mathlib.Topology.Algebra.Group.Basic
import Mathlib.GroupTheory.GroupAction.Transitive
import Mathlib.Topology.Algebra.Group.OpenMapping
import Mathlib.Topology.Algebra.Group.Subgroup
import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# The topological splitting along closed complementary subgroups

Let `H` and `K` be complementary subgroups of a topological group `G`, so that every `g ∈ G` is
uniquely a product `h * k` with `h ∈ H` and `k ∈ K` (`Subgroup.IsComplement.equiv`). If `H` and `K`
are closed and `G` is locally compact and `σ`-compact, the decomposition `g ↦ (h, k)` is a
homeomorphism `G ≃ₜ H × K` (`Subgroup.IsComplement'.homeomorphOfIsClosed`). Neither subgroup is
assumed to be normal, and `G` is automatically Hausdorff, since `{1} = H ∩ K` is closed.

This is an instance of the open mapping theorem for groups: `H × K` acts transitively on `G` by
`(h, k) • g = h * g * k⁻¹`, so its orbit map at `1` is open. The statement fails without
`σ`-compactness: if `ℝ_d` is the discrete group of real numbers, then `ℝ_d × 0` and the diagonal are
complementary closed subgroups of `ℝ_d × ℝ` and both are discrete, but `ℝ_d × ℝ` is not.

For a complement of an open subgroup see `Subgroup.IsComplement'.homeomorphOfIsOpen`.
-/

public section

namespace Subgroup.IsComplement'

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G] {H K : Subgroup G}

/-- **Multiplication along closed complementary subgroups is open.** -/
theorem isOpenMap_mul (h : H.IsComplement' K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : IsOpenMap fun x : H × K ↦ (x.1 : G) * x.2 := by
  -- The group is Hausdorff, since `{1} = H ∩ K` is closed.
  have hone : IsClosed ({1} : Set G) := by
    rw [← coe_bot, ← h.disjoint.eq_bot, coe_inf]
    exact hH.inter hK
  have := IsTopologicalGroup.t1Space G hone
  have := hH.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  have := hK.isClosedEmbedding_subtypeVal.sigmaCompactSpace
  -- The group `H × K` acts transitively on `G` by `(h, k) • g = h * g * k⁻¹`.
  let _ : MulAction (H × K) G :=
    { smul x g := x.1 * g * (x.2 : G)⁻¹
      one_smul g := by simp [HSMul.hSMul]
      mul_smul x y g := by simp [HSMul.hSMul, mul_assoc] }
  have hsmul (x : H × K) (g : G) : x • g = x.1 * g * (x.2 : G)⁻¹ := rfl
  have : ContinuousSMul (H × K) G := ⟨by simp only [hsmul]; fun_prop⟩
  have : MulAction.IsPretransitive (H × K) G := (MulAction.isPretransitive_iff_base 1).2 fun g ↦
    ⟨((h.equiv g).1, (h.equiv g).2⁻¹), by simpa [hsmul] using h.equiv_fst_mul_equiv_snd g⟩
  have horbit : IsOpenMap fun x : H × K ↦ x • (1 : G) := isOpenMap_smul_of_sigmaCompact 1
  convert horbit.comp (IsOpenMap.id.prodMap (Homeomorph.inv K).isOpenMap) using 1
  ext x
  simp [hsmul]

/-- **Closed complementary subgroups split the group topologically.** If `H` and `K` are closed
complementary subgroups of a locally compact and `σ`-compact group `G`, the
decomposition `g = h * k` with `h ∈ H` and `k ∈ K` is a homeomorphism `G ≃ₜ H × K`. -/
noncomputable def homeomorphOfIsClosed (h : H.IsComplement' K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) : G ≃ₜ H × K :=
  (h.equiv.symm.toHomeomorphOfContinuousOpen
    ((continuous_subtypeVal.comp continuous_fst).mul (continuous_subtypeVal.comp continuous_snd))
    (h.isOpenMap_mul hH hK)).symm

@[simp]
theorem homeomorphOfIsClosed_apply (h : H.IsComplement' K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (g : G) : h.homeomorphOfIsClosed hH hK g = h.equiv g :=
  (rfl)

@[simp]
theorem homeomorphOfIsClosed_symm_apply (h : H.IsComplement' K) (hH : IsClosed (H : Set G))
    (hK : IsClosed (K : Set G)) (x : H × K) :
    (h.homeomorphOfIsClosed hH hK).symm x = (x.1 : G) * x.2 :=
  (rfl)

end Subgroup.IsComplement'
