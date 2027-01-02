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
import TauCeti.Topology.Algebra.Group.Pointwise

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

If `G = P K` with `P` closed and `K` compact, but `P ∩ K` is not assumed to be trivial, then `G` is
still a topological quotient of `P × K`. So a continuous function on `K` extends to a continuous
function on `G` which transforms under `P` by a given character, if it transforms under `P ∩ K` by
that character (`Subgroup.exists_continuous_mul_eq_smul`).
-/

public section

open Pointwise Topology

/-- **Extension of equivariant functions from `K` to `G = P K`.** Let `P` be a closed and `K` a
compact subgroup of a topological group `G` with `G = P K`, and let `χ` be a continuous homomorphism
from `P` to a monoid acting continuously on `E`. Every continuous `F : K → E` with
`F (q * k) = χ q • F k` for `q ∈ P ∩ K` extends to a continuous `φ : G → E` with
`φ (p * x) = χ p • φ x` for `p ∈ P`. -/
theorem Subgroup.exists_continuous_mul_eq_smul {G R E : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [Monoid R] [TopologicalSpace R] [TopologicalSpace E] [MulAction R E]
    [ContinuousSMul R E] {P K : Subgroup G} (hP : IsClosed (P : Set G)) (hK : IsCompact (K : Set G))
    (hPK : (P : Set G) * (K : Set G) = Set.univ) {χ : P →* R} (hχ : Continuous χ) {F : K → E}
    (hF : Continuous F) (hFP : ∀ (q : K) (hq : (q : G) ∈ P) (k : K), F (q * k) = χ ⟨q, hq⟩ • F k) :
    ∃ φ : G → E, Continuous φ ∧ (∀ (p : P) (x : G), φ (p * x) = χ p • φ x) ∧
      ∀ k : K, φ k = F k := by
  let π : C(P × K, G) := ⟨fun x ↦ x.1 * x.2, by fun_prop⟩
  have hπ_apply (x : P × K) : π x = x.1 * x.2 := rfl
  have hsurj : Function.Surjective π := fun g ↦ by
    obtain ⟨p, hp, k, hk, rfl⟩ := Set.mem_mul.mp (hPK ▸ Set.mem_univ g)
    exact ⟨(⟨p, hp⟩, ⟨k, hk⟩), hπ_apply _⟩
  have hquot : IsQuotientMap π :=
    (hP.isProperMap_mul_of_isCompact hK).isClosedMap.isQuotientMap π.continuous hsurj
  let Ψ : C(P × K, E) := ⟨fun x ↦ χ x.1 • F x.2, by fun_prop⟩
  have hΨ_apply (x : P × K) : Ψ x = χ x.1 • F x.2 := rfl
  -- `p * k = p' * k'` implies `k' = q * k` and `p = p' * q` with `q = p'⁻¹ * p ∈ P ∩ K`.
  have hfac : Function.FactorsThrough Ψ π := fun ⟨p, k⟩ ⟨p', k'⟩ hxy ↦ by
    rw [hπ_apply, hπ_apply] at hxy
    have hq : ((k' * k⁻¹ : K) : G) = (p'⁻¹ * p : P) := by
      push_cast
      rw [eq_inv_mul_iff_mul_eq, ← mul_assoc, ← hxy, mul_inv_cancel_right]
    have hk := hFP (k' * k⁻¹) (hq ▸ (p'⁻¹ * p).property) k
    simp only [hq, Subtype.coe_eta, inv_mul_cancel_right] at hk
    rw [hΨ_apply, hΨ_apply, hk, smul_smul, ← map_mul, mul_inv_cancel_left]
  let φ : C(G, E) := hquot.lift Ψ hfac
  have hφ (x : P × K) : φ (x.1 * x.2) = χ x.1 • F x.2 :=
    DFunLike.congr_fun (hquot.lift_comp Ψ hfac) x
  refine ⟨φ, φ.continuous, fun p x ↦ ?_, fun k ↦ by simpa using hφ (1, k)⟩
  obtain ⟨⟨q, k⟩, rfl⟩ := hsurj x
  rw [hπ_apply, ← mul_assoc, ← coe_mul, hφ (p * q, k), hφ (q, k), map_mul, mul_smul]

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
