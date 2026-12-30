/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.LocalField.Units.Shell
public import TauCeti.RepresentationTheory.FinitelyGenerated
public import TauCeti.RepresentationTheory.Smooth.Admissible
public import TauCeti.RepresentationTheory.Smooth.Averaging
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.SubringCongruence
import TauCeti.Algebra.Group.AddChar.Basic
import TauCeti.Data.Int.Sign
import TauCeti.NumberTheory.HeckeRing.GLn.LocalField
import TauCeti.NumberTheory.LocalField.CongruenceSubgroup
import TauCeti.NumberTheory.LocalField.Topology
import TauCeti.RepresentationTheory.Whittaker.LocalField
import TauCeti.Topology.Algebra.Matrix.GeneralLinearGroup.Diagonal

/-!
# The growth of Whittaker functions on the diagonal torus

Let `F` be a nonarchimedean local field, `ψ` a nontrivial additive character of `F`, `ρ` an
admissible smooth representation of `GLₙ₊₁(F)` and `ℓ` a Whittaker functional. For
`t = diag(t₀, …, tₙ)` write `|t| = ∑ᵢ |ord tᵢ|`. This file proves that the Whittaker function
`W_v(g) = ℓ (ρ g v)` satisfies

`‖W_v(t)‖ ≤ A * B ^ |t|`

for constants `A` and `B`. If `ρ` is finitely generated, for instance irreducible, then `B` does not
depend on `v`, and the bound holds for `W_v(t k)` uniformly for `k` in a compact set. These bounds
are the input for the convergence of the local Rankin–Selberg integrals on a half-plane.

The proof does not use the asymptotic expansion of `W_v` by finite functions. Let `C` be a small
compact open subgroup with an Iwahori factorization, fixing `v`, and let `e_C` be the projector onto
the finite-dimensional space `V^C`. If `b` is dominant up to a fixed translation, `ℓ ∘ ρ(b)` is
invariant under the upper unitriangular part of `C`. If `t` is dominant and `w ∈ V^C`, `ρ(t) w` is
invariant under the lower triangular part. So `W_w(b t) = W_{w'}(b)` for `w' = e_C ρ(t) w`. For `t`
in a compact set the operators `w ↦ e_C ρ(t) w` of `V^C` are bounded, and every dominant element is
a product of at most `|t| + 1` factors from one compact set.

## Main results

* `Representation.exists_forall_norm_whittakerMap_diagonal_le_pow`: the bound for one vector.
* `Representation.exists_forall_exists_norm_whittakerMap_diagonal_le`: a common `B` for all vectors
  of a finitely generated representation.
* `Representation.exists_forall_mem_norm_whittakerMap_diagonal_mul_le`: the bound for `W_v(t k)`
  with `k` in a compact set.
* `Representation.exists_forall_add_le_of_whittakerMap_diagonal_mul_ne_zero`: on the support of
  `t ↦ W_v(t k)` the orders of the `tᵢ` decrease up to a constant, uniformly for `k` in a compact
  set.

## References

* J. W. Cogdell, *Lectures on L-functions, converse theorems, and functoriality for GLₙ*, in
  *Lectures on Automorphic L-functions*, Fields Institute Monographs 20 (2004), Lecture 6.
* H. Jacquet, I. I. Piatetski-Shapiro, J. A. Shalika, *Rankin–Selberg convolutions*, Amer. J. Math.
  105 (1983), 367–464, §2.
-/

public section

open HeckeRing.GLn Matrix Module TauCeti ValuativeRel
open scoped NNReal Topology

namespace Representation

section Admissible

variable {k G V : Type*} [NormedField k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [AddCommGroup V] [Module k V] (ρ : Representation k G V)

/-- **Compressions to the invariants are bounded on compact sets.** Let `ρ` be admissible, `C` a
compact open subgroup with averaging projector `e_C`, and `K` a compact subset of the group. There
are vectors `x i` spanning `V^C` and a constant `B` such that, for every linear form `φ` and every
`g ∈ K`, the sum of the `‖φ (e_C ρ(g) (x i))‖` is at most `B` times the sum of the `‖φ (x i)‖`. For
every `v ∈ V^C`, `‖φ v‖` is at most a constant times this last sum. -/
theorem exists_forall_sum_norm_smoothAverage_le [IsAdmissible ρ] (C : OpenSubgroup G)
    [CompactSpace (C : Subgroup G)] (hC : HasUnitProOrder k (C : Subgroup G)) {K : Set G}
    (hK : IsCompact K) :
    ∃ (d : ℕ) (x : Fin d → V) (B : ℝ), 0 ≤ B ∧ (∀ i, ∀ c ∈ C, ρ c (x i) = x i) ∧
      (∀ v, (∀ c ∈ C, ρ c v = v) → ∃ A : ℝ, 0 ≤ A ∧ ∀ φ : Dual k V, ‖φ v‖ ≤ A * ∑ i, ‖φ (x i)‖) ∧
      ∀ φ : Dual k V, ∀ g ∈ K,
        ∑ i, ‖φ (smoothAverage (ρ.comp (C : Subgroup G).subtype) hC (ρ g (x i)))‖ ≤
          B * ∑ i, ‖φ (x i)‖ := by
  set σ := ρ.comp (C : Subgroup G).subtype
  have : Module.Finite k (invariants σ) :=
    IsAdmissible.finite_invariants C (isCompact_iff_compactSpace.2 ‹_›)
  -- The sum `N w` of the coordinates of `w ∈ V^C` in a basis bounds every linear form at `w`.
  let e := finBasis k (invariants σ)
  let N (w : invariants σ) : ℝ := ∑ j, ‖e.repr w j‖
  have hN0 (w) : 0 ≤ N w := Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hN (φ : Dual k V) (w : invariants σ) : ‖φ w‖ ≤ N w * ∑ j, ‖φ (e j)‖ := by
    conv_lhs => rw [← e.sum_repr w]
    rw [Submodule.coe_sum, map_sum, Finset.sum_mul]
    refine norm_sum_le_of_le _ fun j _ ↦ ?_
    rw [Submodule.coe_smul, map_smul, norm_smul]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (f := fun j ↦ ‖φ (e j)‖)
      (fun _ _ ↦ norm_nonneg _) (Finset.mem_univ j)) (norm_nonneg _)
  let P (g : G) (i) : invariants σ :=
    ⟨smoothAverage σ hC (ρ g (e i)), smoothAverage_apply_mem_invariants _ _ _⟩
  have hcont : Continuous fun g ↦ ∑ i, N (P g i) :=
    continuous_finsetSum _ fun i _ ↦
      ((ρ.isLocallyConstant_orbit (e i : V)).comp fun w ↦
        N ⟨smoothAverage σ hC w, smoothAverage_apply_mem_invariants _ _ _⟩).continuous
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn hcont.continuousOn
  refine ⟨_, fun i ↦ e i, max B 0, le_max_right _ _, fun i c hc ↦ (e i).property ⟨c, hc⟩,
    fun v hv ↦ ⟨N ⟨v, fun c ↦ hv c c.property⟩, hN0 _, fun φ ↦ hN φ ⟨v, _⟩⟩, fun φ g hg ↦ ?_⟩
  calc _ ≤ (∑ i, N (P g i)) * ∑ j, ‖φ (e j)‖ := by
        rw [Finset.sum_mul]
        exact Finset.sum_le_sum fun i _ ↦ hN φ (P g i)
    _ ≤ _ := mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((hB g hg).trans (le_max_left _ _)))
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end Admissible

variable {F V : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [AddCommGroup V] [Module ℂ V] {n : ℕ}
  {ρ : Representation ℂ (GL (Fin (n + 1)) F) V}

/-! ### Translation by dominant elements -/

section Dominant

variable {ψ : AddChar F ℂˣ}

/-- Let `C` be a congruence subgroup, `w` a vector fixed by `C`, `t` a dominant diagonal matrix, and
`b` a diagonal matrix such that `ψ` is trivial on the superdiagonal entries of `b u b⁻¹` for
`u ∈ C`. Then `W_w(b t)` is the value at `b` of the Whittaker function of `e_C ρ(t) w`. -/
theorem whittakerFunctionals_apply_smoothAverage_diagonal [IsSmooth ρ]
    (ℓ : ρ.whittakerFunctionals ψ) {a : F} (ha : a ≠ 0) (ha1 : valuation F a < 1)
    [CompactSpace (subringCongruenceSubgroup (Fin (n + 1)) 𝒪[F] a⁻¹)]
    (hC : HasUnitProOrder ℂ (subringCongruenceSubgroup (Fin (n + 1)) 𝒪[F] a⁻¹))
    {b t : Fin (n + 1) → Fˣ}
    (hb : ∀ (i : Fin n) (x : F), valuation F x ≤ valuation F a →
      ψ (b i.castSucc * x * (b i.succ)⁻¹) = 1)
    (ht : Monotone fun i ↦ valuation F (t i : F)) {w : V}
    (hw : ∀ c ∈ subringCongruenceSubgroup (Fin (n + 1)) 𝒪[F] a⁻¹, ρ c w = w) :
    (ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) (smoothAverage (ρ.comp
      (subringCongruenceSubgroup (Fin (n + 1)) 𝒪[F] a⁻¹).subtype) hC
        (ρ (GeneralLinearGroup.diagonal t) w))) =
      (ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal (b * t)) w) := by
  rw [map_mul, map_mul, mul_apply_eq_comp]
  refine map_smoothAverage_of_forall_apply_eq _ hC ((ℓ : Dual ℂ V) ∘ₗ ρ _) fun c ↦ ?_
  obtain ⟨u, hu, huC, l, hl, hlow, hc⟩ :=
    exists_eq_mul_of_mem_subringCongruenceSubgroup ha ha1 c.property
  -- The lower triangular factor fixes `ρ(t) w`.
  have hfix : ρ l (ρ (GeneralLinearGroup.diagonal t) w) = ρ (GeneralLinearGroup.diagonal t) w := by
    have h := hw _ (inv_diagonal_mul_mul_diagonal_mem_subringCongruenceSubgroup hl hlow ht)
    nth_rw 2 [← h]
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul]
    congr 2
    group
  -- The unitriangular factor moves to the left of `b`, where it acts by a trivial phase.
  have hconj : GeneralLinearGroup.diagonal b * u * (GeneralLinearGroup.diagonal b)⁻¹ ∈
      upperUnitriangularGroup (Fin (n + 1)) F := by
    simpa only [UpperUnitriangularGroup.coe_diagGLConj_apply] using
      (UpperUnitriangularGroup.diagGLConj b ⟨u, hu⟩).property
  have hmove (x : V) : ρ (GeneralLinearGroup.diagonal b) (ρ u x) =
      ρ (GeneralLinearGroup.diagonal b * u * (GeneralLinearGroup.diagonal b)⁻¹)
        (ρ (GeneralLinearGroup.diagonal b) x) := by
    rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, inv_mul_cancel_right]
  rw [LinearMap.comp_apply, LinearMap.comp_apply, MonoidHom.comp_apply, Subgroup.subtype_apply, hc,
    map_mul, mul_apply_eq_comp, hfix, hmove, whittakerFunctionals_apply_apply ℓ hconj,
    AddChar.map_sum_eq_prod, Finset.prod_eq_one, Units.val_one, one_mul]
  intro i _
  rw [diagGL_mul_mul_inv_apply]
  exact hb i _ (by simpa [i.castSucc_lt_succ.ne] using
        ((mem_subringCongruenceSubgroup_inv_iff ha ha1.le).1 huC).1 i.castSucc i.succ)

/-- Given a vector `v` and a neighbourhood `U` of `0`, there are vectors `x i` and constants `A`,
`B` such that the sum `S(b) = ∑ᵢ ‖W_{x i}(b)‖` bounds `‖W_v(b)‖ / A`, and `S(b t) ≤ B * S(b)` for
every dominant `t` with entries of order `-1`, `0` or `1`, if `ψ` is trivial on the superdiagonal
entries of `b u b⁻¹` for `u` with entries in `U`. -/
theorem exists_forall_sum_norm_diagonal_mul_le (ρ : Representation ℂ (GL (Fin (n + 1)) F) V)
    [IsAdmissible ρ] (ψ : AddChar F ℂˣ) {U : Set F} (hU : U ∈ 𝓝 0)
    (v : V) : ∃ (d : ℕ) (x : Fin d → V) (A B : ℝ), 0 ≤ A ∧ 0 ≤ B ∧
      ∀ (ℓ : ρ.whittakerFunctionals ψ) (b : Fin (n + 1) → Fˣ),
        ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) v)‖ ≤
            A * ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) (x i))‖ ∧
        ((∀ (i : Fin n), ∀ y ∈ U, ψ (b i.castSucc * y * (b i.succ)⁻¹) = 1) →
          ∀ t : Fin (n + 1) → Fˣ, (Monotone fun i ↦ valuation F (t i : F)) →
            (∀ i, (normalizedValuation F (t i)).toAdd ∈ Set.Icc (-1) 1) →
            ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal (b * t)) (x i))‖ ≤
              B * ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) (x i))‖) := by
  obtain ⟨δ, hδ⟩ := IsValuativeTopology.mem_nhds_zero_iff _ |>.1 hU
  -- A small compact open subgroup `C` with Iwahori factorization that fixes `v`.
  have hlt : ∀ᶠ a : F in 𝓝[≠] 0, valuation F a < min (δ : ValueGroupWithZero F) 1 :=
    mem_nhdsWithin_of_mem_nhds <| (IsValuativeTopology.mem_nhds_zero_iff _).2
      ⟨Units.mk0 _ (lt_min δ.zero_lt one_pos).ne', fun _ h ↦ h⟩
  obtain ⟨a, ⟨haC, hav⟩, ha⟩ := ((eventually_subringCongruenceSubgroup_subset
    ((IsSmooth.isOpen_stabilizer (ρ := ρ) v).mem_nhds (one_mem (ρ.stabilizer v)))).and hlt).and
      self_mem_nhdsWithin |>.exists
  obtain ⟨haδ, ha1⟩ := lt_min_iff.1 hav
  let C : OpenSubgroup (GL (Fin (n + 1)) F) := ⟨subringCongruenceSubgroup (Fin (n + 1)) 𝒪[F] a⁻¹,
    isOpen_subringCongruenceSubgroup (valuation F).isOpen_integer _⟩
  have : CompactSpace (C : Subgroup (GL (Fin (n + 1)) F)) := isCompact_iff_compactSpace.1 <|
    isCompact_subringCongruenceSubgroup
      (isCompact_iff_compactSpace.2 (inferInstanceAs (CompactSpace 𝒪[F]))) _
  have hC : HasUnitProOrder ℂ (C : Subgroup (GL (Fin (n + 1)) F)) := hasUnitProOrder_of_algebra ℚ
  have hK : IsCompact (Set.univ.pi fun _ : Fin (n + 1) ↦
      ⋃ k ∈ Set.Icc (-1 : ℤ) 1, valuationShell F k) :=
    isCompact_univ_pi fun _ ↦ (Set.finite_Icc _ _).isCompact_biUnion fun k _ ↦
      isCompact_valuationShell k
  obtain ⟨d, x, B, hB0, hx, hA, hB⟩ :=
    exists_forall_sum_norm_smoothAverage_le ρ C hC (hK.image continuous_diagGL)
  obtain ⟨A, hA0, hA⟩ := hA v haC
  refine ⟨d, x, A, B, hA0, hB0, fun ℓ b ↦ ⟨hA ((ℓ : Dual ℂ V) ∘ₗ ρ _), fun hb t ht ht' ↦ ?_⟩⟩
  refine le_trans (Finset.sum_congr rfl fun i _ ↦ congr_arg _ ?_).le
    (hB ((ℓ : Dual ℂ V) ∘ₗ ρ (GeneralLinearGroup.diagonal b)) (GeneralLinearGroup.diagonal t)
      ⟨t, Set.mem_univ_pi.2 fun i ↦ Set.mem_iUnion₂.2 ⟨_, ht' i, mem_valuationShell.2 rfl⟩, rfl⟩)
  exact (whittakerFunctionals_apply_smoothAverage_diagonal ℓ ha ha1 hC
    (fun i y hy ↦ hb i y (hδ (hy.trans_lt haδ))) ht (hx i)).symm

/-- If a smooth representation of `GLₙ₊₁(F)`, `n ≥ 1`, has a nonzero Whittaker functional for `ψ`,
then `ψ` is trivial on a neighbourhood of `0`. -/
theorem exists_mem_nhds_zero_forall_apply_eq_one [IsSmooth ρ]
    {ℓ : ρ.whittakerFunctionals ψ} (hℓ : ℓ ≠ 0) :
    ∃ U ∈ 𝓝 (0 : F), ∀ _ : Fin n, ∀ y ∈ U, ψ y = 1 := by
  obtain ⟨w, hw⟩ : ∃ w, (ℓ : Dual ℂ V) w ≠ 0 := by
    by_contra! h
    exact hℓ (Subtype.ext (LinearMap.ext h))
  obtain ⟨U, hU, hψU⟩ := exists_mem_nhds_zero_of_whittakerMap_diagonal_ne_zero ρ ψ w
  exact ⟨U, hU, fun i y hy ↦ by simpa using hψU ℓ 1 (by simpa using hw) i y hy⟩

/-- On the support of a Whittaker function `W_v` on the torus, the orders of the diagonal entries
decrease up to a constant: `c + ord tᵢ₊₁ ≤ ord tᵢ`. -/
theorem exists_forall_add_le_of_whittakerMap_diagonal_ne_zero
    (ρ : Representation ℂ (GL (Fin (n + 1)) F) V) [IsSmooth ρ] (hψ : ψ ≠ 1) (v : V) :
    ∃ c : ℤ, ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Fˣ),
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t) ≠ 0 → ∀ i : Fin n,
        c + (normalizedValuation F (t i.succ)).toAdd ≤
          (normalizedValuation F (t i.castSucc)).toAdd := by
  obtain ⟨γ, hγ⟩ := exists_valuation_div_le_of_whittakerMap_diagonal_ne_zero ρ hψ v
  obtain ⟨c, hc⟩ : ∃ c : ℤ, γ ≤ uniformizer F ^ c := by
    obtain ⟨y, rfl⟩ := valuation_surjective γ
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    · exact ⟨_, (valuation_eq_uniformizer_zpow (Units.mk0 y hy)).le⟩
  refine ⟨c, fun ℓ t ht i ↦ ?_⟩
  have := (hγ ℓ t ht i).trans hc
  rw [← Units.val_div_eq_div_val, valuation_le_uniformizer_zpow_iff, map_div, toAdd_div] at this
  lia

/-- Let `ψ` be trivial on a neighbourhood of `0`, `v` a vector and `c` an integer. There are
vectors `x i` and constants `A`, `B` such that `S(b) = ∑ᵢ ‖W_{x i}(b)‖` bounds `‖W_v(b)‖ / A`, and
`S(b s) ≤ B * S(b)` for `b = diag(π ^ (c (n - i) + kᵢ))ᵢ`, `k` decreasing, and `s` dominant with
entries of order `-1`, `0` or `1`. -/
theorem exists_forall_sum_norm_uniformizer_zpow_le (ρ : Representation ℂ (GL (Fin (n + 1)) F) V)
    [IsAdmissible ρ] {π : Fˣ} (hπ : IsUniformizer F π) {U : Set F} (hU : U ∈ 𝓝 0)
    (hψ : ∀ _ : Fin n, ∀ y ∈ U, ψ y = 1) (v : V) (c : ℤ) :
    ∃ (d : ℕ) (x : Fin d → V) (A B : ℝ), 0 ≤ A ∧ 1 ≤ B ∧ ∀ ℓ : ρ.whittakerFunctionals ψ,
      (∀ b, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) v)‖ ≤
        A * ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) (x i))‖) ∧
      ∀ k : Fin (n + 1) → ℤ, Antitone k → ∀ s : Fin (n + 1) → Fˣ,
        (Antitone fun i ↦ (normalizedValuation F (s i)).toAdd) →
        (∀ i, (normalizedValuation F (s i)).toAdd ∈ Set.Icc (-1) 1) →
        ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal
          ((fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)) + k i)) * s)) (x i))‖ ≤
        B * ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal
          fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)) + k i)) (x i))‖ := by
  obtain ⟨δ, hδ⟩ := IsValuativeTopology.mem_nhds_zero_iff _ |>.1 hU
  obtain ⟨d, x, A, B, hA, -, h⟩ := exists_forall_sum_norm_diagonal_mul_le ρ ψ
    (U := {y | (π : F) ^ c * y ∈ {y | valuation F y < δ}})
    ((continuous_const_mul ((π : F) ^ c)).tendsto' 0 0 (mul_zero _)
      ((IsValuativeTopology.mem_nhds_zero_iff _).2 ⟨δ, subset_rfl⟩)) v
  refine ⟨d, x, A, max B 1, hA, le_max_right _ _, fun ℓ ↦ ⟨fun b ↦ (h ℓ b).1,
    fun k hk s hs hs' ↦ ?_⟩⟩
  refine ((h ℓ _).2 (fun i y hy ↦ hψ i _ (hδ ?_)) s (fun i j hij ↦ ?_) hs').trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _))
  swap
  · beta_reduce
    rw [valuation_eq_uniformizer_zpow (s j), valuation_le_uniformizer_zpow_iff]
    exact hs hij
  have hle : valuation F ((π ^ (k i.castSucc - k i.succ) : Fˣ) : F) ≤ uniformizer F ^ (0 : ℤ) := by
    rw [valuation_le_uniformizer_zpow_iff,
      normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ), toAdd_ofAdd]
    exact sub_nonneg.2 (hk i.castSucc_lt_succ.le)
  have heq : ((π ^ (c * (n - (i.castSucc : ℕ)) + k i.castSucc) : Fˣ) : F) * y *
      ((π ^ (c * (n - (i.succ : ℕ)) + k i.succ))⁻¹ : Fˣ) =
        ((π ^ (k i.castSucc - k i.succ) : Fˣ) : F) * (π ^ c * y) := by
    have : c * (n - (i.castSucc : ℕ)) + k i.castSucc =
        c * (n - (i.succ : ℕ)) + k i.succ + (k i.castSucc - k i.succ) + c := by
      simp only [Fin.val_castSucc, Fin.val_succ]
      push_cast
      ring
    rw [this, _root_.zpow_add, _root_.zpow_add π (c * (n - (i.succ : ℕ)) + k i.succ)]
    push_cast
    field_simp
  rw [heq, Set.mem_ofPred_eq, map_mul]
  exact (mul_le_of_le_one_left' (by simpa using hle)).trans_lt hy

/-- The estimate of `exists_forall_sum_norm_uniformizer_zpow_le`, iterated: for `k` decreasing with
`|kᵢ| ≤ N` and `u` with entries of order `0`, `S(b u) ≤ B ^ (N + 1) * S(b₀)` for
`b = diag(π ^ (c (n - i) + kᵢ))ᵢ` and `b₀ = diag(π ^ (c (n - i)))ᵢ`. -/
theorem exists_forall_sum_norm_uniformizer_zpow_le_pow
    (ρ : Representation ℂ (GL (Fin (n + 1)) F) V) [IsAdmissible ρ] {π : Fˣ}
    (hπ : IsUniformizer F π) {U : Set F} (hU : U ∈ 𝓝 0) (hψ : ∀ _ : Fin n, ∀ y ∈ U, ψ y = 1)
    (v : V) (c : ℤ) :
    ∃ (d : ℕ) (x : Fin d → V) (A B : ℝ), 0 ≤ A ∧ 1 ≤ B ∧ ∀ ℓ : ρ.whittakerFunctionals ψ,
      (∀ b, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) v)‖ ≤
        A * ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal b) (x i))‖) ∧
      ∀ k : Fin (n + 1) → ℤ, Antitone k → ∀ u : Fin (n + 1) → Fˣ,
        (∀ i, (normalizedValuation F (u i)).toAdd = 0) → ∀ N : ℕ, (∀ i, (k i).natAbs ≤ N) →
        ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal
          ((fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)) + k i)) * u)) (x i))‖ ≤
        B ^ (N + 1) * ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal
          fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)))) (x i))‖ := by
  obtain ⟨d, x, A, B, hA, hB, h⟩ := exists_forall_sum_norm_uniformizer_zpow_le ρ hπ hU hψ v c
  refine ⟨d, x, A, B, hA, hB, fun ℓ ↦ ⟨(h ℓ).1, fun k hk u hu N hN ↦ ?_⟩⟩
  have hB0 := zero_le_one.trans hB
  have hstep := (h ℓ).2
  refine (hstep k hk u (by simp only [hu]; exact antitone_const) fun i ↦ by simp [hu]).trans ?_
  rw [pow_succ', mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hB0
  -- Move `k` to `0` along the steps `k ↦ k - sign k`, which preserve monotonicity.
  convert Int.le_pow_mul_apply_zero_of_forall_sub_sign (p := Antitone)
    (G := fun k ↦ ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal
      fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)) + k i)) (x i))‖)
    (fun _ hk ↦ Int.monotone_sub_sign.comp_antitone hk) hB0 (fun k hk ↦ ?_) hk hN using 6
  · simp
  · have hπv (k : ℤ) : (normalizedValuation F (π ^ k)).toAdd = k := by
      rw [normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ), toAdd_ofAdd]
    convert hstep (fun i ↦ k i - (k i).sign) (Int.monotone_sub_sign.comp_antitone hk)
      (fun i ↦ π ^ (k i).sign) ?_ fun i ↦ ?_
    · simp [← _root_.zpow_add, add_assoc]
    · simp only [hπv]
      exact Int.monotone_sign.comp_antitone hk
    · rw [hπv]
      rcases Int.sign_trichotomy (k i) with h | h | h <;> simp [h]

/-- **Growth of a Whittaker function on the torus.** For an admissible smooth representation of
`GLₙ₊₁(F)` and a vector `v`, `‖W_v(diag(t₀, …, tₙ))‖ ≤ A * B ^ (∑ᵢ |ord tᵢ|)` for constants `A` and
`B`. -/
theorem exists_forall_norm_whittakerMap_diagonal_le_pow [IsAdmissible ρ] (hψ : ψ ≠ 1)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    ∃ A B : ℝ, 0 ≤ A ∧ 1 ≤ B ∧ ∀ t : Fin (n + 1) → Fˣ,
      ‖(whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t)‖ ≤
        A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
  rcases eq_or_ne ℓ 0 with rfl | hℓ
  · exact ⟨0, 1, le_rfl, le_rfl, fun t ↦ by simp⟩
  obtain ⟨U, hU, hψU⟩ := exists_mem_nhds_zero_forall_apply_eq_one hℓ
  obtain ⟨π, hπ⟩ := exists_isUniformizer F
  obtain ⟨c, hc⟩ := exists_forall_add_le_of_whittakerMap_diagonal_ne_zero ρ hψ v
  obtain ⟨d, x, A, B, hA, hB, h⟩ := exists_forall_sum_norm_uniformizer_zpow_le_pow ρ hπ hU hψU v c
  refine ⟨A * (B ^ (∑ i : Fin (n + 1), (c * (n - (i : ℕ))).natAbs + 1) *
    ∑ i, ‖(ℓ : Dual ℂ V) (ρ (GeneralLinearGroup.diagonal
      fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)))) (x i))‖), B, by positivity, hB, fun t ↦ ?_⟩
  by_cases ht : (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t) = 0
  · rw [ht, norm_zero]
    positivity
  -- Write `t i = π ^ (c (n - i) + k i) * u i` with `k` antitone and `u i` of order `0`.
  let k (i : Fin (n + 1)) : ℤ := (normalizedValuation F (t i)).toAdd - c * (n - (i : ℕ))
  have hk : Antitone k := Fin.antitone_iff_succ_le.2 fun i ↦ by
    have := hc ℓ t ht i
    simp only [k, Fin.val_castSucc, Fin.val_succ]
    push_cast
    linarith
  have h₁ := (h ℓ).2 k hk (fun i ↦ t i / π ^ (c * (n - (i : ℕ)) + k i))
    (fun i ↦ by
      rw [map_div, toAdd_div, normalizedValuation_zpow_of_eq_ofAdd_one ((isUniformizer_def π).1 hπ),
        toAdd_ofAdd]
      ring)
    (∑ i, (normalizedValuation F (t i)).toAdd.natAbs +
      ∑ i : Fin (n + 1), (c * (n - (i : ℕ))).natAbs)
    fun i ↦ (Int.natAbs_sub_le _ _).trans <| add_le_add
      (Finset.single_le_sum (f := fun i ↦ (normalizedValuation F (t i)).toAdd.natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
      (Finset.single_le_sum (f := fun i : Fin (n + 1) ↦ (c * (n - (i : ℕ))).natAbs)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i))
  rw [show (fun i : Fin (n + 1) ↦ π ^ (c * (n - (i : ℕ)) + k i)) *
    (fun i ↦ t i / π ^ (c * (n - (i : ℕ)) + k i)) = t from funext fun i ↦ mul_div_cancel _ _] at h₁
  rw [whittakerMap_apply_apply]
  refine ((h ℓ).1 t).trans ((mul_le_mul_of_nonneg_left h₁ hA).trans_eq ?_)
  rw [add_assoc, _root_.pow_add]
  ring

end Dominant

/-! ### Uniform bounds -/

section Uniform

variable {ψ : AddChar F Circle}

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- A nontrivial unitary additive character is nontrivial as a character with values in `ℂˣ`. -/
theorem toUnits_compAddChar_ne_one (hψ : ψ ≠ 1) : Circle.toUnits.compAddChar ψ ≠ 1 := by
  obtain ⟨x, hx⟩ := AddChar.ne_one_iff.1 hψ
  exact AddChar.ne_one_iff.2 ⟨x, fun h ↦ hx (by ext; simpa using congr_arg Units.val h)⟩

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- For a unitary character `ψ`, the absolute value of a Whittaker function is invariant on the left
under upper unitriangular matrices. -/
theorem norm_whittakerMap_mul_left (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (v : V) {u : GL (Fin (n + 1)) F} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) F)
    (g : GL (Fin (n + 1)) F) :
    ‖(whittakerMap ℓ v).val (u * g)‖ = ‖(whittakerMap ℓ v).val g‖ := by
  rw [whittakerMap_apply_mul_left ℓ v hu, norm_mul]
  simp

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] [ValuativeRel F] in
/-- For a unitary character `ψ` and `g = u * diag(s) * k` with `u` upper unitriangular, the absolute
value of `W_{ρ(g) v}` at `diag(t)` is that of `W_{ρ(k) v}` at `diag(t s)`. -/
theorem norm_whittakerMap_apply_diagonal (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ))
    (v : V) {u : GL (Fin (n + 1)) F} (hu : u ∈ upperUnitriangularGroup (Fin (n + 1)) F)
    (t s : Fin (n + 1) → Fˣ) (k : GL (Fin (n + 1)) F) :
    ‖(whittakerMap ℓ (ρ (u * GeneralLinearGroup.diagonal s * k) v)).val
        (GeneralLinearGroup.diagonal t)‖ =
      ‖(whittakerMap ℓ (ρ k v)).val (GeneralLinearGroup.diagonal (t * s))‖ := by
  have hconj := (UpperUnitriangularGroup.diagGLConj t ⟨u, hu⟩).property
  rw [UpperUnitriangularGroup.coe_diagGLConj_apply] at hconj
  rw [← norm_whittakerMap_mul_left ℓ (ρ k v) hconj, ← whittakerMap_apply_mul_right,
    ← whittakerMap_apply_mul_right, map_mul]
  congr 2
  group

/-- **A uniform exponent.** For a finitely generated admissible smooth representation of `GLₙ₊₁(F)`
there is one `B` such that every Whittaker function `W_v` satisfies
`‖W_v(diag(t₀, …, tₙ))‖ ≤ A * B ^ (∑ᵢ |ord tᵢ|)`, with `A` depending on `v`. -/
theorem exists_forall_exists_norm_whittakerMap_diagonal_le [IsAdmissible ρ]
    [Module.Finite (MonoidAlgebra ℂ (GL (Fin (n + 1)) F)) ρ.asModule] (hψ : ψ ≠ 1)
    (ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)) :
    ∃ B : ℝ≥0, ∀ v, ∃ A : ℝ≥0, ∀ t : Fin (n + 1) → Fˣ,
      ‖(whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t)‖ ≤
        A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
  choose A B hA hB h using exists_forall_norm_whittakerMap_diagonal_le_pow
    (toUnits_compAddChar_ne_one hψ) ℓ
  obtain ⟨T, hT⟩ := Module.Finite.fg_top (R := MonoidAlgebra ℂ (GL (Fin (n + 1)) F))
    (M := ρ.asModule)
  -- The translates of the generators by the maximal compact subgroup form a finite set.
  have hfin (v : V) : (Set.range fun k : integralGL 𝒪[F] F (Fin (n + 1)) ↦ ρ k v).Finite :=
    ((ρ.isLocallyConstant_orbit v).comp_continuous continuous_subtypeVal).range_finite
  classical
  let S : Finset V := T.biUnion fun v ↦ (hfin (ρ.asModuleEquiv v)).toFinset
  let B₀ : ℝ := 1 + ∑ w ∈ S, B w
  have hB₀ : 1 ≤ B₀ :=
    le_add_of_nonneg_right <| Finset.sum_nonneg fun w _ ↦ zero_le_one.trans (hB w)
  refine ⟨.mk B₀ (zero_le_one.trans hB₀), fun v ↦ ?_⟩
  have hv := (ρ.span_biUnion_range_apply_eq_top hT).ge (Submodule.mem_top (x := v))
  induction hv using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨v₀, hv₀, g, rfl⟩ : ∃ v₀ ∈ T, ∃ g, ρ g (ρ.asModuleEquiv v₀) = w := by simpa using hw
    obtain ⟨u, hu, s, k, hk, rfl⟩ := exists_eq_mul_diagonal_mul_mem_integralGL g
    set w := ρ k (ρ.asModuleEquiv v₀)
    have hwS : w ∈ S := Finset.mem_biUnion.2 ⟨v₀, hv₀, (hfin _).mem_toFinset.2 ⟨⟨k, hk⟩, rfl⟩⟩
    refine ⟨.mk (A w * B₀ ^ ∑ i, (normalizedValuation F (s i)).toAdd.natAbs)
      (mul_nonneg (hA w) (by positivity)), fun t ↦ ?_⟩
    rw [norm_whittakerMap_apply_diagonal ℓ _ hu]
    calc _ ≤ A w * B₀ ^ ∑ i, (normalizedValuation F ((t * s) i)).toAdd.natAbs :=
          (h w _).trans <| mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans (hB w))
            ((Finset.single_le_sum (f := B) (fun w _ ↦ zero_le_one.trans (hB w)) hwS).trans
              (le_add_of_nonneg_left zero_le_one)) _) (hA w)
      _ ≤ A w * B₀ ^ (∑ i, (normalizedValuation F (s i)).toAdd.natAbs +
            ∑ i, (normalizedValuation F (t i)).toAdd.natAbs) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hB₀ ?_) (hA w)
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_le_sum fun i _ ↦ ?_
          rw [Pi.mul_apply, map_mul, toAdd_mul, add_comm]
          exact Int.natAbs_add_le _ _
      _ = _ := by rw [_root_.pow_add, ← mul_assoc, NNReal.coe_mk, NNReal.coe_mk]
  | zero => exact ⟨0, fun t ↦ by simp⟩
  | add v w _ _ hv hw =>
    obtain ⟨A₁, h₁⟩ := hv
    obtain ⟨A₂, h₂⟩ := hw
    refine ⟨A₁ + A₂, fun t ↦ ?_⟩
    rw [map_add, NNReal.coe_add, add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h₁ t) (h₂ t))
  | smul c v _ hv =>
    obtain ⟨A₁, h₁⟩ := hv
    refine ⟨‖c‖₊ * A₁, fun t ↦ ?_⟩
    rw [map_smul, NNReal.coe_mul, coe_nnNorm, mul_assoc]
    exact (norm_smul_le _ _).trans (mul_le_mul_of_nonneg_left (h₁ t) (norm_nonneg c))

/-- A bound for all Whittaker functions on the torus gives a bound for `W_v(t k)` that is uniform
for `k` in a compact set. -/
theorem exists_forall_mem_norm_whittakerMap_diagonal_mul_le [IsSmooth ρ]
    {ℓ : ρ.whittakerFunctionals (Circle.toUnits.compAddChar ψ)} {B : ℝ≥0}
    (h : ∀ v, ∃ A : ℝ≥0, ∀ t : Fin (n + 1) → Fˣ,
      ‖(whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t)‖ ≤
        A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs)
    {Ω : Set (GL (Fin (n + 1)) F)} (hΩ : IsCompact Ω) (v : V) :
    ∃ A : ℝ≥0, ∀ t : Fin (n + 1) → Fˣ, ∀ k ∈ Ω,
      ‖(whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t * k)‖ ≤
        A * B ^ ∑ i, (normalizedValuation F (t i)).toAdd.natAbs := by
  choose A h using h
  obtain ⟨M, hM⟩ := (hΩ.image ((ρ.isLocallyConstant_orbit v).comp A).continuous).bddAbove
  refine ⟨M, fun t k hk ↦ ?_⟩
  rw [whittakerMap_apply_mul_right]
  exact (h _ t).trans <| mul_le_mul_of_nonneg_right
    (NNReal.coe_le_coe.2 (hM (Set.mem_image_of_mem _ hk))) (by positivity)

/-- For `k` in a compact set, the orders of the diagonal entries of `t` decrease up to a common
constant on the support of `t ↦ W_v(t k)`: `c + ord tᵢ₊₁ ≤ ord tᵢ`. -/
theorem exists_forall_add_le_of_whittakerMap_diagonal_mul_ne_zero
    (ρ : Representation ℂ (GL (Fin (n + 1)) F) V) [IsSmooth ρ] {ψ : AddChar F ℂˣ} (hψ : ψ ≠ 1)
    {Ω : Set (GL (Fin (n + 1)) F)} (hΩ : IsCompact Ω) (v : V) :
    ∃ c : ℤ, ∀ (ℓ : ρ.whittakerFunctionals ψ) (t : Fin (n + 1) → Fˣ), ∀ k ∈ Ω,
      (whittakerMap ℓ v).val (GeneralLinearGroup.diagonal t * k) ≠ 0 → ∀ i : Fin n,
        c + (normalizedValuation F (t i.succ)).toAdd ≤
          (normalizedValuation F (t i.castSucc)).toAdd := by
  choose c hc using exists_forall_add_le_of_whittakerMap_diagonal_ne_zero ρ hψ
  have := isCompact_iff_compactSpace.1 hΩ
  obtain ⟨c₀, hc₀⟩ := (((ρ.isLocallyConstant_orbit v).comp_continuous
    (continuous_subtypeVal (p := (· ∈ Ω)))).comp c).range_finite.bddBelow
  refine ⟨c₀, fun ℓ t k hk hW i ↦ ?_⟩
  rw [whittakerMap_apply_mul_right] at hW
  exact (add_le_add_left (hc₀ ⟨⟨k, hk⟩, rfl⟩) _).trans (hc _ ℓ t hW i)

end Uniform

end Representation
