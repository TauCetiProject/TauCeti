/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Continuous.FiniteAdic
public import TauCeti.RepresentationTheory.Homological.GroupHomology.Relative.Bar.Completed.Basic
public import TauCeti.Topology.Algebra.Group.Profinite.MazurFiniteness
import Mathlib.RingTheory.Ideal.Quotient.Index
import TauCeti.RepresentationTheory.Homological.ContCohomology.UniformVanishing
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.Topology.Algebra.Group.OpenSubgroup.FiniteIndex
import TauCeti.Topology.Algebra.Module.Compact

/-!
# Finite generation of the completed relative homology

Let `I` be a finitely generated ideal of a commutative ring `R` with `R ⧸ I` finite, `Γ` a compact
topological group with a subgroup `H`, and `M` a continuous representation of `Γ` on a finitely
generated `R`-module. The completed relative homology `H₁(Γ, H; M)^`
(`TauCeti.CompletedRelativeBarH1 I H M`) is the inverse limit of the levels
`H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ Iⁿ M)_U)`. Each level is finite, but the limit need not be finitely
generated: for `H = 1` and trivial `M = R = ℤ_p` it is the largest abelian pro-`p` quotient of `Γ`.

This file shows that `H₁(Γ, H; M)^` is finitely generated when `R` is `I`-adically complete and `Γ`
satisfies Mazur's finiteness condition `Φ_e` (`TauCeti.MazurFiniteness`) for some `e ≠ 0` in `I`:
every open subgroup has only finitely many continuous homomorphisms to `ℤ/e`. For `R = ℤ_p` and
`I = (p)` the condition is `Φ_p`. It holds for Galois groups with restricted ramification by
Hermite's theorem.

The proof has two steps.

* Let `V` be an open normal subgroup acting trivially on `M ⧸ Iⁿ M`, and let `e ∈ Iⁿ`. Modulo `Iⁿ`
  the map `g ↦ [g] ⊗ m` is additive on `V` and killed by `e`. By `Φ_e` there is one open normal
  subgroup `N`, independent of the level and of `m`, on which all these maps vanish. Hence the
  levels modulo `Iⁿ` no longer change for `U ≤ N`, and the reduction of `H₁(Γ, H; M)^` modulo `Iⁿ`
  is the level at any such `U`. Here compactness is used: `Iⁿ H₁(Γ, H; M)^` is closed.
* For `n = 1` the reduction modulo `I` is therefore finitely generated, and Nakayama's lemma for
  complete rings applies.

## Main results

* `TauCeti.RelativeBarH1.exists_openNormalSubgroup_forall_toLevel_mk_eq_zero`: one open normal
  subgroup whose classes `[g] ⊗ m` vanish in all levels modulo `J`.
* `TauCeti.CompletedRelativeBarH1.exists_forall_le_ker_proj_eq`: for small `U`, the kernel of the
  projection of `H₁(Γ, H; M)^` to the level at `U` and `n` is `Iⁿ H₁(Γ, H; M)^`.
* `TauCeti.CompletedRelativeBarH1.finite_of_mazurFiniteness`: `H₁(Γ, H; M)^` is finitely generated.

## References

* T. Feng, S. Galatius, A. Venkatesh, *The Galois action on symplectic K-theory*, Invent. Math.
  230 (2022), 225–319, §7.4.
* B. Mazur, *Deforming Galois representations*, in: Galois groups over ℚ, MSRI Publ. 16 (1989),
  §1.1, for the condition `Φ_p`.
-/

public section

open CategoryTheory Topology

universe u v w

namespace TauCeti

open RelativeBarH1

variable {R : Type u} {Γ : Type v} [CommRing R] [Group Γ] [TopologicalSpace Γ]
  {I : Ideal R} {H : Subgroup Γ} {M : Rep.{w} R Γ}

/-- **Uniform vanishing in the levels.** Let `V` be an open subgroup of finite index which acts
trivially on `M ⧸ J M`, and suppose that `V` has only finitely many continuous homomorphisms to
`ℤ/e` for some `e ≠ 0` in `J`. Then there is one open normal subgroup `N ≤ V` whose classes
`[g] ⊗ m` vanish in the level `H₁(Γ ⧸ U, HU ⧸ U; (M ⧸ J M)_U)` for every open normal subgroup
`U`. -/
theorem RelativeBarH1.exists_openNormalSubgroup_forall_toLevel_mk_eq_zero [IsTopologicalGroup Γ]
    {J : Ideal R} {e : ℕ} [NeZero e] (he : (e : R) ∈ J) {V : Subgroup Γ}
    (hV : IsOpen (V : Set Γ)) [V.FiniteIndex] [Finite (continuousZModDual e V)]
    (hVM : ∀ v ∈ V, ∀ m, M.ρ v m - m ∈ J • (⊤ : Submodule R M.V)) :
    ∃ N : OpenNormalSubgroup Γ, N.toSubgroup ≤ V ∧ ∀ U : OpenNormalSubgroup Γ, ∀ g ∈ N, ∀ m,
      toLevel J U.toSubgroup H M (RelativeBarH1.mk H M g m) = 0 := by
  obtain ⟨N, hNV, hN⟩ :=
    exists_openNormalSubgroup_forall_apply_eq_zero.{v, max v w} hV e
  refine ⟨N, hNV, fun U g hg m ↦ ?_⟩
  let : TopologicalSpace (Level J U.toSubgroup H M) := ⊥
  have : DiscreteTopology (Level J U.toSubgroup H M) := ⟨rfl⟩
  refine hN _ (fun b ↦ ?_) (fun g ↦ toLevel J U.toSubgroup H M (RelativeBarH1.mk H M g m))
    ?_ (fun g _ h hh ↦ ?_) g hg
  · -- The level is killed by `J`, hence by `e`.
    obtain ⟨y, rfl⟩ := toLevel_surjective J U.toSubgroup b
    rw [← Nat.cast_smul_eq_nsmul R, ← map_smul]
    exact smul_top_le_ker_toLevel _ _ _ _ (Submodule.smul_mem_smul he Submodule.mem_top)
  · -- The class of `[g] ⊗ m` in the level depends only on the coset of `g`.
    simp only [toLevel_mk]
    exact (continuous_of_discreteTopology (f := fun q : Γ ⧸ U.toSubgroup ↦
      RelativeBarH1.mk (H.map (QuotientGroup.mk' U.toSubgroup))
        (levelCoefficients J U.toSubgroup M) q
          ((toLevelCoefficients J U.toSubgroup M).hom m))).comp QuotientGroup.continuous_mk
  · -- On `V` the action on `M ⧸ J M` is trivial, so the cocycle relation is additivity.
    rw [mk_mul_apply, map_add, add_left_inj, ← sub_eq_zero, ← map_sub, ← map_sub, toLevel_mk,
      levelCoefficients.toLevelCoefficients_eq_zero J _ (hVM h hh m), map_zero]

namespace CompletedRelativeBarH1

/-- **The reductions of the completed homology are levels.** Let `Γ` be a compact group satisfying
Mazur's condition `Φ_e` for some `e ≠ 0` in `Iⁿ`. For all sufficiently small open normal subgroups
`W`, the kernel of the projection of `H₁(Γ, H; M)^` to the level
`H₁(Γ ⧸ W, HW ⧸ W; (M ⧸ Iⁿ M)_W)` is `Iⁿ H₁(Γ, H; M)^`. -/
theorem exists_forall_le_ker_proj_eq [IsTopologicalGroup Γ] [CompactSpace Γ] (hI : I.FG)
    [Finite (R ⧸ I)] (hM : finiteAdicRepresentations I M) {n e : ℕ} [NeZero e]
    (he : (e : R) ∈ I ^ n) (hΓ : MazurFiniteness e Γ) :
    ∃ V : OpenNormalSubgroup Γ, ∀ W ≤ V, (proj I H M W n).ker = I ^ n • ⊤ := by
  have := hM.finite
  have (k : ℕ) : Finite (R ⧸ I ^ k) := Ideal.finite_quotient_pow hI k
  have (k : ℕ) : Finite (M.V ⧸ (I ^ k • ⊤ : Submodule R M.V)) :=
    Submodule.finite_quotient_smul _ Module.Finite.fg_top
  obtain ⟨U, hU⟩ := hM.exists_openNormalSubgroup_sub_mem n
  have := U.toOpenSubgroup.finiteIndex_toSubgroup
  have : Finite (continuousZModDual e U.toSubgroup) :=
    mazurFiniteness_iff_forall_finite.1 hΓ U.toOpenSubgroup
  obtain ⟨V, -, hV⟩ :=
    exists_openNormalSubgroup_forall_toLevel_mk_eq_zero (H := H) he U.isOpen' hU
  refine ⟨V, fun W hW ↦ le_antisymm (fun x hx ↦ ?_) (pow_smul_top_le_ker_proj W n)⟩
  -- `Iⁿ` times the compact module is compact, hence closed; so it is enough to approximate `x`.
  have hcl : IsClosed ((I ^ n • ⊤ : Submodule R (CompletedRelativeBarH1 I H M)) :
      Set (CompletedRelativeBarH1 I H M)) :=
    (IsCompact.ideal_smul (N := ⊤) isCompact_univ hI.pow).isClosed
  rw [← SetLike.mem_coe, ← hcl.closure_eq, mem_closure_iff_nhds_basis (hasBasis_nhds x)]
  rintro ⟨U, k⟩ -
  obtain ⟨y, hy⟩ := exists_proj_of_eq x (W ⊓ U) (max n k)
  -- The element `y` dies at the level of `W`. The classes of `W` vanish in all levels modulo `Iⁿ`,
  -- so `y` also dies at the level of `W ⊓ U`.
  have hyW : y ∈ (toLevel (I ^ n) W.toSubgroup H M).ker := by
    rw [LinearMap.mem_ker, ← proj_of, proj_eq_proj_of_le inf_le_left (le_max_left n k) hy]
    exact hx
  have hyU : y ∈ (toLevel (I ^ n) (W ⊓ U).toSubgroup H M).ker := by
    rw [ker_toLevel] at hyW
    refine sup_le (smul_top_le_ker_toLevel _ _ _ _) (iSup₂_le fun v hv ↦ ?_) hyW
    rintro _ ⟨m, rfl⟩
    exact hV _ v (hW hv) m
  -- So `y` is a sum of an element of `Iⁿ H₁(Γ, H; M)` and of classes which die at the level of
  -- `W ⊓ U` modulo every power of `I`.
  rw [ker_toLevel, Submodule.mem_sup] at hyU
  obtain ⟨a, ha, b, hb, rfl⟩ := hyU
  refine ⟨of I H M a, ?_, proj_eq_proj_of_le inf_le_right (le_max_right n k) (Eq.trans ?_ hy)⟩
  · have := Submodule.mem_map_of_mem (f := of I H M) ha
    rw [Submodule.map_smul''] at this
    exact Submodule.smul_mono le_rfl le_top this
  · have hb' := (le_sup_right.trans (ker_toLevel (I ^ max n k) _ H M).ge) hb
    rw [map_add, map_add, proj_of _ _ b, LinearMap.mem_ker.1 hb', add_zero]

/-- **Finite generation of the completed relative homology.** Let `R` be complete for the `I`-adic
topology of a finitely generated ideal `I` with `R ⧸ I` finite, and let `Γ` be a compact group
satisfying Mazur's condition `Φ_e` for some `e ≠ 0` in `I`. For every subgroup `H` and every
continuous representation `M` of `Γ` on a finitely generated `R`-module, `H₁(Γ, H; M)^` is a
finitely generated `R`-module. -/
theorem finite_of_mazurFiniteness [IsTopologicalGroup Γ] [CompactSpace Γ] [IsPrecomplete I R]
    (hI : I.FG) [Finite (R ⧸ I)] (hM : finiteAdicRepresentations I M) {e : ℕ} [NeZero e]
    (he : (e : R) ∈ I) (hΓ : MazurFiniteness e Γ) :
    Module.Finite R (CompletedRelativeBarH1 I H M) := by
  have := hM.finite
  obtain ⟨V, hV⟩ := exists_forall_le_ker_proj_eq (H := H) hI hM (n := 1) (by rwa [pow_one]) hΓ
  have : Module.Finite R (CompletedRelativeBarH1 I H M ⧸
      (I • ⊤ : Submodule R (CompletedRelativeBarH1 I H M))) := by
    rw [← (hV V le_rfl).trans (congrArg (· • ⊤) (pow_one I))]
    exact .of_surjective _ ((proj I H M V 1).quotKerEquivOfSurjective
      (proj_surjective V 1)).symm.surjective
  exact .of_finite_quotient_smul_top I _

end CompletedRelativeBarH1

end TauCeti
