/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Analysis.Normed.Ring.Basic
public import Mathlib.GroupTheory.Nilpotent
import TauCeti.Analysis.Normed.Ring.Units
import TauCeti.GroupTheory.Nilpotent.Closure
import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Tactic.Linarith

/-!
# Small elements of discrete linear groups and Zassenhaus neighbourhoods

Let `g ≠ 1` belong to `Γ` with `‖ρ g - 1‖ < 1 / 16`.
`MonoidHom.exists_commute_of_isolated_one` gives a nonidentity `k ∈ Γ` with
`‖ρ k - 1‖ ≤ ‖ρ g - 1‖` that commutes with every `h ∈ Γ` with `‖ρ h - 1‖ < 1 / 16`.
It requires a ball about `1` whose preimage in `Γ` contains only the identity, which exists when
`Γ` is discrete and `ρ` induces its topology
(`MonoidHom.exists_pos_forall_norm_sub_one_lt_imp_eq_one`).
`MonoidHom.exists_commute_of_discrete` gives the same conclusion in that case. These commuting
elements give commuting logarithms in the nondivergence argument.

The same contraction of iterated commutators proves **Zassenhaus's theorem**
(`MonoidHom.isNilpotent_closure_of_isolated_one`): the elements `g ∈ Γ` with
`‖ρ g - 1‖ < 1 / 16` and `‖ρ g⁻¹ - 1‖ < 1 / 16` generate a nilpotent group. Hence a topological
group `G` with such a representation `ρ` inducing its topology has a *Zassenhaus neighbourhood*
`U` of `1`: for every discrete subgroup `Δ` of `G`, the elements of `Δ` in `U` generate a
nilpotent group (`MonoidHom.exists_mem_nhds_one_isNilpotent_closure`). This is the first step of
the Margulis lemma. Conjugates of Zassenhaus neighbourhoods have the same property
(`Subgroup.isNilpotent_closure_inter_image_conj`).

## References

* A. Parreau and P. Will, *Hyperbolic Geometry & Discrete Groups*, notes by A. Marchand
  (2020–2021), §5.4, proof of Lemma 5.18 (Zassenhaus). We use the contraction of iterated
  commutators to find a commuting element.
* M. S. Raghunathan, *Discrete Subgroups of Lie Groups*, Ergebnisse der Mathematik 68, Springer,
  1972, Chapter VIII, for Zassenhaus neighbourhoods.
* N. A. Shah, *Unipotent flows on homogeneous spaces*, Theorem 1.12, pp. 8–9,
  for the application to nondivergence.
-/

public section

open Set Topology
open scoped commutatorElement

namespace MonoidHom

variable {G R : Type*} [Group G] [SeminormedRing R] (ρ : G →* R)
variable {Γ : Subgroup G}

/-- If `‖ρ g - 1‖ < 1 / 16` and `‖ρ h - 1‖ < 1 / 2`, then the commutator `⁅g, h⁆` satisfies
`‖ρ ⁅g, h⁆ - 1‖ ≤ ‖ρ h - 1‖ / 2`. This is `Units.norm_commutator_sub_one_le_half` for the
units `ρ g` and `ρ h`. -/
theorem norm_map_commutatorElement_sub_one_le_half {g h : G}
    (hg : ‖ρ g - 1‖ < 1 / 16) (hh : ‖ρ h - 1‖ < 2⁻¹) :
    ‖ρ ⁅g, h⁆ - 1‖ ≤ ‖ρ h - 1‖ / 2 := by
  simpa only [← map_commutatorElement, coe_toHomUnits] using
    Units.norm_commutator_sub_one_le_half (g := ρ.toHomUnits g) (h := ρ.toHomUnits h)
      (by rwa [coe_toHomUnits]) (by rwa [coe_toHomUnits])

/-- If `‖ρ g - 1‖ < 1 / 32`, then `‖ρ g⁻¹ - 1‖ < 1 / 16`: the inverse of a unit close to `1` is
close to `1`. -/
private theorem norm_map_inv_sub_one_lt {g : G} (hg : ‖ρ g - 1‖ < 1 / 32) :
    ‖ρ g⁻¹ - 1‖ < 1 / 16 := by
  have hinv := NormedRing.norm_units_inv_sub_one_le (ρ.toHomUnits g) (by
    rw [coe_toHomUnits]; linarith)
  rw [← map_inv, coe_toHomUnits, coe_toHomUnits] at hinv
  refine hinv.trans_lt ?_
  rw [div_lt_iff₀ (by linarith [norm_nonneg (ρ g - 1)])]
  nlinarith [norm_nonneg (ρ g - 1)]

/-- Suppose only the identity of `Γ` maps into some ball about `1`.
If `g ∈ Γ`, `g ≠ 1` and `‖ρ g - 1‖ < 1 / 16`, there is a nonidentity `k ∈ Γ`
with `‖ρ k - 1‖ ≤ ‖ρ g - 1‖` that commutes with every `h ∈ Γ` with `‖ρ h - 1‖ < 1 / 16`. -/
theorem exists_commute_of_isolated_one
    {δ : ℝ} (hδ : 0 < δ) (hi : ∀ k ∈ Γ, ‖ρ k - 1‖ < δ → k = 1)
    {g : G} (hg : g ∈ Γ) (hne : g ≠ 1) (hsmall : ‖ρ g - 1‖ < 1 / 16) :
    ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ∀ h ∈ Γ, ‖ρ h - 1‖ < 1 / 16 → Commute h k := by
  by_contra! hn
  have step (n : ℕ) : ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ‖ρ k - 1‖ ≤ (1 / 2 : ℝ) ^ n := by
    induction n with
    | zero =>
      exact ⟨g, hg, hne, le_rfl, by rw [pow_zero]; linarith⟩
    | succ n ih =>
      obtain ⟨k, hk, hk1, hkg, hkn⟩ := ih
      obtain ⟨h, hh, hs, hnc⟩ := hn k hk hk1 hkg
      have hc : ‖ρ ⁅h, k⁆ - 1‖ ≤ ‖ρ k - 1‖ / 2 :=
        ρ.norm_map_commutatorElement_sub_one_le_half hs
          ((hkg.trans_lt hsmall).trans (by norm_num))
      refine ⟨⁅h, k⁆, Γ.commutator_le_self (Subgroup.commutator_mem_commutator hh hk),
        fun e ↦ hnc (commutatorElement_eq_one_iff_commute.mp e), hc.trans ?_, hc.trans ?_⟩
      · exact (half_le_self (norm_nonneg _)).trans hkg
      · rw [pow_succ]
        linarith
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  obtain ⟨k, hk, hne, -, hk'⟩ := step n
  exact hne (hi k hk (hk'.trans_lt hn))

/-- Suppose `ρ` induces the topology on the discrete subgroup `Γ`. Then some ball about `1`
contains the image of no element of `Γ` other than the identity. -/
theorem exists_pos_forall_norm_sub_one_lt_imp_eq_one [TopologicalSpace G] [DiscreteTopology Γ]
    (hρ : IsInducing (fun k : Γ ↦ ρ k)) : ∃ δ > 0, ∀ k ∈ Γ, ‖ρ k - 1‖ < δ → k = 1 := by
  have h : ({1} : Set Γ) ∈ 𝓝 (1 : Γ) := by simp [nhds_discrete]
  obtain ⟨δ, hδ, hd⟩ := (hρ.basis_nhds Metric.nhds_basis_ball).mem_iff.mp h
  refine ⟨δ, hδ, fun k hk hsmall' ↦ ?_⟩
  have hmem : (⟨k, hk⟩ : Γ) ∈ ({1} : Set Γ) := by
    apply hd
    simpa only [Function.comp_apply, Set.mem_preimage, Subgroup.coe_one, map_one,
      mem_ball_iff_norm] using hsmall'
  exact congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)

/-- Suppose `ρ` induces the topology on the discrete subgroup `Γ`.
If `g ∈ Γ`, `g ≠ 1` and `‖ρ g - 1‖ < 1 / 16`, there is a nonidentity `k ∈ Γ`
with `‖ρ k - 1‖ ≤ ‖ρ g - 1‖` that commutes with every `h ∈ Γ` with `‖ρ h - 1‖ < 1 / 16`. -/
theorem exists_commute_of_discrete [TopologicalSpace G] [DiscreteTopology Γ]
    (hρ : IsInducing (fun k : Γ ↦ ρ k)) {g : G} (hg : g ∈ Γ) (hne : g ≠ 1)
    (hsmall : ‖ρ g - 1‖ < 1 / 16) :
    ∃ k ∈ Γ, k ≠ 1 ∧ ‖ρ k - 1‖ ≤ ‖ρ g - 1‖ ∧
      ∀ h ∈ Γ, ‖ρ h - 1‖ < 1 / 16 → Commute h k := by
  obtain ⟨δ, hδ, hi⟩ := ρ.exists_pos_forall_norm_sub_one_lt_imp_eq_one hρ
  exact ρ.exists_commute_of_isolated_one hδ hi hg hne hsmall

/-! ### Zassenhaus neighbourhoods -/

/-- **Zassenhaus's theorem.** Suppose only the identity of `Γ` maps into some ball about `1`.
Then the elements `g ∈ Γ` with `‖ρ g - 1‖ < 1 / 16` and `‖ρ g⁻¹ - 1‖ < 1 / 16` generate a
nilpotent group. -/
theorem isNilpotent_closure_of_isolated_one {δ : ℝ} (hδ : 0 < δ)
    (hi : ∀ k ∈ Γ, ‖ρ k - 1‖ < δ → k = 1) :
    Group.IsNilpotent
      (Subgroup.closure {g | g ∈ Γ ∧ ‖ρ g - 1‖ < 1 / 16 ∧ ‖ρ g⁻¹ - 1‖ < 1 / 16}) := by
  -- A commutator with a generator at least halves the distance to `1`
  -- (`norm_map_commutatorElement_sub_one_le_half`), so the iterated commutators of `K + 1`
  -- generators lie in the ball of radius `2⁻ᴷ / 16 < δ`, where only the identity lies.
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hδ one_half_lt_one
  refine Subgroup.isNilpotent_closure_of_commutatorElement_mem
    (V := fun k ↦ {g | g ∈ Γ ∧ ‖ρ g - 1‖ < (1 / 2 : ℝ) ^ k / 16}) (K := K)
    (fun g ⟨hg, _, h₂⟩ ↦ ⟨inv_mem hg, h₂, by rwa [inv_inv]⟩)
    (fun g ⟨hg, h₁, _⟩ ↦ ⟨hg, by simpa using h₁⟩) (fun k t ⟨ht, ht₁, _⟩ v ⟨hv, hv₁⟩ ↦ ?_)
    (fun v ⟨hv, hv₁⟩ ↦ hi v hv (hv₁.trans_le ?_))
  · refine ⟨Γ.commutator_le_self (Subgroup.commutator_mem_commutator ht hv), ?_⟩
    have hpow : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hc : ‖ρ ⁅t, v⁆ - 1‖ ≤ ‖ρ v - 1‖ / 2 :=
      ρ.norm_map_commutatorElement_sub_one_le_half ht₁ (by linarith)
    rw [pow_succ]
    linarith
  · have : (0 : ℝ) ≤ (1 / 2) ^ K := by positivity
    linarith

/-- **Zassenhaus neighbourhoods.** Let `ρ` be a homomorphism from a topological group `G` to a
seminormed ring which induces the topology of `G`, such as the inclusion of a closed subgroup of
`GL_N` into the matrix ring. Then `1` has a neighbourhood `U` such that for every
discrete subgroup `Δ` of `G`, the elements of `Δ` lying in `U` generate a nilpotent group. -/
theorem exists_mem_nhds_one_isNilpotent_closure [TopologicalSpace G] (hρ : IsInducing ρ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ Δ : Subgroup G, DiscreteTopology Δ →
      Group.IsNilpotent (Subgroup.closure ((Δ : Set G) ∩ U)) := by
  refine ⟨{g | ‖ρ g - 1‖ < 1 / 32}, ?_, fun Δ _ ↦ ?_⟩
  · refine (isOpen_lt (continuous_norm.comp (hρ.continuous.sub continuous_const))
      continuous_const).mem_nhds ?_
    simp
  obtain ⟨δ, hδ, hi⟩ := ρ.exists_pos_forall_norm_sub_one_lt_imp_eq_one (Γ := Δ)
    (hρ.comp IsInducing.subtypeVal)
  have hnil := ρ.isNilpotent_closure_of_isolated_one hδ hi
  have hle : Subgroup.closure ((Δ : Set G) ∩ {g | ‖ρ g - 1‖ < 1 / 32}) ≤
      Subgroup.closure {g | g ∈ Δ ∧ ‖ρ g - 1‖ < 1 / 16 ∧ ‖ρ g⁻¹ - 1‖ < 1 / 16} := by
    refine Subgroup.closure_mono fun g ⟨hg, (hg₁ : ‖ρ g - 1‖ < 1 / 32)⟩ ↦
      ⟨hg, by linarith, ρ.norm_map_inv_sub_one_lt hg₁⟩
  exact (Group.isNilpotent_congr (Subgroup.subgroupOfEquivOfLe hle)).1 inferInstance

end MonoidHom

namespace Subgroup

variable {G : Type*} [Group G] [TopologicalSpace G] [SeparatelyContinuousMul G]

/-- The property of a Zassenhaus neighbourhood passes to its conjugates: if the elements of
every discrete subgroup lying in `U` generate a nilpotent group, so do those lying in `h U h⁻¹`. -/
theorem isNilpotent_closure_inter_image_conj {U : Set G}
    (hZ : ∀ Δ : Subgroup G, DiscreteTopology Δ →
      Group.IsNilpotent (Subgroup.closure ((Δ : Set G) ∩ U)))
    (h : G) (Δ : Subgroup G) [DiscreteTopology Δ] :
    Group.IsNilpotent (Subgroup.closure ((Δ : Set G) ∩ MulAut.conj h '' U)) := by
  set c := MulAut.conj h
  -- The conjugate `h⁻¹ Δ h` is discrete, and conjugation by `h` maps its part in `U` onto the
  -- part of `Δ` in `h U h⁻¹`.
  set Δ' := Δ.comap c.toMonoidHom
  have hc : Continuous c := by
    rw [show ⇑c = fun g ↦ h * g * h⁻¹ from funext (MulAut.conj_apply h)]
    exact (continuous_mul_const h⁻¹).comp (continuous_const_mul h)
  have hΔ' : DiscreteTopology Δ' :=
    DiscreteTopology.preimage_of_continuous_injective (Δ : Set G) hc c.injective
  have := hZ Δ' hΔ'
  have e : Subgroup.closure ((Δ : Set G) ∩ c '' U) =
      (Subgroup.closure ((Δ' : Set G) ∩ U)).map c.toMonoidHom := by
    rw [MonoidHom.map_closure, Subgroup.coe_comap]
    exact congrArg Subgroup.closure (image_preimage_inter _ _ _).symm
  rw [e]
  exact Group.nilpotent_of_surjective _ (c.toMonoidHom.subgroupMap_surjective _)

end Subgroup
