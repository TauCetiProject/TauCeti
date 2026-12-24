/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.NumberTheory.Padics.Distribution.Amice.Character
public import TauCeti.NumberTheory.Padics.Distribution.MvAnalyticStage
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.OrbitChar
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Uniform.OrderedCoordinates

/-!
# Analyticity of the orbit characters of a pro-`p` group

Let `A` be a pro-`p` group and `χ : A →* R` a continuous character with values in a complete
ultrametric normed `ℤ_p`-algebra `R` that is also a normed `ℚ_p`-module. The orbit character
`z ↦ χ(a ^ z)` (`TauCeti.IsProP.orbitChar`) is the Mahler series `(1 + t) ^ z` with
`t = χ(a) - 1`. When `‖t‖ < r_h = p ^ (-1 / ((p - 1) pʰ))`, Amice's expansion of `(1 + t) ^ z`
shows that the orbit character is analytic on every disc `a + pʰ ℤ_p`: it is the evaluation of a
coefficient vector of norm one in the analytic stage `LA_h(R)`. By continuity of `χ`, this holds
at every level for all `a` close enough to `1`.

For commutative `R` the same holds on the multi-parameter charts of `A`: the ordered products
`x ↦ u₁ ^ x₁ ⋯ u_d ^ x_d`, `ℤ_pᵈ → A`, of a finite family `u : Fin d → A`
(`TauCeti.IsProP.padicPowProd`). Since `χ(u₁ ^ x₁ ⋯ u_d ^ x_d) = ∏ᵢ χ(uᵢ ^ xᵢ)`, the function
`x ↦ χ(u₁ ^ x₁ ⋯ u_d ^ x_d)` is analytic on every polydisc `a + pʰ ℤ_pᵈ` as soon as every
`‖χ(uᵢ) - 1‖ < r_h`: it is the evaluation of the product `TauCeti.MvAnalyticStage.prod` of the
one-variable expansions, a coefficient vector of norm one in `LA_h(ℤ_pᵈ, R)`. When `A` is uniform
and `u` is a topological generating family of minimal length, the ordered product is a
homeomorphism `ℤ_pᵈ ≃ A` (`TauCeti.IsUniform.padicPowProdHomeomorph`), and this is analyticity of
`χ` on `A` in these coordinates.

## Main results

* `TauCeti.IsProP.eventually_norm_sub_one_lt_amiceRadius_zero`: near `1` the values of a
  continuous character are within `r_0` of `1`.
* `TauCeti.IsProP.eval_addCharExpansion_eq_orbitChar`: if `‖χ(a) - 1‖ < r_h`, the orbit character
  is the evaluation of the Amice expansion of `(1 + (χ(a) - 1)) ^ z` at level `h`.
* `TauCeti.IsProP.exists_eval_eq_orbitChar_of_norm_sub_one_lt`: in that case the orbit character
  is the evaluation of a coefficient vector of norm one.
* `TauCeti.IsProP.eventually_exists_eval_eq_orbitChar`: for `a` close enough to `1`, the orbit
  character is analytic at every level.
* `TauCeti.IsProP.eval_prod_addCharExpansion_eq_comp_padicPowProd`: if every
  `‖χ(uᵢ) - 1‖ < r_h`, the function `x ↦ χ(u₁ ^ x₁ ⋯ u_d ^ x_d)` is the evaluation of the product
  of the one-variable expansions at level `h`.
* `TauCeti.IsProP.exists_eval_eq_comp_padicPowProd_of_norm_sub_one_lt`: in that case it is the
  evaluation of a coefficient vector of norm one in `LA_h(ℤ_pᵈ, R)`.
* `TauCeti.IsProP.exists_nhds_one_forall_exists_eval_eq_comp_padicPowProd`: for finite families
  close enough to `1`, the function `x ↦ χ(u₁ ^ x₁ ⋯ u_d ^ x_d)` is analytic at every level.

## References

* Y. Amice, *Interpolation p-adique*, Bull. Soc. Math. France 92 (1964).
* F. Andreatta, A. Iovita, V. Pilloni, *The adic, cuspidal, Hilbert eigenvarieties*, Res. Math.
  Sci. 3 (2016), §2, Proposition 2.8.
-/

public section

open Filter Topology

namespace TauCeti.IsProP

/-- Near `1` the values of a continuous character are within `r_0` of `1`. -/
theorem eventually_norm_sub_one_lt_amiceRadius_zero {p : ℕ} [Fact p.Prime] {A : Type*}
    [Monoid A] [TopologicalSpace A] {R : Type*} [NormedRing R] {χ : A →* R} (hχ : Continuous χ) :
    ∀ᶠ a in 𝓝 (1 : A), ‖χ a - 1‖ < amiceRadius p 0 :=
  (continuous_norm.comp (hχ.sub continuous_const)).continuousAt.eventually_lt continuousAt_const
    (by simpa using amiceRadius_pos 0)

section OneParameter

variable {p : ℕ} [Fact p.Prime] {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
  [CompactSpace A] [TotallyDisconnectedSpace A]
  {R : Type*} [NormedRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]

/-- **Analyticity of an orbit character.** If `‖χ(a) - 1‖ < r_h`, the orbit character
`z ↦ χ(a ^ z)` of a continuous character `χ` of a pro-`p` group is analytic on the discs
`a + pʰ ℤ_p` of level `h`: it is the evaluation of the expansion in `LA_h(R)` of the character
`(1 + t) ^ z`, `t = χ(a) - 1`. -/
theorem eval_addCharExpansion_eq_orbitChar (hA : IsProP p A) {χ : A →* R} (hχ : Continuous χ)
    (a : A) {h : ℕ} (ha : ‖χ a - 1‖ < amiceRadius p h) :
    ⇑(AnalyticStage.eval S (AnalyticStage.addCharExpansion p h _ ha)) = hA.orbitChar χ a := by
  rw [AnalyticStage.eval_addCharExpansion S ha (hA.tendsto_apply_sub_one_pow hχ a)]
  exact congrArg DFunLike.coe (hA.orbitChar_eq_addChar_of_value_at_one hχ a _).symm

variable [NormOneClass R]

/-- If `‖χ(a) - 1‖ < r_h`, the orbit character `z ↦ χ(a ^ z)` is the evaluation of a coefficient
vector of norm one in `LA_h(R)`. -/
theorem exists_eval_eq_orbitChar_of_norm_sub_one_lt (hA : IsProP p A) {χ : A →* R}
    (hχ : Continuous χ) (a : A) {h : ℕ} (ha : ‖χ a - 1‖ < amiceRadius p h) :
    ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = hA.orbitChar χ a :=
  ⟨_, AnalyticStage.norm_addCharExpansion ha, hA.eval_addCharExpansion_eq_orbitChar S hχ a ha⟩

/-- **Eventual analyticity of the orbit characters of a continuous character.** For a continuous
character `χ` of a pro-`p` group with values in a complete ultrametric normed `ℚ_p`-algebra `R`,
every `a` close enough to `1` has an orbit character `z ↦ χ(a ^ z)` analytic on `ℤ_p` at every
level `h`: it is the evaluation of a coefficient vector of norm one in `LA_h(R)`. -/
theorem eventually_exists_eval_eq_orbitChar (hA : IsProP p A) {χ : A →* R} (hχ : Continuous χ) :
    ∀ᶠ a in 𝓝 (1 : A),
      ∀ h, ∃ f : AnalyticStage p h R, ‖f‖ = 1 ∧ ⇑(AnalyticStage.eval S f) = hA.orbitChar χ a := by
  -- Near `1` the values of `χ` are within `r_0 ≤ r_h` of `1`.
  filter_upwards [eventually_norm_sub_one_lt_amiceRadius_zero (p := p) hχ] with a ha h
  exact hA.exists_eval_eq_orbitChar_of_norm_sub_one_lt S hχ a
    (ha.trans_le (strictMono_amiceRadius.monotone (Nat.zero_le h)))

end OneParameter

section Chart

variable {p : ℕ} [Fact p.Prime] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] [CompactSpace G] [TotallyDisconnectedSpace G]
  {R : Type*} [NormedCommRing R] [Algebra ℤ_[p] R] [IsBoundedSMul ℤ_[p] R] [Module ℚ_[p] R]
  [IsBoundedSMul ℚ_[p] R] [IsUltrametricDist R] [CompleteSpace R]
  (S : Type*) [Semiring S] [Module S R] [ContinuousConstSMul S R] [SMulCommClass ℤ_[p] S R]
  {d : ℕ}

/-- **Analyticity of a character in ordered coordinates.** Let `χ` be a continuous character of a
pro-`p` group with values in a complete ultrametric normed commutative `ℚ_p`-algebra, and
`u : Fin d → G` a finite family with `‖χ(uᵢ) - 1‖ < r_h` for every `i`. Then the function
`x ↦ χ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is analytic on the polydiscs `a + pʰ ℤ_pᵈ` of level `h`:
it is the evaluation of the product of the expansions in `LA_h(R)` of the characters
`(1 + tᵢ) ^ z`, `tᵢ = χ(uᵢ) - 1`. -/
theorem eval_prod_addCharExpansion_eq_comp_padicPowProd (hG : IsProP p G) {χ : G →* R}
    (hχ : Continuous χ) (u : Fin d → G) {h : ℕ} (hu : ∀ i, ‖χ (u i) - 1‖ < amiceRadius p h) :
    ⇑(MvAnalyticStage.eval S
        (MvAnalyticStage.prod fun i ↦ AnalyticStage.addCharExpansion p h _ (hu i))) =
      χ ∘ hG.padicPowProd u := by
  ext x
  rw [MvAnalyticStage.eval_prod, Function.comp_apply, hG.map_padicPowProd]
  simp only [FunLike.coe_prod, Finset.prod_apply, ContinuousMap.comp_apply,
    ContinuousMap.eval_apply]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [hG.eval_addCharExpansion_eq_orbitChar S hχ (u i) (hu i), orbitChar_apply]

variable [NormOneClass R]

/-- If `‖χ(uᵢ) - 1‖ < r_h` for every member of a finite family `u : Fin d → G`, the function
`x ↦ χ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is the evaluation of a coefficient vector of norm one in
`LA_h(ℤ_pᵈ, R)`. -/
theorem exists_eval_eq_comp_padicPowProd_of_norm_sub_one_lt (hG : IsProP p G) {χ : G →* R}
    (hχ : Continuous χ) (u : Fin d → G) {h : ℕ} (hu : ∀ i, ‖χ (u i) - 1‖ < amiceRadius p h) :
    ∃ f : MvAnalyticStage p (Fin d) h R, ‖f‖ = 1 ∧
      ⇑(MvAnalyticStage.eval S f) = χ ∘ hG.padicPowProd u := by
  refine ⟨_, le_antisymm ?_ ?_, hG.eval_prod_addCharExpansion_eq_comp_padicPowProd S hχ u hu⟩
  · -- Each factor has norm one.
    refine (MvAnalyticStage.norm_prod_le _).trans_eq ?_
    simp
  · -- The constant coefficient on the polydisc of `0` is `∏ᵢ (1 + tᵢ) ^ 0 = 1`.
    refine le_trans ?_ (ZeroAtInftyContinuousMap.norm_coe_le_norm _ (0, 0))
    simp

/-- **Eventual analyticity of a character in ordered coordinates.** For a continuous character `χ`
of a pro-`p` group with values in a complete ultrametric normed commutative `ℚ_p`-algebra `R`,
there is a neighbourhood `U` of `1` such that for every finite family `u : Fin d → G` of elements
of `U` the function `x ↦ χ(u₁ ^ x₁ ⋯ u_d ^ x_d)` on `ℤ_pᵈ` is analytic at every level `h`: it is
the evaluation of a coefficient vector of norm one in `LA_h(ℤ_pᵈ, R)`. -/
theorem exists_nhds_one_forall_exists_eval_eq_comp_padicPowProd (hG : IsProP p G) {χ : G →* R}
    (hχ : Continuous χ) :
    ∃ U ∈ 𝓝 (1 : G), ∀ (n : ℕ) (u : Fin n → G), (∀ i, u i ∈ U) → ∀ h,
      ∃ f : MvAnalyticStage p (Fin n) h R, ‖f‖ = 1 ∧
        ⇑(MvAnalyticStage.eval S f) = χ ∘ hG.padicPowProd u :=
  -- Near `1` the values of `χ` are within `r_0 ≤ r_h` of `1`.
  ⟨_, eventually_norm_sub_one_lt_amiceRadius_zero (p := p) hχ, fun _ u hu h ↦
    hG.exists_eval_eq_comp_padicPowProd_of_norm_sub_one_lt S hχ u
      fun i ↦ (hu i).trans_le (strictMono_amiceRadius.monotone (Nat.zero_le h))⟩

end Chart

end TauCeti.IsProP
