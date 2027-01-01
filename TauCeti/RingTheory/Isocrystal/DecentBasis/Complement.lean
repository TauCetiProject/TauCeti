/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient
import TauCeti.Algebra.BigOperators.Finset.Periodic
import TauCeti.FieldTheory.Galois.Cyclic.TraceOne
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.LinearMap.Comp

/-!
# Stable complements for semilinear maps with a decent basis

Let `Φ` be a `σ`-semilinear map of a vector space `V` over a field `L` with a decent basis,
`Φ ^ m (e i) = π ^ a i • e i` with `m > 0` and `π ≠ 0`, and let `σ` have an element of minimal
period `m`. This file shows that every `Φ`-stable subspace `U` of `V` has a `Φ`-stable complement,
and that `V → V ⧸ U` has a linear section commuting with the maps induced by `Φ`. This gives the
semisimplicity of isocrystals with a decent basis; no completeness of `L` is needed.

The complement is the image of the section. The linear section `g₀` sending a decent basis of
`V ⧸ U` to vectors of `e` commutes with the `m`-th iterates, and averaging its twisted conjugates
with an element of trace one of the fixed field of `σ ^ m` gives the section.

## Main results

Under the hypotheses above:

* `LinearMap.exists_section_mkQ`: the equivariant section of `V → V ⧸ U`.
* `LinearMap.exists_isCompl_hasNewtonSlopes_restrict`: a stable subspace has a stable complement,
  whose Newton slopes are among the `a i / m`.
* `LinearMap.exists_isCompl_hasBlockSlopes_restrict`: if moreover `π` is a uniformizer of a
  rank-one discrete valuation, `σ` preserves the valuation, fixes `π` and has elements of every
  minimal period, and `V ⧸ U` is finite-dimensional, the complement is a direct sum of standard
  blocks, whose slopes are among the `a i / m`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3.
-/

public section

open Finset Function Module

namespace LinearMap

variable {L V ι : Type*} [Field L] [AddCommGroup V] [Module L V] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {π : L} {m : ℕ} {e : Basis ι L V} {a : ι → ℤ} {U : Submodule L V}

/-- **Equivariant sections.** Let `Φ` have a decent basis, `Φ ^ m (e i) = π ^ a i • e i` with
`m > 0` and `π ≠ 0`, let `σ` have an element of minimal period `m`, and let `U` be `Φ`-stable. Then
the projection `V → V ⧸ U` has a linear section which commutes with the maps induced by `Φ`. -/
-- One step: the twisted conjugation `H` and the linear section `g₀` occur in each part.
theorem exists_section_mkQ (hπ : π ≠ 0) (hσ : ∃ c, minimalPeriod σ c = m)
    (hm : 0 < m) (he : ∀ i, Φ^[m] (e i) = π ^ a i • e i) (hU : ∀ x ∈ U, Φ x ∈ U) :
    ∃ g : (V ⧸ U) →ₗ[L] V, U.mkQ ∘ₗ g = .id ∧ ∀ x, g (U.mapQ U Φ hU x) = Φ (g x) := by
  obtain ⟨c₀, hc₀⟩ := hσ
  obtain ⟨t, b, hb, hbm⟩ := exists_basis_mapQ_iterate_eq hU he
  set Ψ := U.mapQ U Φ hU
  obtain ⟨b', hb'⟩ := exists_basis_apply_eq_of_iterate_eq_smul b hm.ne'
    (fun j : t ↦ zpow_ne_zero (a j) hπ) hbm
  -- `H` is the twisted conjugation: `H f (Ψ x) = Φ (f x)`, that is `f ↦ Φ ∘ f ∘ Ψ⁻¹` when `Ψ`
  -- is invertible
  obtain ⟨H, hH⟩ := exists_forall_apply_apply_eq Ψ Φ b b' fun i ↦ (hb' i).symm
  have hiter (n : ℕ) (f : (V ⧸ U) →ₗ[L] V) (x : V ⧸ U) : H^[n] f (Ψ^[n] x) = Φ^[n] (f x) := by
    induction n with
    | zero => simp only [iterate_zero_apply]
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', hH, ih]
  let g₀ : (V ⧸ U) →ₗ[L] V := b.constr L fun j : t ↦ e j
  have hg₀ (j : t) : g₀ (b j) = e j := b.constr_basis L _ j
  have hper : H^[m] g₀ = g₀ := by
    refine (b.isUnitSMul fun j : t ↦ (zpow_ne_zero (a j) hπ).isUnit).ext fun j ↦ ?_
    rw [Basis.isUnitSMul_apply, ← hbm, hiter]
    rw [hbm, map_smul, hg₀, he]
  obtain ⟨c, hc, htr⟩ := σ.exists_sum_iterate_eq_one hm hc₀
  have hsmul (k : ℕ) : H^[k] (c • g₀) = σ^[k] c • H^[k] g₀ :=
    TauCeti.iterate_map_smulₛₗ H k c g₀
  -- the section: the average of the conjugates of `c • g₀`
  set g := ∑ k ∈ Finset.range m, H^[k] (c • g₀) with hg
  have hcg₀ : H^[m] (c • g₀) = c • g₀ := by rw [hsmul, hc, hper]
  have hHg : H g = g :=
    isFixedPt_sum_range_iterate_of_isPeriodicPt (τ := H.toAddMonoidHom) (p := m) hcg₀
  have hgΨ (x : V ⧸ U) : g (Ψ x) = Φ (g x) := by rw [← hH, hHg]
  have hsec (k : ℕ) : U.mkQ ∘ₗ H^[k] g₀ = .id := by
    induction k with
    | zero =>
      exact b.ext fun j ↦ by rw [comp_apply, iterate_zero_apply, hg₀, id_apply, hb]
    | succ k ih =>
      refine b'.ext fun j ↦ ?_
      rw [iterate_succ_apply', hb', comp_apply, hH, id_apply]
      simpa only [comp_apply, id_apply, Submodule.mkQ_apply, Ψ, Submodule.mapQ_apply] using
        congrArg Ψ (LinearMap.congr_fun ih (b j))
  have hgsec : U.mkQ ∘ₗ g = .id := by
    have hterm (k : ℕ) : U.mkQ ∘ₗ H^[k] (c • g₀) = σ^[k] c • .id := by
      rw [hsmul, comp_smul, hsec]
    have h : U.mkQ ∘ₗ g = ∑ k ∈ Finset.range m, U.mkQ ∘ₗ H^[k] (c • g₀) := by
      ext
      simp [hg]
    simp only [h, hterm, ← sum_smul, htr, one_smul]
  exact ⟨g, hgsec, hgΨ⟩

/-- **Stable complements.** Let `Φ` have a decent basis, `Φ ^ m (e i) = π ^ a i • e i` with
`m > 0` and `π ≠ 0`, and let `σ` have an element of minimal period `m`. Then every
`Φ`-stable subspace `U` has a `Φ`-stable complement, whose Newton slopes are among the
`a i / m`. -/
theorem exists_isCompl_hasNewtonSlopes_restrict (hπ : π ≠ 0)
    (hσ : ∃ c, minimalPeriod σ c = m) (hm : 0 < m)
    (he : ∀ i, Φ^[m] (e i) = π ^ a i • e i) (hU : ∀ x ∈ U, Φ x ∈ U) :
    ∃ (W : Submodule L V) (hW : ∀ x ∈ W, Φ x ∈ W), IsCompl U W ∧
      ∃ t : Set ι, (Φ.restrict hW).HasNewtonSlopes π fun j : t ↦ (a j : ℚ) / m := by
  obtain ⟨g, hgsec, hgΨ⟩ := exists_section_mkQ hπ hσ hm he hU
  obtain ⟨t, b, -, hbm⟩ := exists_basis_mapQ_iterate_eq hU he
  set Ψ := U.mapQ U Φ hU
  have hinv : LeftInverse U.mkQ g := LinearMap.congr_fun hgsec
  have hW : ∀ x ∈ range g, Φ x ∈ range g := by
    rintro _ ⟨y, rfl⟩
    exact ⟨Ψ y, hgΨ y⟩
  refine ⟨range g, hW, ?_, t, ?_⟩
  · simpa only [Submodule.ker_mkQ] using (isCompl_range_ker_of_leftInverse hinv).symm
  · have hΨt : Ψ.HasNewtonSlopes π fun j : t ↦ (a j : ℚ) / m :=
      hasNewtonSlopes_iff.2 ⟨b, m, fun j ↦ a j, hm, fun j ↦ by field_simp, hbm⟩
    exact hΨt.of_linearEquiv (LinearEquiv.ofInjective g hinv.injective)
      fun x ↦ Subtype.ext <| by
        simpa only [LinearEquiv.ofInjective_apply, coe_restrict_apply] using hgΨ x

/-- **Completion of a stable subspace by standard blocks.** Let `π` be a uniformizer of a rank-one
discrete valuation `v` of `L`, let `σ` preserve `v`, fix `π` and have elements of every minimal
period `n ≥ 1`, and let `Φ` have a decent basis, `Φ ^ m (e i) = π ^ a i • e i` with `m > 0`. Then
every `Φ`-stable subspace `U` with `V ⧸ U` finite-dimensional has a `Φ`-stable complement which is
a direct sum of standard blocks, and each of their slopes is one of the `a i / m`. -/
theorem exists_isCompl_hasBlockSlopes_restrict [FiniteDimensional L (V ⧸ U)] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) (hσπ : σ π = π) (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n)
    (hm : 0 < m) (he : ∀ i, Φ^[m] (e i) = π ^ a i • e i) (hU : ∀ x ∈ U, Φ x ∈ U) :
    ∃ (W : Submodule L V) (hW : ∀ x ∈ W, Φ x ∈ W), IsCompl U W ∧
      ∃ S : Multiset ℚ, (Φ.restrict hW).HasBlockSlopes π S ∧ ∀ q ∈ S, ∃ i, (a i : ℚ) / m = q := by
  obtain ⟨W, hW, hUW, t, ht⟩ :=
    exists_isCompl_hasNewtonSlopes_restrict hπ.ne_zero (hσ m hm.ne') hm he hU
  have := (U.quotientEquivOfIsCompl W hUW).finiteDimensional
  obtain ⟨b, -⟩ := hasNewtonSlopes_iff.1 ht
  have := Module.Finite.finite_basis b
  have := Fintype.ofFinite t
  obtain ⟨S, hS⟩ := ht.exists_hasBlockSlopes hπ.ne_zero hσπ hσ (ht.den_dvd_card_filter hv hπ)
  refine ⟨W, hW, hUW, S, hS, fun q hq ↦ ?_⟩
  have hcard := hS.card_filter_eq hv hπ.ne_zero hπ.val_lt_one.ne hσπ ht q
  have hpos : 0 < #{j : t | (a j : ℚ) / m = q} :=
    hcard ▸ Nat.mul_pos q.den_pos (Multiset.count_pos.2 hq)
  obtain ⟨j, hj⟩ := card_pos.1 hpos
  exact ⟨j, (mem_filter.1 hj).2⟩

end LinearMap
