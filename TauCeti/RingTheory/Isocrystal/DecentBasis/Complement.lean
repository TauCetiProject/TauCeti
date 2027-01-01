/-
Copyright (c) 2027 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis.BlockSlopes
public import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient
import TauCeti.GroupTheory.GroupAction.Hom
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.Basis.Semilinear

/-!
# Stable complements for semilinear maps with a decent basis

Let `Φ` be a `σ`-semilinear map of a vector space `V` over a field `L` with a decent basis,
`Φ ^ m (e i) = π ^ a i • e i`, and let `σ` have elements of every minimal period. This file shows
that every `Φ`-stable subspace `U` of `V` has a `Φ`-stable complement, so that short exact
sequences of such semilinear maps split. This gives the semisimplicity of isocrystals with a
decent basis; no completeness of `L` is needed.

The complement is the image of a section of `V → V ⧸ U` which commutes with the Frobenii. The
linear section `g₀` sending the decent basis of `V ⧸ U` to the vectors of `e` commutes with the
`m`-th iterates, and averaging its twisted conjugates with an element of trace one of the fixed
field of `σ ^ m` gives the section.

## Main results

* `LinearMap.exists_isCompl_hasNewtonSlopes_restrict`: if `π ≠ 0`, a stable subspace has a stable
  complement, whose Newton slopes are among the `a i / m`.
* `LinearMap.exists_isCompl_hasBlockSlopes_restrict`: if moreover `π` is a uniformizer of a
  rank-one discrete valuation and `σ` preserves the valuation and fixes `π`, the complement is a
  direct sum of standard blocks, whose slopes are among the `a i / m`.

## References

* L. Fargues and J.-M. Fontaine, *Courbes et fibrés vectoriels en théorie de Hodge p-adique*,
  Astérisque 406 (2018), §8.2.3.
-/

public section

open Finset Function Module

namespace LinearMap

variable {L V ι : Type*} [Field L] [AddCommGroup V] [Module L V] {σ : L →+* L}
  {Φ : V →ₛₗ[σ] V} {π : L} {m : ℕ} {e : Basis ι L V} {a : ι → ℤ} {U : Submodule L V}

/-- If `σ` has an element of minimal period `m > 0`, some element fixed by `σ ^ m` has trace `1`
down to the fixed field of `σ`. -/
-- One step: the independence of characters and the normalization share the field `K` and `τ`.
private theorem exists_sum_iterate_eq_one (hm : 0 < m) {c₀ : L} (hc₀ : minimalPeriod σ c₀ = m) :
    ∃ c : L, σ^[m] c = c ∧ ∑ k ∈ Finset.range m, σ^[k] c = 1 := by
  let K := (σ ^ m).eqLocusField (RingHom.id L)
  have hK (x : L) : x ∈ K ↔ σ^[m] x = x := by
    rw [RingHom.mem_eqLocusField, RingHom.id_apply, RingHom.coe_pow]
  let τ : K →+* K := (σ.comp K.subtype).codRestrict K fun x ↦ (hK _).2 <| by
    rw [RingHom.comp_apply, ← iterate_succ_apply, iterate_succ_apply']
    exact congrArg σ ((hK _).1 x.property)
  have hτ (k : ℕ) (x : K) : ((τ^[k] x : K) : L) = σ^[k] (x : L) :=
    -- `show` names the semiconjugacy by the coercion, which no lemma states for `codRestrict`.
    (show Semiconj ((↑) : K → L) τ σ from fun _ ↦ rfl).iterate_right k x
  have hc₀K : c₀ ∈ K := (hK _).2 (hc₀ ▸ iterate_minimalPeriod)
  have hinj : Injective fun k : Fin m ↦ ((τ ^ (k : ℕ) : K →+* K) : K →* K) := by
    intro i j hij
    have h : (τ ^ (i : ℕ)) ⟨c₀, hc₀K⟩ = (τ ^ (j : ℕ)) ⟨c₀, hc₀K⟩ :=
      DFunLike.congr_fun hij (⟨c₀, hc₀K⟩ : K)
    have h' := congrArg Subtype.val h
    rw [RingHom.coe_pow, RingHom.coe_pow, hτ, hτ] at h'
    exact Fin.ext <| (iterate_eq_iterate_iff_of_lt_minimalPeriod (hc₀.symm ▸ i.isLt)
      (hc₀.symm ▸ j.isLt)).1 h'
  -- by independence of characters the trace does not vanish
  have htr : ∃ d : K, ∑ k : Fin m, (τ ^ (k : ℕ)) d ≠ 0 := by
    by_contra! h
    have hli := (linearIndependent_monoidHom K K).comp _ hinj
    refine one_ne_zero (Fintype.linearIndependent_iff.1 hli (fun _ ↦ 1) ?_ ⟨0, hm⟩)
    funext d
    simpa using h d
  obtain ⟨d, hd⟩ := htr
  set s : L := ∑ k ∈ Finset.range m, σ^[k] d with hs
  have hs0 : s ≠ 0 := by
    refine fun h ↦ hd (Subtype.ext ?_)
    simpa [RingHom.coe_pow, hτ, Fin.sum_univ_eq_sum_range (fun k ↦ σ^[k] (d : L)), ← hs] using h
  have hdm : σ^[m] (d : L) = d := (hK _).1 d.property
  have hσs : σ s = s := by
    have h := (sum_range_succ' (fun k ↦ σ^[k] (d : L)) m).symm.trans
      (sum_range_succ (fun k ↦ σ^[k] (d : L)) m)
    rw [hdm, iterate_zero_apply, ← hs] at h
    simpa only [hs, map_sum, ← iterate_succ_apply' σ] using add_right_cancel h
  have hfix (k : ℕ) : σ^[k] (d * s⁻¹ : L) = σ^[k] d * s⁻¹ := by
    rw [← RingHom.coe_pow, map_mul, map_inv₀, RingHom.coe_pow, iterate_fixed hσs]
  refine ⟨d * s⁻¹, by rw [hfix, hdm], ?_⟩
  simp only [hfix]
  rw [← sum_mul, ← hs, mul_inv_cancel₀ hs0]

/-- If `Φ` has a decent basis and `U` is `Φ`-stable, the projection `V → V ⧸ U` has a linear
section which commutes with the maps induced by `Φ`. -/
-- One step: the twisted conjugation `H` and the linear section `g₀` occur in each part.
private theorem exists_section_mkQ (hπ : π ≠ 0) (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n)
    (hm : 0 < m) (he : ∀ i, Φ^[m] (e i) = π ^ a i • e i) (hU : ∀ x ∈ U, Φ x ∈ U) :
    ∃ g : (V ⧸ U) →ₗ[L] V, U.mkQ ∘ₗ g = .id ∧ ∀ x, g (U.mapQ U Φ hU x) = Φ (g x) := by
  obtain ⟨c₀, hc₀⟩ := hσ m hm.ne'
  obtain ⟨t, b, hb, hbm⟩ := exists_basis_mapQ_iterate_eq hU he
  set Ψ := U.mapQ U Φ hU
  obtain ⟨b', hb'⟩ := exists_basis_apply_eq_of_iterate_eq_smul b hm.ne'
    (fun j : t ↦ zpow_ne_zero (a j) hπ) hbm
  -- `H` is the twisted conjugation `f ↦ Φ ∘ f ∘ Ψ⁻¹`
  obtain ⟨H, hH⟩ := exists_forall_apply_apply_eq Ψ Φ b b' fun i ↦ (hb' i).symm
  have hiter (n : ℕ) (f : (V ⧸ U) →ₗ[L] V) (x : V ⧸ U) : H^[n] f (Ψ^[n] x) = Φ^[n] (f x) := by
    induction n with
    | zero => rfl
    | succ n ih => rw [iterate_succ_apply', iterate_succ_apply', iterate_succ_apply', hH, ih]
  let g₀ : (V ⧸ U) →ₗ[L] V := b.constr L fun j : t ↦ e j
  have hg₀ (j : t) : g₀ (b j) = e j := b.constr_basis L _ j
  have hper : H^[m] g₀ = g₀ := by
    refine (b.isUnitSMul fun j : t ↦ (zpow_ne_zero (a j) hπ).isUnit).ext fun j ↦ ?_
    rw [Basis.isUnitSMul_apply, ← hbm, hiter]
    rw [hbm, map_smul, hg₀, he]
  obtain ⟨c, hc, htr⟩ := exists_sum_iterate_eq_one hm hc₀
  have hsmul (k : ℕ) : H^[k] (c • g₀) = σ^[k] c • H^[k] g₀ :=
    TauCeti.iterate_map_smulₛₗ H k c g₀
  -- the section: the average of the conjugates of `c • g₀`
  set g := ∑ k ∈ Finset.range m, H^[k] (c • g₀) with hg
  have hHg : H g = g := by
    have h := (sum_range_succ' (fun k ↦ H^[k] (c • g₀)) m).symm.trans
      (sum_range_succ (fun k ↦ H^[k] (c • g₀)) m)
    rw [hsmul m, hc, hper, iterate_zero_apply] at h
    simpa only [hg, map_sum, ← iterate_succ_apply' H] using add_right_cancel h
  have hgΨ (x : V ⧸ U) : g (Ψ x) = Φ (g x) := by rw [← hH, hHg]
  have hsec (k : ℕ) : U.mkQ ∘ₗ H^[k] g₀ = .id := by
    induction k with
    | zero =>
      exact b.ext fun j ↦ by rw [comp_apply, iterate_zero_apply, hg₀, id_apply, hb]
    | succ k ih =>
      refine b'.ext fun j ↦ ?_
      rw [iterate_succ_apply', hb', comp_apply, hH, id_apply]
      exact congrArg Ψ (LinearMap.congr_fun ih (b j))
  have hgsec : U.mkQ ∘ₗ g = .id := by
    have hterm (k : ℕ) : U.mkQ ∘ₗ H^[k] (c • g₀) = σ^[k] c • .id := by
      rw [hsmul, comp_smul, hsec]
    have h : U.mkQ ∘ₗ g = ∑ k ∈ Finset.range m, U.mkQ ∘ₗ H^[k] (c • g₀) := by
      ext
      simp [hg]
    simp only [h, hterm, ← sum_smul, htr, one_smul]
  exact ⟨g, hgsec, hgΨ⟩

/-- **Stable complements.** Let `Φ` have a decent basis, `Φ ^ m (e i) = π ^ a i • e i` with
`m > 0` and `π ≠ 0`, and let `σ` have elements of every minimal period `n ≥ 1`. Then every
`Φ`-stable subspace `U` has a `Φ`-stable complement, whose Newton slopes are among the
`a i / m`. -/
theorem exists_isCompl_hasNewtonSlopes_restrict (hπ : π ≠ 0)
    (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n) (hm : 0 < m)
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
  refine ⟨range g, hW, ⟨?_, ?_⟩, t, ?_⟩
  · refine Submodule.disjoint_def.2 fun x hx ⟨y, hy⟩ ↦ ?_
    subst hy
    rw [← hinv y, Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero U).2 hx, map_zero]
  · refine Submodule.codisjoint_iff_exists_add_eq.2 fun x ↦
      ⟨x - g (U.mkQ x), g (U.mkQ x), ?_, mem_range_self _ _, sub_add_cancel _ _⟩
    exact (Submodule.Quotient.mk_eq_zero U).1 <| by
      rw [← U.mkQ_apply, map_sub, hinv, sub_self]
  · have hΨt : Ψ.HasNewtonSlopes π fun j : t ↦ (a j : ℚ) / m :=
      hasNewtonSlopes_iff.2 ⟨b, m, fun j ↦ a j, hm, fun j ↦ by field_simp, hbm⟩
    exact hΨt.of_linearEquiv (LinearEquiv.ofInjective g hinv.injective)
      fun x ↦ Subtype.ext (hgΨ x)

/-- **Completion of a stable subspace by standard blocks.** Let `π` be a uniformizer of a rank-one
discrete valuation `v` of `L`, let `σ` preserve `v`, fix `π` and have elements of every minimal
period `n ≥ 1`, and let `Φ` have a decent basis, `Φ ^ m (e i) = π ^ a i • e i` with `m > 0`. Then
every `Φ`-stable subspace `U` has a `Φ`-stable complement which is a direct sum of standard
blocks, and each of their slopes is one of the `a i / m`. -/
theorem exists_isCompl_hasBlockSlopes_restrict [Finite ι] {Γ₀ : Type*}
    [LinearOrderedCommGroupWithZero Γ₀]
    {v : Valuation L Γ₀} [v.IsRankOneDiscrete] (hv : ∀ x, v (σ x) = v x)
    (hπ : v.IsUniformizer π) (hσπ : σ π = π) (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n)
    (hm : 0 < m) (he : ∀ i, Φ^[m] (e i) = π ^ a i • e i) (hU : ∀ x ∈ U, Φ x ∈ U) :
    ∃ (W : Submodule L V) (hW : ∀ x ∈ W, Φ x ∈ W), IsCompl U W ∧
      ∃ S : Multiset ℚ, (Φ.restrict hW).HasBlockSlopes π S ∧ ∀ q ∈ S, ∃ i, (a i : ℚ) / m = q := by
  have := Fintype.ofFinite ι
  obtain ⟨W, hW, hUW, t, ht⟩ :=
    exists_isCompl_hasNewtonSlopes_restrict hπ.ne_zero hσ hm he hU
  have := Fintype.ofFinite t
  obtain ⟨S, hS⟩ := ht.exists_hasBlockSlopes hπ.ne_zero hσπ hσ (ht.den_dvd_card_filter hv hπ)
  refine ⟨W, hW, hUW, S, hS, fun q hq ↦ ?_⟩
  have hcard := hS.card_filter_eq hv hπ.ne_zero hπ.val_lt_one.ne hσπ ht q
  have hpos : 0 < #{j : t | (a j : ℚ) / m = q} :=
    hcard ▸ Nat.mul_pos q.den_pos (Multiset.count_pos.2 hq)
  obtain ⟨j, hj⟩ := card_pos.1 hpos
  exact ⟨j, (mem_filter.1 hj).2⟩

end LinearMap
