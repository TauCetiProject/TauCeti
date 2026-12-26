/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.Algebra.Field.Subfield.Basic
import TauCeti.Data.Fintype.Fiber.Basic
import TauCeti.LinearAlgebra.Basis.LinearMap
import TauCeti.LinearAlgebra.LinearMap.FixedPoints
import TauCeti.LinearAlgebra.Matrix.DetDescent
import TauCeti.LinearAlgebra.Matrix.ToLin
import TauCeti.RingTheory.Isocrystal.SlopeSpace.Basic

/-!
# Newton slopes classify semilinear maps with a decent basis

Let `L` be a field with a ring endomorphism `σ`, and let `π ∈ L` be nonzero and fixed by `σ`.
Suppose that `σ` has elements of every minimal period `n ≥ 1`. This holds for the Frobenius of the
fraction field of the Witt vectors of an algebraically closed field
(`WittVector.FractionRing.exists_minimalPeriod_frobenius_eq`). This file proves that two
`σ`-semilinear maps `Φ : V → V` and `Ψ : W → W` with the same finite tuple of Newton slopes
(`LinearMap.HasNewtonSlopes`) are isomorphic: there is a linear equivalence `g : V ≃ W` with
`g ∘ Φ = Ψ ∘ g`. If moreover `σ` preserves a valuation `v` with `v π ≠ 1`, the Newton slopes are
determined by the map, so they classify the maps that have a decent basis.

The proof does not decompose `V` and `W` into isotypic parts. Passing to a common period, there are
an `n ≥ 1` and bases `e` of `V` and `f` of `W` with `Φ ^ n (e i) = π ^ a i • e i` and
`Ψ ^ n (f i) = π ^ a i • f i`. The maps `Φ` and `Ψ` induce a `σ`-semilinear endomorphism `H` of the
space of linear maps `V → W`, with `H g ∘ Φ = Ψ ∘ g`, whose fixed vectors are the linear maps that
intertwine `Φ` and `Ψ`.

* The isomorphism `e i ↦ f i` is the sum of the elementary maps `e i ↦ f i`, and `H ^ n` fixes each
  of them, because the two exponents agree. By cyclic descent
  (`LinearMap.mem_span_fixedPoints_of_isPeriodicPt`) it is an `L`-linear combination of maps that
  intertwine `Φ` and `Ψ`.
* If the fixed field `F` of `σ` is infinite, the `F`-space of intertwining maps therefore contains
  an isomorphism (`Matrix.exists_mem_det_ne_zero_of_mem_span`), as in the Noether–Deuring theorem.
* If `F` is finite, then `π ∈ F` is a root of unity. After enlarging `n`, both `Φ ^ n` and `Ψ ^ n`
  fix a basis, so by cyclic descent `V` and `W` have bases of vectors fixed by `Φ` and by `Ψ`.

## Main results

* `LinearMap.HasNewtonSlopes.exists_linearEquiv`: semilinear maps with the same Newton slopes are
  isomorphic.
* `LinearMap.HasNewtonSlopes.exists_linearEquiv_iff_card_filter_eq`: semilinear maps with Newton
  slopes `s` and `t` are isomorphic exactly when every rational number has the same multiplicity in
  `s` and `t`.
* `LinearMap.HasNewtonSlopes.exists_linearEquiv_iff_eq_of_antitone`: semilinear maps with
  decreasing tuples `s` and `t` of Newton slopes are isomorphic exactly when `s = t`.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), §§3–4, for
  the classification of isocrystals by their slopes.
* C. W. Curtis and I. Reiner, *Representation Theory of Finite Groups and Associative Algebras*,
  §29 (the Noether–Deuring theorem).
-/

public section

open Function Module Submodule
open scoped Finset

namespace LinearMap

variable {L V W : Type*} [Field L] [AddCommGroup V] [Module L V] [AddCommGroup W] [Module L W]
  {σ : L →+* L} {ι κ : Type*} {Φ : V →ₛₗ[σ] V} {Ψ : W →ₛₗ[σ] W} {π : L}

/-- Let `σ` have infinitely many fixed points and an element of minimal period `n ≥ 1`. If `Φ ^ n`
and `Ψ ^ n` act on bases `e` and `f` by the same powers of `π`, then `Φ` and `Ψ` are isomorphic. -/
private theorem exists_linearEquiv_of_iterate_eq_zpow_smul [Finite ι] (hπ : π ≠ 0)
    (hfix : (fixedPoints σ).Infinite) {c : L} (hc : c ∈ periodicPts σ) {e : Basis ι L V}
    {f : Basis ι L W} {a : ι → ℤ} (he : ∀ i, Φ^[minimalPeriod σ c] (e i) = π ^ a i • e i)
    (hf : ∀ i, Ψ^[minimalPeriod σ c] (f i) = π ^ a i • f i) :
    ∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x) := by
  classical
  have := Fintype.ofFinite ι
  -- the semilinear endomorphism `H` of the space of linear maps induced by `Φ` and `Ψ`
  obtain ⟨e', he'⟩ := exists_basis_apply_eq_of_iterate_eq_smul e
    (minimalPeriod_pos_of_mem_periodicPts hc).ne' (fun i ↦ zpow_ne_zero (a i) hπ) he
  obtain ⟨H, hH⟩ := exists_forall_apply_apply_eq Φ Ψ e e' fun i ↦ (he' i).symm
  -- the vectors fixed by `H` form a subspace `S` over the fixed field `F` of `σ`
  let F := σ.eqLocusField (RingHom.id L)
  have hF {x : L} : x ∈ F ↔ σ x = x := by rw [RingHom.mem_eqLocusField, RingHom.id_apply]
  have : Infinite F := (hfix.mono fun x hx ↦ hF.2 (mem_fixedPoints_iff.1 hx)).to_subtype
  let S : Submodule F (V →ₗ[L] W) := span F (fixedPoints H)
  have hS (g) (hg : g ∈ S) : H g = g := by
    induction hg using span_induction with
    | mem _ hg => exact hg
    | zero => exact map_zero H
    | add g g' _ _ hg hg' => rw [map_add, hg, hg']
    | smul t g _ hg =>
      rw [Subfield.smul_def, map_smulₛₗ, hg, hF.1 t.property]
  -- by cyclic descent, the isomorphism `e i ↦ f i` lies in the `L`-span of the fixed vectors
  have hmem : (e.equiv f (Equiv.refl ι)).toLinearMap ∈ span L (fixedPoints H) := by
    have h : (e.equiv f (Equiv.refl ι)).toLinearMap = ∑ i, e.linearMap f (i, i) :=
      e.ext fun i ↦ by simp [Basis.linearMap_apply_apply]
    rw [h]
    refine sum_mem fun i _ ↦ mem_span_fixedPoints_of_isPeriodicPt hc ?_
    have := iterate_basis_linearMap hπ hH e f he hf (i, i)
    simpa [IsPeriodicPt, IsFixedPt] using this
  -- so `S` contains an isomorphism as well
  let T := toMatrix e f
  obtain ⟨Y, hY, hdet⟩ := Matrix.exists_mem_det_ne_zero_of_mem_span
    (S.map (T.toLinearMap.restrictScalars F)) (X := T (e.equiv f (Equiv.refl ι)).toLinearMap)
    (by
      rw [map_coe, LinearMap.coe_restrictScalars, LinearEquiv.coe_toLinearMap]
      have := mem_map_of_mem (f := T.toLinearMap) hmem
      rw [map_span, LinearEquiv.coe_toLinearMap] at this
      exact span_mono (Set.image_mono subset_span) this)
    ((isUnit_det_toMatrix_iff_bijective e f _).2 (e.equiv f _).bijective).ne_zero
  obtain ⟨g, hg, rfl⟩ := hY
  have hdet' : (toMatrix e f g).det ≠ 0 := by simpa [T] using hdet
  let g' := LinearEquiv.ofBijective g
    ((isUnit_det_toMatrix_iff_bijective e f g).1 (isUnit_iff_ne_zero.2 hdet'))
  exact ⟨g', fun x ↦ by simpa [g', hS g hg] using hH g x⟩

/-- **Newton slopes determine a semilinear map up to isomorphism.** Let `σ` be a ring endomorphism
of a field that has elements of every minimal period `n ≥ 1`, and let `π ≠ 0` be fixed by `σ`. If
two `σ`-semilinear maps `Φ : V → V` and `Ψ : W → W` have the same finite tuple of Newton slopes
with respect to `π`, then there is a linear equivalence `g : V ≃ W` with `g ∘ Φ = Ψ ∘ g`. -/
theorem HasNewtonSlopes.exists_linearEquiv [Finite ι] (hπ : π ≠ 0) (hσπ : σ π = π)
    (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n) {s : ι → ℚ} (hΦ : Φ.HasNewtonSlopes π s)
    (hΨ : Ψ.HasNewtonSlopes π s) : ∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x) := by
  -- decent bases of `V` and `W` of periods `m` and `n`; we use the common periods `m * n * k`
  obtain ⟨e, m, a, hm, ha, he⟩ := hΦ.exists_basis_iterate_mul hσπ
  obtain ⟨f, n, b, hn, hb, hf⟩ := hΨ.exists_basis_iterate_mul hσπ
  have hab (i : ι) : b i * m = a i * n := by
    have : (b i * m : ℚ) = a i * n := by rw [ha, hb]; ring
    exact_mod_cast this
  have key (k : ℕ) (hk : k ≠ 0) : ∃ c ∈ periodicPts σ, minimalPeriod σ c = m * n * k := by
    obtain ⟨c, hc⟩ := hσ (m * n * k) (by positivity)
    exact ⟨c, minimalPeriod_pos_iff_mem_periodicPts.1 (hc ▸ by positivity), hc⟩
  have he' (k : ℕ) (i : ι) : Φ^[m * n * k] (e i) = π ^ (a i * n * k) • e i := by
    simpa [mul_assoc] using he (n * k) i
  have hf' (k : ℕ) (i : ι) : Ψ^[m * n * k] (f i) = π ^ (a i * n * k) • f i := by
    simpa [mul_comm m n, mul_assoc, ← hab] using hf (m * k) i
  by_cases hfin : IsOfFinOrder π
  · -- `π` is a root of unity: both maps have a basis of fixed vectors
    have hz (i : ι) : π ^ (a i * n * orderOf π) = 1 := by
      rw [mul_comm, zpow_mul, zpow_natCast, pow_orderOf_eq_one, one_zpow]
    obtain ⟨c, hc, hcn⟩ := key (orderOf π) (orderOf_pos_iff.2 hfin).ne'
    obtain ⟨b, hb⟩ := exists_basis_isFixedPt_of_iterate_apply_eq (F := Φ) hc e fun i ↦ by
      rw [hcn, he', hz, one_smul]
    obtain ⟨b', hb'⟩ := exists_basis_isFixedPt_of_iterate_apply_eq (F := Ψ) hc f fun i ↦ by
      rw [hcn, hf', hz, one_smul]
    refine ⟨b.equiv b' (Equiv.refl ι), fun x ↦ ?_⟩
    have h : (b.equiv b' (Equiv.refl ι)).toLinearMap.comp Φ =
        Ψ.comp (b.equiv b' (Equiv.refl ι)).toLinearMap := b.ext fun i ↦ by
      simp [(hb i).eq, (hb' i).eq]
    exact LinearMap.congr_fun h x
  · -- the powers of `π` are infinitely many fixed points of `σ`
    obtain ⟨c, hc, hcn⟩ := key 1 one_ne_zero
    have hπ' : ¬IsOfFinOrder (Units.mk0 π hπ) := by rwa [← Units.isOfFinOrder_val]
    have hinf : (fixedPoints σ).Infinite :=
      Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ ((Units.mk0 π hπ ^ k : Lˣ) : L))
        (Units.val_injective.comp (injective_pow_iff_not_isOfFinOrder.2 hπ')) fun k ↦ by
          simp [IsFixedPt, hσπ]
    refine exists_linearEquiv_of_iterate_eq_zpow_smul hπ hinf hc (e := e) (f := f)
      (a := fun i ↦ a i * n * (1 : ℕ)) (fun i ↦ ?_) fun i ↦ ?_
    · rw [hcn, he']
    · rw [hcn, hf']

variable [Fintype ι] [Fintype κ] {Γ₀ : Type*} [LinearOrderedCommGroupWithZero Γ₀]
  {v : Valuation L Γ₀}

/-- **Classification by Newton slopes.** Let `σ` be a ring endomorphism of a field that has
elements of every minimal period `n ≥ 1` and preserves a valuation `v`, and let `π ≠ 0` be fixed by
`σ` with `v π ≠ 1`. Two `σ`-semilinear maps with Newton slopes `s` and `t` are isomorphic exactly
when every rational number occurs in `s` and in `t` with the same multiplicity. -/
theorem HasNewtonSlopes.exists_linearEquiv_iff_card_filter_eq (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π) (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n)
    {s : ι → ℚ} {t : κ → ℚ} (hΦ : Φ.HasNewtonSlopes π s) (hΨ : Ψ.HasNewtonSlopes π t) :
    (∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x)) ↔ ∀ q, #{i | s i = q} = #{j | t j = q} := by
  refine ⟨fun ⟨g, hg⟩ ↦ (hΦ.of_linearEquiv g hg).card_filter_eq hv hπ hvπ hΨ, fun h ↦ ?_⟩
  obtain ⟨ε, hε⟩ := exists_equiv_of_occCount_eq (u := s) (v := t) fun q ↦ by
    rw [occCount_eq_card_filter, occCount_eq_card_filter, h q]
  exact hΦ.exists_linearEquiv hπ hσπ hσ (hε ▸ hΨ.comp_equiv ε)

omit [Fintype ι] in
/-- **Classification by Newton vectors.** Let `σ` be a ring endomorphism of a field that has
elements of every minimal period `n ≥ 1` and preserves a valuation `v`, and let `π ≠ 0` be fixed by
`σ` with `v π ≠ 1`. Two `σ`-semilinear maps with decreasing tuples `s` and `t` of Newton slopes are
isomorphic exactly when `s = t`. -/
theorem HasNewtonSlopes.exists_linearEquiv_iff_eq_of_antitone (hv : ∀ x, v (σ x) = v x)
    (hπ : π ≠ 0) (hvπ : v π ≠ 1) (hσπ : σ π = π) (hσ : ∀ n ≠ 0, ∃ c, minimalPeriod σ c = n)
    [Finite ι] [LinearOrder ι] {s t : ι → ℚ} (hs : Antitone s) (ht : Antitone t)
    (hΦ : Φ.HasNewtonSlopes π s) (hΨ : Ψ.HasNewtonSlopes π t) :
    (∃ g : V ≃ₗ[L] W, ∀ x, g (Φ x) = Ψ (g x)) ↔ s = t :=
  ⟨fun ⟨g, hg⟩ ↦ (hΦ.of_linearEquiv g hg).eq_of_antitone hv hπ hvπ hΨ hs ht,
    fun h ↦ hΦ.exists_linearEquiv hπ hσπ hσ (h ▸ hΨ)⟩

end LinearMap
