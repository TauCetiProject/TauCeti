/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.GroupWithZero.WithZero
public import Mathlib.Algebra.Order.GroupWithZero.WithZero
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Valuation.Basic
public import TauCeti.Algebra.BigOperators.Finset.PartialSum
public import TauCeti.Algebra.Module.Filtration.HodgeNumber
public import TauCeti.LinearAlgebra.LinearMap.Semiconj
public import TauCeti.RingTheory.Isocrystal.DecentBasis
import Mathlib.LinearAlgebra.Dimension.Free
import TauCeti.LinearAlgebra.Basis.Basic
import TauCeti.LinearAlgebra.Basis.Exact
import TauCeti.LinearAlgebra.Basis.ToMatrix
import TauCeti.LinearAlgebra.ExteriorPower.Basic
import TauCeti.LinearAlgebra.ExteriorPower.Basis
import TauCeti.LinearAlgebra.FiniteDimensional.Semilinear
import TauCeti.LinearAlgebra.Matrix.Valuation.TwistedDet
import TauCeti.RingTheory.Isocrystal.DecentBasis.Subquotient
import TauCeti.RingTheory.Valuation.Discrete.Order

/-!
# Weakly admissible filtrations on isocrystals

Let `L` be a field with an endomorphism `σ` and a `σ`-invariant discrete valuation `v`, and let `N`
be a finite-dimensional `L`-vector space with a `σ`-semilinear map `Φ`. In the main example `L` is
the completion of the maximal unramified extension of `ℚ_p`, `σ` is its Frobenius and `(N, Φ)` is
an isocrystal.

The *Newton number* `t_N(N, Φ)` is the additive valuation of the determinant of the matrix of `Φ` in
a basis. It does not depend on the basis, and it is the sum of the Newton slopes.

For a field extension `K / L`, a decreasing filtration `Fil` of `K ⊗ N` is *weakly admissible* if
`t_H(N) = t_N(N)` and `t_H(W) ≤ t_N(W)` for every `Φ`-stable subspace `W` of `N`, where the Hodge
number `t_H(W)` is that of the filtration induced on `K ⊗ W`.

## Main definitions

* `LinearMap.newtonNumber v Φ`: the Newton number.
* `LinearMap.IsWeaklyAdmissible v Φ Fil`: the filtration `Fil` is weakly admissible.

## Main results

* `LinearMap.newtonNumber_eq_neg_log`: the Newton number can be computed in every basis.
* `LinearMap.newtonNumber_congr`: isomorphic semilinear maps have the same Newton number.
* `LinearMap.newtonNumber_eq_add_of_exact`: the Newton number is additive in short exact sequences.
* `LinearMap.newtonNumber_restrict_inf_add_sup`: for a morphism `f` and stable subspaces `P` and
  `Q` of its source and target, the Newton numbers of `P ⊓ f⁻¹ Q` and `Q ⊔ f P` have the same sum as
  those of `P` and `Q`.
* `LinearMap.mul_newtonNumber_eq_sum`: the Newton number from a basis on which an iterate is
  diagonal.
* `LinearMap.HasNewtonSlopes.newtonNumber_eq_sum`: the Newton number is the sum of the slopes.
* `LinearMap.HasNewtonSlopes.sum_sub_prefixSum_le_newtonNumber_restrict`: the Newton number of a
  stable subspace of dimension `r` is at least the sum of the `r` smallest slopes.
* `LinearMap.HasNewtonSlopes.newtonNumber_restrict_le_prefixSum`: it is at most the sum of the `r`
  largest slopes.
* `LinearMap.exists_basis_ιMulti_comp_eq_smul`: the wedge of a basis of a `Φ`-stable subspace is
  multiplied by a scalar whose valuation is the Newton number of the subspace.
* `LinearMap.IsWeaklyAdmissible.comap_linearEquiv`: weak admissibility is preserved by isomorphisms
  of semilinear maps.

## References

* J.-M. Fontaine and M. Rapoport, *Existence de filtrations admissibles sur des isocristaux*,
  Bull. Soc. Math. France 133 (2005), 73–86.
* M. Rapoport and Th. Zink, *Period spaces for p-divisible groups*, Annals of Mathematics Studies
  141, Princeton University Press (1996), Chapter 1.
-/

public section

open Module
open scoped TensorProduct WithZero

namespace LinearMap

variable {L N N' : Type*} [Field L] [AddCommGroup N] [Module L N] [AddCommGroup N'] [Module L N']
  {σ : L →+* L} (v : Valuation L ℤᵐ⁰)

section NewtonNumber

variable [FiniteDimensional L N] [FiniteDimensional L N']

/-- The **Newton number** `t_N` of a `σ`-semilinear map `Φ` on a finite-dimensional space: the
additive valuation of the determinant of the matrix of `Φ` in a basis. If `v` is `σ`-invariant, it
does not depend on the basis; see `LinearMap.newtonNumber_eq_neg_log`. If the determinant is zero,
the value is `0` by convention, so the definition is meaningful only when the matrix of `Φ` is
invertible, as for an isocrystal. -/
noncomputable def newtonNumber (Φ : N →ₛₗ[σ] N) : ℤ :=
  -WithZero.log (v ((finBasis L N).toMatrix (Φ ∘ finBasis L N)).det)

variable {v} (hv : ∀ x, v (σ x) = v x)
include hv

/-- If `σ` preserves the valuation `v`, the Newton number can be computed in every basis. -/
theorem newtonNumber_eq_neg_log {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : N →ₛₗ[σ] N)
    (e : Basis ι L N) :
    Φ.newtonNumber v = -WithZero.log (v (e.toMatrix (Φ ∘ e)).det) := by
  rw [newtonNumber, v.map_det_toMatrix_eq hv _ e (.refl L N) fun _ ↦ rfl]

/-- If `σ` preserves the valuation `v`, isomorphic semilinear maps have the same Newton number. -/
theorem newtonNumber_congr {Φ : N →ₛₗ[σ] N} {Ψ : N' →ₛₗ[σ] N'} (g : N ≃ₗ[L] N')
    (hg : ∀ x, g (Φ x) = Ψ (g x)) : Φ.newtonNumber v = Ψ.newtonNumber v := by
  rw [newtonNumber, newtonNumber, v.map_det_toMatrix_eq hv _ (finBasis L N') g hg]

/-- **The Newton number is additive in short exact sequences.** Let `σ` be surjective and preserve
the valuation `v`, and let `0 → N' → N → N'' → 0` be a short exact sequence of finite-dimensional
spaces whose maps intertwine the `σ`-semilinear maps `Φ'`, `Φ` and `Φ''`. If `Φ` is injective, its
Newton number is the sum of those of `Φ'` and `Φ''`. -/
theorem newtonNumber_eq_add_of_exact [RingHomSurjective σ] {N'' : Type*} [AddCommGroup N'']
    [Module L N''] {i : N' →ₗ[L] N} {p : N →ₗ[L] N''} (hi : Function.Injective i)
    (hip : Function.Exact i p) (hp : Function.Surjective p) {Φ' : N' →ₛₗ[σ] N'} {Φ : N →ₛₗ[σ] N}
    {Φ'' : N'' →ₛₗ[σ] N''} (hΦ : Function.Injective Φ) (h' : Function.Semiconj i Φ' Φ)
    (h'' : Function.Semiconj p Φ Φ'') :
    haveI := Module.Finite.of_surjective p hp
    Φ.newtonNumber v = Φ'.newtonNumber v + Φ''.newtonNumber v := by
  have := Module.Finite.of_surjective p hp
  let e' := finBasis L N'
  let e'' := finBasis L N''
  have hs (j) : p (Function.surjInv hp (e'' j)) = e'' j := Function.surjInv_eq hp _
  let e := Basis.ofExactLift hi hip e' e'' _ hs
  have hdet : (e.toMatrix (Φ ∘ e)).det =
      (e'.toMatrix (Φ' ∘ e')).det * (e''.toMatrix (Φ'' ∘ e'')).det := by
    simpa only [Basis.det_apply] using Basis.ofExactLift_det_eq_mul hi hip e' e'' _ hs
      (Φ' ∘ e') (Φ'' ∘ e'') (Φ ∘ e) (by simp [e, h'.eq]) (by simp [e, h''.eq, hs])
  -- `Φ` is surjective, so its matrix is invertible
  have h0 : (e.toMatrix (Φ ∘ e)).det ≠ 0 := by
    refine ((Matrix.isUnit_iff_isUnit_det _).1 ((e.isUnit_toMatrix_iff_span_eq_top _).2 ?_)).ne_zero
    rw [← e.range_eq_span_comp, range_eq_top]
    exact surjective_of_injectiveₛₗ hΦ
  rw [hdet, mul_ne_zero_iff] at h0
  rw [newtonNumber_eq_neg_log hv Φ e, newtonNumber_eq_neg_log hv Φ' e',
    newtonNumber_eq_neg_log hv Φ'' e'', hdet, map_mul,
    WithZero.log_mul (v.ne_zero_iff.2 h0.1) (v.ne_zero_iff.2 h0.2), neg_add]

omit [FiniteDimensional L N] hv in
/-- **The determinant line of a stable subspace.** Let `P` be a finite-dimensional `Φ`-stable
subspace of `N`. For some basis `p` of `P`, applying `Φ` to the factors multiplies the nonzero wedge
of the `p i` in the exterior power of `N` by a scalar `c`, and the additive valuation of `c` is the
Newton number of `P`. -/
theorem exists_basis_ιMulti_comp_eq_smul (Φ : N →ₛₗ[σ] N) {P : Submodule L N}
    [FiniteDimensional L P] (hP : ∀ x ∈ P, Φ x ∈ P) :
    ∃ (p : Basis (Fin (finrank L P)) L P) (c : L),
      exteriorPower.ιMulti L _ (P.subtype ∘ p) ≠ 0 ∧
      exteriorPower.ιMulti L _ (Φ ∘ P.subtype ∘ p) =
        c • exteriorPower.ιMulti L _ (P.subtype ∘ p) ∧
      (Φ.restrict hP).newtonNumber v = -WithZero.log (v c) := by
  let p := finBasis L P
  refine ⟨p, p.det (Φ.restrict hP ∘ p), (exteriorPower.ιMulti_ne_zero_iff _).2
    (p.linearIndependent.map' P.subtype P.ker_subtype), ?_, by rw [newtonNumber, p.det_apply]⟩
  have h := congrArg (exteriorPower.map _ P.subtype)
    (p.exteriorPower_ιMulti_eq_det_smul (Φ.restrict hP ∘ p))
  have hcomp : P.subtype ∘ Φ.restrict hP ∘ p = Φ ∘ P.subtype ∘ p :=
    funext fun i ↦ by simp
  rwa [map_smul, exteriorPower.map_apply_ιMulti, exteriorPower.map_apply_ιMulti, hcomp] at h

/-- Let `σ` be surjective and preserve the valuation `v`. Let `f` be a morphism between spaces with
injective `σ`-semilinear maps `Φ` and `Ψ`, and let `P` and `Q` be stable subspaces of its source and
target. The Newton numbers of `P ⊓ f⁻¹ Q` and `Q ⊔ f P` have the same sum as those of `P` and
`Q`. -/
theorem newtonNumber_restrict_inf_add_sup [RingHomSurjective σ] {Φ : N →ₛₗ[σ] N}
    {Ψ : N' →ₛₗ[σ] N'} (hΦ : Function.Injective Φ) (hΨ : Function.Injective Ψ) {f : N →ₗ[L] N'}
    (hf : Function.Semiconj f Φ Ψ) {P : Submodule L N} {Q : Submodule L N'}
    (hP : ∀ x ∈ P, Φ x ∈ P) (hQ : ∀ y ∈ Q, Ψ y ∈ Q) :
    (Φ.restrict (mem_inf_comap_of_semiconj hf hP hQ)).newtonNumber v +
        (Ψ.restrict (mem_sup_map_of_semiconj hf hP hQ)).newtonNumber v =
      (Φ.restrict hP).newtonNumber v + (Ψ.restrict hQ).newtonNumber v := by
  -- both `P ⧸ (P ⊓ f⁻¹ Q)` and `(Q ⊔ f P) ⧸ Q` are the image of `P` in `N' ⧸ Q`
  let g : P →ₗ[L] N' ⧸ Q := Q.mkQ ∘ₗ f ∘ₗ P.subtype
  let q : ↥(Q ⊔ P.map f) →ₗ[L] range g := (Q.mkQ ∘ₗ (Q ⊔ P.map f).subtype).codRestrict _ <| by
    rintro ⟨y, hy⟩
    obtain ⟨z, hz, _, ⟨x, hx, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hy
    exact ⟨⟨x, hx⟩, by simpa [g] using hz⟩
  have hR : ∀ y ∈ range g, Q.mapQ Q Ψ hQ y ∈ range g := by
    rintro _ ⟨x, rfl⟩
    exact ⟨⟨Φ x, hP x x.property⟩, by simp [g, hf x.val]⟩
  have hq : Function.Surjective q := by
    rintro ⟨_, x, rfl⟩
    exact ⟨⟨f x, Submodule.mem_sup_right (Submodule.mem_map_of_mem x.property)⟩, rfl⟩
  have h₁ := newtonNumber_eq_add_of_exact hv (Φ := Φ.restrict hP)
    (Φ'' := (Q.mapQ Q Ψ hQ).restrict hR)
    (Submodule.inclusion_injective (inf_le_left : P ⊓ Q.comap f ≤ P))
    (LinearMap.exact_iff.2 (by rw [Submodule.range_inclusion]; ext; simp [g]))
    g.surjective_rangeRestrict (fun x y h ↦ Subtype.ext (hΦ (congrArg Subtype.val h)))
    (Φ' := Φ.restrict (mem_inf_comap_of_semiconj hf hP hQ)) (fun _ ↦ rfl)
    (fun x ↦ Subtype.ext (by simp [g, hf x.val]))
  have h₂ := newtonNumber_eq_add_of_exact hv
    (Φ := Ψ.restrict (mem_sup_map_of_semiconj hf hP hQ)) (Φ'' := (Q.mapQ Q Ψ hQ).restrict hR)
    (Submodule.inclusion_injective (le_sup_left : Q ≤ Q ⊔ P.map f))
    (LinearMap.exact_iff.2 (by rw [Submodule.range_inclusion]; ext; simp [q])) hq
    (fun x y h ↦ Subtype.ext (hΨ (congrArg Subtype.val h))) (Φ' := Ψ.restrict hQ) (fun _ ↦ rfl)
    (fun x ↦ Subtype.ext (by simp [q]))
  omega

/-- Let `σ` preserve the valuation `v`. If an iterate `Φ ^ r` acts on a basis by nonzero scalars
`d i`, then `r` times the Newton number of `Φ` is the sum of the additive valuations of the `d i`.
-/
theorem mul_newtonNumber_eq_sum {ι : Type*} [Fintype ι] {Φ : N →ₛₗ[σ] N} {e : Basis ι L N} {r : ℕ}
    {d : ι → L} (hd : ∀ i, d i ≠ 0) (he : ∀ i, Φ^[r] (e i) = d i • e i) :
    r * Φ.newtonNumber v = ∑ i, -WithZero.log (v (d i)) := by
  classical
  simp only [newtonNumber_eq_neg_log hv Φ e, ← Valuation.ord_def]
  rw [← v.ord_prod _ fun i _ ↦ v.ne_zero_iff.2 (hd i), ← v.ord_pow, v.ord_def, v.ord_def, map_pow,
    v.map_det_toMatrix_pow_eq_prod hv he, map_prod]

/-- **The Newton number is the sum of the Newton slopes.** Here `σ` preserves the valuation `v`, and
the slopes are taken with respect to an element `π` of `L` with additive valuation `1`. -/
theorem HasNewtonSlopes.newtonNumber_eq_sum {π : L} (hvπ : v π = WithZero.exp (-1)) {ι : Type*}
    [Fintype ι] {Φ : N →ₛₗ[σ] N} {s : ι → ℚ} (h : Φ.HasNewtonSlopes π s) :
    (Φ.newtonNumber v : ℚ) = ∑ i, s i := by
  obtain ⟨e, r, a, hr, ha, he⟩ := hasNewtonSlopes_iff.1 h
  have hπ : π ≠ 0 := v.ne_zero_iff.1 (hvπ ▸ WithZero.exp_ne_zero)
  have hsum := mul_newtonNumber_eq_sum hv (fun i ↦ zpow_ne_zero (a i) hπ) he
  simp only [map_zpow₀, hvπ, WithZero.log_zpow, WithZero.log_exp, smul_eq_mul, mul_neg_one,
    neg_neg] at hsum
  have hr' : (r : ℚ) ≠ 0 := by positivity
  refine mul_left_cancel₀ hr' ?_
  rw [Finset.mul_sum, ← Finset.sum_congr rfl fun i _ ↦ ha i]
  exact_mod_cast hsum

/-- Let `σ` preserve the valuation `v` and let `Φ` have Newton slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect
to an element `π` of additive valuation `1`. Then the Newton number of a `Φ`-stable subspace of
dimension `r` is at least the sum of the `r` smallest slopes. -/
theorem HasNewtonSlopes.sum_sub_prefixSum_le_newtonNumber_restrict {π : L}
    (hvπ : v π = WithZero.exp (-1)) {n : ℕ} {ν : Fin n → ℚ} {Φ : N →ₛₗ[σ] N}
    (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν) {W : Submodule L N}
    (hW : ∀ x ∈ W, Φ x ∈ W) :
    ∑ i, ν i - TauCeti.prefixSum (n - finrank L W) ν ≤ (Φ.restrict hW).newtonNumber v := by
  classical
  obtain ⟨s, hs⟩ := h.exists_set_restrict hW
  obtain ⟨b, -⟩ := hasNewtonSlopes_iff.1 hs
  have hcard : s.toFinsetᶜ.card = n - finrank L W := by
    rw [Finset.card_compl, Fintype.card_fin, Set.toFinset_card, finrank_eq_card_basis b]
  rw [hs.newtonNumber_eq_sum hv hvπ, sub_le_iff_le_add, ← hcard,
    ← Finset.sum_add_sum_compl s.toFinset ν,
    ← Finset.sum_subtype s.toFinset (fun _ ↦ Set.mem_toFinset) ν]
  exact add_le_add_right (hν.sum_le_prefixSum _) _

/-- Let `σ` preserve the valuation `v` and let `Φ` have Newton slopes `ν₀ ≥ ⋯ ≥ νₙ₋₁` with respect
to an element `π` of additive valuation `1`. Then the Newton number of a `Φ`-stable subspace of
dimension `r` is at most the sum of the `r` largest slopes. -/
theorem HasNewtonSlopes.newtonNumber_restrict_le_prefixSum {π : L}
    (hvπ : v π = WithZero.exp (-1)) {n : ℕ} {ν : Fin n → ℚ} {Φ : N →ₛₗ[σ] N}
    (h : Φ.HasNewtonSlopes π ν) (hν : Antitone ν) {W : Submodule L N}
    (hW : ∀ x ∈ W, Φ x ∈ W) :
    (Φ.restrict hW).newtonNumber v ≤ TauCeti.prefixSum (finrank L W) ν := by
  classical
  obtain ⟨s, hs⟩ := h.exists_set_restrict hW
  obtain ⟨b, -⟩ := hasNewtonSlopes_iff.1 hs
  rw [hs.newtonNumber_eq_sum hv hvπ, finrank_eq_card_basis b, ← Set.toFinset_card,
    ← Finset.sum_subtype s.toFinset (fun _ ↦ Set.mem_toFinset) ν]
  exact hν.sum_le_prefixSum _

end NewtonNumber

variable {K : Type*} [Field K] [Algebra L K] [FiniteDimensional L N]

/-- **Weak admissibility.** Let `Φ` be a `σ`-semilinear map on `N` and let `Fil` be a filtration of
`K ⊗[L] N`. It is weakly admissible if its Hodge number is the Newton number of `Φ`, and if for
every `Φ`-stable subspace `W` of `N` the Hodge number of the filtration induced on `K ⊗[L] W` is at
most the Newton number of the restriction of `Φ` to `W`.

That `Fil` is decreasing, exhaustive and separated is not part of this predicate, but follows from
`TauCeti.HasFiltrationType`. If `Φ` is injective and `σ` is bijective, as for an isocrystal, the
`Φ`-stable subspaces are the sub-isocrystals. -/
structure IsWeaklyAdmissible (Φ : N →ₛₗ[σ] N) (Fil : ℤ → Submodule K (K ⊗[L] N)) : Prop where
  /-- The Hodge number equals the Newton number. -/
  hodgeNumber_eq : TauCeti.hodgeNumber Fil = Φ.newtonNumber v
  /-- The Hodge number of a stable subspace is at most its Newton number. -/
  hodgeNumber_comap_le (W : Submodule L N) (hW : ∀ x ∈ W, Φ x ∈ W) :
    TauCeti.hodgeNumber (fun i ↦ (Fil i).comap (W.subtype.baseChange K)) ≤
      (Φ.restrict hW).newtonNumber v

variable [FiniteDimensional L N'] {v}

/-- If `σ` preserves the valuation `v`, weak admissibility is preserved by isomorphisms of
semilinear maps. -/
theorem IsWeaklyAdmissible.comap_linearEquiv (hv : ∀ x, v (σ x) = v x) {Φ : N →ₛₗ[σ] N}
    {Ψ : N' →ₛₗ[σ] N'} {Fil : ℤ → Submodule K (K ⊗[L] N')} (h : Ψ.IsWeaklyAdmissible v Fil)
    (g : N ≃ₗ[L] N') (hg : ∀ x, g (Φ x) = Ψ (g x)) :
    Φ.IsWeaklyAdmissible v fun i ↦ (Fil i).comap (g.baseChange L K N N').toLinearMap where
  hodgeNumber_eq := by
    rw [TauCeti.hodgeNumber_comap_linearEquiv, h.hodgeNumber_eq, newtonNumber_congr hv g hg]
  hodgeNumber_comap_le W hW := by
    -- Compare `W` with its image `g W`.
    have hW' : ∀ y ∈ W.map g.toLinearMap, Ψ y ∈ W.map g.toLinearMap := by
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨Φ x, hW x hx, hg x⟩
    let gW : W ≃ₗ[L] W.map g.toLinearMap := g.submoduleMap W
    have hcomp : (g.baseChange L K N N').toLinearMap ∘ₗ W.subtype.baseChange K =
        (W.map g.toLinearMap).subtype.baseChange K ∘ₗ (gW.baseChange L K _ _).toLinearMap := by
      ext x
      simp [gW]
    have hle := h.hodgeNumber_comap_le _ hW'
    rw [← TauCeti.hodgeNumber_comap_linearEquiv (gW.baseChange L K _ _),
      ← newtonNumber_congr hv (Φ := Φ.restrict hW) (Ψ := Ψ.restrict hW') gW
        fun x ↦ Subtype.ext (hg x)] at hle
    simpa only [← Submodule.comap_comp, hcomp] using hle

end LinearMap
