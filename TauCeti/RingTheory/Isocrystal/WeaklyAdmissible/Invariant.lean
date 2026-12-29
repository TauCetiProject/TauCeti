/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.Isocrystal.WeaklyAdmissible.Basic
public import TauCeti.LinearAlgebra.LinearMap.Semiconj
import Mathlib.RingTheory.Flat.Equalizer
import TauCeti.LinearAlgebra.Dimension.Intersection
import TauCeti.LinearAlgebra.TensorProduct.Kernel
import TauCeti.Order.HarderNarasimhan.Basic

/-!
# Testing weak admissibility on invariant subspaces

Let `(N, Φ)` be an isocrystal over `L` with a filtration `Fil` of `K ⊗ N`. The `Φ`-stable subspaces
of `N` form a lattice, on which the dimension is modular and the degree `t_H - t_N` is supermodular.
So there is a Harder–Narasimhan theory: if some stable subspace has positive degree, there is a
unique largest one `c` among those of maximal slope. Let `f` be an endomorphism of `N` that commutes
with `Φ` and preserves `Fil`. The dimensions of `c ⊓ f⁻¹ c` and `c ⊔ f c` add up to twice that of
`c`, and their degrees to at least twice that of `c`. As `c` has maximal slope and is the largest
such subspace, `c ⊔ f c = c`, so `c` is stable under `f`.

Therefore weak admissibility only has to be tested on the `Φ`-stable subspaces which are also stable
under a given set of such endomorphisms. If many endomorphisms are available, few subspaces remain.

## Main results

* `LinearMap.newtonNumber_restrict_inf_add_sup`: for a morphism `f` and stable subspaces `P` and
  `Q` of its source and target, the Newton numbers of `P ⊓ f⁻¹ Q` and `Q ⊔ f P` have the same sum as
  those of `P` and `Q`.
* `LinearMap.isWeaklyAdmissible_of_forall_invariant`: weak admissibility can be tested on the stable
  subspaces that are invariant under a set of endomorphisms of the filtered isocrystal.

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
  [FiniteDimensional L N] [FiniteDimensional L N'] {σ : L →+* L} {v : Valuation L ℤᵐ⁰}
  {Φ : N →ₛₗ[σ] N}

/-- Let `f` be a morphism between spaces with injective `σ`-semilinear maps `Φ` and `Ψ`, and let `P`
and `Q` be stable subspaces of its source and target. The Newton numbers of `P ⊓ f⁻¹ Q` and
`Q ⊔ f P` have the same sum as those of `P` and `Q`. -/
theorem newtonNumber_restrict_inf_add_sup [RingHomSurjective σ] (hv : ∀ x, v (σ x) = v x)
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

variable {K : Type*} [Field K] [Algebra L K] {Fil : ℤ → Submodule K (K ⊗[L] N)}

/-- Let `f` be an endomorphism of `N` whose base change preserves the filtration `Fil` of `K ⊗ N`.
Passing from subspaces `P` and `Q` of `N` to `P ⊓ f⁻¹ Q` and `Q ⊔ f P` does not lower the sum of the
Hodge numbers of the induced filtrations. -/
private theorem hodgeNumber_comap_baseChange_add_le (hFil : Antitone Fil) (htop : ∃ a, Fil a = ⊤)
    (hbot : ∃ b, Fil b = ⊥) {f : N →ₗ[L] N} (hf : ∀ i, Fil i ≤ (Fil i).comap (f.baseChange K))
    (P Q : Submodule L N) :
    TauCeti.hodgeNumber (fun i ↦ (Fil i).comap (P.subtype.baseChange K)) +
        TauCeti.hodgeNumber (fun i ↦ (Fil i).comap (Q.subtype.baseChange K)) ≤
      TauCeti.hodgeNumber (fun i ↦ (Fil i).comap ((P ⊓ Q.comap f).subtype.baseChange K)) +
        TauCeti.hodgeNumber (fun i ↦ (Fil i).comap ((Q ⊔ P.map f).subtype.baseChange K)) := by
  have h (W : Submodule L N) :=
    TauCeti.hodgeNumber_comap_eq_range (W.subtype.baseChange K) Fil
  have key := TauCeti.hodgeNumber_comap_add_le hFil hFil htop hbot hf
    (P.baseChange K) (Q.baseChange K)
  rw [← Submodule.baseChange_comap, ← Submodule.baseChange_inf_of_flat, ← Submodule.baseChange_map,
    ← Submodule.baseChange_sup] at key
  rw [h, h, h, h]
  exact key

variable (Φ) in
/-- The lattice of `Φ`-stable subspaces. -/
private def stableSublattice : Sublattice (Submodule L N) where
  carrier := {W | ∀ x ∈ W, Φ x ∈ W}
  supClosed' P hP Q hQ := by
    simpa [sup_comm] using mem_sup_map_of_semiconj (g := .id) (f' := Φ) (fun _ ↦ rfl) hP hQ
  infClosed' P hP Q hQ := by
    simpa using mem_inf_comap_of_semiconj (g := .id) (f' := Φ) (fun _ ↦ rfl) hP hQ

variable (v Fil) in
/-- The degree `t_H - t_N` of a stable subspace. -/
private noncomputable def stableDegree (P : stableSublattice Φ) : ℤ :=
  TauCeti.hodgeNumber (fun i ↦ (Fil i).comap (P.val.subtype.baseChange K)) -
    (Φ.restrict P.property).newtonNumber v

/-- The degree is supermodular along endomorphisms `f` of the filtered isocrystal. For the identity
this is supermodularity on the lattice of stable subspaces. -/
private theorem stableDegree_add_le [RingHomSurjective σ] (hv : ∀ x, v (σ x) = v x)
    (hΦ : Function.Injective Φ) (hFil : Antitone Fil) (htop : ∃ a, Fil a = ⊤)
    (hbot : ∃ b, Fil b = ⊥) {f : N →ₗ[L] N} (hf : Function.Semiconj f Φ Φ)
    (hf' : ∀ i, Fil i ≤ (Fil i).comap (f.baseChange K)) (P Q : stableSublattice Φ) :
    stableDegree v Fil P + stableDegree v Fil Q ≤
      stableDegree v Fil ⟨_, mem_inf_comap_of_semiconj hf P.property Q.property⟩ +
        stableDegree v Fil ⟨_, mem_sup_map_of_semiconj hf P.property Q.property⟩ := by
  have h₁ := hodgeNumber_comap_baseChange_add_le hFil htop hbot hf' P.val Q.val
  have h₂ := newtonNumber_restrict_inf_add_sup hv hΦ hΦ hf P.property Q.property
  simp only [stableDegree]
  omega

/-- The dimension and the degree of the stable subspaces, as input for Harder–Narasimhan theory. -/
private noncomputable def stableRankDegree [RingHomSurjective σ] (hv : ∀ x, v (σ x) = v x)
    (hΦ : Function.Injective Φ) (hFil : Antitone Fil) (htop : ∃ a, Fil a = ⊤)
    (hbot : ∃ b, Fil b = ⊥) : TauCeti.RankDegree (stableSublattice Φ) ℚ where
  rank P := finrank L P.val
  degree P := stableDegree v Fil P
  rank_strictMono _ _ h := Submodule.finrank_lt_finrank_of_lt h
  rank_sup_add_rank_inf P Q := Submodule.finrank_sup_add_finrank_inf_eq P.val Q.val
  isSubmodular_neg_degree := (TauCeti.isSubmodular_def _).2 fun P Q ↦ by
    have := stableDegree_add_le hv hΦ hFil htop hbot (f := .id) (fun _ ↦ rfl)
      (fun i ↦ by simp) P Q
    simp only [Submodule.map_id, Submodule.comap_id, sup_comm Q.val] at this
    rw [← neg_add, ← neg_add, neg_le_neg_iff, add_comm (stableDegree v Fil (P ⊔ Q) : ℚ)]
    exact_mod_cast this

/-- **Weak admissibility can be tested on invariant subspaces.** Let `σ` be surjective and preserve
the valuation `v`, let `Φ` be injective, and let `S` be a set of endomorphisms of `N` which commute
with `Φ` and preserve the filtration `Fil` of `K ⊗ N`. If `t_H(N) = t_N(N)`, and if
`t_H(W) ≤ t_N(W)` for the `Φ`-stable subspaces `W` which are also stable under `S`, then `Fil` is
weakly admissible. -/
theorem isWeaklyAdmissible_of_forall_invariant [RingHomSurjective σ] (hv : ∀ x, v (σ x) = v x)
    (hΦ : Function.Injective Φ) (hFil : Antitone Fil) (htop : ∃ a, Fil a = ⊤)
    (hbot : ∃ b, Fil b = ⊥) (S : Set (N →ₗ[L] N)) (hS : ∀ f ∈ S, Function.Semiconj f Φ Φ)
    (hSFil : ∀ f ∈ S, ∀ i, Fil i ≤ (Fil i).comap (f.baseChange K))
    (h : TauCeti.hodgeNumber Fil = Φ.newtonNumber v)
    (hle : ∀ (W : Submodule L N) (hW : ∀ x ∈ W, Φ x ∈ W), (∀ f ∈ S, W ≤ W.comap f) →
      TauCeti.hodgeNumber (fun i ↦ (Fil i).comap (W.subtype.baseChange K)) ≤
        (Φ.restrict hW).newtonNumber v) :
    Φ.IsWeaklyAdmissible v Fil := by
  let D := stableRankDegree hv hΦ hFil htop hbot
  have hrank (P) : D.rank P = finrank L P.val := rfl
  have hD (P) : D.degree P = stableDegree v Fil P := rfl
  let z : stableSublattice Φ := ⟨⊥, fun x hx ↦ by simp_all⟩
  let t : stableSublattice Φ := ⟨⊤, fun x _ ↦ trivial⟩
  have hz : stableDegree v Fil z = 0 := by
    have : Subsingleton (K ⊗[L] (⊥ : Submodule L N)) := inferInstance
    simp [stableDegree, z, TauCeti.hodgeNumber_def, finrank_zero_of_subsingleton,
      newtonNumber_eq_neg_log hv _ (Basis.empty (ι := Empty) _)]
  refine ⟨h, fun W hW ↦ ?_⟩
  by_contra! hlt
  let w : stableSublattice Φ := ⟨W, hW⟩
  have hw : 0 < stableDegree v Fil w := sub_pos.2 hlt
  have hzw : z < w := lt_of_le_of_ne (bot_le (a := W)) fun h ↦ hw.ne (h ▸ hz.symm)
  obtain ⟨c, hc⟩ := D.exists_isMaxDestabilizing (b := t) (hzw.trans_le (le_top (a := W)))
  -- the maximal destabilizing subspace `c` is stable under `S`
  have hcS (f) (hf : f ∈ S) : c.val ≤ c.val.comap f := by
    have := hc.eq_of_rank_add_rank_eq
      (x := ⟨_, mem_inf_comap_of_semiconj (hS f hf) c.property c.property⟩)
      (y := ⟨_, mem_sup_map_of_semiconj (hS f hf) c.property c.property⟩)
      (bot_le (a := c.val ⊓ c.val.comap f)) (le_top (a := c.val ⊓ c.val.comap f))
      (bot_le (a := c.val ⊔ c.val.map f)) (le_top (a := c.val ⊔ c.val.map f))
      (by simpa only [hrank] using c.val.finrank_inf_comap_add_finrank_sup_map f c.val) (by
        simpa only [hD, ← Int.cast_add, Int.cast_le] using
          stableDegree_add_le hv hΦ hFil htop hbot (hS f hf) (hSFil f hf) c c)
    exact Submodule.map_le_iff_le_comap.1 (sup_eq_left.1 (congrArg Subtype.val this))
  -- its slope is at least that of `W`, so its degree is positive
  have hμ : 0 < D.slope z c := by
    refine lt_of_lt_of_le ?_ (hc.slope_le w hzw (le_top (a := W)))
    rw [D.slope_def]
    refine div_pos ?_ (D.cast_rank_sub_cast_rank_pos hzw)
    simpa [hD, hz] using hw
  have hc₀ := D.degree_sub_degree_eq_slope_mul hc.left_lt.le ▸
    mul_pos hμ (D.cast_rank_sub_cast_rank_pos hc.left_lt)
  have : 0 < stableDegree v Fil c := by simpa [hD, hz] using hc₀
  exact (sub_pos.1 this).not_ge (hle c.val c.property hcS)

end LinearMap
