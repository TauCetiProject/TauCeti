/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Homological.ContCohomology.FiveTerm
public import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Basic
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Character
import TauCeti.RepresentationTheory.Homological.ContCohomology.TrivialFp.Inflation
import TauCeti.Topology.Algebra.ContinuousMonoidHom.QuotientKerEquiv
import TauCeti.Topology.Algebra.Group.Profinite.ProP.FixedPoints
import TauCeti.Topology.Algebra.Group.Profinite.ProP.InvariantDual
import TauCeti.Topology.Algebra.Group.Profinite.ProP.LowerCentralSeries
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Surjective
import TauCeti.Topology.Algebra.Group.Profinite.ProP.Transgression

/-!
# The isomorphism criterion for pro-`p` groups

A continuous homomorphism `φ : G → H` of profinite pro-`p` groups is an isomorphism exactly when
`H¹(φ, 𝔽_p)` is bijective and `H²(φ, 𝔽_p)` is injective
(`TauCeti.IsProP.bijective_iff_bijective_cohomFpMap_one_and_injective_cohomFpMap_two`). This is
how a pro-`p` group is recognised from its low-degree cohomology, for instance to identify a
pro-`p` group with a free pro-`p` product or with a given presentation.

The proof has two halves.

* `H¹` detects surjectivity (`TauCeti.IsProP.surjective_iff_injective_cohomFpMap_one`):
  `H¹(-, 𝔽_p)` is the continuous `𝔽_p`-dual, and a continuous homomorphism into a pro-`p` group is
  surjective exactly when no nonzero continuous character of the target vanishes on its image.
* `H¹` of a normal subgroup detects triviality
  (`TauCeti.IsProP.subsingleton_H1ConjInvariants_iff_eq_bot`): for a closed normal subgroup `N` of a
  pro-`p` group `G`, the `G`-invariant part of `H¹(N, 𝔽_p)` is the continuous `𝔽_p`-dual of
  `N ⧸ Nᵖ[N, G]`, and it vanishes only for `N = 1`, by Nakayama's lemma for pro-`p` groups.

For surjective `φ` with kernel `N`, the five-term sequence of `1 → N → G → H → 1` with
coefficients `𝔽_p`,

```text
0 → H¹(H) → H¹(G) → H¹(N)^G → H²(H) → H²(G),
```

then gives `H¹(N, 𝔽_p)^G = 0` when `H¹(φ)` is surjective and `H²(φ)` is injective: the first makes
the transgression injective, the second makes it zero.

## Main results

* `TauCeti.IsProP.surjective_iff_injective_cohomFpMap_one`: a continuous homomorphism from a
  compact group to a pro-`p` group is surjective exactly when it is injective on `H¹(-, 𝔽_p)`.
* `TauCeti.IsProP.subsingleton_H1ConjInvariants_iff_eq_bot`: a closed normal subgroup `N` of a
  pro-`p` group `G` is trivial exactly when `H¹(N, 𝔽_p)^G` is.
* `TauCeti.IsProP.bijective_iff_bijective_cohomFpMap_one_and_injective_cohomFpMap_two`: the
  isomorphism criterion.

## References

* J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*, 2nd ed., (1.6.15).
* J.-P. Serre, *Galois Cohomology*, Chapter I, §4.2.
-/

public section

namespace TauCeti

open CategoryTheory ContCohomology

universe u

-- Several imported descriptions derive the additive group of `ZMod p`; the ring structure is the
-- one used by the trivial-coefficient representation and its linear cohomology.
attribute [local instance 2000] Ring.toAddCommGroup

variable {p : ℕ} [Fact p.Prime]

/-! ### Detecting surjectivity on `H¹` -/

section Surjective

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [CompactSpace H]
  [TotallyDisconnectedSpace H]

/-- **`H¹` detects surjectivity onto a pro-`p` group.** A continuous homomorphism `φ` from a compact
group to a profinite pro-`p` group is surjective exactly when the induced map
`H¹(H, 𝔽_p) → H¹(G, 𝔽_p)` is injective. -/
theorem IsProP.surjective_iff_injective_cohomFpMap_one (hH : IsProP p H) (φ : G →ₜ* H) :
    Function.Surjective φ ↔ Function.Injective (cohomFpMap p φ 1) := by
  -- Read through the identifications of `H¹` with continuous characters, the map is the
  -- transpose of `φ`.
  have h : ⇑(cohomFpMap p φ 1) = (cohomFpLinearEquivContinuousZModDual p G).symm ∘
      φ.continuousZModDualMap (n := p) ∘ cohomFpLinearEquivContinuousZModDual p H :=
    funext fun x ↦ (LinearEquiv.eq_symm_apply _).2
      (cohomFpLinearEquivContinuousZModDual_cohomFpMap p φ x)
  rw [hH.surjective_iff_injective_continuousZModDualMap φ, h]
  exact ⟨fun hi ↦ (cohomFpLinearEquivContinuousZModDual p G).symm.injective.comp
      (hi.comp (cohomFpLinearEquivContinuousZModDual p H).injective),
    fun hi ↦ (hi.of_comp.of_comp_right (cohomFpLinearEquivContinuousZModDual p H).surjective)⟩

end Surjective

/-! ### Detecting the trivial subgroup on `H¹` -/

section Kernel

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {N : Subgroup G} [N.Normal]
  [DistribMulAction G (ZMod p)] [ContinuousSMul G (ZMod p)]

/-- **A closed normal subgroup of a pro-`p` group is trivial exactly when it has no nonzero
invariant `𝔽_p`-characters.** For a closed normal subgroup `N` of a profinite pro-`p` group `G`,
the `G`-invariant part `H¹(N, 𝔽_p)^G` of `H¹(N, 𝔽_p)` vanishes exactly when `N = 1`. -/
theorem IsProP.subsingleton_H1ConjInvariants_iff_eq_bot (hG : IsProP p G)
    (hN : IsClosed (N : Set G)) :
    Subsingleton (H1ConjInvariants G (ZMod p) N) ↔ N = ⊥ := by
  have hpM : ∀ m : ZMod p, p • m = 0 := fun m ↦ by
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  -- `H¹(N, 𝔽_p)^G` is the continuous `𝔽_p`-dual of `Q = N ⧸ Nᵖ[N, G]`.
  let e := H1ConjInvariantsEquivOfSmulEqSelf (N := N) hG.smul_zmod_eq_self p hpM
  have : CompactSpace N := isCompact_iff_compactSpace.mp hN.isCompact
  have hQ : IsProP p (N ⧸ (pLowerCentralStep p N).subgroupOf N) :=
    (isPGroup_quotient_pLowerCentralStep_subgroupOf N).isProP
  constructor
  · intro hsub
    -- The dual of `Q` vanishes, so the trivial endomorphism of `Q` is surjective and `Q = 1`;
    -- that is, `N ≤ Nᵖ[N, G]`, and Nakayama's lemma gives `N = 1`.
    have hs : Function.Surjective (1 : (N ⧸ (pLowerCentralStep p N).subgroupOf N) →ₜ*
        (N ⧸ (pLowerCentralStep p N).subgroupOf N)) :=
      (hQ.surjective_iff_injective_continuousZModDualMap 1).2 fun x y _ ↦
        e.symm.injective (Subsingleton.elim _ _)
    refine hG.eq_bot_of_le_pLowerCentralStep Fact.out fun n hn ↦ ?_
    obtain ⟨q, hq⟩ := hs (⟨n, hn⟩ : N)
    rw [FunLike.coe_one, Pi.one_apply, eq_comm, QuotientGroup.eq_one_iff,
      Subgroup.mem_subgroupOf] at hq
    exact hq
  · rintro rfl
    -- The quotient of the trivial subgroup has no nontrivial characters.
    refine ⟨fun x y ↦ e.injective (Additive.toMul.injective (ContinuousMonoidHom.ext fun q ↦ ?_))⟩
    obtain ⟨⟨n, hn⟩, rfl⟩ := QuotientGroup.mk_surjective q
    obtain rfl : n = 1 := Subgroup.mem_bot.1 hn
    exact (map_one _).trans (map_one _).symm

end Kernel

/-! ### The isomorphism criterion -/

section Criterion

variable {G H : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]

omit [CompactSpace G] [TotallyDisconnectedSpace G] [CompactSpace H] [TotallyDisconnectedSpace H] in
/-- If `H¹(φ, 𝔽_p)` is surjective, every continuous `𝔽_p`-character of `G` factors through `φ`, so
the kernel of `φ` lies in the pro-`p` Frattini subgroup of `G`. -/
private theorem ker_le_proPFrattini_of_surjective_cohomFpMap_one {φ : G →ₜ* H}
    (h1 : Function.Surjective (cohomFpMap p φ 1)) :
    (φ : G →* H).ker ≤ proPFrattini p G := by
  refine φ.ker_le_proPFrattini_of_forall_exists_comp_eq fun ψ ↦ ?_
  obtain ⟨x, hx⟩ := h1 ((cohomFpLinearEquivContinuousZModDual p G).symm (Additive.ofMul ψ))
  refine ⟨Additive.toMul (cohomFpLinearEquivContinuousZModDual p H x), ?_⟩
  have := congrArg (cohomFpLinearEquivContinuousZModDual p G) hx
  rw [cohomFpLinearEquivContinuousZModDual_cohomFpMap, LinearEquiv.apply_symm_apply] at this
  rw [← ContinuousMonoidHom.toMul_continuousZModDualMap, this, toMul_ofMul]

omit [TotallyDisconnectedSpace G] [CompactSpace H] in
/-- For a surjective `φ` that is injective on `H²(-, 𝔽_p)`, explicit inflation from `G ⧸ ker φ` to
`G` is injective in degree two, for any trivial action of `G` on `𝔽_p`. -/
private theorem injective_explicitInfl2_ker [DistribMulAction G (ZMod p)]
    [ContinuousSMul G (ZMod p)] (htriv : ∀ (g : G) (m : ZMod p), g • m = m) {φ : G →ₜ* H}
    (hs : Function.Surjective φ) (h2 : Function.Injective (cohomFpMap p φ 2)) :
    Function.Injective (explicitInfl2 G (ZMod p) (φ : G →* H).ker) := by
  -- `φ` is the quotient map followed by the topological isomorphism `G ⧸ ker φ ≃ₜ* H`.
  let e := φ.quotientKerEquivOfSurjective hs
  have hφ : φ = (ContinuousMonoidHom.ofClass e).comp (QuotientTopGroup.mk _) :=
    ContinuousMonoidHom.ext fun g ↦ (φ.quotientKerEquivOfSurjective_apply_mk hs g).symm
  refine (injective_cohomFpMap_quotientMk_two_iff p G _ htriv).1 fun a b hab ↦ ?_
  rw [← (cohomFpLinearEquiv p e 2).symm_apply_apply a,
    ← (cohomFpLinearEquiv p e 2).symm_apply_apply b, cohomFpLinearEquiv_symm_apply,
    cohomFpLinearEquiv_symm_apply] at hab ⊢
  refine congrArg _ (h2 ?_)
  rw [congrArg (fun ψ : G →ₜ* H ↦ cohomFpMap p ψ 2) hφ, cohomFpMap_comp,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, hab]

/-- **The isomorphism criterion for pro-`p` groups.** A continuous homomorphism `φ : G → H` of
profinite pro-`p` groups is bijective, hence a topological isomorphism, exactly when
`H¹(φ, 𝔽_p) : H¹(H, 𝔽_p) → H¹(G, 𝔽_p)` is bijective and
`H²(φ, 𝔽_p) : H²(H, 𝔽_p) → H²(G, 𝔽_p)` is injective. -/
theorem IsProP.bijective_iff_bijective_cohomFpMap_one_and_injective_cohomFpMap_two
    (hG : IsProP p G) (hH : IsProP p H) (φ : G →ₜ* H) :
    Function.Bijective φ ↔
      Function.Bijective (cohomFpMap p φ 1) ∧ Function.Injective (cohomFpMap p φ 2) := by
  refine ⟨fun hφ ↦ ?_, fun ⟨h1, h2⟩ ↦ ?_⟩
  · -- A continuous bijection from a compact group to a Hausdorff group is a topological
    -- isomorphism, which induces bijections on cohomology.
    let e : G ≃ₜ* H :=
      { MulEquiv.ofBijective φ hφ with
        continuous_toFun := φ.continuous
        continuous_invFun :=
          (φ.continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective φ hφ)).symm.continuous }
    have he : ContinuousMonoidHom.ofClass e = φ := ContinuousMonoidHom.ext fun _ ↦ rfl
    have hmap (n : ℕ) : ⇑(cohomFpMap p φ n) = ⇑(cohomFpLinearEquiv p e n).symm :=
      funext fun x ↦ he ▸ (cohomFpLinearEquiv_symm_apply p e n x).symm
    rw [hmap, hmap]
    exact ⟨(cohomFpLinearEquiv p e 1).symm.bijective, (cohomFpLinearEquiv p e 2).symm.injective⟩
  have hs : Function.Surjective φ := (hH.surjective_iff_injective_cohomFpMap_one φ).2 h1.1
  refine ⟨(injective_iff_map_eq_one φ).2 fun g hg ↦ ?_, hs⟩
  -- The kernel `N` of `φ` is closed, normal and inside the Frattini subgroup of `G`.
  set N : Subgroup G := (φ : G →* H).ker
  have hNc : IsClosed (N : Set G) := by
    rw [MonoidHom.coe_ker]
    exact isClosed_singleton.preimage φ.continuous
  -- The explicit five-term sequence needs an action on `ZMod p`; the trivial one is installed.
  let := trivialZModAction p G
  have : ContinuousSMul G (ZMod p) := ⟨continuous_snd⟩
  have htriv : ∀ (g : G) (m : ZMod p), g • m = m := fun _ _ ↦ rfl
  -- Since `N ≤ Φ(G)` the transgression is injective, and since inflation is injective it is zero;
  -- so `H¹(N, 𝔽_p)^G` vanishes and `N = 1`.
  have htg := transgression_injective_of_le_proPFrattini hNc
    (ker_le_proPFrattini_of_surjective_cohomFpMap_one h1.2) htriv fun m ↦ by
      rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hinfl := injective_explicitInfl2_ker htriv hs h2
  have : Subsingleton (H1ConjInvariants G (ZMod p) N) := ⟨fun x y ↦ htg <| hinfl <| by
    rw [explicitInfl2_transgression, explicitInfl2_transgression]⟩
  have hbot := (hG.subsingleton_H1ConjInvariants_iff_eq_bot hNc).1 this
  exact Subgroup.mem_bot.1 (hbot ▸ (MonoidHom.mem_ker.2 hg : g ∈ N))

end Criterion

end TauCeti
