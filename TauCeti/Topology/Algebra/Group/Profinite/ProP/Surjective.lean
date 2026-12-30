/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Algebra.Group.Profinite.ProP.Burnside
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.ContinuousDual
public import TauCeti.Topology.Algebra.Group.Profinite.ProP.PadicPow
import Mathlib.Topology.Separation.Connected

/-!
# Surjectivity detected by the Frattini quotient

A homomorphism into a profinite pro-`p` group has dense range exactly when its composites
with all index-`p` quotient maps are surjective. Equivalently, its composite with the
Frattini quotient map has dense range. Since every open normal subgroup of index `p` is the kernel
of a continuous `𝔽_p`-valued character, density is also detected by the transpose on continuous
`𝔽_p`-duals: a continuous homomorphism to a pro-`p` group has dense range exactly when every
nonzero character of the target stays nonzero on the source
(`IsProP.denseRange_iff_injective_continuousZModDualMap`). For continuous homomorphisms from
compact groups, the images are closed, so these criteria detect surjectivity itself
(`IsProP.surjective_iff_injective_continuousZModDualMap`).

These are the homomorphism forms of Burnside's basis theorem: they check surjectivity of a
map given on generators by checking its values modulo the Frattini subgroup. The source
need not be pro-`p`. The index-`p` and Frattini density criteria need no topology on the source;
the character density criterion needs a topology on the source and continuity of the
homomorphism, but no compactness of the source.

The same reduction shows that a topological generating family stays one when each member is
replaced by a conjugate of a `p`-adic power of it by a unit
(`IsProP.topologicalClosure_closure_range_eq_top_of_isConj_padicPow`): modulo the Frattini
subgroup conjugation is trivial, and a unit power generates the same closed subgroup as its base.
This is what makes a continuous endomorphism of a free pro-`p` group of finite rank that sends each
generator to a conjugate of a unit power of itself an automorphism.

## References

* L. Ribes and P. Zalesskii, *Profinite Groups*, Section 2.8.
-/

public section

namespace TauCeti

namespace IsProP

variable {p : ℕ} [hp : Fact p.Prime]
variable {G : Type*} [Group G]
variable {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [CompactSpace H] [TotallyDisconnectedSpace H]

/-- A homomorphism into a profinite pro-`p` group has dense range exactly when it surjects
onto every quotient of index `p`. No topology or continuity on the source is needed. -/
theorem denseRange_iff_surjective_quotient_index_eq (hH : IsProP p H) (f : G →* H) :
    DenseRange f ↔ ∀ U : OpenNormalSubgroup H, U.toSubgroup.index = p →
      Function.Surjective ((QuotientGroup.mk' U.toSubgroup).comp f) := by
  constructor
  · intro hd U _
    exact denseRange_discrete.mp <|
      (QuotientGroup.mk'_surjective U.toSubgroup).denseRange.comp hd
        QuotientGroup.continuous_mk
  · intro hs
    have htop : f.range.topologicalClosure = ⊤ := by
      apply hH.eq_top_of_forall_not_le_openNormalSubgroup_index_eq
        (Subgroup.isClosed_topologicalClosure _)
      intro U hU hle
      have hUtop : U.toSubgroup = ⊤ := by
        apply top_unique
        intro x _
        obtain ⟨g, hg⟩ := hs U hU ((QuotientGroup.mk' U.toSubgroup) x)
        have hfg : f g ∈ U.toSubgroup :=
          hle (Subgroup.le_topologicalClosure _ ⟨g, rfl⟩)
        apply (QuotientGroup.eq_one_iff x).mp
        exact hg.symm.trans ((QuotientGroup.eq_one_iff (f g)).mpr hfg)
      exact hp.out.ne_one (hU.symm.trans (Subgroup.index_eq_one.mpr hUtop))
    rw [denseRange_iff_closure_range, ← MonoidHom.coe_range,
      ← Subgroup.topologicalClosure_coe, htop, Subgroup.coe_top]

/-- A homomorphism into a profinite pro-`p` group has dense range exactly when its composite
with the Frattini quotient map has dense range. -/
theorem denseRange_iff_denseRange_frattiniQuotient (hH : IsProP p H) (f : G →* H) :
    DenseRange f ↔ DenseRange ((QuotientGroup.mk' (proPFrattini p H)).comp f) := by
  have h := topologicallyGenerates_iff_frattiniQuotient hH (Set.range f)
  rw [← MonoidHom.coe_range, ← Subgroup.coe_map, MonoidHom.map_range,
    Subgroup.closure_eq, Subgroup.closure_eq] at h
  simpa only [← SetLike.coe_set_eq, Subgroup.topologicalClosure_coe,
    Subgroup.coe_top, MonoidHom.coe_range, ← denseRange_iff_closure_range] using h

/-- **Density detected by continuous `𝔽_p`-valued characters.** A continuous homomorphism `f`
into a profinite pro-`p` group `H` has dense range exactly when its transpose on continuous
`𝔽_p`-duals is injective, that is, when no nonzero continuous character `H → 𝔽_p` vanishes on the
image of `f`. No compactness of the source is needed. -/
theorem denseRange_iff_injective_continuousZModDualMap [TopologicalSpace G] (hH : IsProP p H)
    (f : G →ₜ* H) :
    DenseRange f ↔ Function.Injective (f.continuousZModDualMap (n := p)) := by
  -- Two continuous characters agreeing on a dense subset agree.
  refine ⟨fun hd χ ψ h ↦ Additive.toMul.injective <| DFunLike.coe_injective <|
    hd.equalizer χ.toMul.continuous ψ.toMul.continuous <|
      funext fun g ↦ by simpa using DFunLike.congr_fun (congrArg Additive.toMul h) g,
    fun hf ↦ ?_⟩
  have htop : f.toMonoidHom.range.topologicalClosure = ⊤ :=
    hH.eq_top_of_forall_not_le_openNormalSubgroup_index_eq
      (Subgroup.isClosed_topologicalClosure _) fun U hU hle ↦ hp.out.ne_one ?_
  · simpa only [denseRange_iff_closure_range, ← SetLike.coe_set_eq, Subgroup.topologicalClosure_coe,
      Subgroup.coe_top, MonoidHom.coe_range, MonoidHom.coe_ofClass,
      ContinuousMonoidHom.coe_toMonoidHom] using htop
  -- `U` is the kernel of a character `χ`; if the image of `f` lies in `U`, then `χ ∘ f` is trivial,
  -- so injectivity of the transpose makes `χ` trivial and `U` everything.
  obtain ⟨χ, hχ⟩ := exists_continuousMonoidHom_ker_eq hU
  have hχ1 : χ = 1 := Additive.ofMul.injective <| hf <| Additive.toMul.injective <|
    ContinuousMonoidHom.ext fun g ↦ by
      rw [ContinuousMonoidHom.toMul_continuousZModDualMap_apply,
        ContinuousMonoidHom.toMul_continuousZModDualMap_apply, toMul_ofMul, toMul_ofMul]
      simpa using (hχ ▸ hle (Subgroup.le_topologicalClosure _ ⟨g, rfl⟩) : f g ∈ χ.ker)
  rw [← hU, ← hχ, hχ1]
  exact Subgroup.index_eq_one.2 (MonoidHom.ker_one)

variable [TopologicalSpace G] [CompactSpace G]

/-- **Burnside's surjectivity criterion.** A continuous homomorphism from a compact group
to a profinite pro-`p` group is surjective exactly when its composites with all index-`p`
quotient maps are surjective. -/
theorem surjective_iff_surjective_quotient_index_eq (hH : IsProP p H) (f : G →* H)
    (hf : Continuous f) :
    Function.Surjective f ↔ ∀ U : OpenNormalSubgroup H, U.toSubgroup.index = p →
      Function.Surjective ((QuotientGroup.mk' U.toSubgroup).comp f) := by
  rw [← hH.denseRange_iff_surjective_quotient_index_eq f, denseRange_iff_closure_range,
    hf.isClosedMap.isClosed_range.closure_eq, Set.range_eq_univ]

/-- A continuous homomorphism from a compact group to a profinite pro-`p` group is
surjective exactly when its composite with the Frattini quotient map is surjective. -/
theorem surjective_iff_surjective_frattiniQuotient (hH : IsProP p H) (f : G →* H)
    (hf : Continuous f) :
    Function.Surjective f ↔
      Function.Surjective ((QuotientGroup.mk' (proPFrattini p H)).comp f) := by
  have h := hH.denseRange_iff_denseRange_frattiniQuotient f
  have hfq : Continuous ((QuotientGroup.mk' (proPFrattini p H)).comp f) :=
    QuotientGroup.continuous_mk.comp hf
  simpa only [denseRange_iff_closure_range, hf.isClosedMap.isClosed_range.closure_eq,
    hfq.isClosedMap.isClosed_range.closure_eq,
    Set.range_eq_univ] using h

/-- **Surjectivity detected by continuous `𝔽_p`-valued characters.** A continuous homomorphism
`f` from a compact group to a profinite pro-`p` group `H` is surjective exactly when its transpose
on continuous `𝔽_p`-duals is injective, that is, when no nonzero continuous character
`H → 𝔽_p` vanishes on the image of `f`. -/
theorem surjective_iff_injective_continuousZModDualMap (hH : IsProP p H) (f : G →ₜ* H) :
    Function.Surjective f ↔ Function.Injective (f.continuousZModDualMap (n := p)) := by
  rw [← hH.denseRange_iff_injective_continuousZModDualMap f, denseRange_iff_closure_range,
    (map_continuous f).isClosedMap.isClosed_range.closure_eq, Set.range_eq_univ]

/-- **Conjugates of unit powers of topological generators generate.** If `x` topologically
generates a profinite pro-`p` group `H` and each `y i` is conjugate to the `p`-adic power of `x i`
by a unit `u i`, then `y` topologically generates `H`. -/
theorem topologicalClosure_closure_range_eq_top_of_isConj_padicPow (hH : IsProP p H)
    {ι : Type*} {x y : ι → H} (hx : (Subgroup.closure (Set.range x)).topologicalClosure = ⊤)
    (u : ι → ℤ_[p]ˣ) (h : ∀ i, IsConj (hH.padicPow (x i) (u i)) (y i)) :
    (Subgroup.closure (Set.range y)).topologicalClosure = ⊤ := by
  let q := QuotientGroup.mk' (proPFrattini p H)
  have hQ : IsProP p (H ⧸ proPFrattini p H) := hH.quotient _
  rw [topologicallyGenerates_iff_frattiniQuotient hH] at hx ⊢
  refine top_unique (hx ▸ Subgroup.topologicalClosure_minimal _ ?_
    (Subgroup.isClosed_topologicalClosure _))
  rw [Subgroup.closure_le, ← Set.range_comp]
  rintro _ ⟨i, rfl⟩
  -- In the abelian Frattini quotient, the class of `y i` is the unit power of the class of `x i`.
  have hyi : q (y i) = hQ.padicPow (q (x i)) (u i) :=
    (isConj_iff_eq.mp (q.map_isConj (h i))).symm.trans (hH.mk_padicPow_quotient _ (x i) (u i))
  have hmem : q (x i) ∈ (Subgroup.closure {q (y i)}).topologicalClosure := by
    have : q (x i) ∈ closedZpowers (q (y i)) := by
      rw [hyi, hQ.closedZpowers_padicPow]
      exact mem_closedZpowers _
    simpa only [closedZpowers_def, Subgroup.zpowers_eq_closure] using this
  refine Subgroup.topologicalClosure_mono (Subgroup.closure_mono ?_) hmem
  rw [Set.singleton_subset_iff, ← Set.range_comp]
  exact ⟨i, rfl⟩

end IsProP

end TauCeti
