/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.GroupExtension.Pullback
public import TauCeti.Topology.Algebra.GroupExtension.Profinite
import TauCeti.Topology.Algebra.GroupExtension.Splitting

/-!
# Comparing a compact group extension with a pullback

Consider a map between group extensions over a homomorphism `q : G →* Q`. If the induced
map on kernels is an isomorphism, the source total group identifies with the fibre product
of `G` and the target total group over `Q`. For profinite groups this identification is a
homeomorphism. Every continuous lift of `q` to the target total group therefore comes from
a unique continuous splitting of the source extension. This gives the group-theoretic step in
restricting sections of the arithmetic fundamental group to a decomposition group.

## References

* L. A. Betts and J. Stix, *Galois sections and p-adic period mappings*, §1.
-/

public section

namespace GroupExtension

variable {N E Q N' E' G : Type*} [Group N] [Group E] [Group Q] [Group N'] [Group E'] [Group G]
  [TopologicalSpace G] [TopologicalSpace E] [TopologicalSpace E']
  [CompactSpace E'] [T2Space G] [T2Space E]
  (S : GroupExtension N E Q) (q : G →* Q) (T : GroupExtension N' E' G)
  (φ : E' →* E) (e : N' ≃* N) (hinl : φ.comp T.inl = S.inl.comp e.toMonoidHom)
  (hπ : S.rightHom.comp φ = q.comp T.rightHom) (hT : Continuous T.rightHom) (hφ : Continuous φ)

/-- The comparison with the pullback is a multiplicative homeomorphism if the source total
group is compact, the two factors are Hausdorff and both coordinate maps are continuous. -/
noncomputable def continuousMulEquivPullback : E' ≃ₜ* S.pullbackSubgroup q :=
  TauCeti.GroupExtension.continuousMulEquivOfEquiv (S.equivPullback q T φ e hinl hπ)
    (continuous_induced_rng.mpr (by
      simpa only [Function.comp_def, coe_equivPullback_apply] using hT.prodMk hφ))

/-- In product coordinates the homeomorphism sends `x` to `(T.rightHom x, φ x)`. -/
@[simp]
theorem coe_continuousMulEquivPullback_apply (x : E') :
    (S.continuousMulEquivPullback q T φ e hinl hπ hT hφ x : G × E) = (T.rightHom x, φ x) := by
  rw [continuousMulEquivPullback, TauCeti.GroupExtension.continuousMulEquivOfEquiv_apply,
    coe_equivPullback_apply]

include e hinl hπ hT hφ in
/-- Every continuous lift of the base map to the target total group comes from a unique
continuous splitting of the source extension. When `q` and a global splitting `s` are
continuous, the lift `s ∘ q` gives the restriction of `s`. -/
theorem existsUnique_continuous_splitting_of_lift (ℓ : G →ₜ* E)
    (hℓ : S.rightHom.comp ℓ.toMonoidHom = q) :
    ∃! s : T.Splitting, Continuous ⇑s ∧ ∀ g, φ (s g) = ℓ g := by
  let F := S.continuousMulEquivPullback q T φ e hinl hπ hT hφ
  let t := (S.pullbackSplittingEquiv q).symm ⟨ℓ.toMonoidHom, hℓ⟩
  have ht (g : G) : (t g : G × E) = (g, ℓ g) :=
    S.coe_pullbackSplittingEquiv_symm_apply q _ g
  have hcont : Continuous ⇑t := continuous_induced_rng.mpr (by
    simpa only [Function.comp_def, ht, id_eq] using (continuous_id.prodMk (map_continuous ℓ)))
  let f : G →ₜ* E' := ⟨F.symm.toMulEquiv.toMonoidHom.comp t.toMonoidHom,
    F.symm.continuous.comp hcont⟩
  have hcoords (g : G) : (T.rightHom (f g), φ (f g)) = (g, ℓ g) := calc
    _ = (F (F.symm (t g)) : G × E) := (S.coe_continuousMulEquivPullback_apply ..).symm
    _ = _ := by rw [F.apply_symm_apply, ht]
  obtain ⟨s, hs, hsf⟩ := T.exists_splitting_continuous_of_comp_eq_id f
    (MonoidHom.ext fun g ↦ congrArg Prod.fst (hcoords g))
  refine ⟨s, ⟨hs, fun g ↦ (congrArg φ (hsf g)).trans (congrArg Prod.snd (hcoords g))⟩, ?_⟩
  rintro u ⟨_, hu⟩
  apply DFunLike.ext _ _ fun g ↦ F.injective (Subtype.ext ?_)
  simp only [F, coe_continuousMulEquivPullback_apply, u.rightHom_splitting, hu, hsf, hcoords]

variable {S}

include hT hφ in
/-- In a compact-to-Hausdorff pullback comparison, a restricted splitting is continuous
exactly when the original splitting is continuous along the base map. -/
theorem Splitting.continuous_restrictOfPullback_iff (s : S.Splitting) :
    Continuous (s.restrictOfPullback q T φ e hinl hπ) ↔ Continuous (s ∘ q) := by
  constructor
  · intro h
    simpa [Function.comp_def] using hφ.comp h
  · intro h
    let ℓ : G →ₜ* E := ⟨s.toMonoidHom.comp q, h⟩
    obtain ⟨t, ⟨ht, htφ⟩, -⟩ := S.existsUnique_continuous_splitting_of_lift q T φ e hinl hπ hT hφ
      ℓ (by ext g; exact s.rightHom_splitting (q g))
    rwa [(s.restrictOfPullback_eq_iff q T φ e hinl hπ t).mpr htφ]

end GroupExtension
