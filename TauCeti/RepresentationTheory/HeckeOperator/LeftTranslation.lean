/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.FunLeft
public import TauCeti.RepresentationTheory.HeckeOperator.Pullback

/-!
# Left-translation Hecke operators: right invariance and pullback

Two unconditional compatibility lemmas for Hecke operators acting via the left-translation
representation `Representation.funLeft (Representation.trivial A G' A) G'`:

* `Representation.heckeOperator_funLeft_apply_mul_right_of_rightInvariant`: a left-translation
  Hecke operator preserves invariance under right translation by a fixed element `m : G'`.
* `Representation.heckeOperator_funLeft_apply_comp_eq_comp_heckeOperator`: for `F` fixed by
  `a'(K')`, `f` right `K'`-invariant, `φ` meeting every left coset of `K'`, and
  `(a' (φ h))⁻¹ * bc (a h)` fixing `F`, applying the local left-translation Hecke operator on `G`
  to `F ∘ bc` equals pulling back the global Hecke operator on `G'` along `bc`.

## Provenance

Adapted from `grh-lean` (https://github.com/lsernau/grh-lean, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`, Apache 2.0, Copyright 2026 Anthropic, PBC), file
`src/Lib/GaloisRep/BaseChange/StepMatchingPairs.lean` (`New.heckeSplit_comp_baseChangeGf` and
`New.isHeckeStableAt_biInvariantPairs`).
-/

public section

open Function Set

namespace Representation

variable {A G G' H H' : Type*} [CommSemiring A] [Group G] [Group G'] [Group H] [Group H']

/-- A left-translation Hecke operator along `a' : H' →* G'` preserves invariance under right
translation by any fixed `m : G'`, unconditionally. -/
theorem heckeOperator_funLeft_apply_mul_right_of_rightInvariant (a' : H' →* G')
    {K' : Subgroup H'} {f : H' → A} {F : G' → A} {m : G'}
    (hF : ∀ g : G', F (g * m) = F g) (g : G') :
    heckeOperator ((funLeft (trivial A G' A) G').comp a') K' f F (g * m) =
      heckeOperator ((funLeft (trivial A G' A) G').comp a') K' f F g := by
  let R : (G' → A) →ₗ[A] (G' → A) := LinearMap.funLeft A A (· * m)
  have hcomm :
      heckeOperator ((funLeft (trivial A G' A) G').comp a') K' f F =
        R (heckeOperator ((funLeft (trivial A G' A) G').comp a') K' f F) :=
    heckeOperator_apply_eq_map_of_equiv (_root_.Equiv.refl (H' ⧸ K')) R (fun _ ↦ rfl) fun q ↦ by
      ext y
      simp only [R, LinearMap.funLeft_apply, MonoidHom.comp_apply, funLeft_apply,
        trivial_apply, smul_eq_mul, _root_.Equiv.refl_apply, ← mul_assoc, hF]
  exact (congrFun hcomm g).symm

/-- For `F : G' → A` fixed by `a'(K')`, `f : H' → A` right `K'`-invariant, `φ : H →* H'` meeting
every left coset of `K'`, and `(a' (φ h))⁻¹ * bc (a h)` fixing `F` for all `h : H`, applying the
left-translation Hecke operator of `f ∘ φ` along `a : H →* G` to `F ∘ bc` equals pulling back the
left-translation Hecke operator of `f` along `a' : H' →* G'` along `bc : G →* G'`,
unconditionally. -/
theorem heckeOperator_funLeft_apply_comp_eq_comp_heckeOperator (bc : G →* G') (a : H →* G)
    (a' : H' →* G') (φ : H →* H') {K' : Subgroup H'} {f : H' → A}
    (hφ : Surjective fun h : H ↦ (φ h : H' ⧸ K')) (hf : ∀ g, ∀ k ∈ K', f (g * k) = f g)
    {F : G' → A}
    (hFK : F ∈ weightSpace (((funLeft (trivial A G' A) G').comp a').comp K'.subtype) 1)
    (hfix : ∀ h : H, funLeft (trivial A G' A) G' ((a' (φ h))⁻¹ * bc (a h)) F = F) :
    heckeOperator ((funLeft (trivial A G A) G).comp a) (K'.comap φ) (f ∘ φ) (F ∘ bc) =
      (heckeOperator ((funLeft (trivial A G' A) G').comp a') K' f F) ∘ bc := by
  let P : (G' → A) →ₗ[A] (G → A) := LinearMap.funLeft A A bc
  have hP :
      P (heckeOperator (((funLeft (trivial A G' A) G').comp bc).comp a)
          (K'.comap φ) (f ∘ φ) F) =
        heckeOperator ((funLeft (trivial A G A) G).comp a) (K'.comap φ) (f ∘ φ) (P F) := by
    by_cases hf_fin : (support fun q : H ⧸ K'.comap φ ↦ (f ∘ φ) q.out).Finite
    · exact heckeOperator_apply_map hf_fin P (fun h _ x ↦ by
        ext g
        simp only [P, LinearMap.funLeft_apply, MonoidHom.comp_apply, funLeft_apply,
          trivial_apply, smul_eq_mul, map_mul, map_inv]) F
    · have hL : heckeOperator (((funLeft (trivial A G' A) G').comp bc).comp a)
          (K'.comap φ) (f ∘ φ) = 0 := by
        rw [heckeOperator_def, finsum_of_infinite_support]
        refine fun hfin ↦ hf_fin (hfin.subset fun q hq h0 ↦ hq ?_)
        simpa [LinearMap.smul_apply, funLeft_apply] using
          congrFun (LinearMap.congr_fun h0 (fun _ ↦ 1)) (1 : G')
      have hR : heckeOperator ((funLeft (trivial A G A) G).comp a) (K'.comap φ) (f ∘ φ) = 0 := by
        rw [heckeOperator_def, finsum_of_infinite_support]
        refine fun hfin ↦ hf_fin (hfin.subset fun q hq h0 ↦ hq ?_)
        simpa [LinearMap.smul_apply, funLeft_apply] using
          congrFun (LinearMap.congr_fun h0 (fun _ ↦ 1)) (1 : G)
      simp [hL, hR]
  exact hP.symm.trans (congrArg P
    (heckeOperator_comp_apply_of_apply_inv_mul (funLeft (trivial A G' A) G') bc a a' φ
      hφ hf hFK hfix))

end Representation
