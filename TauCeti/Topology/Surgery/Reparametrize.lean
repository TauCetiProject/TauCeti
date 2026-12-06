/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.Surgery.Basic

/-!
# Reparameterizing a framed-sphere surgery

A bijection of the framed tube and a homeomorphism of the replacement piece, agreeing
through the same surjective map of their entire seam, reparameterize a surgery on its original
carrier. The tube boundary square already forces preservation of the open tube; this is not
an additional hypothesis. The exterior keeps every original ambient point, while the replacement
uses the prescribed whole-piece homeomorphism. This is a raw surgery record: continuity of the
reparameterized framing is not asserted. Arbitrary changes of framing need not extend
over the replacement and are not covered by this construction.
-/

public section

noncomputable section

open Set Metric TauCeti

variable {E F M : Type*} [SeminormedAddCommGroup E] [SeminormedAddCommGroup F]

namespace Function.Injective

section Tube

variable {T : (sphere (0 : E) 1 × closedBall (0 : F) 1) →
    (sphere (0 : E) 1 × closedBall (0 : F) 1)}
  {Q : (sphere (0 : E) 1 × sphere (0 : F) 1) →
    (sphere (0 : E) 1 × sphere (0 : F) 1)}
  (hTinj : Function.Injective T) (hQsurj : Function.Surjective Q)
  (hT : ∀ q, T (sphereBallBoundaryInclusion q) = sphereBallBoundaryInclusion (Q q))

include hTinj hQsurj hT

/-- An injective tube map with a surjective full boundary square preserves and reflects
unit norm. -/
theorem norm_snd_eq_one_iff_of_sphereBallBoundaryInclusion
    (p : sphere (0 : E) 1 × closedBall (0 : F) 1) :
    ‖((T p).2 : F)‖ = 1 ↔ ‖(p.2 : F)‖ = 1 := by
  constructor
  · intro hp
    let q : sphere (0 : E) 1 × sphere (0 : F) 1 :=
      ((T p).1, ⟨(T p).2, mem_sphere_zero_iff_norm.mpr hp⟩)
    have hq : sphereBallBoundaryInclusion q = T p :=
      sphereBallBoundaryInclusion_mk_of_norm_eq_one (T p) hp
    obtain ⟨q0, hq0⟩ := hQsurj q
    have he : sphereBallBoundaryInclusion q0 = p := hTinj <| by
      rw [hT, hq0, hq]
    rw [← he, coe_sphereBallBoundaryInclusion_snd]
    exact mem_sphere_zero_iff_norm.mp q0.2.property
  · intro hp
    let q : sphere (0 : E) 1 × sphere (0 : F) 1 :=
      (p.1, ⟨p.2, mem_sphere_zero_iff_norm.mpr hp⟩)
    have hq : sphereBallBoundaryInclusion q = p :=
      sphereBallBoundaryInclusion_mk_of_norm_eq_one p hp
    rw [← hq, hT, coe_sphereBallBoundaryInclusion_snd]
    exact mem_sphere_zero_iff_norm.mp (Q q).2.property

/-- The same full boundary square also preserves and reflects the open tube condition. -/
theorem norm_snd_lt_one_iff_of_sphereBallBoundaryInclusion
    (p : sphere (0 : E) 1 × closedBall (0 : F) 1) :
    ‖((T p).2 : F)‖ < 1 ↔ ‖(p.2 : F)‖ < 1 := by
  constructor
  · intro hp
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp p.2.property) with h | h
    · exact h
    · exact False.elim (hp.ne
        ((norm_snd_eq_one_iff_of_sphereBallBoundaryInclusion hTinj hQsurj hT p).mpr h))
  · intro hp
    rcases lt_or_eq_of_le (mem_closedBall_zero_iff.mp (T p).2.property) with h | h
    · exact h
    · exact False.elim (hp.ne
        ((norm_snd_eq_one_iff_of_sphereBallBoundaryInclusion hTinj hQsurj hT p).mp h))

end Tube

end Function.Injective

namespace Equiv

variable (T : (sphere (0 : E) 1 × closedBall (0 : F) 1) ≃
    (sphere (0 : E) 1 × closedBall (0 : F) 1))
  (Q : (sphere (0 : E) 1 × sphere (0 : F) 1) →
    (sphere (0 : E) 1 × sphere (0 : F) 1))
  (hQsurj : Function.Surjective Q)
  (hT : ∀ q, T (sphereBallBoundaryInclusion q) = sphereBallBoundaryInclusion (Q q))

include Q hQsurj hT

/-- Reparameterizing the tube through its full boundary square leaves its actual exterior fixed. -/
theorem sphereExterior_comp_of_sphereBallBoundaryInclusion
    (φ : sphere (0 : E) 1 × closedBall (0 : F) 1 → M) :
    sphereExterior (φ ∘ T) = sphereExterior φ := by
  ext x
  rw [mem_sphereExterior, mem_sphereExterior]
  apply not_congr
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨T p,
      (T.injective.norm_snd_lt_one_iff_of_sphereBallBoundaryInclusion hQsurj hT p).mpr hp, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨T.symm p, ?_, ?_⟩
    · exact
        (T.injective.norm_snd_lt_one_iff_of_sphereBallBoundaryInclusion hQsurj hT (T.symm p)).mp
          (by simpa only [mem_ofPred_eq, T.apply_symm_apply] using hp)
    · simp only [Function.comp_apply, T.apply_symm_apply]

end Equiv

namespace TauCeti

namespace SphereSurgery

variable [TopologicalSpace M]
  {φ : sphere (0 : E) 1 × closedBall (0 : F) 1 → M}
  {hφ : Function.Injective φ} {Y : Type*} [TopologicalSpace Y]

-- Equal exterior sets reindex subtype proofs without moving the ambient point.
private theorem setCongr_apply {s t : Set M} (h : s = t) (x : s) :
    Homeomorph.setCongr h x = ⟨x, h ▸ x.property⟩ := by
  -- The Homeomorph uses Set.equivOfEq as its underlying equivalence; expose that
  -- function to apply the named subtype-evaluation formula.
  change Set.equivOfEq h x = _
  exact Set.equivOfEq_apply h x

/-- Compatible tube and replacement reparameterizations give a surgery on the same carrier.
This uses equality of exterior sets, not equality of the framing maps: in general `φ ∘ T`
is not `φ`, so `congrFraming` cannot replace the reparameterization construction. -/
def reparametrize (S : SphereSurgery hφ Y)
    (T : (sphere (0 : E) 1 × closedBall (0 : F) 1) ≃
      (sphere (0 : E) 1 × closedBall (0 : F) 1))
    (R : (closedBall (0 : E) 1 × sphere (0 : F) 1) ≃ₜ
      (closedBall (0 : E) 1 × sphere (0 : F) 1))
    (Q : (sphere (0 : E) 1 × sphere (0 : F) 1) →
      (sphere (0 : E) 1 × sphere (0 : F) 1))
    (hQsurj : Function.Surjective Q)
    (hT : ∀ q, T (sphereBallBoundaryInclusion q) = sphereBallBoundaryInclusion (Q q))
    (hR : ∀ q, R (ballSphereBoundaryInclusion q) = ballSphereBoundaryInclusion (Q q)) :
    SphereSurgery (hφ.comp T.injective) Y where
  exteriorEmbedding := S.exteriorEmbedding ∘
    Homeomorph.setCongr (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion T Q hQsurj hT φ)
  isClosedEmbedding_exteriorEmbedding := S.isClosedEmbedding_exteriorEmbedding.comp
    (Homeomorph.setCongr
      (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion
        T Q hQsurj hT φ)).isClosedEmbedding
  ballSphereEmbedding := S.ballSphereEmbedding ∘ R
  isClosedEmbedding_ballSphereEmbedding := S.isClosedEmbedding_ballSphereEmbedding.comp
    R.isClosedEmbedding
  exteriorEmbedding_sphereExteriorBoundaryInclusion q := by
    have he : Homeomorph.setCongr
        (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion T Q hQsurj hT φ)
        (sphereExteriorBoundaryInclusion (hφ.comp T.injective) q) =
          sphereExteriorBoundaryInclusion hφ (Q q) := by
      rw [setCongr_apply]
      apply Subtype.ext
      rw [coe_sphereExteriorBoundaryInclusion_apply,
        coe_sphereExteriorBoundaryInclusion_apply, Function.comp_apply]
      exact congrArg φ (hT q)
    rw [Function.comp_apply, he, S.exteriorEmbedding_sphereExteriorBoundaryInclusion,
      Function.comp_apply, hR]
  range_union_range := by
    simp [Set.range_comp, S.range_union_range]
  range_inter_range_subset := by
    rintro y ⟨⟨x, hx⟩, ⟨p, hp⟩⟩
    obtain ⟨q, hq⟩ := S.range_inter_range_subset
      ⟨⟨Homeomorph.setCongr
        (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion
          T Q hQsurj hT φ) x, hx⟩, ⟨R p, hp⟩⟩
    obtain ⟨q0, hq0⟩ := hQsurj q
    refine ⟨q0, ?_⟩
    rw [Function.comp_apply, Function.comp_apply, hR, hq0]
    exact hq

section Evaluation

variable (S : SphereSurgery hφ Y)
  (T : (sphere (0 : E) 1 × closedBall (0 : F) 1) ≃
    (sphere (0 : E) 1 × closedBall (0 : F) 1))
  (R : (closedBall (0 : E) 1 × sphere (0 : F) 1) ≃ₜ
    (closedBall (0 : E) 1 × sphere (0 : F) 1))
  (Q : (sphere (0 : E) 1 × sphere (0 : F) 1) →
    (sphere (0 : E) 1 × sphere (0 : F) 1))
  (hQsurj : Function.Surjective Q)
  (hT : ∀ q, T (sphereBallBoundaryInclusion q) = sphereBallBoundaryInclusion (Q q))
  (hR : ∀ q, R (ballSphereBoundaryInclusion q) = ballSphereBoundaryInclusion (Q q))

/-- The exterior retains every ambient point under reparameterization. -/
@[simp]
theorem reparametrize_exteriorEmbedding (x : sphereExterior (φ ∘ T)) :
    (S.reparametrize T R Q hQsurj hT hR).exteriorEmbedding x =
      S.exteriorEmbedding ⟨x, (Set.ext_iff.mp
        (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion
          T Q hQsurj hT φ) (x : M)).mp x.property⟩ := by
  -- This record projection is the original embedding composed with the exterior
  -- set-congruence homeomorphism; expose it to use setCongr_apply.
  change S.exteriorEmbedding (Homeomorph.setCongr
    (Equiv.sphereExterior_comp_of_sphereBallBoundaryInclusion T Q hQsurj hT φ) x) = _
  rw [setCongr_apply]

/-- Every replacement point follows the prescribed whole-piece reparameterization. -/
@[simp]
theorem reparametrize_ballSphereEmbedding (p : closedBall (0 : E) 1 × sphere (0 : F) 1) :
    (S.reparametrize T R Q hQsurj hT hR).ballSphereEmbedding p =
      S.ballSphereEmbedding (R p) := (rfl)

end Evaluation

/-- Identity reparameterizations leave the entire surgery record unchanged. -/
@[simp]
theorem reparametrize_refl (S : SphereSurgery hφ Y) :
    S.reparametrize (Equiv.refl _) (Homeomorph.refl _) id
      (fun q ↦ ⟨q, rfl⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) = S := by
  ext x
  · calc
      _ = S.exteriorEmbedding ⟨x, x.property⟩ :=
        reparametrize_exteriorEmbedding S (Equiv.refl _) (Homeomorph.refl _) id
          (fun q ↦ ⟨q, rfl⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) x
      _ = _ := congrArg S.exteriorEmbedding (Subtype.ext rfl)
  · simpa only [Homeomorph.refl_apply, id] using
      reparametrize_ballSphereEmbedding S (Equiv.refl _) (Homeomorph.refl _) id
        (fun q ↦ ⟨q, rfl⟩) (fun _ ↦ rfl) (fun _ ↦ rfl) x

end SphereSurgery

end TauCeti
