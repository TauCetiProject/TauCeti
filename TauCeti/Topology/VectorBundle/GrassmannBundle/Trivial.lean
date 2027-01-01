/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.GrassmannBundle.Basic
import TauCeti.Topology.VectorBundle.Trivial

/-!
# The Grassmann bundle of a trivial bundle

For a complete real inner product space `F` the Grassmann bundle of the trivial bundle with fibre
`F` over `B` is the product `B × G(F, k)` with the product topology: the map `(b, P) ↦ (b, P)` is a
homeomorphism (`TauCeti.grassmannBundle.trivialHomeomorph`). With `B` an open subset of `F` this
identifies the `k`-varifolds of the Euclidean theory, which are measures on `B × G(F, k)`, with
measures on a Grassmann bundle.

## References

* L. Simon, *Lectures on Geometric Measure Theory*, Proceedings of the Centre for Mathematical
  Analysis, Australian National University 3, 1983, §38.
-/

public section

noncomputable section

open Bundle Topology

namespace TauCeti.grassmannBundle

variable (B F : Type*) [TopologicalSpace B] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [CompleteSpace F] (k : ℕ)

/-- **The Grassmann bundle of a trivial bundle is a product**: `(b, P) ↦ (b, P)` is a homeomorphism
from the Grassmann bundle of the trivial bundle with fibre `F` over `B` to `B × G(F, k)`. -/
def trivialHomeomorph :
    grassmannBundle F (Trivial B F) k ≃ₜ B × Euclidean.grassmannian ℝ F k where
  toFun p := (p.val.proj, ⟨p.val.snd, mem_grassmannBundle.1 p.property⟩)
  invFun q := ⟨⟨q.1, q.2.val⟩, mem_grassmannBundle.2 q.2.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by
    have hval : Continuous (Subtype.val : grassmannBundle F (Trivial B F) k →
      TotalSpace (F →L[ℝ] F) fun b ↦ Trivial B F b →L[ℝ] Trivial B F b) := continuous_subtypeVal
    refine ((FiberBundle.continuous_proj _ _).comp hval).prodMk
      (Continuous.subtype_mk (continuous_iff_continuousAt.2 fun p ↦ ?_) _)
    exact ((continuousAt_hom_bundle (σ := RingHom.id ℝ) _).1 hval.continuousAt).2.congr
      (.of_forall fun q ↦ Trivial.inCoordinates_trivial _ _ _ _ _)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_iff_continuousAt.2 fun q ↦ ?_) _
    refine (continuousAt_hom_bundle (σ := RingHom.id ℝ) _).2 ⟨continuous_fst.continuousAt, ?_⟩
    exact (continuous_subtypeVal.comp continuous_snd).continuousAt.congr
      (.of_forall fun q ↦ (Trivial.inCoordinates_trivial _ _ _ _ _).symm)

variable {B F k}

/-- The base point of the pair attached to a point of the Grassmann bundle of a trivial bundle. -/
@[simp]
theorem trivialHomeomorph_apply_fst (p : grassmannBundle F (Trivial B F) k) :
    (trivialHomeomorph B F k p).1 = proj p :=
  (proj_apply p).symm

/-- The projection of the pair attached to a point of the Grassmann bundle of a trivial bundle. -/
@[simp]
theorem coe_trivialHomeomorph_apply_snd (p : grassmannBundle F (Trivial B F) k) :
    ((trivialHomeomorph B F k p).2 : F →L[ℝ] F) = p.val.snd :=
  (rfl)

/-- The base point of the point of the Grassmann bundle attached to a pair. -/
@[simp]
theorem proj_trivialHomeomorph_symm (q : B × Euclidean.grassmannian ℝ F k) :
    proj ((trivialHomeomorph B F k).symm q) = q.1 :=
  proj_apply _

/-- The point of the Grassmann bundle of a trivial bundle attached to a pair. -/
@[simp]
theorem coe_trivialHomeomorph_symm_apply (q : B × Euclidean.grassmannian ℝ F k) :
    ((trivialHomeomorph B F k).symm q).val = ⟨q.1, q.2.val⟩ :=
  (rfl)

/-- A set of pairs and its preimage in the Grassmann bundle of the trivial bundle have the same base
points. -/
@[simp]
theorem image_proj_preimage_trivialHomeomorph (K : Set (B × Euclidean.grassmannian ℝ F k)) :
    proj '' (trivialHomeomorph B F k ⁻¹' K) = Prod.fst '' K := by
  have h : (proj : grassmannBundle F (Trivial B F) k → B) = Prod.fst ∘ trivialHomeomorph B F k :=
    funext fun p ↦ (trivialHomeomorph_apply_fst p).symm
  rw [h, Set.image_comp, (trivialHomeomorph B F k).surjective.image_preimage]

/-- The pairs with base point in `t` correspond to the points of the Grassmann bundle of the trivial
bundle over `t`. -/
@[simp]
theorem preimage_trivialHomeomorph_preimage_fst (t : Set B) :
    trivialHomeomorph B F k ⁻¹' (Prod.fst ⁻¹' t) = proj ⁻¹' t := by
  ext p
  simp only [Set.mem_preimage, trivialHomeomorph_apply_fst]

end TauCeti.grassmannBundle
