/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic

/-!
# Vector frames of lifts of the orthonormal frame bundle

Let `s` be a lift of the orthonormal frame bundle of `E → X` along `ρ : G →* GL(ℝⁿ)`
(`TauCeti.OrthonormalFrameLift`), with principal bundle `P`, and let `V` be a real inner product
space with an orthonormal basis `b` indexed by `Fin n`. A point `p` of `P` over `x` gives an
orthonormal frame `ℝⁿ ≃ E x` (`TauCeti.OrthonormalFrameLift.frameAt`), hence a linear isometry
`κ_p : E x ≃ V` (`TauCeti.OrthonormalFrameLift.vectorFrame`), sending a vector to the vector of `V`
whose coordinates in `b` are its coordinates in the frame of `p`.

Changing `p` by `g` transforms `κ_p` by `ρ g`, read on `V` through `b`
(`TauCeti.OrthonormalFrameLift.vectorFrame_smul`). The vector frames are natural: equivalences of
lifts and pullbacks keep them (`TauCeti.OrthonormalFrameLift.Equiv.vectorFrame_toEquiv`,
`TauCeti.OrthonormalFrameLift.vectorFrame_pullback`), and the transport of `s` along fibrewise
isometries `Φ x : E x ≃ E' x` precomposes them with `(Φ x)⁻¹`
(`TauCeti.OrthonormalFrameLift.vectorFrame_map`).

For Spin and `Spinᶜ` structures the vector frames define Clifford multiplication on the spinor
bundles, for a model Clifford module of a quadratic form on `V`.
-/

public section

noncomputable section

open Bundle MulOpposite

universe w

namespace TauCeti

namespace OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)]
  [∀ x, NormedAddCommGroup (E x)] [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The linear isometry `κ_p : E x ≃ V` given by a point `p` of the principal bundle over `x`:
the inverse of the frame of `E x` at `p` (`TauCeti.OrthonormalFrameLift.frameAt`), followed by
the isometry `ℝⁿ ≃ V` of the orthonormal basis `b`. -/
def vectorFrame (s : OrthonormalFrameLift F E n G ρ) (b : OrthonormalBasis (Fin n) ℝ V) {x : X}
    (p : s.P x) : E x ≃ₗᵢ[ℝ] V :=
  (s.frameAt p).symm.trans b.repr.symm

/-- `κ_p⁻¹` sends `v` to the frame of `E x` at `p` applied to the coordinates of `v` in `b`. -/
@[simp]
theorem vectorFrame_symm_apply (s : OrthonormalFrameLift F E n G ρ)
    (b : OrthonormalBasis (Fin n) ℝ V) {x : X} (p : s.P x) (v : V) :
    (s.vectorFrame b p).symm v = s.frameAt p (b.repr v) :=
  (rfl)

/-- `κ_p` is `b.repr.symm` applied to the coordinates of `v` in the frame `p`. -/
theorem vectorFrame_apply_eq_repr_symm (s : OrthonormalFrameLift F E n G ρ)
    (b : OrthonormalBasis (Fin n) ℝ V) {x : X} (p : s.P x) (v : E x) :
    s.vectorFrame b p v = b.repr.symm ((s.frameAt p).symm v) := by
  rw [vectorFrame, LinearIsometryEquiv.trans_apply]

variable {b : OrthonormalBasis (Fin n) ℝ V}

/-- The vector frame `κ_p` depends only on the frame of `E x` at `p`: points of the principal
bundles of two lifts, possibly along different homomorphisms, with the same frame have the same
vector frame. -/
theorem vectorFrame_eq_of_frameAt_eq {G' : Type*} [Group G'] [TopologicalSpace G']
    {ρ' : G' →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} {s : OrthonormalFrameLift F E n G ρ}
    {t : OrthonormalFrameLift F E n G' ρ'} {x : X} {p : s.P x} {q : t.P x}
    (h : s.frameAt p = t.frameAt q) : s.vectorFrame b p = t.vectorFrame b q := by
  rw [vectorFrame, vectorFrame, h]

/-- **Changing the frame transforms the vector frame by `ρ`**: `κ_p = ρ(g) κ_{p • g}`, where
`ρ(g)` acts on `V` through the coordinates of `b`. -/
theorem vectorFrame_smul (s : OrthonormalFrameLift F E n G ρ) {x : X} (p : s.P x) (g : G)
    (v : E x) :
    b.repr.symm (WithLp.toLp 2 (ρ g (b.repr (s.vectorFrame b (op g • p) v)).ofLp)) =
      s.vectorFrame b p v := by
  rw [vectorFrame_apply_eq_repr_symm, vectorFrame_apply_eq_repr_symm,
    LinearIsometryEquiv.apply_symm_apply, s.toLp_frameAt_smul_symm]

/-- An equivalence of lifts keeps the vector frames: `κ_{φ p} = κ_p`. -/
@[simp]
theorem Equiv.vectorFrame_toEquiv {s t : OrthonormalFrameLift F E n G ρ} (φ : s.Equiv t) {x : X}
    (p : s.P x) : t.vectorFrame b (φ.toEquiv x p) = s.vectorFrame b p :=
  vectorFrame_eq_of_frameAt_eq (φ.frameAt_toEquiv p)

/-- **The vector frames of a pullback**: the vector frame of a point `p` of the pulled-back
principal bundle over `y` is the vector frame of `p` as a point over `f y`, on the fibre
`(f *ᵖ E) y = E (f y)`. -/
@[simp]
theorem vectorFrame_pullback {Y : Type*} [TopologicalSpace Y] {K : Type*} [FunLike K Y X]
    [ContinuousMapClass K Y X] (s : OrthonormalFrameLift F E n G ρ) (f : K) {y : Y}
    (p : s.P (f y)) : (s.pullback f).vectorFrame b (x := y) p = s.vectorFrame b p := by
  simp only [vectorFrame, frameAt_pullback]
  -- The two sides differ only in the instances of the pullback fibre `(f *ᵖ E) y`.
  rfl

/-- **The vector frames of a transport**: transporting `s` along fibrewise isometries
`Φ x : E x ≃ E' x` (`TauCeti.OrthonormalFrameLift.map`) keeps its principal bundle and precomposes
each vector frame `κ_p` with `(Φ x)⁻¹`. -/
@[simp]
theorem vectorFrame_map {F' : Type*} {E' : X → Type w} [TopologicalSpace (TotalSpace F' E')]
    [∀ x, NormedAddCommGroup (E' x)] [∀ x, InnerProductSpace ℝ (E' x)]
    {Φ : ∀ x, E x ≃ₗᵢ[ℝ] E' x}
    {hΦ : Continuous fun v : TotalSpace F E ↦ (⟨v.proj, Φ v.proj v.snd⟩ : TotalSpace F' E')}
    (s : OrthonormalFrameLift F E n G ρ) {x : X} (p : s.P x) :
    (s.map Φ hΦ).vectorFrame b p = (Φ x).symm.trans (s.vectorFrame b p) := by
  simp only [vectorFrame, frameAt_map, LinearIsometryEquiv.symm_trans]
  exact (LinearIsometryEquiv.trans_assoc _ _ _).symm

end OrthonormalFrameLift

end TauCeti
