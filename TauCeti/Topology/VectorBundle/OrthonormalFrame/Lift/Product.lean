/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Topology.VectorBundle.OrthonormalFrame.Lift.Basic

/-!
# Lifts of orthonormal frame bundles pulled back to a product

Let `s` and `t` be lifts of the orthonormal frame bundle of a vector bundle `E → X`. The slice
`X × {t₀}` of a product `X × T` maps identically to `X`, so an equivalence between the pullbacks of
`s` and `t` along the projection `X × T → X` restricts over the slice to an equivalence of `s` and
`t` (`TauCeti.OrthonormalFrameLift.Equiv.ofPullbackFst`). For `T` nonempty, two lifts are
therefore equivalent exactly when their pullbacks to `X × T` are
(`TauCeti.OrthonormalFrameLift.nonempty_equiv_pullback_fst_iff`).

## Main definitions

* `TauCeti.OrthonormalFrameLift.Equiv.ofPullbackFst`: the restriction to a slice of an equivalence
  of lifts pulled back to a product.
-/

public section

noncomputable section

open Bundle

universe w

namespace TauCeti.OrthonormalFrameLift

variable {X : Type*} [TopologicalSpace X] {F : Type*} {E : X → Type w}
  [TopologicalSpace (TotalSpace F E)] [∀ x, NormedAddCommGroup (E x)]
  [∀ x, InnerProductSpace ℝ (E x)] {n : ℕ}
  {G : Type*} [Group G] [TopologicalSpace G] {ρ : G →* (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)}
  {T : Type*} [TopologicalSpace T] {s t : OrthonormalFrameLift F E n G ρ}

/-- The inclusion of the slice over `X × {t₀}` into the pullback of a lift to `X × T` is
continuous. -/
private theorem continuous_slice (s : OrthonormalFrameLift F E n G ρ) (t₀ : T) :
    Continuous fun p : TotalSpace G s.P ↦
      (⟨(p.proj, t₀), p.snd⟩ : TotalSpace G ((ContinuousMap.fst : C(X × T, X)) *ᵖ s.P)) :=
  Pullback.continuous_iff.2
    ⟨(FiberBundle.continuous_proj G s.P).prodMk continuous_const, continuous_id⟩

/-- The **restriction to a slice** `X × {t₀}` of an equivalence between the pullbacks of the lifts
`s` and `t` along the projection `X × T → X`, as an equivalence between `s` and `t`. -/
def Equiv.ofPullbackFst (t₀ : T)
    (φ : (s.pullback (ContinuousMap.fst : C(X × T, X))).Equiv (t.pullback ContinuousMap.fst)) :
    s.Equiv t where
  toEquiv x := φ.toEquiv (x, t₀)
  continuous_toFun := (Pullback.continuous_lift G t.P _).comp <|
    φ.continuous_toFun.comp (s.continuous_slice t₀)
  continuous_invFun := (Pullback.continuous_lift G s.P _).comp <|
    φ.continuous_invFun.comp (t.continuous_slice t₀)
  map_smul x := φ.map_smul (x, t₀)
  toFrame_map x p := by
    have h := φ.frameAt_toEquiv (x := (x, t₀)) p
    rw [toFrame_mk, toFrame_mk]
    exact congrArg (OrthonormalFrameBundle.mk x)
      ((t.frameAt_pullback ContinuousMap.fst (y := (x, t₀)) _).symm.trans
        (h.trans (s.frameAt_pullback ContinuousMap.fst (y := (x, t₀)) p)))

/-- The restriction to the slice `X × {t₀}` is the given equivalence at the points `(x, t₀)`. -/
@[simp]
theorem Equiv.ofPullbackFst_toEquiv (t₀ : T)
    (φ : (s.pullback (ContinuousMap.fst : C(X × T, X))).Equiv (t.pullback ContinuousMap.fst))
    (x : X) : (φ.ofPullbackFst t₀).toEquiv x = φ.toEquiv (x, t₀) :=
  (rfl)

/-- Restricting the pullback of an equivalence to a slice gives back the equivalence. -/
@[simp]
theorem Equiv.ofPullbackFst_pullback (t₀ : T) (φ : s.Equiv t) :
    (φ.pullback (ContinuousMap.fst : C(X × T, X))).ofPullbackFst t₀ = φ :=
  Equiv.ext fun x p ↦ by
    rw [ofPullbackFst_toEquiv, Equiv.pullback_toEquiv]
    rfl

variable (T) in
/-- **Lifts are equivalent when their pullbacks to a product are**, for a nonempty second
factor. -/
theorem nonempty_equiv_pullback_fst_iff [Nonempty T] :
    Nonempty ((s.pullback (ContinuousMap.fst : C(X × T, X))).Equiv
        (t.pullback ContinuousMap.fst)) ↔ Nonempty (s.Equiv t) :=
  ⟨fun ⟨φ⟩ ↦ ⟨φ.ofPullbackFst (Classical.arbitrary T)⟩, fun ⟨φ⟩ ↦ ⟨φ.pullback _⟩⟩

end TauCeti.OrthonormalFrameLift
