/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.Differential
public import TauCeti.RepresentationTheory.WeilDeligne.GroupValued.Pure
import TauCeti.Algebra.AlgebraicGroup.Tangent.Lie.Adjoint.BasePoints

/-!
# The adjoint composite of a group-valued Weil–Deligne parameter

Let `(φ, N)` be a Weil–Deligne parameter with values in an affine group `G`
(`TauCeti.GroupWeilDeligneParameter`), with Lie algebra `𝔤`. Its composite with the adjoint
representation is the linear parameter `(𝔤, Ad ∘ φ, ad N)`. Here `𝔤` is the dual of the cotangent
space of `G` at the identity, with the adjoint comodule structure `Derivation.adjointComodule`, and
the tangent vector `N` is viewed in it through `Derivation.cotangentDualLieEquiv`.

The operator `N` is itself a vector of `𝔤`, on which `Ad ∘ φ` acts by the character
`w ↦ q ^ deg w`. Purity of the adjoint composite is weaker than purity of the parameter: it does not
see the centre of `G`. For `G = GL₁` the adjoint representation is trivial, so for `q ≥ 2` the
adjoint composite of every parameter is pure of weight `0`.

## Main definitions

* `TauCeti.GroupWeilDeligneParameter.adjointComp`: the composite with the adjoint representation.

## Main results

* `TauCeti.GroupWeilDeligneParameter.adjointComp_r_apply_symm_N`: `Ad(φ(w))` multiplies `N` by
  `q ^ deg w`.
* `TauCeti.GroupWeilDeligneParameter.isPure_adjointComp_conj_iff`: conjugation does not change the
  weights of the adjoint composite.
* `TauCeti.GroupWeilDeligneParameter.adjointComp_centralTwist`: a central twist does not change the
  adjoint composite.
* `TauCeti.GroupWeilDeligneParameter.IsPure.isPure_adjointComp`: the adjoint composite of a pure
  parameter is pure of weight `0`.

## References

* W. T. Gan, M. Harris, W. Sawin, *Local parameters of supercuspidal representations*, §3.1.
* J. S. Milne, *Algebraic Groups*, Cambridge University Press (2017), §10.d.
-/

public section

namespace TauCeti.GroupWeilDeligneParameter

open WithConv

universe u

attribute [local instance] Derivation.adjointComodule

variable {E H : Type u} {W : Type*} [Field E] [Group W] [TopologicalSpace W]
  [SeparatelyContinuousMul W] [CommRing H] [HopfAlgebra E H]
  [Module.Finite E (Bialgebra.CotangentSpace E H)] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-- The composite `Ad ∘ (φ, N) = (𝔤, Ad ∘ φ, ad N)` of a parameter with values in an affine group
with the adjoint representation, where the Lie algebra `𝔤` is the dual of the cotangent space at the
identity. -/
noncomputable def adjointComp (D : GroupWeilDeligneParameter E W H deg q) :
    WeilDeligneParameter E W (Module.Dual E (Bialgebra.CotangentSpace E H)) deg q :=
  D.algebraicComp _

variable (D : GroupWeilDeligneParameter E W H deg q)

/-- Unfolding lemma for `TauCeti.GroupWeilDeligneParameter.adjointComp`. -/
theorem adjointComp_def :
    D.adjointComp = D.algebraicComp (Module.Dual E (Bialgebra.CotangentSpace E H)) :=
  (rfl)

/-- An element `w` acts on the composite by `Ad(φ(w))`. For the action in terms of
`Derivation.adjointRepresentation`, see `Derivation.cotangentLinearEquiv_basePointsRepresentation`.
-/
@[simp]
theorem adjointComp_r_apply (w : W) :
    D.adjointComp.r w = Comodule.basePointsRepresentation (H := H)
      (Module.Dual E (Bialgebra.CotangentSpace E H)) (D.φ w) := by
  rw [adjointComp_def, algebraicComp_r]

/-- The monodromy of the composite is `ad N`. -/
@[simp]
theorem adjointComp_N_apply (x : Module.Dual E (Bialgebra.CotangentSpace E H)) :
    D.adjointComp.N x = ⁅Derivation.cotangentDualLieEquiv.symm D.N, x⁆ := by
  rw [adjointComp_def, algebraicComp_N, Derivation.differential_adjointComodule]

/-- The monodromy operator, as an element of the Lie algebra, is rescaled by `Ad ∘ φ`. -/
theorem adjointComp_r_apply_symm_N (w : W) :
    D.adjointComp.r w (Derivation.cotangentDualLieEquiv.symm D.N) =
      (q : E) ^ (deg w).toAdd • Derivation.cotangentDualLieEquiv.symm D.N := by
  rw [adjointComp_r_apply, Derivation.basePointsRepresentation_cotangentDualLieEquiv_symm,
    D.adDerivation_N, map_smul]

/-- The representation `Ad ∘ φ` depends only on `φ`. -/
theorem adjointComp_r_congr {D D' : GroupWeilDeligneParameter E W H deg q} (hφ : D'.φ = D.φ) :
    D'.adjointComp.r = D.adjointComp.r := by
  rw [adjointComp_def, adjointComp_def, algebraicComp_r_congr _ hφ]

/-- A central twist does not change the adjoint composite, since central points act trivially on
the Lie algebra. -/
@[simp]
theorem adjointComp_centralTwist (z : W →* HopfAlgebra.center E H E)
    (hz : IsOpen (z.ker : Set W)) : (D.centralTwist z hz).adjointComp = D.adjointComp :=
  WeilDeligneParameter.ext (MonoidHom.ext fun w ↦ by
    rw [adjointComp_r_apply, adjointComp_r_apply, centralTwist_φ, map_mul,
      Derivation.basePointsRepresentation_eq_one_of_isCentralPoint
        (HopfAlgebra.mem_center.1 (z w).property), one_mul]) <|
    LinearMap.ext fun x ↦ by rw [adjointComp_N_apply, adjointComp_N_apply, centralTwist_N]

/-- The composites of a parameter and of its conjugate with the adjoint representation are pure of
the same weights. -/
@[simp]
theorem isPure_adjointComp_conj_iff [Algebra ℚ E] (g : WithConv (H →ₐ[E] E)) {w : ℤ} :
    (D.conj g).adjointComp.IsPure w ↔ D.adjointComp.IsPure w := by
  rw [adjointComp_def, adjointComp_def, isPure_algebraicComp_conj_iff]

/-- The composite of a pure parameter with the adjoint representation is pure of weight `0`. -/
theorem IsPure.isPure_adjointComp [Algebra ℚ E] {D : GroupWeilDeligneParameter E W H deg q}
    (h : D.IsPure) : D.adjointComp.IsPure 0 :=
  h.isPure_algebraicComp _

/-- Finiteness of the inertia image passes to the composite with the adjoint representation. -/
theorem finite_image_adjointComp_r_ker {D : GroupWeilDeligneParameter E W H deg q}
    (hI : (D.φ '' (deg.ker : Set W)).Finite) :
    (D.adjointComp.r '' (deg.ker : Set W)).Finite := by
  rw [adjointComp_def]
  exact finite_image_algebraicComp_r_ker _ hI

end TauCeti.GroupWeilDeligneParameter
