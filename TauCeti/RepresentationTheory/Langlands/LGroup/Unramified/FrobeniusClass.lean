/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.GroupTheory.CrossedCocycle.Splitting
public import TauCeti.RepresentationTheory.Langlands.LGroup.JordanDecomposition.ConjClass
public import TauCeti.RepresentationTheory.Langlands.LGroup.JordanDecomposition.GeneralLinear
public import TauCeti.RepresentationTheory.Langlands.LGroup.Unipotent
import TauCeti.GroupTheory.CrossedCocycle.Inflation

/-!
# Semisimple classes of parameters and Frobenius classes

Let a group `W` act on an affine group `G` through a finite quotient, and let `η : Γ → W` be a
homomorphism of groups. A homomorphism `Γ → G(K) ⋊ W` over `W` is given by a crossed cocycle `b`, as
`γ ↦ (b γ, η γ)`. For a perfect field `K`, this file defines the semisimple class of `b` at `γ`, the
class of the semisimple part of `(b γ, η γ)` under conjugation by `G(K)`.

The main example is a parameter that is unramified at a place `v`. Then `Γ` is the Weil group of the
local field at `v`, and `W` is its quotient by the inertia group, on which the crossed cocycle is
trivial. For a lift `γ` of Frobenius the semisimple class does not depend on the lift. It is the
semisimple class of the parameter at `v`, and lies in the coset of Frobenius in `G(K) ⋊ W`. The
value of a parameter at Frobenius need not be semisimple, so the semisimple part has to be taken.
For example, if `W` acts trivially on `GL₂` and `ν` is a homomorphism from `W` to the additive group
of `K`, then the value of the parameter `w ↦ (!![1, ν w; 0, 1], w)` is semisimple only if `ν w = 0`
(`TauCeti.Langlands.LGroup.isSemisimple_unipotentCocycle_iff`).

## Main definitions

* `TauCeti.CrossedCocycle.semisimpleClass`: the semisimple class of a crossed cocycle at an element.

## Main results

* `TauCeti.CrossedCocycle.semisimpleClass_eq_of_map_eq`: if `b` is trivial on the kernel of `η`,
  then the semisimple class at `γ` depends only on `η γ`. So the class at Frobenius does not depend
  on the lift.
* `TauCeti.CrossedCocycle.semisimpleClass_smul`: equivalent parameters have the same classes.
* `TauCeti.CrossedCocycle.semisimpleClass_conj`: the class at a conjugate element. This describes
  how the Frobenius class at a place changes with the choice of the embedding of algebraic closures.
* `TauCeti.CrossedCocycle.semisimpleClass_map_mapValue`: compatibility with a change of the
  coefficient field, which need not be continuous.
* `TauCeti.CrossedCocycle.semisimpleClass_eq_semisimpleClass_iff_charpoly`: for `GL_n` with trivial
  action of `W`, the class is determined by the characteristic polynomial and the image in `W`.
* `TauCeti.CrossedCocycle.semisimpleClass_eq_mk_inr`: if `b γ` is unipotent and fixed by `η γ`, and
  `η γ` acts on `G` with order nonzero in `K`, then the semisimple class at `γ` is that of the
  trivial parameter.
* `TauCeti.CrossedCocycle.semisimpleClass_unipotentCocycle`: if `W` acts trivially on `G`, then a
  parameter that factors through a homomorphism `𝔾ₐ → G` has the semisimple classes of the trivial
  parameter.

## References

* A. Borel, *Automorphic L-functions*, §8.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.Langlands

namespace TauCeti.CrossedCocycle

universe u

variable {k : Type u} [Field k] {H : _root_.CommHopfAlgCat.{u} k} {W Γ : Type*} [Group W] [Group Γ]
  {σ : W →* Aut H} [Finite σ.range] {η : Γ →* W} {K : Type u} [Field K] [Algebra k K]
  [PerfectField K]

/-- **The semisimple class of a parameter at an element.** For a crossed cocycle `b` of `Γ`, where
`Γ` acts on `G(K)` through `η : Γ → W`, this is the class of the semisimple part of the element
`(b γ, η γ)` of the L-group `G(K) ⋊ W`. If `γ` is a lift of Frobenius at a place at which the
parameter given by `b` is unramified, then it is the semisimple class of the parameter at this
place. -/
def semisimpleClass (b : CrossedCocycle ((pointsAction σ K).comp η)) (γ : Γ) :
    LGroup.ConjClass σ K :=
  LGroup.ConjClass.semisimplePart (.mk (b.toSemidirectHom γ))

variable (b : CrossedCocycle ((pointsAction σ K).comp η))

/-- The semisimple class is the semisimple part of the class of the value of the parameter. -/
theorem semisimpleClass_def (γ : Γ) :
    b.semisimpleClass γ = LGroup.ConjClass.semisimplePart (.mk (b.toSemidirectHom γ)) :=
  (rfl)

/-- The semisimple class at `γ` lies over the image of `γ` in `W`. -/
@[simp]
theorem right_semisimpleClass (γ : Γ) : (b.semisimpleClass γ).right = η γ := by
  simp [semisimpleClass_def]

/-- The semisimple class at `γ` is semisimple exactly when `η γ` acts on `G` with order nonzero in
`K`. -/
theorem isSemisimple_semisimpleClass_iff {γ : Γ} :
    (b.semisimpleClass γ).IsSemisimple ↔ (orderOf (σ (η γ)) : K) ≠ 0 := by
  rw [semisimpleClass_def, LGroup.ConjClass.isSemisimple_semisimplePart_iff,
    InlConjClasses.right_mk, right_toSemidirectHom]

/-- The semisimple class is semisimple, if the order of `σ(W)` is nonzero in `K`, for example in
characteristic zero. -/
@[simp]
theorem isSemisimple_semisimpleClass [NeZero (Nat.card σ.range : K)] (γ : Γ) :
    (b.semisimpleClass γ).IsSemisimple :=
  LGroup.ConjClass.isSemisimple_semisimplePart _

/-- If the value of the parameter at `γ` is semisimple, then the semisimple class at `γ` is the
class of this value. -/
theorem semisimpleClass_eq_mk {γ : Γ}
    (h : LGroup.IsSemisimple (b.toSemidirectHom γ : LGroup σ K)) :
    b.semisimpleClass γ = .mk (b.toSemidirectHom γ) :=
  (LGroup.ConjClass.isSemisimple_mk.mpr h).semisimplePart_eq_self

/-- The semisimple class of the trivial parameter at `γ` is the class of `(1, η γ)`. -/
@[simp]
theorem semisimpleClass_one (γ : Γ) :
    (1 : CrossedCocycle ((pointsAction σ K).comp η)).semisimpleClass γ = .mk (inr (η γ)) := by
  rw [semisimpleClass_def, toSemidirectHom_one, MonoidHom.comp_apply,
    LGroup.ConjClass.semisimplePart_mk, LGroup.semisimplePart_inr]

/-- **Unipotent values.** If the value `b γ` is a unipotent point of `G` that is fixed by `η γ`, and
`η γ` acts on `G` with order nonzero in `K`, then the semisimple class at `γ` is the class of
`(1, η γ)`, which is the class of the trivial parameter. -/
theorem semisimpleClass_eq_mk_inr {γ : Γ} (hn : (orderOf (σ (η γ)) : K) ≠ 0)
    (hγ : pointsAction σ K (η γ) (b γ) = b γ) (hu : HopfAlgebra.IsUnipotentPoint (b γ)) :
    b.semisimpleClass γ = .mk (inr (η γ)) := by
  rw [semisimpleClass_def, LGroup.ConjClass.semisimplePart_mk, toSemidirectHom_apply,
    LGroup.semisimplePart_of_pointsAction_eq_self (x := ⟨b γ, η γ⟩) hn hγ,
    HopfAlgebra.Point.semisimplePart_eq_one_of_isUnipotent k H K hu, mk_eq_inl_mul_inr,
    _root_.map_one, one_mul]

/-- **Equivalent parameters have the same semisimple classes.** -/
@[simp]
theorem semisimpleClass_smul (g : WithConv (H →ₐ[k] K)) :
    (g • b).semisimpleClass = b.semisimpleClass :=
  funext fun γ ↦ by
    rw [semisimpleClass_def, toSemidirectHom_smul, InlConjClasses.mk_conj_inl, semisimpleClass_def]

/-- **The Frobenius class does not depend on the lift of Frobenius.** If the crossed cocycle is
trivial on the kernel of `η`, then its semisimple class at `γ` depends only on the image of `γ` in
`W`. For a parameter that is unramified at a place, `η` is the quotient map of the local Weil group
by the inertia group. -/
theorem semisimpleClass_eq_of_map_eq {b : CrossedCocycle ((pointsAction σ K).comp η)}
    (hb : ∀ γ ∈ η.ker, b γ = 1) {γ δ : Γ} (h : η γ = η δ) :
    b.semisimpleClass γ = b.semisimpleClass δ := by
  have hd := apply_mul_of_mem hb γ ((MonoidHom.eq_iff η).mp h.symm)
  rw [mul_inv_cancel_left] at hd
  rw [semisimpleClass_def, semisimpleClass_def, toSemidirectHom_apply, toSemidirectHom_apply, hd, h]

/-- The semisimple classes of the restriction of a parameter along `f`, for example of a global
parameter along a local Weil map. -/
@[simp]
theorem semisimpleClass_comap {Δ : Type*} [Group Δ] (f : Δ →* Γ) (δ : Δ) :
    semisimpleClass (η := η.comp f) (b.comap f) δ = b.semisimpleClass (f δ) := by
  rw [semisimpleClass_def, toSemidirectHom_comap, MonoidHom.comp_apply, semisimpleClass_def]

/-- **The semisimple class at a conjugate element** is obtained by conjugation by an element of `W`.
For a global parameter, this describes how the class at a place changes if the embedding of
algebraic closures, and with it the local Weil map, is replaced by a conjugate. -/
theorem semisimpleClass_conj (γ δ : Γ) :
    b.semisimpleClass (δ * γ * δ⁻¹) =
      InlConjClasses.map (MulAut.conj (inr (η δ) : LGroup σ K)).toMonoidHom (fun _ ↦ by simp)
        (b.semisimpleClass γ) := by
  rw [semisimpleClass_def, semisimpleClass_def, LGroup.ConjClass.semisimplePart_mk,
    LGroup.ConjClass.semisimplePart_mk, InlConjClasses.map_mk, map_mul, map_mul, map_inv,
    LGroup.semisimplePart_conj, MulEquiv.coe_toMonoidHom, MulAut.conj_apply,
    ← InlConjClasses.mk_conj_inl (b δ) (inr (η δ) * _ * _), toSemidirectHom_apply b δ,
    mk_eq_inl_mul_inr]
  simp only [mul_inv_rev, mul_assoc]

/-- **Change of coefficients.** The semisimple classes of the parameter that is obtained by applying
a homomorphism `f : K → L` of coefficient fields are the images of the semisimple classes. The
homomorphism can be an isomorphism from an algebraic closure of `ℚ_ℓ` to `ℂ`. The new parameter is
then in general not continuous, but its semisimple classes are defined. -/
@[simp]
theorem semisimpleClass_map_mapValue {L : Type u} [Field L] [Algebra k L] [PerfectField L]
    (f : K →ₐ[k] L) (γ : Γ) :
    semisimpleClass (σ := σ) (η := η) (b.map (α' := (pointsAction σ L).comp η) (AlgHom.mapValue f)
        fun γ ↦ mapValue_pointsAction σ f (η γ)) γ =
      InlConjClasses.map (LGroup.mapValue σ f) (fun _ ↦ by simp) (b.semisimpleClass γ) := by
  rw [semisimpleClass_def, semisimpleClass_def, ← LGroup.ConjClass.semisimplePart_mapValue,
    InlConjClasses.map_mk]
  exact congrArg (fun x ↦ LGroup.ConjClass.semisimplePart (.mk x))
    (SemidirectProduct.ext (by simp) (by simp))

section GeneralLinear

variable {n : ℕ} {σ : W →* Aut (GeneralLinear.coordinateHopfAlgebra k n)} [Finite σ.range]
  (hσ : σ = 1) {b b' : CrossedCocycle ((pointsAction σ K).comp η)} {γ γ' : Γ}

/-- **Semisimple classes of parameters for `GL_n`.** If `W` acts trivially on `GL_n`, then the
semisimple class at an element is determined by the image in `W` and the characteristic polynomial.
-/
theorem semisimpleClass_eq_semisimpleClass_iff_charpoly :
    b.semisimpleClass γ = b'.semisimpleClass γ' ↔
      (LGroup.toGeneralLinear hσ (b.toSemidirectHom γ) : Matrix (Fin n) (Fin n) K).charpoly =
        (LGroup.toGeneralLinear hσ (b'.toSemidirectHom γ') : Matrix (Fin n) (Fin n) K).charpoly ∧
      η γ = η γ' := by
  rw [semisimpleClass_def, semisimpleClass_def,
    LGroup.ConjClass.semisimplePart_mk_eq_semisimplePart_mk_iff hσ, right_toSemidirectHom,
    right_toSemidirectHom]

end GeneralLinear

/-- **Unipotent parameters.** Let `W` act trivially on `G`, let `𝔾ₐ → G` be a homomorphism and let
`ν` be a homomorphism from `W` to the additive group of `K`. The semisimple classes of the parameter
`W → K → G(K)` are those of the trivial parameter. For `G = GL₂` and the upper triangular root
group this is the parameter `w ↦ (!![1, ν w; 0, 1], w)`. -/
theorem semisimpleClass_unipotentCocycle (hσ : σ = 1)
    (φ : H ⟶ AdditiveGroup.coordinateHopfAlgebra k) (ν : W →* Multiplicative K) (w : W) :
    semisimpleClass (σ := σ) (η := .id W) (LGroup.unipotentCocycle hσ φ ν) w = .mk (inr w) :=
  semisimpleClass_eq_mk_inr (η := .id W) _ (by simp [hσ]) (by simp [hσ])
    (LGroup.isUnipotentPoint_unipotentCocycle hσ φ ν w)

end TauCeti.CrossedCocycle
