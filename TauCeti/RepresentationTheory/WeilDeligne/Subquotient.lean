/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.Module.Filtration.Basic
public import TauCeti.RepresentationTheory.WeilDeligne.Operations

import Mathlib.RingTheory.Nilpotent.Lemmas

/-!
# Subobjects, quotients and graded pieces of Weil–Deligne parameters

Let `D = (V, r, N)` be a raw Weil–Deligne parameter (`TauCeti.WeilDeligneParameter`) of a
topological group `W`, and `p` a subspace of `V` stable under the Weil action `r` and the monodromy
`N`. Then `r` and `N` restrict to `p` and descend to `V ⧸ p`, giving the subobject
`TauCeti.WeilDeligneParameter.subrepresentation` and the quotient
`TauCeti.WeilDeligneParameter.quotient`. For an increasing filtration
`Fil : ℤ → Submodule E V` by stable subspaces, the graded pieces
`Fil i ⧸ Fil (i - 1)` (`TauCeti.GradedPiece`) are parameters as well
(`TauCeti.WeilDeligneParameter.gradedPiece`), on which `r(w)` and `N` act by the induced maps
`TauCeti.GradedPiece.map`.

The example to have in mind is the restriction to a decomposition group of a global Galois
representation with a weight filtration: the filtration is stable under the local Weil group and
its monodromy, and its graded pieces are the local parameters of the pure constituents.

## Main definitions

* `TauCeti.WeilDeligneParameter.subrepresentation`, with the inclusion
  `TauCeti.WeilDeligneParameter.Hom.subtype`.
* `TauCeti.WeilDeligneParameter.quotient`, with the projection
  `TauCeti.WeilDeligneParameter.Hom.mkQ`.
* `TauCeti.WeilDeligneParameter.gradedPiece`: the graded pieces of a stable filtration.
* `TauCeti.WeilDeligneParameter.isoGradedPiece`: a filtration that jumps from `0` to `V` at the step
  `i` has graded piece `D` in degree `i`.

## References

* P. Deligne, *Les constantes des équations fonctionnelles des fonctions L*, in *Modular functions
  of one variable II*, Lecture Notes in Math. 349 (1973), §8.4.
-/

public section

noncomputable section

namespace TauCeti.WeilDeligneParameter

variable {E W V : Type*} [Field E] [Group W] [TopologicalSpace W] [SeparatelyContinuousMul W]
  [AddCommGroup V] [Module E V] {deg : W →* Multiplicative ℤ} {q : ℕ}

/-! ### Subobjects -/

section Sub

variable (D : WeilDeligneParameter E W V deg q) (p : Submodule E V)
  (hr : ∀ w, p ≤ p.comap (D.r w)) (hN : p ≤ p.comap D.N)

/-- The restriction of a Weil–Deligne parameter to a subspace stable under the Weil action and the
monodromy. -/
def subrepresentation : WeilDeligneParameter E W p deg q where
  r := D.r.subrepresentation p hr
  isOpen_ker := Subgroup.isOpen_mono (fun w hw ↦ MonoidHom.mem_ker.2 <| LinearMap.ext fun x ↦
    Subtype.ext <| by simp [MonoidHom.mem_ker.1 hw]) D.isOpen_ker
  N := D.N.restrict hN
  isNilpotent_N := Module.End.isNilpotent.restrict hN D.isNilpotent_N
  conj_N w := LinearMap.ext fun x ↦ Subtype.ext <| by simpa using D.r_apply_N_apply_r_inv_apply w x

@[simp]
theorem subrepresentation_r : (D.subrepresentation p hr hN).r = D.r.subrepresentation p hr :=
  (rfl)

@[simp]
theorem subrepresentation_N : (D.subrepresentation p hr hN).N = D.N.restrict hN :=
  (rfl)

/-- The inclusion of a stable subspace, as a morphism of parameters. -/
def Hom.subtype : Hom (D.subrepresentation p hr hN) D where
  toLinearMap := p.subtype
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp
  comp_N := LinearMap.ext fun _ ↦ by simp

@[simp]
theorem Hom.subtype_apply (x : p) : Hom.subtype D p hr hN x = x :=
  (rfl)

end Sub

/-! ### Quotients -/

section Quotient

variable (D : WeilDeligneParameter E W V deg q) (p : Submodule E V)
  (hr : ∀ w, p ≤ p.comap (D.r w)) (hN : p ≤ p.comap D.N)

/-- The quotient of a Weil–Deligne parameter by a subspace stable under the Weil action and the
monodromy. -/
def quotient : WeilDeligneParameter E W (V ⧸ p) deg q where
  r := D.r.quotient p hr
  isOpen_ker := Subgroup.isOpen_mono (fun w hw ↦ MonoidHom.mem_ker.2 <|
    Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [MonoidHom.mem_ker.1 hw])
    D.isOpen_ker
  N := p.mapQ p D.N hN
  isNilpotent_N := Module.End.IsNilpotent.mapQ hN D.isNilpotent_N
  conj_N w := Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
    simpa using congrArg p.mkQ (D.r_apply_N_apply_r_inv_apply w x)

@[simp]
theorem quotient_r : (D.quotient p hr hN).r = D.r.quotient p hr :=
  (rfl)

@[simp]
theorem quotient_N : (D.quotient p hr hN).N = p.mapQ p D.N hN :=
  (rfl)

/-- The projection onto the quotient by a stable subspace, as a morphism of parameters. -/
def Hom.mkQ : Hom D (D.quotient p hr hN) where
  toLinearMap := p.mkQ
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp
  comp_N := LinearMap.ext fun _ ↦ by simp

@[simp]
theorem Hom.mkQ_apply (x : V) : Hom.mkQ D p hr hN x = Submodule.Quotient.mk x :=
  (rfl)

end Quotient

/-! ### Graded pieces -/

section GradedPiece

variable (D : WeilDeligneParameter E W V deg q) (Fil : ℤ → Submodule E V)
  (hr : ∀ w i, Fil i ≤ (Fil i).comap (D.r w)) (hN : ∀ i, Fil i ≤ (Fil i).comap D.N) (i : ℤ)

/-- The graded piece `Fil i ⧸ Fil (i - 1)` of a Weil–Deligne parameter along a filtration by
subspaces stable under the Weil action and the monodromy. -/
def gradedPiece : WeilDeligneParameter E W (GradedPiece Fil i) deg q :=
  (D.subrepresentation (Fil i) (fun w ↦ hr w i) (hN i)).quotient
    ((Fil (i - 1)).comap (Fil i).subtype) (fun w _ hx ↦ hr w (i - 1) hx) (fun _ hx ↦ hN (i - 1) hx)

/-- The Weil group acts on a graded piece by the induced maps. -/
@[simp]
theorem gradedPiece_r_apply (w : W) :
    (D.gradedPiece Fil hr hN i).r w = GradedPiece.map (D.r w) (hr w) i :=
  -- After `simp`, both sides are the class of `r(w) x`, with two proofs that it lies in `Fil i`.
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [gradedPiece]; rfl

/-- The monodromy of a graded piece is the induced map. -/
@[simp]
theorem gradedPiece_N : (D.gradedPiece Fil hr hN i).N = GradedPiece.map D.N hN i :=
  -- As in `gradedPiece_r_apply`, both sides are the class of `N x`.
  Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by simp [gradedPiece]; rfl

variable {Fil i}

/-- If a stable filtration is everything at the step `i`, a parameter maps onto its graded piece of
degree `i`. -/
def Hom.toGradedPiece (h : Fil i = ⊤) : Hom D (D.gradedPiece Fil hr hN i) where
  toLinearMap := ((Fil (i - 1)).comap (Fil i).subtype).mkQ ∘ₗ
    LinearMap.id.codRestrict (Fil i) fun _ ↦ h ▸ Submodule.mem_top
  -- After `simp`, both sides are the class of the same vector of `V`, seen in `Fil i`.
  isIntertwining' _ := LinearMap.ext fun _ ↦ by simp; rfl
  comp_N := LinearMap.ext fun _ ↦ by simp; rfl

/-- The map onto the graded piece sends a vector to its class. -/
@[simp]
theorem Hom.toGradedPiece_apply (h : Fil i = ⊤) (v : V) :
    Hom.toGradedPiece D hr hN h v = Submodule.Quotient.mk ⟨v, h ▸ Submodule.mem_top⟩ :=
  (rfl)

/-- If a stable filtration jumps from `0` to `V` at the step `i`, the map onto the graded piece of
degree `i` is bijective. -/
theorem Hom.toGradedPiece_bijective (h₀ : Fil (i - 1) = ⊥) (h₁ : Fil i = ⊤) :
    Function.Bijective (Hom.toGradedPiece D hr hN h₁) := by
  refine ⟨(injective_iff_map_eq_zero _).2 fun x hx ↦ ?_, fun z ↦ ?_⟩
  · rwa [Hom.toGradedPiece_apply, Submodule.Subquotient.mk_eq_zero_iff, h₀,
      Submodule.mem_bot] at hx
  · induction z using Submodule.Quotient.induction_on with | _ y
    exact ⟨y, Hom.toGradedPiece_apply D hr hN h₁ y⟩

/-- If a stable filtration jumps from `0` to `V` at the step `i`, the graded piece of degree `i` of
a parameter `D` on `V` is `D` itself. -/
def isoGradedPiece (h₀ : Fil (i - 1) = ⊥) (h₁ : Fil i = ⊤) :
    Iso D (D.gradedPiece Fil hr hN i) :=
  .ofBijective (Hom.toGradedPiece D hr hN h₁) (Hom.toGradedPiece_bijective D hr hN h₀ h₁)

/-- The isomorphism `isoGradedPiece` sends a vector to its class. -/
@[simp]
theorem isoGradedPiece_apply (h₀ : Fil (i - 1) = ⊥) (h₁ : Fil i = ⊤) (v : V) :
    D.isoGradedPiece hr hN h₀ h₁ v = Submodule.Quotient.mk ⟨v, h₁ ▸ Submodule.mem_top⟩ := by
  rw [isoGradedPiece, Iso.coe_ofBijective, Hom.toGradedPiece_apply]

end GradedPiece

end TauCeti.WeilDeligneParameter
