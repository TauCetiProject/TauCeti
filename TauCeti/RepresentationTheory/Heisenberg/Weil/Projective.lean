/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Heisenberg.StoneVonNeumann
public import TauCeti.RepresentationTheory.Heisenberg.Schroedinger.Finite
public import TauCeti.RepresentationTheory.ProjectiveRepresentation.Twist
import TauCeti.RepresentationTheory.Irreducible
import TauCeti.RepresentationTheory.Subrepresentation

/-!
# The finite projective Weil action

An irreducible representation of a finite Heisenberg group with a fixed nontrivial central
character is equivalent to every symplectic twist of itself. Choosing these equivalences gives
implementing operators with Egorov covariance and a normalized factor set. The choice is unique
up to scalars, and changing it changes the factor set by a coboundary.

`LinearMap.BilinForm.IsAlt.exists_isProjectiveRep_heisenberg` gives this action on any irreducible
model. `LinearMap.exists_isProjectiveRep_schroedinger` applies it to the explicit finite
Schrödinger model of a perfect pairing. The lift is constructed by
`TauCeti.exists_isProjectiveRep_of_nonempty_equiv`; normalized scalar changes and their
coboundaries use `TauCeti.IsProjectiveRep.rescale`. No determinant normalization is chosen.

## References

* M. Neuhauser, *An explicit construction of the metaplectic representation over a finite field*,
  J. Lie Theory 12 (2002), 15–30, §4.
* A. Weil, *Sur certains groupes d'opérateurs unitaires*, Acta Math. 111 (1964), I.§10.
-/

public section

noncomputable section

open Multiplicative Representation TauCeti
open LinearMap (BilinForm isometryGroup)
open LinearMap.BilinForm

attribute [local instance] trivialMulDistribMulAction

namespace LinearMap.BilinForm.IsAlt

variable {k V K E : Type*} [Field k] [AddCommGroup V] [Module k V]
  [Finite k] [Finite V] [Field K] [CharZero K] [AddCommGroup E] [Module K E]
  {ω : BilinForm k V} {ψ : AddChar k K}

/-- Every symplectic twist of an irreducible finite Heisenberg representation with nontrivial
central character is equivalent to the original representation. -/
theorem heisenberg_nonempty_equiv_comp (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0)
    (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1)
    (ρ : Representation K ω.Heisenberg E) [ρ.IsIrreducible]
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ)
    (g : isometryGroup ω) :
    Nonempty (ρ.Equiv (ρ.comp (ω.heisenbergAction g).toMonoidHom)) := by
  have : Representation.IsIrreducible (ρ.comp (ω.heisenbergAction g).toMonoidHom) :=
    ((ω.heisenbergAction g).isIrreducible_comp_equiv_iff ρ).mpr inferInstance
  exact hω.heisenberg_nonempty_equiv h2 hsep hψ ρ _ hρ fun t ξ ↦ by
    simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      heisenbergAction_inl] using hρ t ξ

/-- **The finite projective Weil action.** The symplectic group acts projectively on every
irreducible finite Heisenberg model with nontrivial central character. The operators implement
the action `(t, v) ↦ (t, g v)` and send the identity to the identity. -/
theorem exists_isProjectiveRep_heisenberg [IsAlgClosed K]
    (hω : ω.IsAlt) (h2 : (2 : k) ≠ 0) (hsep : ω.SeparatingLeft) (hψ : ψ ≠ 1)
    (ρ : Representation K ω.Heisenberg E) [ρ.IsIrreducible]
    (hρ : ∀ (t : k) (ξ : E), ρ (FactorSet.inl _ (ofAdd t)) ξ = ψ t • ξ) :
    ∃ (A : isometryGroup ω → E ≃ₗ[K] E) (α : isometryGroup ω → isometryGroup ω → Kˣ),
      IsProjectiveRep A α ∧ ∀ g h ξ, A g (ρ h ξ) = ρ (ω.heisenbergAction g h) (A g ξ) := by
  have : FiniteDimensional K E :=
    (inferInstance : ρ.IsIrreducible).finiteDimensional_of_finite_range (Set.finite_range ρ)
  refine exists_isProjectiveRep_of_nonempty_equiv (ρ := ρ) ?_
    (hω.heisenberg_nonempty_equiv_comp h2 hsep hψ ρ hρ)
  intro f hf
  obtain ⟨c, hc⟩ := IsIrreducible.exists_forall_apply_eq_smul (ρ := ρ) f
    (fun h ξ ↦ LinearMap.congr_fun (hf h).eq ξ)
  exact ⟨c, LinearMap.ext fun ξ ↦ by simpa using hc ξ⟩

end LinearMap.BilinForm.IsAlt

namespace LinearMap

variable {k X Y K : Type*} [Field k] [AddCommGroup X] [Module k X]
  [AddCommGroup Y] [Module k Y] [Finite k] [Finite X] [Field K] [CharZero K] [IsAlgClosed K]
  (B : X →ₗ[k] Y →ₗ[k] k) [B.IsPerfPair] (ψ : AddChar k K) [Invertible (2 : k)]

/-- **The finite projective Weil action on the Schrödinger model.** For a perfect pairing over a
finite field of characteristic different from two, the symplectic group of its skew form acts
projectively on `X → K`. The covariance formula uses coefficient-first Heisenberg coordinates.
The additive character need only be nontrivial, including over nonprime finite fields. -/
theorem exists_isProjectiveRep_schroedinger (hψ : ψ ≠ 1) :
    ∃ (A : isometryGroup (B.polarizedForm - B.polarizedForm.flip) → (X → K) ≃ₗ[K] (X → K))
      (α : isometryGroup (B.polarizedForm - B.polarizedForm.flip) →
        isometryGroup (B.polarizedForm - B.polarizedForm.flip) → Kˣ),
      IsProjectiveRep A α ∧ ∀ g p f,
        A g (B.schroedinger ψ K p f) = B.schroedinger ψ K
          ⟨p.left, ofAdd ((g : (X × Y) ≃ₗ[k] (X × Y)) p.right.toAdd)⟩ (A g f) := by
  let ω : BilinForm k (X × Y) := B.polarizedForm - B.polarizedForm.flip
  have hsep : ω.SeparatingLeft := by
    intro v hv
    have hx : v.1 = 0 := (inferInstance : B.IsPerfPair).separatingLeft _ fun y ↦ by
      simpa [ω] using hv (0, y)
    have hy : v.2 = 0 := (inferInstance : B.IsPerfPair).separatingRight _ fun x ↦ by
      simpa [ω] using hv (x, 0)
    exact Prod.ext hx hy
  let e : Y ≃ X :=
    (B.flip.toPerfPair.trans (Module.Free.chooseBasis k X).toDualEquiv.symm).toEquiv
  have : Finite Y := Finite.of_equiv X e.symm
  -- Present the Schrödinger model, stated for `⅟2 • ω`, as a model of `H(V)`, built on `2⁻¹ • ω`.
  let eH := ω.heisenbergEquivHalfForm
  have := isIrreducible_schroedinger B ψ hψ
  have : Representation.IsIrreducible ((B.schroedinger ψ K).comp eH.toMonoidHom) :=
    (eH.isIrreducible_comp_equiv_iff _).mpr inferInstance
  obtain ⟨A, α, hA, hcov⟩ := BilinForm.IsAlt.exists_isProjectiveRep_heisenberg
    (isAlt_polarizedForm_sub_flip B) (isUnit_of_invertible (2 : k)).ne_zero hsep hψ
    ((B.schroedinger ψ K).comp eH.toMonoidHom) fun t f ↦ by
      have he : eH (FactorSet.inl _ (ofAdd t)) = FactorSet.inl _ (ofAdd t) := by ext <;> simp [eH]
      change B.schroedinger ψ K (eH (FactorSet.inl _ (ofAdd t))) f = ψ t • f
      rw [he]
      simpa only [LinearMap.smul_apply, LinearMap.id_apply] using
        congrArg (fun T : Module.End K (X → K) ↦ T f) (schroedinger_inl B ψ K t)
  refine ⟨A, α, hA, fun g p f ↦ ?_⟩
  simpa [eH] using hcov g (eH.symm p) f

end LinearMap
