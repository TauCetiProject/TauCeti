/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Langlands.LGroup.Basic
public import TauCeti.Topology.Algebra.Module.FGContinuous.Compacts
import TauCeti.Algebra.AlgebraicGroup.ConstantGroup.SemidirectProduct.Topology
import TauCeti.Algebra.AlgebraicGroup.Representation.PointsAction.FGContinuous

/-!
# Composites of homomorphisms to an L-group with algebraic representations

Let a finite group `Q` act on an affine group `G` over a commutative ring `k`, let `K` be a
commutative algebra over `k`, and let `φ : Γ → G(K) ⋊ Q` be a homomorphism from a group or monoid
`Γ` to the finite form of the L-group of `G`. An algebraic representation `τ` of the affine group
`G ⋊ Q` on a `k`-module `V` gives the representation `τ ∘ φ` of `Γ` on `K ⊗ V`. For a Galois or Weil
group `Γ` this is the local system attached to `φ` and `τ`.

## Main definitions

* `TauCeti.Langlands.LGroup.algebraicComp φ V`: the representation `τ ∘ φ`.

## Main results

* `TauCeti.Langlands.LGroup.algebraicComp_corestrict`: compatibility with the pullback of `τ` along
  a homomorphism `G ⋊ Q → G' ⋊ Q'`.
* `TauCeti.Langlands.LGroup.fgContinuousOnCompacts_algebraicComp`: if `φ` is continuous and its
  `Q`-component is locally constant, then `τ ∘ φ` is continuous.

## References

* A. Borel, *Automorphic L-functions*, §2.
* V. Lafforgue, *Chtoucas pour les groupes réductifs et paramétrisation de Langlands globale*,
  J. Amer. Math. Soc. 31 (2018), §0.
-/

public section

noncomputable section

open CategoryTheory SemidirectProduct WithConv TauCeti.CommHopfAlgCat
open scoped TensorProduct

namespace TauCeti.Langlands.LGroup

universe u

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} {Q : Type u} [Group Q]
  [Finite Q] {ρ : Q →* Aut H} {K : Type u} [CommRing K] [Algebra k K] {Γ : Type*} [Monoid Γ]

section

variable (φ : Γ →* LGroup ρ K) (V : Type*) [AddCommMonoid V] [Module k V]
  [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V]

/-- **The representation `τ ∘ φ`** of `Γ` on `K ⊗ V`, for a homomorphism `φ : Γ → G(K) ⋊ Q` and an
algebraic representation `τ` of `G ⋊ Q` on `V`. -/
def algebraicComp : Representation K Γ (K ⊗[k] V) :=
  MonoidHom.comp (representation ρ K V) φ

/-- The definition of `algebraicComp`: it is the composite of `LGroup.representation` with `φ`. -/
theorem algebraicComp_def : algebraicComp φ V = MonoidHom.comp (representation ρ K V) φ :=
  (rfl)

/-- The value of `τ ∘ φ` at `γ` is the action of `φ γ`. -/
@[simp]
theorem algebraicComp_apply (γ : Γ) :
    algebraicComp φ V γ = representation ρ K V (φ γ) :=
  (rfl)

/-- The value of `τ ∘ φ` at `γ` is the action on the comodule `V` of the point of `G ⋊ Q` given by
`φ γ`. -/
theorem algebraicComp_apply_eq_endOfPoint (γ : Γ) :
    algebraicComp φ V γ =
      Comodule.endOfPoint V (ConstantGroup.semidirectPoint ρ K (φ γ)).ofConv := by
  rw [algebraicComp_apply, representation_apply, Comodule.pointsRepresentation_apply]

end

/-- **Pullback of representations along a homomorphism of finite forms.** Let `ψ` be a homomorphism
`G ⋊ Q → G' ⋊ Q'` of affine groups, given on coordinate rings, which on the elements of `G(K) ⋊ Q`
is the homomorphism `m` to `G'(K) ⋊ Q'`, and let `V` be a representation of `G' ⋊ Q'`. The
representation of `Γ` given by `φ` and the pullback of `V` along `ψ` is the one given by `m ∘ φ` and
`V`. -/
theorem algebraicComp_corestrict (φ : Γ →* LGroup ρ K) {H' : _root_.CommHopfAlgCat.{u} k}
    {Q' : Type u} [Group Q'] [Finite Q'] {ρ' : Q' →* Aut H'}
    {ψ : (ConstantGroup.action ρ').coordinateHopfAlgebra ⟶
      (ConstantGroup.action ρ).coordinateHopfAlgebra} {m : LGroup ρ K →* LGroup ρ' K}
    (h : ∀ x, BialgHom.mapDomain ψ.hom (ConstantGroup.semidirectPoint ρ K x) =
      ConstantGroup.semidirectPoint ρ' K (m x)) (V : Type*) [AddCommMonoid V]
    [Module k V] [Comodule k (ConstantGroup.action ρ').coordinateHopfAlgebra V] :
    letI := Comodule.Corestrict (M := V) ψ.hom.toCoalgHom
    algebraicComp φ V = algebraicComp (m.comp φ) V := by
  rw [algebraicComp, algebraicComp, representation_corestrict h, MonoidHom.comp_assoc]

/-- For the trivial representation `τ` of `G ⋊ Q` on `V`, the representation `τ ∘ φ` is trivial. -/
theorem algebraicComp_trivial (φ : Γ →* LGroup ρ K) (V : Type*) [AddCommMonoid V] [Module k V] :
    letI : Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V := Comodule.trivial
    algebraicComp φ V = Representation.trivial K Γ (K ⊗[k] V) := by
  let : Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V := Comodule.trivial
  ext1 γ
  rw [algebraicComp_apply_eq_endOfPoint, Comodule.endOfPoint_trivial]
  exact LinearMap.ext fun v ↦ (Representation.trivial_apply ..).symm

section Continuity

-- The actions of `k` and `R` on a commutative algebra over both of them commute.
attribute [local instance] SMulCommClass.of_commMonoid

/-- **Continuity of the representation `τ ∘ φ`.** Let the `Q`-component of `φ` be locally
constant, and let each function on `G` give a function on `Γ` which, on compact subsets, is
continuous with a finite coefficient model over a topological ring `R`. Then the orbit map of each
vector of `K ⊗ V` has this property too. -/
theorem fgContinuousOnCompacts_algebraicComp {R : Type*} [CommSemiring R] [TopologicalSpace R]
    [Algebra R K] [TopologicalSpace Γ] {φ : Γ →* LGroup ρ K}
    (hright : IsLocallyConstant fun γ ↦ (φ γ).right)
    (hleft : ∀ a : H, FGContinuousOnCompacts R fun γ ↦ (φ γ).left.ofConv a) {V : Type*}
    [AddCommMonoid V] [Module k V] [Comodule k (ConstantGroup.action ρ).coordinateHopfAlgebra V]
    (v : K ⊗[k] V) : FGContinuousOnCompacts R fun γ ↦ algebraicComp φ V γ v := by
  rw [fgContinuousOnCompacts_iff]
  intro C hC
  have hpoint (b) := fgContinuousOnCompacts_iff.1
    (ConstantGroup.fgContinuousOnCompacts_semidirectPoint_apply hright hleft b) C hC
  simpa only [algebraicComp_apply_eq_endOfPoint] using Comodule.fgContinuous_endOfPoint hpoint v

end Continuity

end TauCeti.Langlands.LGroup
