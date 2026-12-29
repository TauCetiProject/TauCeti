/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Finiteness.Nilpotent
public import TauCeti.RepresentationTheory.PeriodRing.ChangeOfRing
import TauCeti.LinearAlgebra.End.TensorProduct

/-!
# Operators on period invariants induced by operators on the period ring

Let `B` be an `F`-algebra with an action of `G`, `E` a ring of `G`-invariant scalars of `B` and
`N : B → B` an `F`-linear map commuting with `G` and with the scalars `E`. For an
`F`-representation `ρ` of `G` on `V`, `N ⊗ id` commutes with the diagonal action on `B ⊗[F] V`, so
it restricts to an `E`-linear endomorphism of the period invariants `D_B(V) = (B ⊗[F] V)^G`.

This is how the monodromy operator of `D_pdR`, induced by the derivation `ν` of `B_pdR`, is
obtained, and likewise the monodromy of `D_st` from that of `B_st`. Two general
facts control such an operator:

* if `N` is locally nilpotent and `D_B(V)` is finitely generated over `E`, the induced operator is
  nilpotent;
* if `φ : B' → B` is an injective `G`-equivariant map identifying `B'` with the kernel of `N`, the
  kernel of the induced operator is the image of `D_{B'}(V)` in `D_B(V)`.

## Main definitions

* `Representation.periodInvariantsRTensor`: the endomorphism of `D_B(V)` induced by `N`.

For an algebra endomorphism `φ` of `B` and an endomorphism `f` of `V` such that `φ ⊗ f` preserves
`D_B(V)`, the restriction of `φ ⊗ f` is `Representation.periodInvariantsEnd`; the operators here
are only linear, such as derivations of `B`, and preserve `D_B(V)` because they commute with `G`.

## Main results

* `Representation.coe_periodInvariantsRTensor_pow_apply`: its iterates are induced by the iterates
  of `N`.
* `Representation.isNilpotent_periodInvariantsRTensor`: it is nilpotent when `N` is locally
  nilpotent and `D_B(V)` is finitely generated.
* `Representation.ker_periodInvariantsRTensor`: its kernel is the image of `D_{B'}(V)` when `B'` is
  the kernel of `N`.

## References

* J.-M. Fontaine, *Arithmétique des représentations galoisiennes p-adiques*, Astérisque 295
  (2004), 1–115, §4.3.
-/

public section

open TensorProduct

namespace Representation

variable {F G B V : Type*} [Field F] [CommRing B] [Algebra F B] [AddCommGroup V] [Module F V]
  [Monoid G] [MulSemiringAction G B] [SMulCommClass G F B]
  (ρ : Representation F G V)
  {E : Type*} [CommSemiring E] [Algebra E B] [SMulCommClass F E B] [SMulCommClass G E B]
  (N : B →ₗ[F] B) (hN : ∀ (g : G) (b : B), N (g • b) = g • N b)
  (hNE : ∀ (e : E) (b : B), N (e • b) = e • N b)

include hN in
/-- For a `G`-equivariant `N : B → B`, `N ⊗ id` commutes with the diagonal action on
`B ⊗[F] V`. -/
theorem periodAction_rTensor_of_map_smul (g : G) (x : B ⊗[F] V) :
    ρ.periodAction B g (N.rTensor V x) = N.rTensor V (ρ.periodAction B g x) := by
  induction x using TensorProduct.inductionOn with
  | tmul b v => simp [periodAction_tmul, hN]
  | add x y hx hy => simp only [map_add, hx, hy]

/-- **The operator on period invariants induced by an operator on the period ring.** For an
`F`-linear map `N : B → B` commuting with `G` and with the scalars `E`, the `E`-linear endomorphism
of `D_B(V) = (B ⊗[F] V)^G` given by `N ⊗ id`. -/
def periodInvariantsRTensor : Module.End E (ρ.periodInvariants B E) where
  toFun x := ⟨N.rTensor V x, ρ.mem_periodInvariants_iff.mpr fun g ↦ by
    rw [periodAction_rTensor_of_map_smul ρ N hN, ρ.mem_periodInvariants_iff.mp x.prop g]⟩
  map_add' x y := Subtype.ext (map_add _ _ _)
  map_smul' e x := Subtype.ext <| by
    simp only [Submodule.coe_smul_of_tower, RingHom.id_apply]
    induction (x : B ⊗[F] V) using TensorProduct.inductionOn with
    | tmul b v => rw [smul_tmul', LinearMap.rTensor_tmul, LinearMap.rTensor_tmul, hNE, smul_tmul']
    | add y z hy hz => rw [smul_add, map_add, map_add, hy, hz, smul_add]

/-- The operator induced by `N` on `D_B(V)` is `N ⊗ id`. -/
@[simp]
theorem coe_periodInvariantsRTensor_apply (x : ρ.periodInvariants B E) :
    (ρ.periodInvariantsRTensor N hN hNE x : B ⊗[F] V) = N.rTensor V x :=
  (rfl)

/-- The iterates of the operator induced by `N` are the iterates of `N ⊗ id`. -/
theorem coe_periodInvariantsRTensor_pow_apply (n : ℕ) (x : ρ.periodInvariants B E) :
    ((ρ.periodInvariantsRTensor N hN hNE ^ n) x : B ⊗[F] V) = (N.rTensor V ^ n) x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ', mul_apply_eq_comp, coe_periodInvariantsRTensor_apply, ih, pow_succ',
      mul_apply_eq_comp]

/-- **The induced operator is nilpotent** when `N` is locally nilpotent and the period invariants
are finitely generated over `E`. -/
theorem isNilpotent_periodInvariantsRTensor [Module.Finite E (ρ.periodInvariants B E)]
    (hnil : ∀ b : B, ∃ n : ℕ, (N ^ n) b = 0) :
    IsNilpotent (ρ.periodInvariantsRTensor N hN hNE) := by
  refine Module.End.isNilpotent_iff_of_finite.mpr fun x ↦ ?_
  obtain ⟨n, hn⟩ := Module.End.exists_pow_apply_eq_zero_of_tmul (D := N.rTensor V)
    (fun b v ↦ (hnil b).imp fun n hn ↦ by rw [LinearMap.rTensor_pow, LinearMap.rTensor_tmul, hn,
      zero_tmul]) (x : B ⊗[F] V)
  exact ⟨n, Subtype.ext <| by rw [coe_periodInvariantsRTensor_pow_apply, hn, Submodule.coe_zero]⟩

/-- **The kernel of the induced operator.** Let `φ : B' → B` be an injective `G`-equivariant map
whose image is the kernel of `N`, compatible with the scalars `E`. Then the kernel of the operator
induced by `N` on `D_B(V)` is the image of `D_{B'}(V)`. -/
theorem ker_periodInvariantsRTensor {B' : Type*} [CommRing B'] [Algebra F B']
    [MulSemiringAction G B'] [SMulCommClass G F B'] [Algebra E B'] [SMulCommClass F E B']
    [SMulCommClass G E B']
    (φ : B' →ₐ[F] B) (hφ : ∀ (g : G) (b : B'), g • φ b = φ (g • b))
    (hφE : ∀ e : E, φ (algebraMap E B' e) = algebraMap E B e) (hφinj : Function.Injective φ)
    (hexact : Function.Exact φ N) :
    LinearMap.ker (ρ.periodInvariantsRTensor N hN hNE) =
      LinearMap.range (periodInvariantsMap ρ φ hφ (RingHom.id E) hφE) := by
  have hexV : Function.Exact (φ.toLinearMap.rTensor V) (N.rTensor V) :=
    Module.Flat.rTensor_exact V (f := φ.toLinearMap) (g := N) hexact
  ext x
  rw [LinearMap.mem_ker, LinearMap.mem_range]
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := (hexV x.val).mp (by
      rw [← coe_periodInvariantsRTensor_apply ρ N hN hNE, hx, Submodule.coe_zero])
    have hyinv : y ∈ ρ.periodInvariants B' E := ρ.mem_periodInvariants_iff.mpr fun g ↦
      Module.Flat.rTensor_preserves_injective_linearMap φ.toLinearMap hφinj <| by
        rw [← periodAction_rTensor ρ φ hφ, hy, ρ.mem_periodInvariants_iff.mp x.prop g]
    exact ⟨⟨y, hyinv⟩, Subtype.ext <| by rw [coe_periodInvariantsMap, hy]⟩
  · rintro ⟨y, rfl⟩
    refine Subtype.ext <| (hexV _).mpr ⟨y.val, ?_⟩
    rw [coe_periodInvariantsMap]

end Representation
