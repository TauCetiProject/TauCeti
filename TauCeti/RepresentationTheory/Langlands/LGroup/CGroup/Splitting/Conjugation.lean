/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.Splitting
import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.ConjugatesBy.Cocharacter
import TauCeti.RingTheory.AdjoinRoot.FaithfullyFlat

/-!
# Conjugates of the splittings of the C-group

Let `G` be an affine group with a homomorphism `D(X) → G` from a diagonalizable group, and let `ψ`
be a cocharacter of `D(X)` whose restriction to `μ₂` is central in `G`. It gives the homomorphism
`λ : 𝔾ₘ → E = (G × 𝔾ₘ) / μ₂` with `λ(z²) = [(ψ(z), z)]`
(`TauCeti.Langlands.CGroup.splittingPoint`).

If a point `n` of `G` acts on `D(X)` through `w`, and if `ψ ∘ w = ψ + 2 δ`, then
`n λ(u) n⁻¹ = δ(u) λ(u)` for every unit `u`. For squares this is a computation in `G × 𝔾ₘ`. The
general case follows, because every unit is a square over a faithfully flat extension. In
particular `λ` commutes with `D(X)`.

## Main results

* `TauCeti.Langlands.CGroup.mapDomain_inl_mul_splittingPoint_mul_inv`: the conjugates of `λ`.
* `TauCeti.Langlands.CGroup.commute_mapDomain_inl_splittingPoint`: the points of `D(X)` commute with
  the values of `λ`.
* `TauCeti.Langlands.CGroup.comp_conjugationBialgEquiv_splittingPoint`: conjugation by a rational
  value of `λ` is trivial on `D(X)`.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, preprint
  version, arXiv:1407.2346v1, §7.8.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

open WithConv TauCeti.DiagonalizableGroup TauCeti.RootsOfUnityGroup BialgHom

namespace TauCeti.Langlands.CGroup

universe u w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
  {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
  {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
  (hψ : (π.cocharacter ψ).restrictToRootsOfUnityGroup 2 = ε)
  {A : Type w} [CommRing A] [Algebra k A]

/-- The coordinate map of the homomorphism `G → (G × 𝔾ₘ) / μ₂`. -/
local notation "ιG" => CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)

/-- The formula for the conjugates of `λ`, for a square. -/
private theorem mul_splittingPoint_sq {n : WithConv (H →ₐ[k] A)} {w : X →* X}
    (hn : π.ConjugatesBy n w) {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) (z : Aˣ) :
    mapDomain ιG n * splittingPoint hε hψ A (z ^ 2) =
      mapDomain ιG (Cocharacter.pointsHom A (π.cocharacter δ) (z ^ 2)) *
        splittingPoint hε hψ A (z ^ 2) * mapDomain ιG n := by
  have h : n * Cocharacter.pointsHom A (π.cocharacter ψ) z =
      Cocharacter.pointsHom A (π.cocharacter δ) (z ^ 2) *
        Cocharacter.pointsHom A (π.cocharacter ψ) z * n := by
    rw [hn.mul_pointsHom_cocharacter, hδ, sq δ, pointsHom_cocharacter_mul,
      pointsHom_cocharacter_mul, map_pow, sq]
  rw [splittingPoint_sq, CentralPushout.mapDomain_inl, CentralPushout.mapDomain_inl, ← map_mul,
    ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext h (MonoidHom.ext fun _ ↦ by simp))

/-- **The conjugates of `λ` by points that normalize the torus.** Suppose that `n` acts on `D(X)`
through `w`, and that the cocharacter `ψ ∘ w` of `D(X)` is `ψ` times the square of `δ`. Then
`n λ(u) n⁻¹ = δ(u) λ(u)` for every unit `u`, whether or not `u` has a square root. -/
theorem mapDomain_inl_mul_splittingPoint_mul_inv {n : WithConv (H →ₐ[k] A)} {w : X →* X}
    (hn : π.ConjugatesBy n w) {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) (u : Aˣ) :
    mapDomain ιG n * splittingPoint hε hψ A u * (mapDomain ιG n)⁻¹ =
      mapDomain ιG (Cocharacter.pointsHom A (π.cocharacter δ) u) * splittingPoint hε hψ A u := by
  rw [mul_inv_eq_iff_eq_mul]
  -- Over a faithfully flat extension `B` of `A` the unit `u` is a square.
  obtain ⟨B, _, _, _, _, r, hr⟩ :=
    exists_faithfullyFlat_finitePresentation_pow_eq (u : A) two_ne_zero
  let _ : Algebra k B := ((algebraMap A B).comp (algebraMap k A)).toAlgebra
  have : IsScalarTower k A B := .of_algebraMap_eq fun _ ↦ rfl
  let i : A →ₐ[k] B := IsScalarTower.toAlgHom k A B
  have hu : (Units.map i.toMonoidHom u : B) = r ^ 2 := by simp [i, hr]
  obtain ⟨z, hz⟩ := exists_unit_eq_pow_iff.mpr ⟨r, hu⟩
  refine AlgHom.mapValue_injective (φ := i) (FaithfulSMul.algebraMap_injective A B) ?_
  simp only [map_mul, ← mapDomain_mapValue_apply, mapValue_splittingPoint,
    Cocharacter.mapValue_pointsHom]
  have h := mul_splittingPoint_sq hε hψ (hn.mapValue i) hδ z
  rwa [← hz] at h

/-- The points of `D(X)` commute with `λ(u)`. -/
theorem commute_mapDomain_inl_splittingPoint (t : WithConv (MonoidAlgebra k X →ₐ[k] A)) (u : Aˣ) :
    Commute (mapDomain ιG (mapDomain π t)) (splittingPoint hε hψ A u) := by
  have h := mapDomain_inl_mul_splittingPoint_mul_inv hε hψ (conjugatesBy_mapDomain t)
    (δ := 1) (by rw [one_pow, one_mul, MonoidHom.comp_id]) u
  rwa [pointsHom_cocharacter_one, map_one, one_mul, mul_inv_eq_iff_eq_mul] at h

/-- Conjugation by `λ(q)` is trivial on `D(X)`. -/
@[simp]
theorem comp_conjugationBialgEquiv_splittingPoint (q : kˣ) :
    π.comp (CentralPushout.conjugationBialgEquiv (splittingPoint hε hψ k q)).toBialgHom = π := by
  let t : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X) := toConv (AlgHom.id k _)
  have h := (CentralPushout.isNormal_kerOfSurjective_inl hε
    (toMultiplicativeZMod_surjective 2)).mapDomain_mapDomain_conjugationBialgEquiv
    (splittingPoint hε hψ k q) (mapDomain π t)
  rw [mapValue_splittingPoint, ← (commute_mapDomain_inl_splittingPoint hε hψ t _).eq,
    mul_inv_cancel_right] at h
  have h' := mapDomain_injective_of_surjective _ (CentralPushout.inl_surjective hε _) h
  rw [← MonoidHom.comp_apply, ← mapDomain_comp, mapDomain_apply, mapDomain_apply, ofConv_toConv,
    AlgHom.id_comp, AlgHom.id_comp] at h'
  exact BialgHom.coe_toAlgHom_injective (toConv_injective h')

end TauCeti.Langlands.CGroup
