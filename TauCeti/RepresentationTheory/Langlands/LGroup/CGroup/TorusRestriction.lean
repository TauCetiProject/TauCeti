/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Reductive
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.ClassFunction
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.Splitting.Conjugation

/-!
# Restriction of invariant functions on the C-group to the dual torus

Let `G` be an affine group with a homomorphism `D(X) → G` from a diagonalizable group, and let `ψ`
be a cocharacter of `D(X)` whose restriction to `μ₂` is central in `G`. It gives the homomorphism
`λ : 𝔾ₘ → E = (G × 𝔾ₘ) / μ₂` with `λ(z²) = [(ψ(z), z)]`. For a unit `q` the point `λ(q)` lies in the
fibre of `E → 𝔾ₘ`, `[(g, z)] ↦ z²`, over `q`. So a function `p` on this fibre that is
invariant under `y ↦ g y τ(g)⁻¹`, for an endomorphism `τ` of `G` that preserves `D(X)`, has a
restriction `t ↦ p(t λ(q))` to `D(X)`, which does not involve a square root of `q`.

Let `n` be a point of `G` with values in a `k`-algebra `A`. Suppose that `n` is fixed by `τ` and
acts on `D(X)` through an injective `w`, and that `ψ ∘ w = ψ + 2 δ`. Then `n λ(q) n⁻¹ = δ(q) λ(q)`
(`TauCeti.Langlands.CGroup.mapDomain_inl_mul_splittingPoint_mul_inv`). So the restriction of `p` has
a symmetry: if the characters `x` and `w x` are both fixed by the endomorphism `φ` through which `τ`
acts on the characters, then the coefficient at `w x` is `q ^ δ(x)` times the coefficient at `x`, as
an equality in `A`. For a rational point `n` this is an equality in `k`.

If `z² = q`, then the restriction of `p` is the restriction to `D(X)` of the twisted class function
`g ↦ p([(g, z)])` on `G`, multiplied by `z ^ ψ(x)` on the character `x`.

## Main definitions

* `TauCeti.Langlands.CGroup.torusRestrict`: the restriction `p ↦ (t ↦ p(t λ(q)))`.

## Main results

* `TauCeti.Langlands.CGroup.coeff_torusRestrict` and
  `TauCeti.Langlands.CGroup.point_torusRestrict`: the coefficients and the values of the
  restriction.
* `TauCeti.Langlands.CGroup.algebraMap_coeff_torusRestrict_of_eq`: its symmetry.
* `TauCeti.Langlands.CGroup.mapDomain_torusRestrict_eq_charTwist`: the comparison with the twisted
  class functions on `G`, for a square root of `q`.
* `TauCeti.Langlands.CGroup.torusRestrict_injective_iff`: the restriction is injective exactly when
  the twisted Chevalley restriction map for `G` is.
* `TauCeti.Langlands.CGroup.torusRestrict_injective`: the restriction to a split maximal torus of a
  reductive group over a field of characteristic zero is injective, if `τ` acts on the characters of
  the torus through an automorphism of the root datum that preserves a base.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.
* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, preprint
  version, arXiv:1407.2346v1, §§7.8–7.9 and Theorem 7.9, for the formulation with the C-group.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

noncomputable section

open WithConv TauCeti.DiagonalizableGroup TauCeti.RootsOfUnityGroup BialgHom

namespace TauCeti.Langlands.CGroup

universe u w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
  {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))

/-- The coordinate map of the homomorphism `G → (G × 𝔾ₘ) / μ₂`. -/
local notation "ιG" => CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)

section Torus

variable {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
  (hψ : (π.cocharacter ψ).restrictToRootsOfUnityGroup 2 = ε)
  {A : Type w} [CommRing A] [Algebra k A]
  {τ : H →ₐc[k] H} {φ : X →* X}
  (hτ : π.comp τ = (MonoidAlgebra.mapDomainBialgHom k φ).comp π) (q : kˣ)

include hτ in
/-- The composite of `τ` with conjugation by `λ(q)` acts on `D(X)` as `τ` does, through `φ`. -/
theorem comp_comp_conjugationBialgEquiv_splittingPoint :
    π.comp (τ.comp (CentralPushout.conjugationBialgEquiv (splittingPoint hε hψ k q)).toBialgHom) =
      (MonoidAlgebra.mapDomainBialgHom k φ).comp π := by
  rw [← BialgHom.comp_assoc, hτ, BialgHom.comp_assoc, comp_conjugationBialgEquiv_splittingPoint]

/-- **Restriction of invariant functions on the fibre over `q` to the torus**: the algebra map
`p ↦ (t ↦ p(t λ(q)))`. Its values are combinations of the characters of `D(X)` fixed by `φ`, the
endomorphism by which `τ` acts on the characters. No square root of `q` is used. -/
def torusRestrict : fiberClassFunctions hε q τ →ₐ[k] MonoidAlgebra k (fixedSubgroup φ) :=
  (twistedClassFunctionsRestrictFixed π
    (comp_comp_conjugationBialgEquiv_splittingPoint hε hψ hτ q)).comp
      (fiberClassFunctionsEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) τ).toAlgHom

/-- The coefficients of `torusRestrict p` are those of the restriction to `D(X)` of the function
`g ↦ p(g λ(q))` on `G`. -/
@[simp]
theorem coeff_torusRestrict (p : fiberClassFunctions hε q τ) (x : fixedSubgroup φ) :
    (torusRestrict hε hψ hτ q p).coeff x =
      (π (fiberEquiv (splittingPoint_ofConv_dCoordinate hε hψ q)
        (p : FiberRing hε q))).coeff x := by
  simp [torusRestrict]

/-- As a function on `D(X)`, `torusRestrict p` is the restriction of the function `g ↦ p(g λ(q))` on
`G`. -/
@[simp]
theorem mapDomain_torusRestrict (p : fiberClassFunctions hε q τ) :
    MonoidAlgebra.mapDomain Subtype.val (torusRestrict hε hψ hτ q p) =
      π (fiberEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) (p : FiberRing hε q)) := by
  simp [torusRestrict]

/-- The value of `torusRestrict p` at the restriction to the fixed characters of a point `t` of
`D(X)` is `p(t λ(q))`. -/
theorem point_torusRestrict (χ : X →* Aˣ) (p : fiberClassFunctions hε q τ) :
    point (χ.comp (fixedSubgroup φ).subtype) (torusRestrict hε hψ hτ q p) =
      evalFiber (mapDomain ιG (mapDomain π (toConv (point χ))) *
          splittingPoint hε hψ A (Units.map (algebraMap k A) q))
        (by simp) (p : FiberRing hε q) := by
  rw [torusRestrict, AlgHom.comp_apply, point_twistedClassFunctionsRestrictFixed,
    AlgEquiv.coe_toAlgHom, coe_fiberClassFunctionsEquiv, ofConv_fiberEquiv]
  simp only [mapValue_ofId_splittingPoint]

/-- **The symmetry of the restriction.** Let `n` be a point of `G`, with values in a `k`-algebra
`A`, that is fixed by `τ` and acts on `D(X)` through an injective `w`, and suppose that `ψ ∘ w` is
`ψ` times the square of `δ`. If the characters `x` and `w x` are fixed by `φ`, then, in `A`, the
coefficient of `torusRestrict p` at `w x` is `q ^ δ(x)` times the coefficient at `x`. -/
theorem algebraMap_coeff_torusRestrict_of_eq {n : WithConv (H →ₐ[k] A)} {w : X →* X}
    (hn : π.ConjugatesBy n w) (hnτ : mapDomain τ n = n) (hw : Function.Injective w)
    {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) {x y : fixedSubgroup φ}
    (hxy : w x = y) (p : fiberClassFunctions hε q τ) :
    algebraMap k A ((torusRestrict hε hψ hτ q p).coeff y) =
      algebraMap k A (↑(q ^ (δ x).toAdd) * (torusRestrict hε hψ hτ q p).coeff x) := by
  obtain ⟨u, hu⟩ : ∃ u, u = Units.map (algebraMap k A : k →* A) q := ⟨_, rfl⟩
  let c : X →* Aˣ := DiagonalizableGroup.pointsMulEquiv
    (cocharPoints δ ((DiagonalizableGroup.pointsMulEquiv (R := k)).symm (zpowersHom Aˣ u)))
  have hc : Cocharacter.pointsHom A (π.cocharacter δ) u = mapDomain π (toConv (point c)) := by
    rw [pointsHom_cocharacter, ← pointsMulEquiv_symm_apply, MulEquiv.symm_apply_apply]
  have h : n * (mapDomain (τ.comp (CentralPushout.conjugationBialgEquiv
      (splittingPoint hε hψ k q)).toBialgHom) n)⁻¹ = mapDomain π (toConv (point c)) := by
    refine mapDomain_injective_of_surjective _ (CentralPushout.inl_surjective hε
      (toMultiplicativeZMod_surjective 2)) ?_
    have h := mapDomain_inl_mul_splittingPoint_mul_inv hε hψ hn hδ u
    simp only [mapDomain_comp, MonoidHom.comp_apply, hnτ, map_mul, map_inv, ← hc,
      HopfIdeal.IsNormal.mapDomain_mapDomain_conjugationBialgEquiv, mapValue_ofId_splittingPoint,
      ← hu]
    rw [← mul_inv_eq_iff_eq_mul] at h
    rw [← h]
    group
  have hcx : c x = u ^ (δ x).toAdd := by
    rw [pointsMulEquiv_cocharPoints_symm_zpowersHom, pairing_def]
  have key := hn.algebraMap_coeff_apply_of_mem_twistedClassFunctions hw h
    (fiberClassFunctionsEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) τ p).property x
  rw [hcx, hxy, coe_fiberClassFunctionsEquiv] at key
  simpa [hu, ← map_zpow] using key

/-- **Comparison with a square root of `q`.** If `z² = q`, then `torusRestrict p`, as a function on
`D(X)`, is the restriction to `D(X)` of the function `g ↦ p([(g, z)])` on `G`, twisted by the
character `x ↦ z ^ ψ(x)`. -/
theorem mapDomain_torusRestrict_eq_charTwist {z : kˣ} (hz : z ^ 2 = q)
    (p : fiberClassFunctions hε q τ) :
    MonoidAlgebra.mapDomain Subtype.val (torusRestrict hε hψ hτ q p) =
      MonoidAlgebra.charTwist ((zpowersMulHom kˣ z).comp ψ)
        (π (fiberClassFunctionsEquivOfSq hε hz τ p : H)) := by
  -- Compare the two functions at the universal point `t` of `D(X)`.
  let c := (zpowersMulHom kˣ z).comp ψ
  let z' := Units.map (algebraMap k (MonoidAlgebra k X) : k →* MonoidAlgebra k X) z
  let t : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X) := toConv (AlgHom.id k _)
  let t' : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X) :=
    toConv (MonoidAlgebra.charTwist c).toAlgHom
  have htt' : mapDomain π t * Cocharacter.pointsHom _ (π.cocharacter ψ) z' = mapDomain π t' := by
    rw [pointsHom_cocharacter, ← map_mul]
    congr 1
    refine ofConv_injective (MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext))
    have hx := congrArg Units.val
      (pointsMulEquiv_cocharPoints_symm_zpowersHom (R := k) ψ z' x)
    rw [DiagonalizableGroup.pointsMulEquiv_apply, charOfPoint_apply_coe] at hx
    rw [MonoidAlgebra.convMul_algHom_single_one, hx]
    simp [t, t', c, z', pairing_def, ← map_zpow]
  have hpt : mapDomain ιG (mapDomain π t) * splittingPoint hε hψ _ (z' ^ 2) =
      CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)
        (mapDomain π t', zpowersMulHom _ z') := by
    rw [splittingPoint_sq, CentralPushout.mapDomain_inl, ← map_mul, ← htt']
    exact congrArg _ (Prod.ext rfl (MonoidHom.ext fun _ ↦ one_mul _))
  have h := ofConv_fiberEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) (mapDomain π t)
    (p : FiberRing hε q)
  have h' := ofConv_fiberClassFunctionsEquivOfSq hε hz τ (mapDomain π t') p
  have hq : Units.map (algebraMap k (MonoidAlgebra k X) : k →* MonoidAlgebra k X) q = z' ^ 2 := by
    rw [← hz, map_pow]
  simp only [mapValue_ofId_splittingPoint, hq, hpt] at h
  rw [← h', mapDomain_apply_apply, mapDomain_apply_apply] at h
  rw [mapDomain_torusRestrict]
  simpa [t, t', c] using h

/-- **Injectivity of the restriction to `D(X)`**: `torusRestrict` is injective exactly when the
twisted Chevalley restriction map is, for the composite of `τ` with conjugation by `λ(q)`. -/
theorem torusRestrict_injective_iff :
    Function.Injective (torusRestrict hε hψ hτ q) ↔
      Function.Injective (twistedClassFunctionsRestrict π
        (comp_comp_conjugationBialgEquiv_splittingPoint hε hψ hτ q)) := by
  have h : Subtype.val ∘ twistedClassFunctionsRestrict π
      (comp_comp_conjugationBialgEquiv_splittingPoint hε hψ hτ q) ∘
        fiberClassFunctionsEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) τ =
          torusRestrict hε hψ hτ q := by
    ext p : 1
    simp [torusRestrict]
  rw [← h, Subtype.val_injective.of_comp_iff, EquivLike.injective_comp]

end Torus

/-! ### Injectivity for reductive groups -/

section Reductive

open TauCeti.SplitMaximalTorus

variable {k : Type u} [Field k] [CharZero k] {H : _root_.CommHopfAlgCat.{u} k}
  [Algebra.FiniteType k H] {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootDatum ι M N} {b : P.Base} {r : ℕ}
  {T : SplitMaximalTorus k H r} {B : HopfIdeal k H}

/-- **Injectivity of the restriction to the torus**, for every unit `q`. Let `T` be a split maximal
torus of a reductive group over a field of characteristic zero, and let `τ` act on the characters of
`T` through an automorphism of the root datum that preserves a base. Then an invariant function on
the fibre over `q` is determined by its values at the points `t λ(q)` with `t` in `T`. -/
theorem torusRestrict_injective (R : T.RootModel B b)
    (hH : reductiveCommHopfAlgProperty k (FiniteTypeCommHopfAlgCat.of k H))
    (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))
    {ψ : Multiplicative (ULift.{u} (Fin r) →₀ ℤ) →* Multiplicative ℤ}
    (hψ : (T.coordinateMap.hom.cocharacter ψ).restrictToRootsOfUnityGroup 2 = ε)
    {τ : H →ₐc[k] H} {g : P.Aut} (hg : g ∈ b.basedAut)
    (hτ : T.coordinateMap.hom.comp τ =
      (MonoidAlgebra.mapDomainBialgHom k (R.characterAut g).toMonoidHom).comp T.coordinateMap.hom)
    (q : kˣ) : Function.Injective (torusRestrict hε hψ hτ q) :=
  (torusRestrict_injective_iff hε hψ hτ q).mpr <| R.twistedClassFunctionsRestrict_injective hH hg
    (comp_comp_conjugationBialgEquiv_splittingPoint hε hψ hτ q)

end Reductive

end TauCeti.Langlands.CGroup
