/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Reductive
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.ClassFunction
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup.Splitting

/-!
# Restriction of invariant functions on the C-group to the dual torus

Let `G` be an affine group with a homomorphism `D(X) → G` from a diagonalizable group, and let `ψ`
be a cocharacter of `D(X)` whose restriction to `μ₂` is central in `G`. It gives the homomorphism
`λ : 𝔾ₘ → E = (G × 𝔾ₘ) / μ₂` with `λ(z²) = [(ψ(z), z)]`. For a unit `q` the point `λ(q)` lies in the
fibre of `E → 𝔾ₘ`, `[(g, z)] ↦ z²`, over `q`. So an invariant function `p` on this fibre has a
restriction `t ↦ p(t λ(q))` to `D(X)`, which does not involve a square root of `q`.

If `n` normalizes `D(X)` and acts on it through `w`, and if `ψ ∘ w = ψ + 2 δ`, then
`n λ(u) n⁻¹ = δ(u) λ(u)` for every unit `u`. For squares this is a computation in `G × 𝔾ₘ`. The
general case follows from that of the universal unit `T`, because `T ↦ T²` is injective on Laurent
polynomials. So the restriction of `p` is invariant under a twisted action of `w`, in which the
coefficient at `w x` is `q ^ δ(x)` times the coefficient at `x`.

If `z² = q`, then the restriction of `p` is the restriction to `D(X)` of the twisted class function
`g ↦ p([(g, z)])` on `G`, multiplied by `z ^ ψ(x)` on the character `x`.

## Main definitions

* `TauCeti.Langlands.CGroup.torusRestrict`: the restriction `p ↦ (t ↦ p(t λ(q)))`.

## Main results

* `TauCeti.Langlands.CGroup.mapDomain_inl_mul_splittingPoint_mul_inv`: the conjugates of `λ`.
* `TauCeti.Langlands.CGroup.point_torusRestrict`: the values of the restriction.
* `TauCeti.Langlands.CGroup.coeff_torusRestrict_of_eq`: its symmetry.
* `TauCeti.Langlands.CGroup.mapDomain_torusRestrict_eq_charTwist`: the comparison with the twisted
  class functions on `G`, for a square root of `q`.
* `TauCeti.Langlands.CGroup.torusRestrict_injective`: the restriction to a split maximal torus of a
  reductive group over a field of characteristic zero is injective.

## References

* D. Treumann, A. Venkatesh, *Functoriality, Smith theory, and the Brauer homomorphism*, Annals of
  Mathematics 183 (2016), §7.
* K. Buzzard, T. Gee, *The conjectural connections between automorphic representations and Galois
  representations*, §5.3.
-/

public section

noncomputable section

open CategoryTheory WithConv SemidirectProduct TauCeti.CommHopfAlgCat TauCeti.DiagonalizableGroup
open TauCeti.RootsOfUnityGroup BialgHom

namespace TauCeti.Langlands.CGroup

universe u v w

variable {k : Type u} [CommRing k] {H : _root_.CommHopfAlgCat.{u} k} [Module.Flat k H]
  {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))

/-- The coordinate ring of `(G × 𝔾ₘ) / μ₂`. -/
local notation "𝒪E" => centralPushout hε (toMultiplicativeZMod_surjective 2)

/-- The coordinate map of the homomorphism `G → (G × 𝔾ₘ) / μ₂`. -/
local notation "ιG" => CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)

section Splitting

variable {f : H →ₐc[k] LaurentPolynomial k} (hf : f.restrictToRootsOfUnityGroup 2 = ε)
  {A : Type w} [CommRing A] [Algebra k A]

/-- The point `λ(u)` lies in the fibre over `u`, where `λ = splittingPoint hε hf A`. -/
@[simp]
theorem splittingPoint_ofConv_dCoordinate (u : Aˣ) :
    (splittingPoint hε hf A u).ofConv (dCoordinate hε) = u := by
  rw [ofConv_dCoordinate, splittingPoint_apply, ← MonoidHom.comp_apply (mapDomain _),
    ← mapDomain_comp, splittingCoordinate_comp_toDiagonalizable]
  simp

end Splitting

section Torus

variable {X : Type*} [CommGroup X] {π : H →ₐc[k] MonoidAlgebra k X} {ψ : X →* Multiplicative ℤ}
  (hψ : (π.cocharacter ψ).restrictToRootsOfUnityGroup 2 = ε)
  {A : Type w} [CommRing A] [Algebra k A]

/-- The point `χ(u)` of `D(X)`, for a unit `u` and a cocharacter `χ` of `D(X)`. -/
private def cocharPoint (χ : X →* Multiplicative ℤ) (u : Aˣ) :
    WithConv (MonoidAlgebra k X →ₐ[k] A) :=
  (DiagonalizableGroup.pointsMulEquiv (R := k)).symm ((zpowersMulHom Aˣ u).comp χ)

private theorem mapValue_cocharPoint {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (χ : X →* Multiplicative ℤ) (u : Aˣ) :
    AlgHom.mapValue φ (cocharPoint (k := k) χ u) = cocharPoint χ (Units.map (φ : A →* B) u) := by
  have h : (Units.map (φ : A →* B)).comp (zpowersMulHom Aˣ u) =
      zpowersMulHom Bˣ (Units.map (φ : A →* B) u) := MonoidHom.ext_mint (by simp)
  rw [cocharPoint, cocharPoint, pointsMulEquiv_symm_apply, pointsMulEquiv_symm_apply,
    AlgHom.mapValue_apply, ofConv_toConv, comp_point, ← MonoidHom.comp_assoc, h]

omit [Module.Flat k H] in
private theorem pointsHom_cocharacter_eq (χ : X →* Multiplicative ℤ) (u : Aˣ) :
    Cocharacter.pointsHom A (π.cocharacter χ) u = mapDomain π (cocharPoint χ u) := by
  rw [pointsHom_cocharacter]
  congr 1
  refine (DiagonalizableGroup.pointsMulEquiv (R := k) (A := A)).injective (MonoidHom.ext fun x ↦ ?_)
  rw [DiagonalizableGroup.pointsMulEquiv_cocharPoints, cocharPoint, MulEquiv.apply_symm_apply]
  simp

/-- The formula for the conjugates of `λ`, for a square. -/
private theorem mul_splittingPoint_sq {n : WithConv (H →ₐ[k] A)} {w : X →* X}
    (hn : π.ConjugatesBy n w) {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) (z : Aˣ) :
    mapDomain ιG n * splittingPoint hε hψ A (z ^ 2) =
      mapDomain ιG (mapDomain π (cocharPoint δ (z ^ 2))) * splittingPoint hε hψ A (z ^ 2) *
        mapDomain ιG n := by
  have h : n * mapDomain π (cocharPoint ψ z) =
      mapDomain π (cocharPoint δ (z ^ 2)) * mapDomain π (cocharPoint ψ z) * n := by
    rw [hn.mul_mapDomain, ← map_mul]
    congr 2
    rw [cocharPoint, cocharPoint, pointsMap_pointsMulEquiv_symm_apply, MonoidHom.comp_assoc, hδ,
      ← map_mul]
    congr 1
    refine MonoidHom.ext fun x ↦ ?_
    have hx : (z ^ 2) ^ (δ x).toAdd = (z ^ (δ x).toAdd) ^ 2 := by group
    simp [zpow_add, zpow_mul, hx]
  rw [splittingPoint_sq, pointsHom_cocharacter_eq, CentralPushout.mapDomain_inl,
    CentralPushout.mapDomain_inl, ← map_mul, ← map_mul, ← map_mul]
  exact congrArg _ (Prod.ext h (MonoidHom.ext fun _ ↦ by simp))

/-- The formula for the conjugates of `λ` is natural in the value algebra. -/
private theorem mapValue_mul_splittingPoint (n : WithConv (H →ₐ[k] A)) (δ : X →* Multiplicative ℤ)
    {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B) (u : Aˣ) :
    AlgHom.mapValue φ (mapDomain ιG n * splittingPoint hε hψ A u) =
        mapDomain ιG (AlgHom.mapValue φ n) *
          splittingPoint hε hψ B (Units.map (φ : A →* B) u) ∧
      AlgHom.mapValue φ (mapDomain ιG (mapDomain π (cocharPoint δ u)) *
          splittingPoint hε hψ A u * mapDomain ιG n) =
        mapDomain ιG (mapDomain π (cocharPoint δ (Units.map (φ : A →* B) u))) *
          splittingPoint hε hψ B (Units.map (φ : A →* B) u) *
            mapDomain ιG (AlgHom.mapValue φ n) := by
  constructor
  · rw [map_mul, ← mapDomain_mapValue_apply, mapValue_splittingPoint]
  · rw [map_mul, map_mul, ← mapDomain_mapValue_apply, ← mapDomain_mapValue_apply,
      ← mapDomain_mapValue_apply, mapValue_splittingPoint, mapValue_cocharPoint]

/-- The formula for the conjugates of `λ`, for every unit. -/
private theorem mul_splittingPoint {n : WithConv (H →ₐ[k] A)} {w : X →* X}
    (hn : π.ConjugatesBy n w) {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) (u : Aˣ) :
    mapDomain ιG n * splittingPoint hε hψ A u =
      mapDomain ιG (mapDomain π (cocharPoint δ u)) * splittingPoint hε hψ A u *
        mapDomain ιG n := by
  -- Over `A[T, T⁻¹]` the formula holds for `T²`, and `T ↦ T²` is injective, so it holds for `T`.
  let L := MonoidAlgebra A (Multiplicative ℤ)
  let T : Lˣ := (MonoidAlgebra.of A (Multiplicative ℤ)).toHomUnits (.ofAdd 1)
  let i : A →ₐ[k] L := IsScalarTower.toAlgHom k A L
  let s : L →ₐ[k] L := MonoidAlgebra.mapDomainAlgHom k A (powMonoidHom 2)
  have hs : Function.Injective s := by
    have h : Function.Injective (powMonoidHom 2 : Multiplicative ℤ →* Multiplicative ℤ) :=
      pow_left_injective two_ne_zero
    refine fun x y hxy ↦ MonoidAlgebra.mapDomain_injective h ?_
    rw [← MonoidAlgebra.mapDomainAlgHom_apply (R := k),
      ← MonoidAlgebra.mapDomainAlgHom_apply (R := k)]
    exact hxy
  have hsi : s.comp i = i := by
    ext a
    simp [s, i, L]
  have hsT : Units.map (s : L →* L) T = T ^ 2 :=
    Units.ext (by simp [s, T, L, MonoidAlgebra.single_pow])
  have hT : mapDomain ιG (AlgHom.mapValue i n) * splittingPoint hε hψ L T =
      mapDomain ιG (mapDomain π (cocharPoint δ T)) * splittingPoint hε hψ L T *
        mapDomain ιG (AlgHom.mapValue i n) := by
    refine AlgHom.mapValue_injective hs ?_
    rw [(mapValue_mul_splittingPoint hε hψ _ δ s T).1,
      (mapValue_mul_splittingPoint hε hψ _ δ s T).2,
      AlgHom.mapValue_mapValue, hsi, hsT]
    exact mul_splittingPoint_sq hε hψ (hn.mapValue i) hδ T
  -- Specialize `T` to `u`.
  let e : L →ₐ[k] A := (point (R := A) (zpowersMulHom Aˣ u)).restrictScalars k
  have hei : e.comp i = .id k A :=
    AlgHom.ext fun a ↦ by simp [e, i, L]
  have heT : Units.map (e : L →* A) T = u :=
    Units.ext (by simp [e, T, L])
  have h := congrArg (AlgHom.mapValue e) hT
  rwa [(mapValue_mul_splittingPoint hε hψ _ δ e T).1, (mapValue_mul_splittingPoint hε hψ _ δ e T).2,
    AlgHom.mapValue_mapValue, hei, heT, AlgHom.mapValue_id, MonoidHom.id_apply] at h

/-- **The conjugates of `λ` by points that normalize the torus.** Suppose that `n` acts on `D(X)`
through `w`, and that the cocharacter `ψ ∘ w` of `D(X)` is `ψ` times the square of `δ`. Then
`n λ(u) n⁻¹ = δ(u) λ(u)` for every unit `u`, whether or not `u` has a square root. -/
theorem mapDomain_inl_mul_splittingPoint_mul_inv {n : WithConv (H →ₐ[k] A)} {w : X →* X}
    (hn : π.ConjugatesBy n w) {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) (u : Aˣ) :
    mapDomain ιG n * splittingPoint hε hψ A u * (mapDomain ιG n)⁻¹ =
      mapDomain ιG (mapDomain π (toConv (point ((zpowersMulHom Aˣ u).comp δ)))) *
        splittingPoint hε hψ A u := by
  rw [mul_splittingPoint hε hψ hn hδ, mul_inv_cancel_right, cocharPoint, pointsMulEquiv_symm_apply]

/-- The points of `D(X)` commute with `λ(u)`. -/
theorem commute_mapDomain_inl_splittingPoint (t : WithConv (MonoidAlgebra k X →ₐ[k] A)) (u : Aˣ) :
    Commute (mapDomain ιG (mapDomain π t)) (splittingPoint hε hψ A u) := by
  have h := mapDomain_inl_mul_splittingPoint_mul_inv hε hψ (conjugatesBy_mapDomain t)
    (δ := 1) (by rw [one_pow, one_mul, MonoidHom.comp_id]) u
  rw [MonoidHom.comp_one, ← pointsMulEquiv_symm_apply, map_one, map_one, map_one, one_mul,
    mul_inv_eq_iff_eq_mul] at h
  exact h

/-- Conjugation by `λ(q)` is trivial on `D(X)`. -/
theorem comp_conjugationBialgEquiv_splittingPoint (q : kˣ) :
    π.comp (CentralPushout.conjugationBialgEquiv (splittingPoint hε hψ k q)).toBialgHom = π := by
  let t : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X) := toConv (AlgHom.id k _)
  have h := CentralPushout.mapDomain_inl_mapDomain_conjugationBialgEquiv
    (splittingPoint hε hψ k q) (mapDomain π t)
  rw [mapValue_splittingPoint, ← (commute_mapDomain_inl_splittingPoint hε hψ t _).eq,
    mul_inv_cancel_right] at h
  have h' := mapDomain_injective_of_surjective _ (CentralPushout.inl_surjective hε _) h
  rw [← MonoidHom.comp_apply, ← mapDomain_comp, mapDomain_apply, mapDomain_apply, ofConv_toConv,
    AlgHom.id_comp, AlgHom.id_comp] at h'
  exact BialgHom.coe_toAlgHom_injective (toConv_injective h')

/-! ### Restriction of invariant functions to the torus -/

section Restrict

variable {τ : H →ₐc[k] H} {φ : X →* X}
  (hτ : π.comp τ = (MonoidAlgebra.mapDomainBialgHom k φ).comp π) (q : kˣ)

include hτ in
private theorem comp_comp_conjugationBialgEquiv :
    π.comp (τ.comp (CentralPushout.conjugationBialgEquiv (splittingPoint hε hψ k q)).toBialgHom) =
      (MonoidAlgebra.mapDomainBialgHom k φ).comp π := by
  rw [← BialgHom.comp_assoc, hτ, BialgHom.comp_assoc, comp_conjugationBialgEquiv_splittingPoint]

/-- **Restriction of invariant functions on the fibre over `q` to the torus**: the algebra map
`p ↦ (t ↦ p(t λ(q)))`. Its values are combinations of the characters of `D(X)` fixed by `φ`, the
endomorphism by which `τ` acts on the characters. No square root of `q` is used. -/
def torusRestrict : fibreClassFunctions hε q τ →ₐ[k] MonoidAlgebra k (fixedSubgroup φ) :=
  (twistedClassFunctionsRestrictFixed π (comp_comp_conjugationBialgEquiv hε hψ hτ q)).comp
    (fibreClassFunctionsEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) τ).toAlgHom

/-- The value of `torusRestrict p` at the restriction to the fixed characters of a point `t` of
`D(X)` is `p(t λ(q))`. -/
theorem point_torusRestrict (χ : X →* Aˣ) (p : fibreClassFunctions hε q τ) :
    point (χ.comp (fixedSubgroup φ).subtype) (torusRestrict hε hψ hτ q p) =
      evalFibre (mapDomain ιG (mapDomain π (toConv (point χ))) *
          splittingPoint hε hψ A (Units.map (algebraMap k A) q))
        (by simp) (p : FibreRing hε q) := by
  have hq : Units.map (Algebra.ofId k A : k →* A) q = Units.map (algebraMap k A) q :=
    Units.ext (by simp [Algebra.ofId_apply])
  rw [torusRestrict, AlgHom.comp_apply, point_twistedClassFunctionsRestrictFixed,
    AlgEquiv.coe_toAlgHom, coe_fibreClassFunctionsEquiv, ofConv_fibreEquiv]
  simp only [mapValue_splittingPoint, hq]

/-- **The symmetry of the restriction.** Let `n` be a rational point of `G` that is fixed by `τ` and
acts on `D(X)` through `w`, and suppose that `ψ ∘ w` is `ψ` times the square of `δ`. Then the
coefficient of `torusRestrict p` at `w x` is `q ^ δ(x)` times the coefficient at `x`. -/
theorem coeff_torusRestrict_of_eq {n : WithConv (H →ₐ[k] k)} {w : X →* X}
    (hn : π.ConjugatesBy n w) (hnτ : mapDomain τ n = n) (hw : Function.Injective w)
    {δ : X →* Multiplicative ℤ} (hδ : ψ.comp w = δ ^ 2 * ψ) {x y : fixedSubgroup φ}
    (hxy : w x = y) (p : fibreClassFunctions hε q τ) :
    (torusRestrict hε hψ hτ q p).coeff y =
      ↑(q ^ (δ x).toAdd) * (torusRestrict hε hψ hτ q p).coeff x := by
  have h : n * (mapDomain (τ.comp (CentralPushout.conjugationBialgEquiv
      (splittingPoint hε hψ k q)).toBialgHom) n)⁻¹ =
        mapDomain π (toConv (point ((zpowersMulHom kˣ q).comp δ))) := by
    refine mapDomain_injective_of_surjective _ (CentralPushout.inl_surjective hε
      (toMultiplicativeZMod_surjective 2)) ?_
    have hc := mapDomain_inl_mul_splittingPoint_mul_inv hε hψ hn hδ q
    rw [mapDomain_comp, MonoidHom.comp_apply, hnτ, map_mul, map_inv,
      CentralPushout.mapDomain_inl_mapDomain_conjugationBialgEquiv, Algebra.ofId_self,
      AlgHom.mapValue_id, MonoidHom.id_apply, mul_inv_rev, mul_inv_rev, inv_inv, ← mul_assoc,
      ← mul_assoc, hc, mul_inv_cancel_right]
  simpa [torusRestrict, ← hxy] using
    hn.algebraMap_coeff_apply_of_mem_twistedClassFunctions hw h
      (fibreClassFunctionsEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) τ p).property x

/-- **Comparison with a square root of `q`.** If `z² = q`, then `torusRestrict p`, as a function on
`D(X)`, is the restriction to `D(X)` of the function `g ↦ p([(g, z)])` on `G`, twisted by the
character `x ↦ z ^ ψ(x)`. -/
theorem mapDomain_torusRestrict_eq_charTwist {z : kˣ} (hz : z ^ 2 = q)
    (p : fibreClassFunctions hε q τ) :
    MonoidAlgebra.mapDomain Subtype.val (torusRestrict hε hψ hτ q p) =
      MonoidAlgebra.charTwist ((zpowersMulHom kˣ z).comp ψ)
        (π (fibreClassFunctionsEquivOfSq hε hz τ p : H)) := by
  -- Compare the two functions at the universal point `t` of `D(X)`.
  let c := (zpowersMulHom kˣ z).comp ψ
  let t : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X) := toConv (AlgHom.id k _)
  let t' : WithConv (MonoidAlgebra k X →ₐ[k] MonoidAlgebra k X) :=
    toConv (MonoidAlgebra.charTwist c).toAlgHom
  have htt' : t * cocharPoint ψ (Units.map (algebraMap k (MonoidAlgebra k X)) z) = t' := by
    refine ofConv_injective (MonoidAlgebra.algHom_ext (fun x ↦ ?_) (by ext))
    rw [MonoidAlgebra.convMul_algHom_single_one]
    simp [t, t', c, cocharPoint, pointsMulEquiv_symm_apply, ← map_zpow]
  have hpt : mapDomain ιG (mapDomain π t) *
      splittingPoint hε hψ _ (Units.map (algebraMap k (MonoidAlgebra k X)) q) =
        CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)
          (mapDomain π t', zpowersMulHom _ (Units.map (algebraMap k (MonoidAlgebra k X)) z)) := by
    rw [← hz, map_pow, splittingPoint_sq, pointsHom_cocharacter_eq, CentralPushout.mapDomain_inl,
      ← map_mul, ← htt', map_mul (mapDomain π)]
    exact congrArg _ (Prod.ext rfl (MonoidHom.ext fun _ ↦ one_mul _))
  have hq : Units.map (Algebra.ofId k (MonoidAlgebra k X) : k →* MonoidAlgebra k X) q =
      Units.map (algebraMap k (MonoidAlgebra k X)) q :=
    Units.ext (by simp [Algebra.ofId_apply])
  have h := ofConv_fibreEquiv (splittingPoint_ofConv_dCoordinate hε hψ q) (mapDomain π t)
    (p : FibreRing hε q)
  have h' := ofConv_fibreClassFunctionsEquivOfSq hε hz τ (mapDomain π t') p
  simp only [mapValue_splittingPoint, hq, hpt] at h
  rw [← h', mapDomain_apply_apply, mapDomain_apply_apply] at h
  rw [torusRestrict, AlgHom.comp_apply, mapDomain_twistedClassFunctionsRestrictFixed,
    AlgEquiv.coe_toAlgHom, coe_fibreClassFunctionsEquiv]
  exact h

end Restrict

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
    (q : kˣ) : Function.Injective (torusRestrict hε hψ hτ q) := by
  have h := R.twistedClassFunctionsRestrict_injective hH hg
    (comp_comp_conjugationBialgEquiv hε hψ hτ q)
  refine fun p p' hp ↦ (fibreClassFunctionsEquiv (splittingPoint_ofConv_dCoordinate hε hψ q)
    τ).injective (h (Subtype.ext ?_))
  rw [coe_twistedClassFunctionsRestrict, coe_twistedClassFunctionsRestrict]
  exact hp

end Reductive

end TauCeti.Langlands.CGroup
