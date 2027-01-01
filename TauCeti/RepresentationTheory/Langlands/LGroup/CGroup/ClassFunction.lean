/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.Algebra.AlgebraicGroup.DiagonalizableGroup.CentralPushout.Conjugation
public import TauCeti.Algebra.AlgebraicGroup.Hopf.ClassFunction.Twisted.Basic
public import TauCeti.RepresentationTheory.Langlands.LGroup.CGroup

/-!
# Invariant functions on the fibres of the C-group

Let `G` be an affine group over a commutative ring `k` with a central homomorphism `μ₂ → G`, and let
`E = (G × 𝔾ₘ) / μ₂`. The C-group of `G` is `E ⋊ W`, with the homomorphism `d` that sends
`[(g, z)] w` to `z²`. The elements `x` of the C-group over `w ∈ W` with `d x = q` form a copy of the
fibre of `E → 𝔾ₘ` over `q`, and `G` acts on them by conjugation. We study the regular functions on
this fibre that are invariant under this action. For `w` the Frobenius of an unramified group and
`q` the cardinality of the residue field, they are the target of the Satake isomorphism in its form
without a choice of a square root of `q`.

A rational point `y₀` of the fibre identifies `G` with the fibre, by `g ↦ g y₀`, and invariant
functions on the fibre with twisted class functions on `G`. The twist is the composite of the
action of `w` with conjugation by `y₀`. If `z² = q`, then `y₀ = [(1, z)]` is central, and one gets
the twisted class functions for the action of `w` alone, as for the L-group. This identification
depends on `z`.

## Main definitions

* `TauCeti.Langlands.CGroup.dCoordinate`: the function `[(g, z)] ↦ z²` on `E`.
* `TauCeti.Langlands.CGroup.FibreRing`: the coordinate ring of the fibre over `q`.
* `TauCeti.Langlands.CGroup.evalFibre`: evaluation at a point of the fibre.
* `TauCeti.Langlands.CGroup.fibreClassFunctions`: the functions on the fibre that are invariant
  under `y ↦ g y τ(g)⁻¹`, for an endomorphism `τ` of `G`.
* `TauCeti.Langlands.CGroup.fibreEquiv`: the isomorphism `k[fibre] ≃ k[G]` given by a rational point
  of the fibre.
* `TauCeti.Langlands.CGroup.fibreClassFunctionsEquiv` and
  `TauCeti.Langlands.CGroup.fibreClassFunctionsEquivOfSq`: the isomorphisms from the invariant
  functions to the twisted class functions, for a rational point of the fibre and for a square root
  of `q`.

## Main results

* `TauCeti.Langlands.CGroup.evalFibre_mul_mul_inv_of_mem`: the invariance holds for points with
  values in algebras in every universe.
* `TauCeti.Langlands.CGroup.ofConv_fibreEquiv` and
  `TauCeti.Langlands.CGroup.ofConv_fibreClassFunctionsEquivOfSq`: the values of the isomorphisms.
* `TauCeti.Langlands.CGroup.mem_fibreClassFunctions_iff_forall_conj`: the description by conjugation
  in the C-group.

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
  {W : Type v} [Group W] {ε : H →ₐc[k] MonoidAlgebra k (Multiplicative (ZMod 2))}
  (hε : HopfAlgebra.IsCentralPoint (toConv ε.toAlgHom))

/-- The coordinate ring of `(G × 𝔾ₘ) / μ₂`. -/
local notation "𝒪E" => centralPushout hε (toMultiplicativeZMod_surjective 2)

/-- The coordinate map of the homomorphism `G → (G × 𝔾ₘ) / μ₂`. -/
local notation "ιG" => CentralPushout.inl hε (toMultiplicativeZMod_surjective 2)

/-! ### The fibres of `d` -/

/-- The regular function `[(g, z)] ↦ z²` on `(G × 𝔾ₘ) / μ₂`. -/
def dCoordinate : 𝒪E :=
  CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
    (toMultiplicativeZMod_comp_powMonoidHom 2) (.single (.ofAdd 1) 1)

/-- The coordinate ring of the fibre over `q` of the homomorphism `(G × 𝔾ₘ) / μ₂ → 𝔾ₘ` that sends
`[(g, z)]` to `z²`. -/
abbrev FibreRing (q : kˣ) : Type u :=
  𝒪E ⧸ Ideal.span {dCoordinate hε - algebraMap k _ (q : k)}

section Points

variable {A : Type w} [CommRing A] [Algebra k A]

/-- The value of the function `[(g, z)] ↦ z²` at a point of `(G × 𝔾ₘ) / μ₂` is the value at `1` of
the character of `ℤ` given by the image of the point in `𝔾ₘ`. -/
theorem ofConv_dCoordinate (y : WithConv (𝒪E →ₐ[k] A)) :
    y.ofConv (dCoordinate hε) = DiagonalizableGroup.pointsMulEquiv (mapDomain
      (CentralPushout.toDiagonalizable hε (toMultiplicativeZMod_surjective 2)
        (toMultiplicativeZMod_comp_powMonoidHom 2)) y) (.ofAdd 1) := by
  simp [dCoordinate, DiagonalizableGroup.pointsMulEquiv_apply]

/-- The function `[(g, z)] ↦ z²` is multiplicative. -/
@[simp]
theorem mul_ofConv_dCoordinate (y y' : WithConv (𝒪E →ₐ[k] A)) :
    (y * y').ofConv (dCoordinate hε) =
      y.ofConv (dCoordinate hε) * y'.ofConv (dCoordinate hε) := by
  simp only [ofConv_dCoordinate, map_mul, _root_.mul_apply, Units.val_mul]

/-- The value of the function `[(g, z)] ↦ z²` at the class of `(g, χ)`, where `χ` is the character
`n ↦ z ^ n` of `ℤ`. -/
@[simp]
theorem mk_ofConv_dCoordinate (x : WithConv (H →ₐ[k] A) × (Multiplicative ℤ →* Aˣ)) :
    (CentralPushout.mk hε (toMultiplicativeZMod_surjective 2) x).ofConv (dCoordinate hε) =
      (x.2 (.ofAdd 1) : A) ^ 2 := by
  rw [ofConv_dCoordinate, CentralPushout.mapDomain_toDiagonalizable_mk, MulEquiv.apply_symm_apply]
  simp

/-- The function `[(g, z)] ↦ z²` is `1` on `G`. -/
theorem mapDomain_inl_ofConv_dCoordinate (g : WithConv (H →ₐ[k] A)) :
    (mapDomain ιG g).ofConv (dCoordinate hε) = 1 := by
  rw [CentralPushout.mapDomain_inl, mk_ofConv_dCoordinate]
  simp

/-- A point of `(G × 𝔾ₘ) / μ₂` is a point of `G` exactly when the function `[(g, z)] ↦ z²` is `1`
there. -/
theorem exists_mapDomain_inl_eq_iff {y : WithConv (𝒪E →ₐ[k] A)} :
    (∃ g, mapDomain ιG g = y) ↔ y.ofConv (dCoordinate hε) = 1 := by
  refine ⟨?_, fun h ↦ CentralPushout.exists_mapDomain_inl_eq hε _
    (toMultiplicativeZMod_comp_powMonoidHom 2) (ker_toMultiplicativeZMod_eq_range 2).le ?_⟩
  · rintro ⟨g, rfl⟩
    exact mapDomain_inl_ofConv_dCoordinate hε g
  · rw [← map_eq_one_iff _ (DiagonalizableGroup.pointsMulEquiv (R := k) (A := A)).injective]
    refine MonoidHom.ext_mint (Units.ext ?_)
    rw [← ofConv_dCoordinate, h, _root_.one_apply, Units.val_one]

variable {hε} {q : kˣ}

/-- The function `[(g, z)] ↦ z²` is invariant under `y ↦ g y h⁻¹` for points `g` and `h` of `G`. -/
theorem mul_mul_inv_ofConv_dCoordinate (g h : WithConv (H →ₐ[k] A)) (y : WithConv (𝒪E →ₐ[k] A)) :
    (mapDomain ιG g * y * (mapDomain ιG h)⁻¹).ofConv (dCoordinate hε) =
      y.ofConv (dCoordinate hε) := by
  rw [← map_inv, mul_ofConv_dCoordinate, mul_ofConv_dCoordinate, mapDomain_inl_ofConv_dCoordinate,
    mapDomain_inl_ofConv_dCoordinate, one_mul, mul_one]

/-- **Evaluation of the functions on the fibre over `q`** at a point `y` of `(G × 𝔾ₘ) / μ₂` in this
fibre. -/
def evalFibre (y : WithConv (𝒪E →ₐ[k] A)) (hy : y.ofConv (dCoordinate hε) = algebraMap k A q) :
    FibreRing hε q →ₐ[k] A :=
  Ideal.Quotient.liftₐ _ y.ofConv fun a ha ↦ by
    have h : Ideal.span {dCoordinate hε - algebraMap k _ (q : k)} ≤
        RingHom.ker y.ofConv.toRingHom := by
      rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker]
      simp [hy]
    exact RingHom.mem_ker.mp (h ha)

@[simp]
theorem evalFibre_mk (y : WithConv (𝒪E →ₐ[k] A))
    (hy : y.ofConv (dCoordinate hε) = algebraMap k A q) (p : 𝒪E) :
    evalFibre y hy (Ideal.Quotient.mk _ p) = y.ofConv p :=
  (rfl)

/-- Evaluation at a point is natural in the value algebra. -/
theorem comp_evalFibre {B : Type*} [CommRing B] [Algebra k B] (φ : A →ₐ[k] B)
    (y : WithConv (𝒪E →ₐ[k] A)) (hy : y.ofConv (dCoordinate hε) = algebraMap k A q) :
    φ.comp (evalFibre y hy) = evalFibre (AlgHom.mapValue φ y) (by
      rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hy, φ.commutes]) :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun p ↦ by
    simp [AlgHom.mapValue_apply]

end Points

section Generic

variable {hε} (q : kˣ)

variable (hε) in
/-- The tautological point of `(G × 𝔾ₘ) / μ₂` in the fibre over `q`, with values in the coordinate
ring of the fibre. -/
def fibrePoint : WithConv (𝒪E →ₐ[k] FibreRing hε q) :=
  toConv (Ideal.Quotient.mkₐ k _)

@[simp]
theorem fibrePoint_ofConv (p : 𝒪E) : (fibrePoint hε q).ofConv p = Ideal.Quotient.mk _ p :=
  (rfl)

/-- The tautological point lies in the fibre over `q`. -/
theorem fibrePoint_ofConv_dCoordinate :
    (fibrePoint hε q).ofConv (dCoordinate hε) = algebraMap k (FibreRing hε q) q := by
  rw [fibrePoint_ofConv, ← sub_eq_zero, ← Ideal.Quotient.mk_algebraMap, ← map_sub,
    Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.mem_span_singleton_self _

variable {q}

/-- Every point in the fibre over `q` is a specialization of the tautological point. -/
theorem mapValue_evalFibre_fibrePoint {A : Type w} [CommRing A] [Algebra k A]
    (y : WithConv (𝒪E →ₐ[k] A)) (hy : y.ofConv (dCoordinate hε) = algebraMap k A q) :
    AlgHom.mapValue (evalFibre y hy) (fibrePoint hε q) = y :=
  ofConv_injective <| AlgHom.ext fun p ↦ by simp [AlgHom.mapValue_apply]

/-- Evaluation at the tautological point is the identity. -/
theorem evalFibre_fibrePoint :
    evalFibre (fibrePoint hε q) (fibrePoint_ofConv_dCoordinate q) = AlgHom.id k _ :=
  Ideal.Quotient.algHom_ext _ <| AlgHom.ext fun p ↦ by simp

end Generic

/-! ### Invariant functions on the fibres -/

section ClassFunctions

variable {hε} (q : kˣ) (τ : H →ₐc[k] H)

variable (hε) in
/-- The functions on the fibre over `q` that are **invariant under twisted conjugation** by `G`,
`y ↦ g y τ(g)⁻¹`, for points with values in every commutative `k`-algebra. Here `τ` is an
endomorphism of `G`. -/
def fibreClassFunctions : Subalgebra k (FibreRing hε q) where
  carrier := {p | ∀ (A : Type u) [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A))
    (y : WithConv (𝒪E →ₐ[k] A)) (hy : y.ofConv (dCoordinate hε) = algebraMap k A q),
      evalFibre (mapDomain ιG g * y * (mapDomain ιG (mapDomain τ g))⁻¹)
        ((mul_mul_inv_ofConv_dCoordinate ..).trans hy) p = evalFibre y hy p}
  mul_mem' hp hp' A _ _ g y hy := by rw [map_mul, map_mul, hp, hp']
  add_mem' hp hp' A _ _ g y hy := by rw [map_add, map_add, hp, hp']
  algebraMap_mem' r A _ _ g y hy := by rw [AlgHom.commutes, AlgHom.commutes]

variable {q τ}

/-- The invariance of a function at a pair `(g, y)` implies the invariance at its
specializations. -/
private theorem evalFibre_mapValue_of_eq {A B : Type*} [CommRing A] [Algebra k A] [CommRing B]
    [Algebra k B] (φ : A →ₐ[k] B) {g : WithConv (H →ₐ[k] A)} {y : WithConv (𝒪E →ₐ[k] A)}
    {hy : y.ofConv (dCoordinate hε) = algebraMap k A q} {p : FibreRing hε q}
    (h : evalFibre (mapDomain ιG g * y * (mapDomain ιG (mapDomain τ g))⁻¹)
      ((mul_mul_inv_ofConv_dCoordinate ..).trans hy) p = evalFibre y hy p)
    {hy' : (AlgHom.mapValue φ y).ofConv (dCoordinate hε) = algebraMap k B q} :
    evalFibre (mapDomain ιG (AlgHom.mapValue φ g) * AlgHom.mapValue φ y *
        (mapDomain ιG (mapDomain τ (AlgHom.mapValue φ g)))⁻¹)
      ((mul_mul_inv_ofConv_dCoordinate ..).trans hy') p =
        evalFibre (AlgHom.mapValue φ y) hy' p := by
  have h' := congrArg φ h
  rw [← AlgHom.comp_apply, ← AlgHom.comp_apply, comp_evalFibre, comp_evalFibre] at h'
  simpa only [map_mul, map_inv, ← mapDomain_mapValue_apply] using h'

/-- A function in `fibreClassFunctions` is invariant under twisted conjugation, for points with
values in every commutative `k`-algebra. -/
theorem evalFibre_mul_mul_inv_of_mem {p : FibreRing hε q} (hp : p ∈ fibreClassFunctions hε q τ)
    {A : Type w} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A))
    (y : WithConv (𝒪E →ₐ[k] A)) (hy : y.ofConv (dCoordinate hε) = algebraMap k A q) :
    evalFibre (mapDomain ιG g * y * (mapDomain ιG (mapDomain τ g))⁻¹)
      ((mul_mul_inv_ofConv_dCoordinate ..).trans hy) p = evalFibre y hy p := by
  -- The universal pair takes values in `H ⊗ FibreRing hε q`, and `(g, y)` is a specialization.
  let y₀ := AlgHom.mapValue (Algebra.TensorProduct.includeRight (A := H)) (fibrePoint hε q)
  let g₀ : WithConv (H →ₐ[k] TensorProduct k H (FibreRing hε q)) :=
    toConv Algebra.TensorProduct.includeLeft
  let φ := Algebra.TensorProduct.lift g.ofConv (evalFibre y hy) fun _ _ ↦ .all _ _
  have hg : AlgHom.mapValue φ g₀ = g := by
    simp [φ, g₀, AlgHom.mapValue_apply]
  have hy' : AlgHom.mapValue φ y₀ = y := by
    refine ofConv_injective (AlgHom.ext fun x ↦ ?_)
    simp [φ, y₀, AlgHom.mapValue_apply]
  have hy₀ : y₀.ofConv (dCoordinate hε) = algebraMap k _ q := by
    simp [y₀, AlgHom.mapValue_apply, fibrePoint_ofConv_dCoordinate, -fibrePoint_ofConv]
  have h := evalFibre_mapValue_of_eq φ (hp _ g₀ y₀ hy₀) (hy' := hy'.symm ▸ hy)
  simpa only [hg, hy'] using h

end ClassFunctions

/-! ### The fibres as translates of `G` -/

section Chart

variable {hε} {q : kˣ}
  {y₀ : WithConv (centralPushout hε (toMultiplicativeZMod_surjective 2) →ₐ[k] k)}

private theorem mapValue_ofConv_dCoordinate (hy₀ : y₀.ofConv (dCoordinate hε) = q) (A : Type*)
    [CommRing A] [Algebra k A] :
    (AlgHom.mapValue (Algebra.ofId k A) y₀).ofConv (dCoordinate hε) = algebraMap k A q := by
  rw [AlgHom.mapValue_apply, ofConv_toConv, AlgHom.comp_apply, hy₀, Algebra.ofId_apply]

/-- The translate of a point of `G` by a point in the fibre over `q` lies in this fibre. -/
theorem mapDomain_inl_mul_ofConv_dCoordinate {A : Type*} [CommRing A] [Algebra k A]
    (hy₀ : y₀.ofConv (dCoordinate hε) = q) (g : WithConv (H →ₐ[k] A)) :
    (mapDomain ιG g * AlgHom.mapValue (Algebra.ofId k A) y₀).ofConv (dCoordinate hε) =
      algebraMap k A q := by
  rw [mul_ofConv_dCoordinate, mapDomain_inl_ofConv_dCoordinate, one_mul,
    mapValue_ofConv_dCoordinate hy₀]

/-- A point in the fibre over `q` is a translate of a point of `G` by a rational point in this
fibre. -/
theorem exists_mapDomain_inl_mul_eq {A : Type*} [CommRing A] [Algebra k A]
    (hy₀ : y₀.ofConv (dCoordinate hε) = q) {y : WithConv (𝒪E →ₐ[k] A)}
    (hy : y.ofConv (dCoordinate hε) = algebraMap k A q) :
    ∃ g, mapDomain ιG g * AlgHom.mapValue (Algebra.ofId k A) y₀ = y := by
  obtain ⟨g, hg⟩ := (exists_mapDomain_inl_eq_iff hε).mpr <|
    show (y * (AlgHom.mapValue (Algebra.ofId k A) y₀)⁻¹).ofConv (dCoordinate hε) = 1 by
      have h := mul_ofConv_dCoordinate hε (y * (AlgHom.mapValue (Algebra.ofId k A) y₀)⁻¹)
        (AlgHom.mapValue (Algebra.ofId k A) y₀)
      rw [inv_mul_cancel_right, hy, mapValue_ofConv_dCoordinate hy₀] at h
      exact ((q.isUnit.map (algebraMap k A)).mul_right_cancel ((one_mul _).trans h)).symm
  exact ⟨g, by rw [hg, inv_mul_cancel_right]⟩

/-- **The fibre over `q` is a translate of `G`**: for a rational point `y₀` in the fibre, this is
the isomorphism of coordinate rings given by `g ↦ g y₀`. -/
def fibreEquiv (hy₀ : y₀.ofConv (dCoordinate hε) = q) : FibreRing hε q ≃ₐ[k] H :=
  have h := exists_mapDomain_inl_mul_eq hy₀ (fibrePoint_ofConv_dCoordinate (hε := hε) q)
  AlgEquiv.ofAlgHom
    (evalFibre (mapDomain ιG (toConv (AlgHom.id k H)) * AlgHom.mapValue (Algebra.ofId k H) y₀)
      (mapDomain_inl_mul_ofConv_dCoordinate hy₀ _))
    h.choose.ofConv
    (by
      have hg := congrArg (AlgHom.mapValue (evalFibre _
        (mapDomain_inl_mul_ofConv_dCoordinate hy₀ (toConv (AlgHom.id k H))))) h.choose_spec
      rw [mapValue_evalFibre_fibrePoint, map_mul, AlgHom.mapValue_mapValue_ofId,
        ← mapDomain_mapValue_apply] at hg
      have hg' := mapDomain_injective_of_surjective _ (CentralPushout.inl_surjective hε _)
        (mul_right_cancel hg)
      rw [AlgHom.mapValue_apply] at hg'
      exact toConv_injective hg')
    (by
      rw [comp_evalFibre, ← evalFibre_fibrePoint (hε := hε) (q := q)]
      congr 1
      rw [map_mul, AlgHom.mapValue_mapValue_ofId, ← mapDomain_mapValue_apply, AlgHom.mapValue_apply,
        ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
      exact h.choose_spec)

/-- The value at a point `g` of `G` of the function on `G` given by a function on the fibre over
`q` is the value of the latter at `g y₀`. -/
theorem ofConv_fibreEquiv {A : Type*} [CommRing A] [Algebra k A]
    (hy₀ : y₀.ofConv (dCoordinate hε) = q) (g : WithConv (H →ₐ[k] A)) (p : FibreRing hε q) :
    g.ofConv (fibreEquiv hy₀ p) =
      evalFibre (mapDomain ιG g * AlgHom.mapValue (Algebra.ofId k A) y₀)
        (mapDomain_inl_mul_ofConv_dCoordinate hy₀ g) p := by
  have h : AlgHom.mapValue g.ofConv (mapDomain ιG (toConv (AlgHom.id k H)) *
      AlgHom.mapValue (Algebra.ofId k H) y₀) =
        mapDomain ιG g * AlgHom.mapValue (Algebra.ofId k A) y₀ := by
    rw [map_mul, AlgHom.mapValue_mapValue_ofId, ← mapDomain_mapValue_apply, AlgHom.mapValue_apply,
      ofConv_toConv, AlgHom.comp_id, toConv_ofConv]
  rw [fibreEquiv, AlgEquiv.ofAlgHom_apply, ← AlgHom.comp_apply, comp_evalFibre]
  simp only [h]

/-- **Invariant functions on the fibre over `q` are twisted class functions on `G`**, after
translation by a rational point `y₀` in the fibre, for the composite of `τ` with conjugation
by `y₀`. -/
theorem fibreEquiv_mem_twistedClassFunctions_iff (hy₀ : y₀.ofConv (dCoordinate hε) = q)
    {τ : H →ₐc[k] H} {p : FibreRing hε q} :
    fibreEquiv hy₀ p ∈
        twistedClassFunctions (τ.comp (CentralPushout.conjugationBialgEquiv y₀).toBialgHom) ↔
      p ∈ fibreClassFunctions hε q τ := by
  have key {A : Type u} [CommRing A] [Algebra k A] (g x : WithConv (H →ₐ[k] A)) :
      mapDomain ιG (g * x * (mapDomain
          (τ.comp (CentralPushout.conjugationBialgEquiv y₀).toBialgHom) g)⁻¹) *
            AlgHom.mapValue (Algebra.ofId k A) y₀ =
        mapDomain ιG g * (mapDomain ιG x * AlgHom.mapValue (Algebra.ofId k A) y₀) *
          (mapDomain ιG (mapDomain τ g))⁻¹ := by
    rw [mapDomain_comp, MonoidHom.comp_apply, map_mul, map_mul, map_inv,
      CentralPushout.mapDomain_inl_mapDomain_conjugationBialgEquiv]
    group
  rw [mem_twistedClassFunctions_iff_forall_commRing]
  refine ⟨fun h A _ _ g y hy ↦ ?_, fun h A _ _ g x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := exists_mapDomain_inl_mul_eq hy₀ hy
    simpa only [ofConv_fibreEquiv, key] using h A g x
  · simpa only [ofConv_fibreEquiv, key] using
      h A g _ (mapDomain_inl_mul_ofConv_dCoordinate hy₀ x)

/-- The isomorphism from the invariant functions on the fibre over `q` to the twisted class
functions on `G` for the composite of `τ` with conjugation by a rational point `y₀` in the fibre. It
is the translation by `y₀`. -/
def fibreClassFunctionsEquiv (hy₀ : y₀.ofConv (dCoordinate hε) = q) (τ : H →ₐc[k] H) :
    fibreClassFunctions hε q τ ≃ₐ[k]
      twistedClassFunctions (τ.comp (CentralPushout.conjugationBialgEquiv y₀).toBialgHom) :=
  ((fibreEquiv hy₀).subalgebraMap _).trans <| Subalgebra.equivOfEq _ _ <| by
    ext a
    obtain ⟨p, rfl⟩ := (fibreEquiv hy₀).surjective a
    rw [fibreEquiv_mem_twistedClassFunctions_iff]
    simp

@[simp]
theorem coe_fibreClassFunctionsEquiv (hy₀ : y₀.ofConv (dCoordinate hε) = q) (τ : H →ₐc[k] H)
    (p : fibreClassFunctions hε q τ) :
    (fibreClassFunctionsEquiv hy₀ τ p : H) = fibreEquiv hy₀ (p : FibreRing hε q) :=
  (rfl)

end Chart

section SquareRoot

variable {q z : kˣ}

/-- The point `[(1, z)]` lies in the fibre over `q` if `z² = q`. -/
theorem mk_one_ofConv_dCoordinate (hz : z ^ 2 = q) :
    (CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)
      (1, zpowersMulHom kˣ z)).ofConv (dCoordinate hε) = q := by
  simp [← hz]

/-- **A square root `z` of `q` identifies the invariant functions on the fibre over `q` with the
twisted class functions on `G`**, by translation by `[(1, z)]`. -/
def fibreClassFunctionsEquivOfSq (hz : z ^ 2 = q) (τ : H →ₐc[k] H) :
    fibreClassFunctions hε q τ ≃ₐ[k] twistedClassFunctions τ :=
  (fibreClassFunctionsEquiv (mk_one_ofConv_dCoordinate hε hz) τ).trans <|
    Subalgebra.equivOfEq _ _ <| by
      rw [CentralPushout.toBialgHom_conjugationBialgEquiv_mk]
      congr
      refine BialgHom.ext fun a ↦ ?_
      have h := AlgHom.congr_fun (HopfAlgebra.pointConjugationAlgHom_one (R := k) (H := H)) a
      rw [← HopfAlgebra.pointConjugationBialgEquiv_toAlgHom] at h
      exact congrArg τ h

/-- The value at `g` of the twisted class function given by an invariant function on the fibre over
`z²` is the value of the latter at `[(g, z)]`. -/
theorem ofConv_fibreClassFunctionsEquivOfSq (hz : z ^ 2 = q) (τ : H →ₐc[k] H)
    {A : Type*} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A))
    (p : fibreClassFunctions hε q τ) :
    g.ofConv (fibreClassFunctionsEquivOfSq hε hz τ p : H) =
      evalFibre (CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)
        (g, zpowersMulHom Aˣ (Units.map (algebraMap k A) z)))
          (by simp [← hz]) (p : FibreRing hε q) := by
  have h : mapDomain ιG g * AlgHom.mapValue (Algebra.ofId k A) (CentralPushout.mk hε
      (toMultiplicativeZMod_surjective 2) (1, zpowersMulHom kˣ z)) =
        CentralPushout.mk hε (toMultiplicativeZMod_surjective 2)
          (g, zpowersMulHom Aˣ (Units.map (algebraMap k A) z)) := by
    have hz' : (Units.map (Algebra.ofId k A : k →* A)).comp (zpowersMulHom kˣ z) =
        zpowersMulHom Aˣ (Units.map (algebraMap k A) z) :=
      MonoidHom.ext_mint (Units.ext (by simp [Algebra.ofId_apply]))
    rw [CentralPushout.mapDomain_inl, CentralPushout.mapValue_mk, ← map_mul, hz', map_one]
    exact congrArg _ (Prod.ext (mul_one _) (MonoidHom.ext fun _ ↦ one_mul _))
  refine (ofConv_fibreEquiv (mk_one_ofConv_dCoordinate hε hz) g (p : FibreRing hε q)).trans ?_
  simp only [h]

end SquareRoot

/-! ### Conjugation in the C-group -/

section CGroup

variable (σ : W →* Aut H) (hσ : ∀ w, ε.comp (σ w).asIso.hom.hom = ε)

variable {hε σ hσ} in
/-- The first component of an element `x` of the C-group lies in the fibre over `q` exactly when
`d x = q`. -/
theorem left_ofConv_dCoordinate_eq_iff {A : Type*} [CommRing A] [Algebra k A] {q : kˣ}
    {x : CGroup hε σ hσ A} : x.left.ofConv (dCoordinate hε) = algebraMap k A q ↔
      d hε σ hσ A x = Units.map (algebraMap k A) q := by
  rw [ofConv_dCoordinate, ← d_apply, Units.ext_iff, Units.coe_map, MonoidHom.coe_ofClass]

/-- **Invariant functions on the component of the C-group over `w` with `d = q`.** A function `p` on
the fibre over `q` lies in `fibreClassFunctions` for the automorphism of `G` given by `w` exactly
when `p(x) = p(y)` for all elements `x` and `y` of the C-group over `w` with `d x = d y = q` which
are conjugate under `G`, with values in every commutative `k`-algebra. -/
theorem mem_fibreClassFunctions_iff_forall_conj {q : kˣ} {w : W} {p : FibreRing hε q} :
    p ∈ fibreClassFunctions hε q ((σ w)⁻¹).asIso.hom.hom ↔
      ∀ (A : Type u) [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A)) (x y : CGroup hε σ hσ A)
        (hx : d hε σ hσ A x = Units.map (algebraMap k A) q)
        (hy : d hε σ hσ A y = Units.map (algebraMap k A) q),
        x.right = w → ofLGroup hε σ hσ A (inl g) * x * (ofLGroup hε σ hσ A (inl g))⁻¹ = y →
          evalFibre y.left (left_ofConv_dCoordinate_eq_iff.mpr hy) p =
            evalFibre x.left (left_ofConv_dCoordinate_eq_iff.mpr hx) p := by
  have key {A : Type u} [CommRing A] [Algebra k A] (g : WithConv (H →ₐ[k] A))
      (x : CGroup hε σ hσ A) :
      (ofLGroup hε σ hσ A (inl g) * x * (ofLGroup hε σ hσ A (inl g))⁻¹).left =
        mapDomain ιG g * x.left *
          (mapDomain ιG (mapDomain ((σ x.right)⁻¹).asIso.hom.hom g))⁻¹ := by
    rw [ofLGroup_inl, mk_apply, LGroup.conj_inl_left, ← map_inv (CentralPushout.mapAut ..),
      ← map_inv σ, CentralPushout.mapAut_apply_asIso_hom_hom, CentralPushout.mapDomain_map_mk,
      CentralPushout.mapDomain_inl, CentralPushout.mapDomain_inl, map_one]
  constructor
  · rintro h A _ _ g x _ hx hy rfl rfl
    simpa only [key] using h A g x.left (left_ofConv_dCoordinate_eq_iff.mpr hx)
  · intro h A _ _ g y hy
    have hx : d hε σ hσ A ⟨y, w⟩ = Units.map (algebraMap k A) q :=
      left_ofConv_dCoordinate_eq_iff.mp hy
    have h' := h A g ⟨y, w⟩ _ hx (by rw [map_mul, map_mul, map_inv, mul_inv_cancel_comm, hx])
      rfl rfl
    simpa only [key] using h'

end CGroup

end TauCeti.Langlands.CGroup
