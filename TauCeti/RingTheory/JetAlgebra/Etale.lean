/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.IsTensorProduct
public import Mathlib.RingTheory.Localization.Away.Basic
public import TauCeti.RingTheory.JetAlgebra.Truncation
import Mathlib.RingTheory.Localization.BaseChange
import TauCeti.RingTheory.Derivation.HasseSchmidt.Lifting

/-!
# Étale base change and localization of jet and arc algebras

Let `R → A → A'` be maps of commutative rings and `n ∈ ℕ ∪ {∞}`. The algebras of Hasse–Schmidt
derivations of order `n` of `A` and `A'` over `R`, that is, the jet algebras for `n = m` finite and
the arc algebras for `n = ∞`, form a commutative square with the projections `a ↦ a⁽⁰⁾`,

```
  A   →  HasseSchmidtAlgebra R A n
  ↓                ↓
  A'  →  HasseSchmidtAlgebra R A' n
```

and hence give a comparison map
`A' ⊗[A] HasseSchmidtAlgebra R A n → HasseSchmidtAlgebra R A' n`, `a' ⊗ a⁽ᵏ⁾ ↦ a'⁽⁰⁾ * a⁽ᵏ⁾`,
where the last `a` is the image of `a` in `A'`. On spectra it is the map
`J_n(Spec A') → Spec A' ×_{Spec A} J_n(Spec A)` recording the base point of a jet or arc and its
image in `Spec A`. We show that the comparison map is

* surjective if `A'` is formally unramified over `A`: the map of jet spaces is a closed immersion;
* injective if `A'` is formally smooth over `A`;
* bijective if `A'` is formally étale over `A`: the square above is a pushout.

The surjectivity holds because a subalgebra containing all `a'⁽⁰⁾` and all `a⁽ᵏ⁾` for `a` in the
image of `A` is everything, by induction on the order. The injectivity holds because jets and arcs
of `Spec A` lift to `Spec A'` through any lift of their base point: the Hasse–Schmidt derivation
`a ↦ 1 ⊗ a⁽ᵏ⁾` of `A` extends to `A'`, and the algebra map classifying an extension is a left
inverse of the comparison map. Both arguments treat jets and arcs uniformly.

Since localizations are formally étale, the algebra of Hasse–Schmidt derivations of a localization
`M⁻¹A` is the localization of that of `A` at the elements `a⁽⁰⁾` for `a ∈ M`. When `A` itself is
formally unramified over `R`, all jets and arcs are constant: the projection
`A → HasseSchmidtAlgebra R A n` is an isomorphism, with inverse the constant-jet map. Hence the
algebra of Hasse–Schmidt derivations of a formally unramified (resp. formally étale, étale) algebra
is again formally unramified (resp. formally étale, étale).

## Main definitions

* `TauCeti.HasseSchmidtAlgebra.projectionAlgebra`, `TauCeti.HasseSchmidtAlgebra.mapAlgebra`: the
  algebra structures given by the projection and by functoriality. They are not global instances.
* `TauCeti.HasseSchmidtAlgebra.tensorComparison`: the comparison map.
* `TauCeti.HasseSchmidtAlgebra.tensorEquivOfFormallyEtale`: étale base change, as an isomorphism
  `A' ⊗[A] HasseSchmidtAlgebra R A n ≃ₐ[A'] HasseSchmidtAlgebra R A' n`.
* `TauCeti.HasseSchmidtAlgebra.projectionEquivOfFormallyUnramified`: the projection as an
  isomorphism `A ≃ₐ[R] HasseSchmidtAlgebra R A n` for `A` formally unramified over `R`.

## Main results

* `TauCeti.HasseSchmidtAlgebra.tensorComparison_surjective_of_formallyUnramified`,
  `TauCeti.HasseSchmidtAlgebra.tensorComparison_injective_of_formallySmooth`,
  `TauCeti.HasseSchmidtAlgebra.tensorComparison_bijective_of_formallyEtale`.
* `TauCeti.HasseSchmidtAlgebra.isPushout_of_formallyEtale`: étale base change, as a pushout square.
* `TauCeti.HasseSchmidtAlgebra.isLocalization_algebraMapSubmonoid`,
  `TauCeti.HasseSchmidtAlgebra.isLocalization_away_jetCoord`: compatibility with localization.
* `TauCeti.HasseSchmidtAlgebra.projection_bijective_of_formallyUnramified`: jets and arcs of a
  formally unramified algebra are constant.
* `TauCeti.HasseSchmidtAlgebra.instFormallyUnramified`,
  `TauCeti.HasseSchmidtAlgebra.instFormallyEtale`, `TauCeti.HasseSchmidtAlgebra.instEtale`: jet and
  arc algebras of a formally unramified (resp. formally étale, étale) algebra are of the same kind.

## References

* P. Vojta, *Jets via Hasse–Schmidt derivations*, in *Diophantine geometry*, CRM Series 4,
  Ed. Norm., Pisa (2007), 335–361, Lemmas 3.3, 3.4 and 4.2 and Theorem 3.6.
-/

public section

noncomputable section

namespace TauCeti

namespace HasseSchmidtAlgebra

open scoped TensorProduct

/-! ### The algebra structures of the base change square -/

section Algebra

variable (R A A' : Type*) [CommRing R] [CommSemiring A] [CommSemiring A'] [Algebra R A']
  [Algebra A A'] (n : ℕ∞)

/-- The algebra of Hasse–Schmidt derivations of an `A`-algebra `A'` as an `A`-algebra through the
projection `A' → HasseSchmidtAlgebra R A' n`, `a ↦ a⁽⁰⁾`. For `A = A'` this is the algebra structure
of the projection itself.

This is not an instance: for `A = R` it agrees with the `R`-algebra structure of
`HasseSchmidtAlgebra R A' n` only propositionally. Use it as a local instance of low priority. -/
abbrev projectionAlgebra : Algebra A (HasseSchmidtAlgebra R A' n) :=
  ((projection R A' n : A' →+* HasseSchmidtAlgebra R A' n).comp (algebraMap A A')).toAlgebra

/-- For a tower `R → A → A'`, the algebra of Hasse–Schmidt derivations of `A'` as an algebra over
that of `A`, through the induced map `HasseSchmidtAlgebra R A n → HasseSchmidtAlgebra R A' n`.

This is not an instance: for `A = A'` it agrees with `Algebra.id` only propositionally. Use it as a
local instance of low priority. -/
abbrev mapAlgebra [Algebra R A] [IsScalarTower R A A'] :
    Algebra (HasseSchmidtAlgebra R A n) (HasseSchmidtAlgebra R A' n) :=
  (map (n := n) (IsScalarTower.toAlgHom R A A')).toRingHom.toAlgebra

end Algebra

attribute [local instance 100] projectionAlgebra mapAlgebra

section Algebra

variable {R A A' : Type*} [CommRing R] [CommSemiring A] [CommSemiring A'] [Algebra R A']
  [Algebra A A'] {n : ℕ∞}

@[simp]
theorem algebraMap_projectionAlgebra (a : A) :
    algebraMap A (HasseSchmidtAlgebra R A' n) a = jetCoord R n (algebraMap A A' a) 0 :=
  projection_apply _

instance isScalarTower_projectionAlgebra : IsScalarTower A A' (HasseSchmidtAlgebra R A' n) :=
  .of_algebraMap_eq fun _ ↦ by simp

variable [Algebra R A] [IsScalarTower R A A']

@[simp]
theorem algebraMap_mapAlgebra (x : HasseSchmidtAlgebra R A n) :
    algebraMap (HasseSchmidtAlgebra R A n) (HasseSchmidtAlgebra R A' n) x =
      map (IsScalarTower.toAlgHom R A A') x := (rfl)

instance isScalarTower_projectionAlgebra_left :
    IsScalarTower R A (HasseSchmidtAlgebra R A' n) :=
  .of_algebraMap_eq fun r ↦ by
    simp [← IsScalarTower.algebraMap_apply R A A']

instance isScalarTower_mapAlgebra :
    IsScalarTower A (HasseSchmidtAlgebra R A n) (HasseSchmidtAlgebra R A' n) :=
  .of_algebraMap_eq fun _ ↦ by simp

instance isScalarTower_mapAlgebra_left :
    IsScalarTower R (HasseSchmidtAlgebra R A n) (HasseSchmidtAlgebra R A' n) :=
  .of_algebraMap_eq fun r ↦ ((map (n := n) (IsScalarTower.toAlgHom R A A')).commutes r).symm

/-! ### The comparison map -/

variable (R A A' n) in
/-- The **comparison map** `A' ⊗[A] HasseSchmidtAlgebra R A n → HasseSchmidtAlgebra R A' n`,
`a' ⊗ x ↦ a'⁽⁰⁾ * map x`, for a tower `R → A → A'`. On spectra, it is the map
`J_n(Spec A') → Spec A' ×_{Spec A} J_n(Spec A)` sending a jet or arc to its base point and its image
in `Spec A`. -/
def tensorComparison : A' ⊗[A] HasseSchmidtAlgebra R A n →ₐ[A'] HasseSchmidtAlgebra R A' n :=
  Algebra.TensorProduct.productLeftAlgHom (Algebra.ofId A' _)
    (IsScalarTower.toAlgHom A (HasseSchmidtAlgebra R A n) (HasseSchmidtAlgebra R A' n))

@[simp]
theorem tensorComparison_tmul (a' : A') (x : HasseSchmidtAlgebra R A n) :
    tensorComparison R A A' n (a' ⊗ₜ x) =
      jetCoord R n a' 0 * map (IsScalarTower.toAlgHom R A A') x := by
  simp [tensorComparison, Algebra.ofId_apply]

end Algebra

section CommRing

variable {R A A' : Type*} [CommRing R] [CommRing A] [CommRing A'] [Algebra R A] [Algebra R A']
  [Algebra A A'] [IsScalarTower R A A'] {n : ℕ∞}

omit [Algebra R A] [IsScalarTower R A A'] in
/-- If `A'` is formally unramified over `A`, the algebra of Hasse–Schmidt derivations of `A'` is
generated by the elements `a'⁽⁰⁾` for `a' : A'` and the jet coordinates of the image of `A`. -/
private theorem eq_top_of_formallyUnramified [Algebra.FormallyUnramified A A']
    {S : Subalgebra R (HasseSchmidtAlgebra R A' n)} (h₀ : ∀ a' : A', jetCoord R n a' 0 ∈ S)
    (h : ∀ (k : ℕ) (a : A), jetCoord R n (algebraMap A A' a) k ∈ S) : S = ⊤ := by
  rw [eq_top_iff, ← adjoin_range_jetCoord, Algebra.adjoin_le_iff]
  rintro _ ⟨⟨a', k⟩, rfl⟩
  simpa using (universalDerivation R A' n).apply_mem_of_formallyUnramified (A := A) S.toSubring
    (by simpa using h₀) (by simpa using h) k a'

variable (R A A' n) in
/-- **The comparison map is surjective for formally unramified extensions** (Vojta, Lemma 3.4): if
`A'` is formally unramified over `A`, then `J_n(Spec A') → Spec A' ×_{Spec A} J_n(Spec A)` is a
closed immersion. -/
theorem tensorComparison_surjective_of_formallyUnramified [Algebra.FormallyUnramified A A'] :
    Function.Surjective (tensorComparison R A A' n) := by
  have h : ((tensorComparison R A A' n).restrictScalars R).range = ⊤ :=
    eq_top_of_formallyUnramified (A := A) (fun a' ↦ ⟨a' ⊗ₜ 1, by simp⟩)
      fun k a ↦ ⟨1 ⊗ₜ jetCoord R n a k, by simp⟩
  exact (AlgHom.range_eq_top ((tensorComparison R A A' n).restrictScalars R)).1 h

variable (R A A' n) in
/-- **The comparison map is injective for formally smooth extensions**: if `A'` is formally smooth
over `A`, then `A' ⊗[A] HasseSchmidtAlgebra R A n → HasseSchmidtAlgebra R A' n` is injective. -/
theorem tensorComparison_injective_of_formallySmooth [Algebra.FormallySmooth A A'] :
    Function.Injective (tensorComparison R A A' n) := by
  -- The Hasse–Schmidt derivation `a ↦ 1 ⊗ a⁽ᵏ⁾` of `A` extends to `A'`, with component of index
  -- zero `a' ↦ a' ⊗ 1`. It classifies a left inverse of the comparison map.
  let i : HasseSchmidtAlgebra R A n →ₐ[R] A' ⊗[A] HasseSchmidtAlgebra R A n :=
    Algebra.TensorProduct.includeRight.restrictScalars R
  obtain ⟨E, hE, hE₀⟩ := (homEquiv R A n _ i).exists_compAlgHom_eq_of_formallySmooth
    (Algebra.TensorProduct.includeLeft : A' →ₐ[R] A' ⊗[A] HasseSchmidtAlgebra R A n) (by
      ext a
      simp [i, Algebra.TensorProduct.tmul_one_eq_one_tmul])
  let r := (homEquiv R A' n _).symm E
  have hi : r.comp (map (IsScalarTower.toAlgHom R A A')) = i := by
    apply (homEquiv R A n _).injective
    rw [homEquiv_comp_map, Equiv.apply_symm_apply, hE]
  have h₀ (a' : A') : r (jetCoord R n a' 0) = a' ⊗ₜ 1 := by
    simpa [r] using congr($hE₀ a')
  have (x : A' ⊗[A] HasseSchmidtAlgebra R A n) : r (tensorComparison R A A' n x) = x := by
    induction x with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul a' x =>
      have hx : r (map (IsScalarTower.toAlgHom R A A') x) = 1 ⊗ₜ x := congr($hi x)
      simp [h₀, hx]
  exact Function.LeftInverse.injective this

variable (R A A' n) in
/-- **The comparison map is bijective for formally étale extensions** (Vojta, Theorem 3.6). -/
theorem tensorComparison_bijective_of_formallyEtale [Algebra.FormallyEtale A A'] :
    Function.Bijective (tensorComparison R A A' n) :=
  ⟨tensorComparison_injective_of_formallySmooth R A A' n,
    tensorComparison_surjective_of_formallyUnramified R A A' n⟩

variable (R A A' n) in
/-- **Étale base change** (Vojta, Theorem 3.6): if `A'` is formally étale over `A`, then
`HasseSchmidtAlgebra R A' n` is the base change `A' ⊗[A] HasseSchmidtAlgebra R A n`, through the
comparison map `a' ⊗ a⁽ᵏ⁾ ↦ a'⁽⁰⁾ * (algebraMap A A' a)⁽ᵏ⁾`. -/
def tensorEquivOfFormallyEtale [Algebra.FormallyEtale A A'] :
    A' ⊗[A] HasseSchmidtAlgebra R A n ≃ₐ[A'] HasseSchmidtAlgebra R A' n :=
  .ofBijective _ (tensorComparison_bijective_of_formallyEtale R A A' n)

@[simp]
theorem tensorEquivOfFormallyEtale_apply [Algebra.FormallyEtale A A']
    (x : A' ⊗[A] HasseSchmidtAlgebra R A n) :
    tensorEquivOfFormallyEtale R A A' n x = tensorComparison R A A' n x := (rfl)

@[simp]
theorem tensorEquivOfFormallyEtale_symm_jetCoord_zero [Algebra.FormallyEtale A A'] (a' : A') :
    (tensorEquivOfFormallyEtale R A A' n).symm (jetCoord R n a' 0) = a' ⊗ₜ 1 := by
  simp [AlgEquiv.symm_apply_eq]

@[simp]
theorem tensorEquivOfFormallyEtale_symm_jetCoord_algebraMap [Algebra.FormallyEtale A A'] (a : A)
    (k : ℕ) :
    (tensorEquivOfFormallyEtale R A A' n).symm (jetCoord R n (algebraMap A A' a) k) =
      1 ⊗ₜ jetCoord R n a k := by
  simp [AlgEquiv.symm_apply_eq]

@[simp]
theorem tensorEquivOfFormallyEtale_symm_map [Algebra.FormallyEtale A A']
    (x : HasseSchmidtAlgebra R A n) :
    (tensorEquivOfFormallyEtale R A A' n).symm (map (IsScalarTower.toAlgHom R A A') x) =
      1 ⊗ₜ x := by
  simp [AlgEquiv.symm_apply_eq]

variable (R A A' n) in
/-- **Étale base change** (Vojta, Theorem 3.6), as a pushout square: if `A'` is formally étale over
`A`, then `J_n(Spec A') = Spec A' ×_{Spec A} J_n(Spec A)`. -/
theorem isPushout_of_formallyEtale [Algebra.FormallyEtale A A'] :
    Algebra.IsPushout A A' (HasseSchmidtAlgebra R A n) (HasseSchmidtAlgebra R A' n) where
  out := .of_equiv (tensorEquivOfFormallyEtale R A A' n).toLinearEquiv fun x ↦ by
    simp

variable (R A' n) in
/-- **Localization** (Vojta, Lemma 4.2): if `A'` is the localization of `A` at `M`, then the algebra
of Hasse–Schmidt derivations of `A'` is the localization of that of `A` at the elements `a⁽⁰⁾` for
`a ∈ M`. -/
theorem isLocalization_algebraMapSubmonoid (M : Submonoid A) [IsLocalization M A'] :
    IsLocalization (Algebra.algebraMapSubmonoid (HasseSchmidtAlgebra R A n) M)
      (HasseSchmidtAlgebra R A' n) := by
  have : Algebra.FormallyEtale A A' := .of_isLocalization M
  exact (Algebra.isLocalization_iff_isPushout M A').2 (isPushout_of_formallyEtale R A A' n).symm

variable (R A' n) in
/-- **Localization away from an element** (Vojta, Lemma 4.2): the algebra of Hasse–Schmidt
derivations of `A_f` is the localization of that of `A` away from `f⁽⁰⁾`. On spectra, the jets and
arcs of the basic open `D(f)` are the jets and arcs of `Spec A` with base point in `D(f)`. -/
theorem isLocalization_away_jetCoord (f : A) [IsLocalization.Away f A'] :
    IsLocalization.Away (jetCoord R n f 0) (HasseSchmidtAlgebra R A' n) := by
  have := isLocalization_algebraMapSubmonoid R A' n (Submonoid.powers f)
  rwa [Algebra.algebraMapSubmonoid_powers, algebraMap_projectionAlgebra] at this

end CommRing

section Projection

variable (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] (n : ℕ∞)

/-- **Jets and arcs of a formally unramified algebra are constant** (Vojta, Lemma 3.3): if `A` is
formally unramified over `R`, the projection `a ↦ a⁽⁰⁾` is bijective, with inverse the constant-jet
map. -/
theorem projection_bijective_of_formallyUnramified [Algebra.FormallyUnramified R A] :
    Function.Bijective (projection R A n) := by
  refine ⟨Function.LeftInverse.injective (g := constantJet R A n) fun a ↦ by simp, ?_⟩
  rw [← AlgHom.range_eq_top]
  refine eq_top_of_formallyUnramified (A := R) (fun a ↦ ⟨a, by simp⟩)
    fun k r ↦ ⟨if k = 0 then algebraMap R A r else 0, ?_⟩
  split_ifs with hk <;> simp [hk]

variable {R A n}

/-- If `A` is formally unramified over `R`, the projection is also a left inverse of the
constant-jet map. -/
@[simp]
theorem jetCoord_constantJet_of_formallyUnramified [Algebra.FormallyUnramified R A]
    (x : HasseSchmidtAlgebra R A n) : jetCoord R n (constantJet R A n x) 0 = x := by
  obtain ⟨a, rfl⟩ := (projection_bijective_of_formallyUnramified R A n).surjective x
  simp

variable (R A n) in
/-- **Jets and arcs of a formally unramified algebra are constant** (Vojta, Lemma 3.3), as an
isomorphism: if `A` is formally unramified over `R`, then `a ↦ a⁽⁰⁾` identifies `A` with
`HasseSchmidtAlgebra R A n`, that is, `J_n(Spec A) = Spec A`. Its two directions are the projection
and the constant-jet map. -/
def projectionEquivOfFormallyUnramified [Algebra.FormallyUnramified R A] :
    A ≃ₐ[R] HasseSchmidtAlgebra R A n :=
  .ofAlgHom (projection R A n) (constantJet R A n) (AlgHom.ext fun x ↦ by simp)
    constantJet_comp_projection

@[simp]
theorem projectionEquivOfFormallyUnramified_apply [Algebra.FormallyUnramified R A] (a : A) :
    projectionEquivOfFormallyUnramified R A n a = jetCoord R n a 0 := by
  simp [projectionEquivOfFormallyUnramified]

@[simp]
theorem projectionEquivOfFormallyUnramified_symm_apply [Algebra.FormallyUnramified R A]
    (x : HasseSchmidtAlgebra R A n) :
    (projectionEquivOfFormallyUnramified R A n).symm x = constantJet R A n x := (rfl)

/-- **Jets and arcs of a formally unramified algebra are formally unramified**, since the
projection `A → HasseSchmidtAlgebra R A n` is then an isomorphism (Vojta, Lemma 3.3). -/
instance instFormallyUnramified [Algebra.FormallyUnramified R A] :
    Algebra.FormallyUnramified R (HasseSchmidtAlgebra R A n) :=
  .of_equiv (projectionEquivOfFormallyUnramified R A n)

/-- **Jets and arcs of a formally étale algebra are formally étale**, since the projection
`A → HasseSchmidtAlgebra R A n` is then an isomorphism (Vojta, Lemma 3.3). -/
instance instFormallyEtale [Algebra.FormallyEtale R A] :
    Algebra.FormallyEtale R (HasseSchmidtAlgebra R A n) :=
  .of_equiv (projectionEquivOfFormallyUnramified R A n)

/-- **Jets and arcs of an étale algebra are étale**, since the projection
`A → HasseSchmidtAlgebra R A n` is then an isomorphism (Vojta, Lemma 3.3). -/
instance instEtale [Algebra.Etale R A] : Algebra.Etale R (HasseSchmidtAlgebra R A n) :=
  .of_equiv (projectionEquivOfFormallyUnramified R A n)

end Projection

end HasseSchmidtAlgebra

end TauCeti
