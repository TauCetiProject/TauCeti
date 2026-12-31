/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RepresentationTheory.Coinvariants.CharTwist
public import TauCeti.RepresentationTheory.Smooth.Character
public import TauCeti.RepresentationTheory.Whittaker.Model
public import TauCeti.Topology.Algebra.Group.Profinite.UnitProOrder
import TauCeti.RepresentationTheory.Smooth.Coinvariants.Exact

/-!
# Whittaker coinvariants

Let `ρ` be a representation of a group `U` on a module `V` over a commutative ring `k`, and let
`ψ : U →* kˣ` be a character. The module of **Whittaker coinvariants**, or twisted Jacquet module,

`V_{U,ψ} = V ⧸ ⟨ρ(u) v - ψ(u) v⟩`

is the largest quotient of `V` on which `U` acts through `ψ`. Its linear forms are the
`ψ`-equivariant forms on `V`. In the main example `U` is the unipotent radical of a Borel subgroup
of a reductive group `G`, the character `ψ` is nondegenerate and `V` is a smooth representation of
`G`. Then the equivariant forms are the Whittaker functionals of `V`, and by Frobenius reciprocity
they are the maps from `V` to the smoothly induced representation of `ψ`.

The Whittaker coinvariants are the coinvariants of the twist of `ρ` by `ψ⁻¹`. So they are right
exact in `V`. They are exact on smooth representations if `U` is a directed union of compact
subgroups with pro-order invertible in `k`.

## Main definitions

* `Representation.WhittakerCoinvariants ρ ψ`: the module `V_{U,ψ}`, with the projection
  `Representation.WhittakerCoinvariants.mk ρ ψ` from `V`.
* `Representation.WhittakerCoinvariants.lift`, `Representation.WhittakerCoinvariants.map`: its
  universal property and its functoriality.
* `Representation.WhittakerCoinvariants.dualEquiv`: the linear forms on `V_{U,ψ}` are the
  equivariant maps from `ρ` to the line of `ψ`.
* `Representation.WhittakerCoinvariants.dualEquivInd`: for a smooth representation of `G` and a
  character `ψ` of a subgroup `H`, the linear forms on `V_{H,ψ}` are the intertwining maps from `V`
  to the smooth induction of `ψ`.
* `Representation.whittakerFunctionalsEquivDual`: the Whittaker functionals of a
  representation of `GLₙ₊₁(R)` are the linear forms on its Whittaker coinvariants.

## Main results

* `Representation.WhittakerCoinvariants.exact_map`,
  `Representation.WhittakerCoinvariants.map_surjective`: right exactness.
* `Representation.WhittakerCoinvariants.map_injective_of_isSmooth`: on smooth representations, left
  exactness.
* `Representation.isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants`,
  `Representation.finrank_whittakerFunctionals`: over a field, a representation of `GLₙ₊₁(R)` is
  generic exactly when its Whittaker coinvariants are nonzero, and both spaces have the same
  dimension.

## References

* I. N. Bernstein and A. V. Zelevinsky, *Induced representations of reductive `p`-adic groups I*,
  Ann. Sci. École Norm. Sup. (4) 10 (1977), 441–472, §1.8.
* C. J. Bushnell and G. Henniart, *The Local Langlands Conjecture for GL(2)*, Grundlehren der
  mathematischen Wissenschaften 335, Springer (2006), §8 and §36.
-/

public section

open Module TauCeti

namespace Representation

section General

variable {k U V W X : Type*} [CommRing k] [Monoid U] [AddCommGroup V] [Module k V]
  [AddCommGroup W] [Module k W] [AddCommGroup X] [Module k X]
  (ρ : Representation k U V) (ψ : U →* kˣ)

/-- The **Whittaker coinvariants** `V_{U,ψ}` of a representation `ρ` of `U` on `V` for a character
`ψ` of `U`: the quotient of `V` by the span of the vectors `ρ u v - ψ u • v`. They are the
coinvariants of the twist of `ρ` by `ψ⁻¹`. -/
abbrev WhittakerCoinvariants : Type _ :=
  Coinvariants (charTwist ψ⁻¹ ρ)

namespace WhittakerCoinvariants

/-- The projection of `V` onto the Whittaker coinvariants `V_{U,ψ}`. -/
abbrev mk : V →ₗ[k] ρ.WhittakerCoinvariants ψ :=
  Coinvariants.mk (charTwist ψ⁻¹ ρ)

/-- The group acts on the Whittaker coinvariants through `ψ`. -/
@[simp]
theorem mk_self_apply (u : U) (v : V) : mk ρ ψ (ρ u v) = (ψ u : k) • mk ρ ψ v := by
  rw [← map_smul, ← sub_eq_zero, ← map_sub, Coinvariants.mk_eq_zero]
  exact apply_sub_smul_mem_coinvariantsKer_charTwist_inv u v

variable {ρ ψ}

/-- **The universal property of the Whittaker coinvariants**: a linear map `f` with
`f (ρ u v) = ψ u • f v` factors through `V_{U,ψ}`. -/
def lift (f : V →ₗ[k] W) (hf : ∀ u v, f (ρ u v) = (ψ u : k) • f v) :
    ρ.WhittakerCoinvariants ψ →ₗ[k] W :=
  Coinvariants.lift _ f fun u ↦ LinearMap.ext fun v ↦ by
    simp [hf, smul_smul]

@[simp]
theorem lift_mk (f : V →ₗ[k] W) (hf : ∀ u v, f (ρ u v) = (ψ u : k) • f v) (v : V) :
    lift f hf (mk ρ ψ v) = f v :=
  Coinvariants.lift_mk ..

/-- If some `u` in `U` acts on `V` by a scalar `r` with `r - ψ u` a unit, then `V_{U,ψ} = 0`. -/
theorem subsingleton_of_forall_apply_eq_smul {u : U} {r : k} (hu : ∀ v, ρ u v = r • v)
    (hr : IsUnit (r - ψ u)) : Subsingleton (ρ.WhittakerCoinvariants ψ) := by
  refine subsingleton_of_forall_eq 0 fun x ↦ ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
  rw [← hr.smul_eq_zero, sub_smul, ← map_smul, ← hu, mk_self_apply, sub_self]

variable {σ : Representation k U W} {τ : Representation k U X}

variable (ψ) in
/-- The map of Whittaker coinvariants induced by an intertwining map. -/
noncomputable def map (f : IntertwiningMap ρ σ) :
    ρ.WhittakerCoinvariants ψ →ₗ[k] σ.WhittakerCoinvariants ψ :=
  Coinvariants.map _ _ (IntertwiningMap.charTwistLinearEquiv ψ⁻¹ f)

@[simp]
theorem map_mk (f : IntertwiningMap ρ σ) (v : V) : map ψ f (mk ρ ψ v) = mk σ ψ (f v) := by
  simp [map]

@[simp]
theorem map_id : map ψ (IntertwiningMap.id ρ) = LinearMap.id :=
  Coinvariants.hom_ext (LinearMap.ext fun v ↦ by simp)

theorem map_comp (g : IntertwiningMap σ τ) (f : IntertwiningMap ρ σ) :
    map ψ (g.comp f) = map ψ g ∘ₗ map ψ f :=
  Coinvariants.hom_ext (LinearMap.ext fun v ↦ by simp)

/-- A surjective intertwining map is surjective on Whittaker coinvariants. -/
theorem map_surjective {f : IntertwiningMap ρ σ} (hf : Function.Surjective f) :
    Function.Surjective (map ψ f) :=
  IntertwiningMap.coinvariantsMap_surjective (by simpa using hf)

/-- **Whittaker coinvariants are right exact**: if `V → W → X → 0` is exact, then so is
`V_{U,ψ} → W_{U,ψ} → X_{U,ψ}`. The last map is surjective by
`Representation.WhittakerCoinvariants.map_surjective`. -/
theorem exact_map {f : IntertwiningMap ρ σ} {g : IntertwiningMap σ τ} (h : Function.Exact f g)
    (hg : Function.Surjective g) : Function.Exact (map ψ f) (map ψ g) :=
  IntertwiningMap.exact_coinvariantsMap (by simpa using h) (by simpa using hg)

end WhittakerCoinvariants

end General

section Dual

variable {k U V : Type*} [CommRing k] [Monoid U] [AddCommGroup V] [Module k V]

/-- **Linear forms on the Whittaker coinvariants**: the dual of `V_{U,ψ}` is the space of
`U`-equivariant maps from `V` to the line of `ψ`, that is, of linear forms `ℓ` with
`ℓ (ρ u v) = ψ u * ℓ v`. -/
def WhittakerCoinvariants.dualEquiv (ρ : Representation k U V) (ψ : U →* kˣ) :
    Dual k (ρ.WhittakerCoinvariants ψ) ≃ₗ[k] IntertwiningMap ρ (ofLinearCharacter ψ) where
  toFun ℓ := (ℓ ∘ₗ mk ρ ψ).intertwiningMap_of_isIntertwiningMap _ _ fun u v ↦ by
    simp
  invFun f := lift f.toLinearMap fun u v ↦ by
    simpa using f.isIntertwining _ _ u v
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := Coinvariants.hom_ext (LinearMap.ext fun v ↦ by simp)
  right_inv _ := IntertwiningMap.ext (LinearMap.ext fun v ↦ by simp)

@[simp]
theorem WhittakerCoinvariants.dualEquiv_apply_apply (ρ : Representation k U V) (ψ : U →* kˣ)
    (ℓ : Dual k (ρ.WhittakerCoinvariants ψ)) (v : V) : dualEquiv ρ ψ ℓ v = ℓ (mk ρ ψ v) :=
  (rfl)

@[simp]
theorem WhittakerCoinvariants.dualEquiv_symm_apply_mk (ρ : Representation k U V) (ψ : U →* kˣ)
    (f : IntertwiningMap ρ (ofLinearCharacter ψ)) (v : V) :
    (dualEquiv ρ ψ).symm f (mk ρ ψ v) = f v :=
  lift_mk f.toLinearMap (fun u v ↦ by simpa using f.isIntertwining _ _ u v) v

end Dual

section Smooth

variable {k G V W ι : Type*} [CommRing k] [Group G] [TopologicalSpace G]
  [SeparatelyContinuousMul G] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {ρ : Representation k G V} {σ : Representation k G W}
  {K : ι → Subgroup G} [∀ i, CompactSpace (K i)]

/-- **Whittaker coinvariants are left exact on smooth representations.** Let `U` be the union of a
directed family of compact subgroups with pro-order invertible in `k`, and let `ψ` be a smooth
character of `U`. An injective map into a smooth representation of `U` is injective on Whittaker
coinvariants. -/
theorem WhittakerCoinvariants.map_injective_of_isSmooth [IsSmooth σ] {ψ : G →* kˣ}
    (hψ : IsSmoothCharacter ψ) {f : IntertwiningMap ρ σ} (hf : Function.Injective f)
    (hK : Directed (· ≤ ·) K) (hU : ⨆ i, K i = ⊤) (hk : ∀ i, HasUnitProOrder k (K i)) :
    Function.Injective (map ψ f) := by
  have : IsSmooth ρ := .of_injective f hf
  have := hψ.inv.isSmooth_charTwist ρ
  have := hψ.inv.isSmooth_charTwist σ
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ ?_
  obtain ⟨v, rfl⟩ := Coinvariants.mk_surjective _ x
  have htop : Function.Surjective (⊤ : Subgroup G).subtype := fun g ↦ ⟨⟨g, Subgroup.mem_top g⟩, rfl⟩
  have h := (IntertwiningMap.charTwistLinearEquiv ψ⁻¹ f).apply_mem_coinvariantsKer_iff_of_injective
    (by simpa using hf) hK hU.symm hk (v := v)
  rw [coinvariantsKer_comp_of_surjective _ _ htop, coinvariantsKer_comp_of_surjective _ _ htop,
    IntertwiningMap.coe_charTwistLinearEquiv] at h
  rw [map_mk, Coinvariants.mk_eq_zero, h] at hx
  exact (Coinvariants.mk_eq_zero _).2 hx

/-- **Frobenius reciprocity for the Whittaker coinvariants.** Let `ρ` be a smooth representation of
`G` and `ψ` a character of a subgroup `H`. The linear forms on the Whittaker coinvariants `V_{H,ψ}`
are the intertwining maps from `ρ` to the smooth induction of `ψ`, the space of smooth functions `f`
on `G` with `f (h g) = ψ h * f g`. The form `ℓ` corresponds to `v ↦ (g ↦ ℓ [ρ g v])`. -/
def WhittakerCoinvariants.dualEquivInd (ρ : Representation k G V) [IsSmooth ρ] {H : Subgroup G}
    (ψ : H →* kˣ) :
    Dual k (WhittakerCoinvariants (ρ.comp H.subtype) ψ) ≃ₗ[k]
      IntertwiningMap ρ
        ((ofLinearCharacter ψ).coind H.subtype).smoothVectors.toRepresentation :=
  ((dualEquiv _ ψ).trans (coindLiftEquiv H.subtype ρ (ofLinearCharacter ψ))).trans
    { toFun f := f.liftSmoothVectors
      invFun f := (Subrepresentation.subtype _).comp f
      map_add' _ _ := by ext; simp
      map_smul' _ _ := by ext; simp
      left_inv f := f.subtype_comp_liftSmoothVectors
      right_inv f := (IntertwiningMap.liftSmoothVectors_unique _ f rfl).symm }

/-- The function on `G` attached to a linear form `ℓ` on `V_{H,ψ}` and a vector `v` is
`g ↦ ℓ [ρ g v]`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivInd_apply_apply_val_val (ρ : Representation k G V)
    [IsSmooth ρ] {H : Subgroup G} (ψ : H →* kˣ)
    (ℓ : Dual k (WhittakerCoinvariants (ρ.comp H.subtype) ψ)) (v : V) (g : G) :
    (dualEquivInd ρ ψ ℓ v).val.val g = ℓ (mk _ ψ (ρ g v)) := by
  simp [dualEquivInd]

/-- The linear form on `V_{H,ψ}` attached to an intertwining map `Φ` from `ρ` to the smooth
induction of `ψ` sends the class of `v` to the value of `Φ v` at `1`. -/
@[simp]
theorem WhittakerCoinvariants.dualEquivInd_symm_apply_mk (ρ : Representation k G V)
    [IsSmooth ρ] {H : Subgroup G} (ψ : H →* kˣ)
    (Φ : IntertwiningMap ρ
      ((ofLinearCharacter ψ).coind H.subtype).smoothVectors.toRepresentation) (v : V) :
    (dualEquivInd ρ ψ).symm Φ (mk _ ψ v) = (Φ v).val.val 1 := by
  obtain ⟨ℓ, rfl⟩ := (dualEquivInd ρ ψ).surjective Φ
  simp

end Smooth

section GeneralLinearGroup

variable {R k V : Type*} [Ring R] {n : ℕ}

open UpperUnitriangularGroup

/-- **Whittaker functionals are the linear forms on the Whittaker coinvariants**, for a
representation of `GLₙ₊₁(R)` and an additive character `ψ` of `R`. The coinvariants are those of
the group of upper unitriangular matrices for the character `u ↦ ψ (∑ᵢ uᵢ,ᵢ₊₁)`. -/
def whittakerFunctionalsEquivDual [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ) :
    ρ.whittakerFunctionals ψ ≃ₗ[k]
      Dual k (WhittakerCoinvariants (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype)
        (adjacentChar ψ 1)) :=
  (whittakerFunctionalsIntertwiningMapEquiv ρ ψ).trans (WhittakerCoinvariants.dualEquiv _ _).symm

/-- The linear form of a Whittaker functional `ℓ` sends the class of `v` to `ℓ v`. -/
@[simp]
theorem whittakerFunctionalsEquivDual_apply_mk [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)
    (ℓ : ρ.whittakerFunctionals ψ) (v : V) :
    ρ.whittakerFunctionalsEquivDual ψ ℓ (WhittakerCoinvariants.mk _ _ v) = (ℓ : Dual k V) v := by
  simp [whittakerFunctionalsEquivDual]

/-- The Whittaker functional of a linear form `f` on the Whittaker coinvariants sends `v` to the
value of `f` at the class of `v`. -/
@[simp]
theorem coe_whittakerFunctionalsEquivDual_symm_apply [CommRing k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (GL (Fin (n + 1)) R) V) (ψ : AddChar R kˣ)
    (f : Dual k (WhittakerCoinvariants
      (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1))) (v : V) :
    ((ρ.whittakerFunctionalsEquivDual ψ).symm f : Dual k V) v =
      f (WhittakerCoinvariants.mk _ _ v) := by
  simp [whittakerFunctionalsEquivDual]

variable [Field k] [AddCommGroup V] [Module k V]
  {ρ : Representation k (GL (Fin (n + 1)) R) V} {ψ : AddChar R kˣ}

/-- Over a field, a representation of `GLₙ₊₁(R)` is generic exactly when its Whittaker coinvariants
are nonzero. -/
theorem isWhittakerGeneric_iff_nontrivial_whittakerCoinvariants :
    ρ.IsWhittakerGeneric ψ ↔
      Nontrivial (WhittakerCoinvariants
        (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1)) := by
  rw [isWhittakerGeneric_iff_ne_bot, ← Submodule.nontrivial_iff_ne_bot,
    (ρ.whittakerFunctionalsEquivDual ψ).toEquiv.nontrivial_congr, nontrivial_dual_iff]

variable (ρ ψ) in
/-- Over a field, the spaces of Whittaker functionals and of Whittaker coinvariants have the same
dimension. Both sides are `0` if the dimension is infinite. -/
theorem finrank_whittakerFunctionals :
    finrank k (ρ.whittakerFunctionals ψ) =
      finrank k (WhittakerCoinvariants
        (ρ.comp (upperUnitriangularGroup (Fin (n + 1)) R).subtype) (adjacentChar ψ 1)) := by
  rw [(ρ.whittakerFunctionalsEquivDual ψ).finrank_eq, Subspace.dual_finrank_eq]

end GeneralLinearGroup

end Representation
