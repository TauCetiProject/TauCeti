/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.NewtonPoint
public import TauCeti.RepresentationTheory.Cyclic.ZPowers
import TauCeti.GroupTheory.FixedSubgroup.Lang

/-!
# Twisted conjugacy classes of character groups

Let `X` and `U` be commutative groups, `s` an automorphism of `X` and `φ` an endomorphism of `U`.
The group `X →* U` carries the endomorphism `b ↦ φ ∘ b ∘ s⁻¹`. If `X` is the character group of a
split torus `T` and `U = Lˣ`, this is the group of points `T(L)` with a Frobenius endomorphism.

Let `o : U →* ℤ` be a `φ`-invariant homomorphism, for instance the normalized valuation of `L`.
Composition with `o` sends `b : X →* U` to the element `x ↦ o (b x)` of the dual `X^∨ = Hom(X, ℤ)`,
which is the group of cocharacters of `T`. This file proves that the induced map from the twisted
conjugacy classes `b ∼ g b (φ ∘ g ∘ s⁻¹)⁻¹` to the coinvariants of `s` on `X^∨` is a bijection, if

* `X` is a projective `ℤ`-module,
* `o` is surjective, and
* `sⁿ = 1` for some `n` such that every `u` in the kernel of `o` has the form `z / φⁿ z`.

For surjectivity one uses the homomorphisms `x ↦ u ^ λ(x)` with `o u = 1`. For injectivity, let
`o ∘ b = 1`. Then `b` lifts along `z ↦ z / φⁿ z` to some `c : X →* U`, because `X` is projective,
and `b` is a value of the Lang map of the `n`-th iterate of the endomorphism of `X →* U`, because
`sⁿ = 1`. So it is a value of the Lang map of the endomorphism itself.

## Main definitions

* `MonoidHom.conjComp s φ`: the endomorphism `b ↦ φ ∘ b ∘ s⁻¹` of `X →* U`.
* `MulEquiv.cocharacterAddEquiv s`: the automorphism `λ ↦ λ ∘ s⁻¹` of `X^∨`.
* `MonoidHom.toCocharacter o`: the homomorphism `b ↦ o ∘ b` from `X →* U` to `X^∨`.
* `MonoidHom.ofCocharacter u`: the homomorphism from `X^∨` to `X →* U` sending `λ` to
  `x ↦ u ^ λ(x)`.
* `MonoidHom.conjCompClassesEquiv`: the bijection from the twisted conjugacy classes of `X →* U` to
  the coinvariants of `s` on `X^∨`.
* `MulEquiv.cocharacterAverage`: the average of an element of `X^∨` under `s`, in `X^∨ ⊗ ℚ`.

## Main results

* `MonoidHom.exists_comp_eq_of_range_le`: a homomorphism from a projective commutative group lifts
  along `f` if its values are values of `f`.
* `MonoidHom.ker_toCocharacter_subset_range_commutatorMap`: the kernel of `b ↦ o ∘ b` consists of
  values of the Lang map.

## References

* R. E. Kottwitz, *Isocrystals with additional structure*, Compositio Math. 56 (1985), 201–220,
  Section 2, for the classes of an unramified torus.
-/

public section

open Function Representation TensorProduct

namespace MulEquiv

variable {X : Type*} [CommGroup X] (s : X ≃* X)

/-- The automorphism `λ ↦ λ ∘ s⁻¹` of the dual `Hom(X, ℤ)` of a commutative group `X`, for an
automorphism `s` of `X`. -/
def cocharacterAddEquiv : Module.Dual ℤ (Additive X) ≃+ Module.Dual ℤ (Additive X) :=
  s.toAdditive.toIntLinearEquiv.symm.dualMap.toAddEquiv

@[simp]
theorem cocharacterAddEquiv_apply_ofMul (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.cocharacterAddEquiv l (.ofMul x) = l (.ofMul (s.symm x)) :=
  (rfl)

@[simp]
theorem cocharacterAddEquiv_symm_apply_ofMul (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.cocharacterAddEquiv.symm l (.ofMul x) = l (.ofMul (s x)) :=
  (rfl)

/-- The iterates of `λ ↦ λ ∘ s⁻¹` are `λ ↦ λ ∘ s⁻ⁿ`. -/
theorem iterate_cocharacterAddEquiv_apply_ofMul (n : ℕ) (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.cocharacterAddEquiv^[n] l (.ofMul x) = l (.ofMul (s.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', cocharacterAddEquiv_apply_ofMul, ih, iterate_succ_apply]

/-- If the `n`-th iterate of `s` is the identity, so is the `n`-th iterate of `λ ↦ λ ∘ s⁻¹`. -/
theorem isPeriodicPt_cocharacterAddEquiv {n : ℕ} (hs : ∀ x, IsPeriodicPt s n x)
    (l : Module.Dual ℤ (Additive X)) : IsPeriodicPt s.cocharacterAddEquiv n l :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, iterate_cocharacterAddEquiv_apply_ofMul,
      ((hs _).to_leftInverse (LeftInverse.iterate s.symm_apply_apply n)).eq]

end MulEquiv

namespace MonoidHom

variable {X U V : Type*} [CommGroup X] [CommGroup U] [CommGroup V]

/-- A homomorphism `b : X →* V` from a commutative group which is projective over `ℤ` lifts along
`f : U →* V` if all its values are values of `f`. -/
theorem exists_comp_eq_of_range_le [Module.Projective ℤ (Additive X)] {f : U →* V} {b : X →* V}
    (h : b.range ≤ f.range) : ∃ c : X →* U, f.comp c = b := by
  let f' : Additive U →ₗ[ℤ] Additive f.range := f.rangeRestrict.toAdditive.toIntLinearMap
  let b' : Additive X →ₗ[ℤ] Additive f.range :=
    (b.codRestrict f.range fun x ↦ h ⟨x, rfl⟩).toAdditive.toIntLinearMap
  obtain ⟨c, hc⟩ := Module.projective_lifting_property f' b' f.rangeRestrict_surjective
  exact ⟨MonoidHom.toAdditive.symm c.toAddMonoidHom,
    MonoidHom.ext fun x ↦ congr((($hc (.ofMul x)).toMul : V))⟩

section ConjComp

variable (s : X ≃* X) (φ : U →* U)

/-- The endomorphism `b ↦ φ ∘ b ∘ s⁻¹` of the group of homomorphisms from `X` to `U`. -/
def conjComp : (X →* U) →* (X →* U) :=
  (compHom φ).comp (compHom' s.symm.toMonoidHom)

@[simp]
theorem conjComp_apply_apply (b : X →* U) (x : X) : conjComp s φ b x = φ (b (s.symm x)) :=
  (rfl)

/-- The iterates of `b ↦ φ ∘ b ∘ s⁻¹` are `b ↦ φⁿ ∘ b ∘ s⁻ⁿ`. -/
theorem iterate_conjComp_apply_apply (n : ℕ) (b : X →* U) (x : X) :
    (conjComp s φ)^[n] b x = φ^[n] (b (s.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', conjComp_apply_apply, ih, ← iterate_succ_apply' φ,
      ← iterate_succ_apply s.symm]

end ConjComp

section Cocharacter

/-- Composition with `o : U →* ℤ`, as a homomorphism from the group of homomorphisms `X →* U` to
the dual `Hom(X, ℤ)`. -/
def toCocharacter (o : U →* Multiplicative ℤ) :
    (X →* U) →* Multiplicative (Module.Dual ℤ (Additive X)) where
  toFun b := .ofAdd (o.comp b).toAdditiveLeft.toIntLinearMap
  map_one' := Multiplicative.toAdd.injective <| LinearMap.ext fun x ↦ by simp
  map_mul' b c := Multiplicative.toAdd.injective <| LinearMap.ext fun x ↦ by simp

@[simp]
theorem toAdd_toCocharacter_apply_ofMul (o : U →* Multiplicative ℤ) (b : X →* U) (x : X) :
    (toCocharacter o b).toAdd (.ofMul x) = (o (b x)).toAdd :=
  (rfl)

theorem mem_ker_toCocharacter {o : U →* Multiplicative ℤ} {b : X →* U} :
    b ∈ (toCocharacter (X := X) o).ker ↔ b.range ≤ o.ker := by
  rw [mem_ker, ← Multiplicative.toAdd.injective.eq_iff, LinearMap.ext_iff]
  simp [Additive.forall, IsMemLE.le_iff_mem_imp_mem, mem_ker]

/-- The homomorphism from the dual `Hom(X, ℤ)` to the group of homomorphisms `X →* U` which sends
`λ` to `x ↦ u ^ λ(x)`, for `u : U`. If `X` is the character group of a torus `T` and `U = Lˣ`, then
`λ` is a cocharacter of `T` and its image is the point `λ(u)` of `T`. -/
def ofCocharacter (u : U) : Multiplicative (Module.Dual ℤ (Additive X)) →* (X →* U) where
  toFun l := (zpowersHom U u).comp (AddMonoidHom.toMultiplicativeRight l.toAdd.toAddMonoidHom)
  map_one' := MonoidHom.ext fun x ↦ by simp
  map_mul' l m := MonoidHom.ext fun x ↦ by simp [zpow_add]

@[simp]
theorem ofCocharacter_apply_apply (u : U) (l : Multiplicative (Module.Dual ℤ (Additive X)))
    (x : X) : ofCocharacter u l x = u ^ l.toAdd (.ofMul x) := by
  simp [ofCocharacter]

/-- If `o u = 1`, then `λ` is recovered from the homomorphism `x ↦ u ^ λ(x)`. -/
theorem toCocharacter_ofCocharacter {o : U →* Multiplicative ℤ} {u : U}
    (hu : o u = .ofAdd 1) (l : Multiplicative (Module.Dual ℤ (Additive X))) :
    toCocharacter o (ofCocharacter u l) = l :=
  Multiplicative.toAdd.injective <| LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toCocharacter_apply_ofMul]
    simp [hu]

/-- If `o` is surjective, every element of the dual of `X` has the form `o ∘ b`. -/
theorem toCocharacter_surjective {o : U →* Multiplicative ℤ} (ho : Surjective o) :
    Surjective (toCocharacter (X := X) o) :=
  fun l ↦
    let ⟨_, hu⟩ := ho (.ofAdd 1)
    ⟨_, toCocharacter_ofCocharacter hu l⟩

end Cocharacter

section Classes

variable {s : X ≃* X} {φ : U →* U} {o : U →* Multiplicative ℤ}

/-- If `o` is `φ`-invariant, `b ↦ o ∘ b` intertwines `b ↦ φ ∘ b ∘ s⁻¹` with `λ ↦ λ ∘ s⁻¹`. -/
theorem toAdd_toCocharacter_conjComp (ho : o.comp φ = o) (b : X →* U) :
    (toCocharacter o (conjComp s φ b)).toAdd =
      s.cocharacterAddEquiv (toCocharacter o b).toAdd :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toCocharacter_apply_ofMul, conjComp_apply_apply,
      ← MonoidHom.comp_apply, ho, MulEquiv.cocharacterAddEquiv_apply_ofMul,
      toAdd_toCocharacter_apply_ofMul]

/-- **The Lang map on homomorphisms with values in the kernel of `o`.** Let `X` be projective over
`ℤ` and `sⁿ = 1`, and suppose that every element of the kernel of `o` has the form `z / φⁿ z`.
Then every `b : X →* U` with `o ∘ b = 1` has the form `c / (φ ∘ c ∘ s⁻¹)`. -/
theorem ker_toCocharacter_subset_range_commutatorMap [Module.Projective ℤ (Additive X)] {n : ℕ}
    (hs : ∀ x, IsPeriodicPt s n x) (hφ : (o.ker : Set U) ⊆ Set.range (commutatorMap φ^[n])) :
    ((toCocharacter (X := X) o).ker : Set (X →* U)) ⊆ Set.range (commutatorMap (conjComp s φ)) := by
  refine Set.Subset.trans (fun b hb ↦ ?_) (range_commutatorMap_iterate_subset (conjComp s φ) n)
  let f : U →* U := .mk' (commutatorMap φ^[n]) fun y z ↦ by
    simp only [commutatorMap_apply, iterate_map_mul, mul_div_mul_comm]
  have hf (z : U) : f z = commutatorMap φ^[n] z := congrFun (MonoidHom.mk'_apply _ _) z
  obtain ⟨c, hc⟩ := exists_comp_eq_of_range_le (f := f) (b := b) fun y hy ↦
    hφ (mem_ker_toCocharacter.mp hb hy)
  refine ⟨c, MonoidHom.ext fun x ↦ ?_⟩
  rw [commutatorMap_apply, div_apply, iterate_conjComp_apply_apply,
    ((hs x).to_leftInverse (LeftInverse.iterate s.symm_apply_apply n)).eq, ← hc, comp_apply, hf,
    commutatorMap_apply]

/-- **Twisted conjugacy classes of a group of homomorphisms.** Let `X` be a commutative group which
is projective over `ℤ`, with an automorphism `s`, and let `φ` be an endomorphism of a commutative
group `U`. Let `o : U →* ℤ` be `φ`-invariant and surjective, and suppose that there is some `n` with
`sⁿ = 1` such that every element of the kernel of `o` has the form `z / φⁿ z`. Then `b ↦ o ∘ b` is a
bijection from the classes of `X →* U` under twisted conjugation `b ↦ g b (φ ∘ g ∘ s⁻¹)⁻¹` to the
coinvariants of `s` on the dual of `X`. -/
noncomputable def conjCompClassesEquiv [Module.Projective ℤ (Additive X)] (ho : o.comp φ = o)
    (hsurj : Surjective o)
    (h : ∃ n, (∀ x, IsPeriodicPt s n x) ∧ (o.ker : Set U) ⊆ Set.range (commutatorMap φ^[n])) :
    (conjComp s φ).TwistedConjClasses ≃ s.cocharacterAddEquiv.zpowersRepresentation.Coinvariants :=
  Equiv.ofBijective
    (TwistedConjClasses.toCoinvariants (toCocharacter o) (toAdd_toCocharacter_conjComp ho))
    ⟨(TwistedConjClasses.toCoinvariants_injective_iff _ (toCocharacter_surjective hsurj)).mpr
      fun b ↦ by
        have hb : (MulAut.conj b : (X →* U) →* (X →* U)).comp (conjComp s φ) = conjComp s φ :=
          MonoidHom.ext fun c ↦ by simp
        rw [hb]
        exact ker_toCocharacter_subset_range_commutatorMap h.choose_spec.1 h.choose_spec.2,
    TwistedConjClasses.toCoinvariants_surjective _ (toCocharacter_surjective hsurj)⟩

section

variable [Module.Projective ℤ (Additive X)] (ho : o.comp φ = o) (hsurj : Surjective o)
  (h : ∃ n, (∀ x, IsPeriodicPt s n x) ∧ (o.ker : Set U) ⊆ Set.range (commutatorMap φ^[n]))

/-- The bijection sends the class of `b` to the class of `o ∘ b`. -/
@[simp]
theorem conjCompClassesEquiv_mk (b : X →* U) :
    conjCompClassesEquiv ho hsurj h (.mk _ b) =
      Coinvariants.mk s.cocharacterAddEquiv.zpowersRepresentation (toCocharacter o b).toAdd :=
  TwistedConjClasses.toCoinvariants_mk (toAdd_toCocharacter_conjComp ho) b

/-- The inverse of the bijection sends the class of `λ` to the class of `x ↦ u ^ λ(x)`, for every
`u` with `o u = 1`. -/
theorem conjCompClassesEquiv_symm_mk {u : U} (hu : o u = .ofAdd 1)
    (l : Module.Dual ℤ (Additive X)) :
    (conjCompClassesEquiv ho hsurj h).symm
        (Coinvariants.mk s.cocharacterAddEquiv.zpowersRepresentation l) =
      .mk _ (ofCocharacter u (.ofAdd l)) := by
  rw [Equiv.symm_apply_eq, conjCompClassesEquiv_mk, toCocharacter_ofCocharacter hu, toAdd_ofAdd]

end

end Classes

end MonoidHom

namespace MulEquiv

/-! ### Averages of cocharacters -/

variable {X : Type*} [CommGroup X] (s : X ≃* X)

/-- **The average of an element of the dual** of `X` under an automorphism `s` of `X`: the element
`(λ + s λ + ⋯ + sⁿ⁻¹ λ) / n` of `Hom(X, ℤ) ⊗ ℚ`, for any `n ≠ 0` with `sⁿ λ = λ`
(`MulEquiv.cocharacterAverage_eq`). It is defined as the Newton point of the translation by `λ`, and
is `0` when there is no such `n`. -/
noncomputable def cocharacterAverage (l : Module.Dual ℤ (Additive X)) :
    Module.Dual ℤ (Additive X) ⊗[ℤ] ℚ :=
  TensorProduct.comm ℤ ℚ _ ((AffineEquiv.constVAddHom ℤ _).newtonPoint
    (s.cocharacterAddEquiv : _ →+ _).toMultiplicative (.ofAdd l))

/-- The average of `λ` is the sum of its translates over a period, divided by the period. -/
theorem cocharacterAverage_eq {n : ℕ} (hn : n ≠ 0) {l : Module.Dual ℤ (Additive X)}
    (hl : IsPeriodicPt s.cocharacterAddEquiv n l) :
    s.cocharacterAverage l =
      (∑ i ∈ Finset.range n, s.cocharacterAddEquiv^[i] l) ⊗ₜ (n : ℚ)⁻¹ := by
  rw [cocharacterAverage, MonoidHom.newtonPoint_constVAddHom hn hl, TensorProduct.comm_tmul,
    AddMonoidHom.coe_ofClass]

/-- The averages of `λ` and `m + λ - s m` agree if `m` is periodic under `s`. -/
theorem cocharacterAverage_add_sub {m : Module.Dual ℤ (Additive X)}
    (hm : m ∈ periodicPts s.cocharacterAddEquiv) (l : Module.Dual ℤ (Additive X)) :
    s.cocharacterAverage (m + l - s.cocharacterAddEquiv m) = s.cocharacterAverage l :=
  congrArg (TensorProduct.comm ℤ ℚ _) (MonoidHom.newtonPoint_constVAddHom_add_sub
    (τ := (s.cocharacterAddEquiv : _ →+ _)) hm l)

/-- If `sⁿ = 1`, the pairing of the average of `λ` with `x` is the average of `λ(s⁻ⁱ x)` over
`i < n`. -/
theorem dualTensorHom_cocharacterAverage_apply {n : ℕ} (hn : n ≠ 0) (hs : ∀ x, IsPeriodicPt s n x)
    (l : Module.Dual ℤ (Additive X)) (x : X) :
    dualTensorHom ℤ _ ℚ (s.cocharacterAverage l) (.ofMul x) =
      (∑ i ∈ Finset.range n, l (.ofMul (s.symm^[i] x)) : ℤ) / n := by
  rw [s.cocharacterAverage_eq hn (s.isPeriodicPt_cocharacterAddEquiv hs l), dualTensorHom_apply,
    LinearMap.sum_apply, zsmul_eq_mul, div_eq_mul_inv]
  simp only [iterate_cocharacterAddEquiv_apply_ofMul]

end MulEquiv
