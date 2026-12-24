/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.LinearAlgebra.AffineSpace.NewtonPoint
public import TauCeti.RepresentationTheory.Cyclic.ZPowers
import TauCeti.Algebra.Module.Projective.Schanuel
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
* `MulEquiv.intDualAddEquiv s`: the automorphism `λ ↦ λ ∘ s⁻¹` of `X^∨`.
* `MonoidHom.intDualMulEquiv`: the isomorphism from the group of homomorphisms `X →* ℤ` to `X^∨`.
* `MonoidHom.toIntDual o`: the homomorphism `b ↦ o ∘ b` from `X →* U` to `X^∨`.
* `MonoidHom.ofIntDual u`: the homomorphism from `X^∨` to `X →* U` sending `λ` to
  `x ↦ u ^ λ(x)`.
* `MonoidHom.conjCompClassesEquivCoinvariants`: the bijection from the twisted conjugacy classes of
  `X →* U` to the coinvariants of `s` on `X^∨`.
* `MulEquiv.intDualAverage`: the average of an element of `X^∨` under `s`, in `X^∨ ⊗ ℚ`.

## Main results

* `MulEquiv.rTensor_intDualAddEquiv_intDualAverage`: the average is invariant under `s`.
* `MonoidHom.toAdd_toIntDual_comp`, `MonoidHom.ofIntDual_comp`,
  `MulEquiv.rTensor_dualMap_intDualAverage`: naturality in `X`.
* `MonoidHom.ker_toIntDual_subset_range_commutatorMap`: the kernel of `b ↦ o ∘ b` consists of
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
def intDualAddEquiv : Module.Dual ℤ (Additive X) ≃+ Module.Dual ℤ (Additive X) :=
  s.toAdditive.toIntLinearEquiv.symm.dualMap.toAddEquiv

@[simp]
theorem intDualAddEquiv_apply_ofMul (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.intDualAddEquiv l (.ofMul x) = l (.ofMul (s.symm x)) :=
  (rfl)

@[simp]
theorem intDualAddEquiv_symm_apply_ofMul (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.intDualAddEquiv.symm l (.ofMul x) = l (.ofMul (s x)) :=
  (rfl)

/-- The iterates of `λ ↦ λ ∘ s⁻¹` are `λ ↦ λ ∘ s⁻ⁿ`. -/
@[simp]
theorem iterate_intDualAddEquiv_apply_ofMul (n : ℕ) (l : Module.Dual ℤ (Additive X)) (x : X) :
    s.intDualAddEquiv^[n] l (.ofMul x) = l (.ofMul (s.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => rw [iterate_succ_apply', intDualAddEquiv_apply_ofMul, ih, iterate_succ_apply]

/-- If the `n`-th iterate of `s` is the identity, so is the `n`-th iterate of `λ ↦ λ ∘ s⁻¹`. -/
theorem isPeriodicPt_intDualAddEquiv {n : ℕ} (hs : ∀ x, IsPeriodicPt s n x)
    (l : Module.Dual ℤ (Additive X)) : IsPeriodicPt s.intDualAddEquiv n l :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, iterate_intDualAddEquiv_apply_ofMul,
      ((hs _).to_leftInverse (LeftInverse.iterate s.symm_apply_apply n)).eq]

end MulEquiv

namespace MonoidHom

variable {X U : Type*} [CommGroup X] [CommGroup U]

section ConjComp

variable (s : X ≃* X) (φ : U →* U)

/-- The endomorphism `b ↦ φ ∘ b ∘ s⁻¹` of the group of homomorphisms from `X` to `U`. -/
def conjComp : (X →* U) →* (X →* U) :=
  (compHom φ).comp (compHom' s.symm.toMonoidHom)

@[simp]
theorem conjComp_apply_apply (b : X →* U) (x : X) : conjComp s φ b x = φ (b (s.symm x)) :=
  (rfl)

/-- The iterates of `b ↦ φ ∘ b ∘ s⁻¹` are `b ↦ φⁿ ∘ b ∘ s⁻ⁿ`. -/
@[simp]
theorem iterate_conjComp_apply_apply (n : ℕ) (b : X →* U) (x : X) :
    (conjComp s φ)^[n] b x = φ^[n] (b (s.symm^[n] x)) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', conjComp_apply_apply, ih, ← iterate_succ_apply' φ,
      ← iterate_succ_apply s.symm]

end ConjComp

section IntDual

/-- The isomorphism from the group of homomorphisms from `X` to `ℤ`, written multiplicatively, to the
dual `Hom(X, ℤ)`. -/
def intDualMulEquiv :
    (X →* Multiplicative ℤ) ≃* Multiplicative (Module.Dual ℤ (Additive X)) :=
  toAdditiveLeftMulEquiv.trans (addMonoidHomLequivInt ℤ).toAddEquiv.toMultiplicative

@[simp]
theorem toAdd_intDualMulEquiv_apply_ofMul (f : X →* Multiplicative ℤ) (x : X) :
    (intDualMulEquiv f).toAdd (.ofMul x) = (f x).toAdd :=
  (rfl)

@[simp]
theorem intDualMulEquiv_symm_apply_apply (l : Multiplicative (Module.Dual ℤ (Additive X))) (x : X) :
    intDualMulEquiv.symm l x = .ofAdd (l.toAdd (.ofMul x)) :=
  (rfl)

/-- Composition with `o : U →* ℤ`, as a homomorphism from the group of homomorphisms `X →* U` to
the dual `Hom(X, ℤ)`. -/
def toIntDual (o : U →* Multiplicative ℤ) :
    (X →* U) →* Multiplicative (Module.Dual ℤ (Additive X)) :=
  intDualMulEquiv.toMonoidHom.comp (compHom o)

@[simp]
theorem toAdd_toIntDual_apply_ofMul (o : U →* Multiplicative ℤ) (b : X →* U) (x : X) :
    (toIntDual o b).toAdd (.ofMul x) = (o (b x)).toAdd :=
  (rfl)

theorem mem_ker_toIntDual {o : U →* Multiplicative ℤ} {b : X →* U} :
    b ∈ (toIntDual (X := X) o).ker ↔ b.range ≤ o.ker := by
  rw [mem_ker, ← Multiplicative.toAdd.injective.eq_iff, LinearMap.ext_iff]
  simp [Additive.forall, IsMemLE.le_iff_mem_imp_mem, mem_ker]

/-- The homomorphism from the dual `Hom(X, ℤ)` to the group of homomorphisms `X →* U` which sends
`λ` to `x ↦ u ^ λ(x)`, for `u : U`. If `X` is the character group of a torus `T` and `U = Lˣ`, then
`λ` is a cocharacter of `T` and its image is the point `λ(u)` of `T`. -/
def ofIntDual (u : U) : Multiplicative (Module.Dual ℤ (Additive X)) →* (X →* U) :=
  (compHom (zpowersHom U u)).comp intDualMulEquiv.symm.toMonoidHom

@[simp]
theorem ofIntDual_apply_apply (u : U) (l : Multiplicative (Module.Dual ℤ (Additive X)))
    (x : X) : ofIntDual u l x = u ^ l.toAdd (.ofMul x) :=
  (rfl)

/-- If `o u = 1`, then `λ` is recovered from the homomorphism `x ↦ u ^ λ(x)`. -/
theorem toIntDual_ofIntDual {o : U →* Multiplicative ℤ} {u : U}
    (hu : o u = .ofAdd 1) (l : Multiplicative (Module.Dual ℤ (Additive X))) :
    toIntDual o (ofIntDual u l) = l :=
  Multiplicative.toAdd.injective <| LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul]
    simp [hu]

/-- If `o` is surjective, every element of the dual of `X` has the form `o ∘ b`. -/
theorem toIntDual_surjective {o : U →* Multiplicative ℤ} (ho : Surjective o) :
    Surjective (toIntDual (X := X) o) :=
  fun l ↦
    let ⟨_, hu⟩ := ho (.ofAdd 1)
    ⟨_, toIntDual_ofIntDual hu l⟩

variable {Y : Type*} [CommGroup Y]

/-- **Naturality in the character group**: composition with `f : X →* Y` corresponds to the dual
map of `f`. -/
theorem toAdd_toIntDual_comp (o : U →* Multiplicative ℤ) (b : Y →* U) (f : X →* Y) :
    (toIntDual o (b.comp f)).toAdd =
      f.toAdditive.toIntLinearMap.dualMap (toIntDual o b).toAdd :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul, LinearMap.dualMap_apply,
      AddMonoidHom.coe_toIntLinearMap, toAdditive_apply_apply, toMul_ofMul,
      toAdd_toIntDual_apply_ofMul, comp_apply]

/-- Composition of `y ↦ u ^ λ(y)` with `f : X →* Y` is `x ↦ u ^ (λ ∘ f)(x)`. -/
theorem ofIntDual_comp (u : U) (l : Module.Dual ℤ (Additive Y)) (f : X →* Y) :
    (ofIntDual u (.ofAdd l)).comp f =
      ofIntDual u (.ofAdd (f.toAdditive.toIntLinearMap.dualMap l)) :=
  MonoidHom.ext fun x ↦ by simp

end IntDual

section Classes

variable {s : X ≃* X} {φ : U →* U} {o : U →* Multiplicative ℤ}

/-- If `o` is `φ`-invariant, `b ↦ o ∘ b` intertwines `b ↦ φ ∘ b ∘ s⁻¹` with `λ ↦ λ ∘ s⁻¹`. -/
theorem toAdd_toIntDual_conjComp (ho : o.comp φ = o) (b : X →* U) :
    (toIntDual o (conjComp s φ b)).toAdd =
      s.intDualAddEquiv (toIntDual o b).toAdd :=
  LinearMap.ext fun x ↦ by
    rw [← ofMul_toMul x, toAdd_toIntDual_apply_ofMul, conjComp_apply_apply,
      ← MonoidHom.comp_apply, ho, MulEquiv.intDualAddEquiv_apply_ofMul,
      toAdd_toIntDual_apply_ofMul]

/-- The endomorphism `b ↦ φ ∘ b ∘ s⁻¹` sends `x ↦ u ^ λ(x)` to `x ↦ φ(u) ^ (λ ∘ s⁻¹)(x)`. -/
theorem conjComp_ofIntDual (u : U) (l : Module.Dual ℤ (Additive X)) :
    conjComp s φ (ofIntDual u (.ofAdd l)) =
      ofIntDual (φ u) (.ofAdd (s.intDualAddEquiv l)) :=
  MonoidHom.ext fun x ↦ by simp

/-- **The Lang map on homomorphisms with values in the kernel of `o`.** Let `X` be projective over
`ℤ` and `sⁿ = 1`, and suppose that every element of the kernel of `o` has the form `z / φⁿ z`.
Then every `b : X →* U` with `o ∘ b = 1` has the form `c / (φ ∘ c ∘ s⁻¹)`. -/
theorem ker_toIntDual_subset_range_commutatorMap [Module.Projective ℤ (Additive X)] {n : ℕ}
    (hs : ∀ x, IsPeriodicPt s n x) (hφ : (o.ker : Set U) ⊆ Set.range (commutatorMap φ^[n])) :
    ((toIntDual (X := X) o).ker : Set (X →* U)) ⊆ Set.range (commutatorMap (conjComp s φ)) := by
  refine Set.Subset.trans (fun b hb ↦ ?_) (range_commutatorMap_iterate_subset (conjComp s φ) n)
  let f : U →* U := .mk' (commutatorMap φ^[n]) fun y z ↦ by
    simp only [commutatorMap_apply, iterate_map_mul, mul_div_mul_comm]
  have hf (z : U) : f z = commutatorMap φ^[n] z := congrFun (MonoidHom.mk'_apply _ _) z
  -- lift `b` along `f`
  obtain ⟨c', hc'⟩ := TauCeti.exists_comp_eq_of_range_le (a := b.toAdditive.toIntLinearMap)
    (b := f.toAdditive.toIntLinearMap) (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨z, hz⟩ := hφ (mem_ker_toIntDual.mp hb ⟨x.toMul, rfl⟩)
      exact ⟨.ofMul z, by simp [(hf z).trans hz]⟩)
  let c : X →* U := MonoidHom.toAdditive.symm c'.toAddMonoidHom
  have hc : f.comp c = b := MonoidHom.ext fun x ↦ by
    simpa only [c, comp_apply, toAdditive_symm_apply_apply, LinearMap.toAddMonoidHom_coe,
      LinearMap.comp_apply, AddMonoidHom.coe_toIntLinearMap, toAdditive_apply_apply,
      toMul_ofMul] using congr(($hc' (.ofMul x)).toMul)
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
noncomputable def conjCompClassesEquivCoinvariants [Module.Projective ℤ (Additive X)]
    (ho : o.comp φ = o) (hsurj : Surjective o)
    (h : ∃ n, (∀ x, IsPeriodicPt s n x) ∧ (o.ker : Set U) ⊆ Set.range (commutatorMap φ^[n])) :
    (conjComp s φ).TwistedConjClasses ≃ s.intDualAddEquiv.zpowersRepresentation.Coinvariants :=
  Equiv.ofBijective
    (TwistedConjClasses.toCoinvariants (toIntDual o) (toAdd_toIntDual_conjComp ho))
    ⟨(TwistedConjClasses.toCoinvariants_injective_iff _ (toIntDual_surjective hsurj)).mpr
      fun b ↦ by
        have hb : (MulAut.conj b : (X →* U) →* (X →* U)).comp (conjComp s φ) = conjComp s φ :=
          MonoidHom.ext fun c ↦ by simp
        rw [hb]
        exact ker_toIntDual_subset_range_commutatorMap h.choose_spec.1 h.choose_spec.2,
    TwistedConjClasses.toCoinvariants_surjective _ (toIntDual_surjective hsurj)⟩

section

variable [Module.Projective ℤ (Additive X)] (ho : o.comp φ = o) (hsurj : Surjective o)
  (h : ∃ n, (∀ x, IsPeriodicPt s n x) ∧ (o.ker : Set U) ⊆ Set.range (commutatorMap φ^[n]))

/-- The bijection sends the class of `b` to the class of `o ∘ b`. -/
@[simp]
theorem conjCompClassesEquivCoinvariants_mk (b : X →* U) :
    conjCompClassesEquivCoinvariants ho hsurj h (.mk _ b) =
      Coinvariants.mk s.intDualAddEquiv.zpowersRepresentation (toIntDual o b).toAdd :=
  TwistedConjClasses.toCoinvariants_mk (toAdd_toIntDual_conjComp ho) b

/-- The inverse of the bijection sends the class of `λ` to the class of `x ↦ u ^ λ(x)`, for every
`u` with `o u = 1`. -/
theorem conjCompClassesEquivCoinvariants_symm_mk {u : U} (hu : o u = .ofAdd 1)
    (l : Module.Dual ℤ (Additive X)) :
    (conjCompClassesEquivCoinvariants ho hsurj h).symm
        (Coinvariants.mk s.intDualAddEquiv.zpowersRepresentation l) =
      .mk _ (ofIntDual u (.ofAdd l)) := by
  rw [Equiv.symm_apply_eq, conjCompClassesEquivCoinvariants_mk, toIntDual_ofIntDual hu, toAdd_ofAdd]

end

end Classes

end MonoidHom

namespace MulEquiv

/-! ### Averages of elements of the dual -/

variable {X : Type*} [CommGroup X] (s : X ≃* X)

/-- **The average of an element of the dual** of `X` under an automorphism `s` of `X`: the element
`(λ + s λ + ⋯ + sⁿ⁻¹ λ) / n` of `Hom(X, ℤ) ⊗ ℚ`, for any `n ≠ 0` with `sⁿ λ = λ`
(`MulEquiv.intDualAverage_eq`). It is defined as the Newton point of the translation by `λ`, and
is `0` when there is no such `n`. -/
noncomputable def intDualAverage (l : Module.Dual ℤ (Additive X)) :
    Module.Dual ℤ (Additive X) ⊗[ℤ] ℚ :=
  TensorProduct.comm ℤ ℚ _ ((AffineEquiv.constVAddHom ℤ _).newtonPoint
    (s.intDualAddEquiv : _ →+ _).toMultiplicative (.ofAdd l))

/-- The average of `λ` is the sum of its translates over a period, divided by the period. -/
theorem intDualAverage_eq {n : ℕ} (hn : n ≠ 0) {l : Module.Dual ℤ (Additive X)}
    (hl : IsPeriodicPt s.intDualAddEquiv n l) :
    s.intDualAverage l =
      (∑ i ∈ Finset.range n, s.intDualAddEquiv^[i] l) ⊗ₜ (n : ℚ)⁻¹ := by
  rw [intDualAverage, MonoidHom.newtonPoint_constVAddHom hn hl, TensorProduct.comm_tmul,
    AddMonoidHom.coe_ofClass]

/-- The averages of `λ` and `m + λ - s m` agree if `m` is periodic under `s`. -/
theorem intDualAverage_add_sub {m : Module.Dual ℤ (Additive X)}
    (hm : m ∈ periodicPts s.intDualAddEquiv) (l : Module.Dual ℤ (Additive X)) :
    s.intDualAverage (m + l - s.intDualAddEquiv m) = s.intDualAverage l := by
  have h := MonoidHom.newtonPoint_constVAddHom_add_sub (τ := (s.intDualAddEquiv : _ →+ _)) hm l
  rw [AddMonoidHom.coe_ofClass] at h
  rw [intDualAverage, intDualAverage, h]

/-- The average of `λ` is `0` if `λ` is not periodic under `s`. -/
theorem intDualAverage_of_notMem_periodicPts {l : Module.Dual ℤ (Additive X)}
    (hl : l ∉ periodicPts s.intDualAddEquiv) : s.intDualAverage l = 0 := by
  rw [intDualAverage, MonoidHom.newtonPoint_constVAddHom_of_notMem_periodicPts hl, map_zero]

/-- The average is additive on the elements which are periodic under `s`. -/
theorem intDualAverage_add {l m : Module.Dual ℤ (Additive X)}
    (hl : l ∈ periodicPts s.intDualAddEquiv) (hm : m ∈ periodicPts s.intDualAddEquiv) :
    s.intDualAverage (l + m) = s.intDualAverage l + s.intDualAverage m := by
  rw [intDualAverage, MonoidHom.newtonPoint_constVAddHom_add hl hm, map_add, intDualAverage,
    intDualAverage]

/-- **The average of an element of the dual is invariant under `s`.** -/
theorem rTensor_intDualAddEquiv_intDualAverage (l : Module.Dual ℤ (Additive X)) :
    s.intDualAddEquiv.toAddMonoidHom.toIntLinearMap.rTensor ℚ (s.intDualAverage l) =
      s.intDualAverage l := by
  rw [intDualAverage, LinearMap.rTensor_comm, ← LinearMap.baseChange_eq_lTensor,
    AddEquiv.toAddMonoidHom_eq_coe, MonoidHom.baseChange_newtonPoint_constVAddHom]

/-- If `sⁿ λ = λ`, the pairing of the average of `λ` with `x` is the average of `λ(s⁻ⁱ x)` over
`i < n`. -/
theorem dualTensorHom_intDualAverage_apply {n : ℕ} (hn : n ≠ 0) {l : Module.Dual ℤ (Additive X)}
    (hl : IsPeriodicPt s.intDualAddEquiv n l) (x : X) :
    dualTensorHom ℤ _ ℚ (s.intDualAverage l) (.ofMul x) =
      (∑ i ∈ Finset.range n, l (.ofMul (s.symm^[i] x)) : ℤ) / n := by
  rw [s.intDualAverage_eq hn hl, dualTensorHom_apply, LinearMap.sum_apply, zsmul_eq_mul,
    div_eq_mul_inv]
  simp only [iterate_intDualAddEquiv_apply_ofMul]

section Map

variable {s} {Y : Type*} [CommGroup Y] {t : Y ≃* Y} {f : X →* Y}

/-- If `f : X →* Y` intertwines `s` with `t`, the dual map of `f` intertwines `λ ↦ λ ∘ t⁻¹` with
`λ ↦ λ ∘ s⁻¹`. -/
theorem dualMap_intDualAddEquiv (hf : Semiconj f s t) (l : Module.Dual ℤ (Additive Y)) :
    f.toAdditive.toIntLinearMap.dualMap (t.intDualAddEquiv l) =
      s.intDualAddEquiv (f.toAdditive.toIntLinearMap.dualMap l) :=
  LinearMap.ext fun x ↦ by
    have hx : t.symm (f x.toMul) = f (s.symm x.toMul) := by
      rw [MulEquiv.symm_apply_eq, ← hf.eq, MulEquiv.apply_symm_apply]
    rw [← ofMul_toMul x, LinearMap.dualMap_apply, intDualAddEquiv_apply_ofMul,
      LinearMap.dualMap_apply, AddMonoidHom.coe_toIntLinearMap, MonoidHom.toAdditive_apply_apply,
      MonoidHom.toAdditive_apply_apply, toMul_ofMul, toMul_ofMul, intDualAddEquiv_apply_ofMul, hx]

/-- **Naturality of the average.** If `f : X →* Y` intertwines `s` with `t` and `λ` is periodic
under `t`, the dual map of `f` carries the average of `λ` to the average of `λ ∘ f`. -/
theorem rTensor_dualMap_intDualAverage (hf : Semiconj f s t) {l : Module.Dual ℤ (Additive Y)}
    (hl : l ∈ periodicPts t.intDualAddEquiv) :
    f.toAdditive.toIntLinearMap.dualMap.rTensor ℚ (t.intDualAverage l) =
      s.intDualAverage (f.toAdditive.toIntLinearMap.dualMap l) := by
  obtain ⟨n, hn, hl⟩ := hl
  have h : Semiconj f.toAdditive.toIntLinearMap.dualMap t.intDualAddEquiv s.intDualAddEquiv :=
    dualMap_intDualAddEquiv hf
  rw [t.intDualAverage_eq hn.ne' hl, s.intDualAverage_eq hn.ne' (hl.map h),
    LinearMap.rTensor_tmul, map_sum]
  simp only [(h.iterate_right _).eq]

end Map

end MulEquiv
