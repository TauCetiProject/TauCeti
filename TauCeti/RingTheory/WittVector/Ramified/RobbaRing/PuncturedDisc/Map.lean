/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Basic

import TauCeti.Algebra.Group.Units.Basic

/-!
# Maps between the rings of punctured relative period discs

Let `B_(0,r]` be the ring of functions on the punctured relative period disc with exponents in
`(0, r]` (`TauCeti.RamifiedWittVector.PuncturedPeriodDiscRing`). The maps between the rings of
annuli in `TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map` are compatible with restriction,
so they pass to the inverse limit. This file constructs in this way

* *restriction* `B_(0,r] → B_(0,r']` for `r' ≤ r`, which is injective with dense image if `r' > 0`;
* the *Frobenius* `B_(0,q r] → B_(0,r]`, an isomorphism of topological rings that fixes `π` and
  divides exponents by `q`. Its inverse, followed by restriction, is an endomorphism of `B_(0,r]`;
* the map `B_(0,r](A) → B_(0,r](A')` of a contractive map `A → A'` of coefficient algebras.

These maps are functorial, commute with each other and preserve the powers of `π`.

## Main definitions

* `TauCeti.RamifiedWittVector.puncturedDiscRestrict`: restriction to a smaller punctured disc.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobenius`,
  `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusEquiv`: the Frobenius.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusInv`: the inverse Frobenius as an endomorphism
  of `B_(0,r]`.
* `TauCeti.RamifiedWittVector.puncturedDiscMap`: functoriality in the coefficient algebra.

## Main results

* `TauCeti.RamifiedWittVector.puncturedDiscRestrict_injective`,
  `TauCeti.RamifiedWittVector.denseRange_puncturedDiscRestrict`: restriction is injective with dense
  image.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobenius_bijective`: the Frobenius is an isomorphism.
  The coefficient algebra need not be perfect.
* `TauCeti.RamifiedWittVector.map_puncturedDiscUniformizer_zpow`,
  `TauCeti.RamifiedWittVector.puncturedDiscRestrict_puncturedDiscUniformizer_zpow`: these maps
  preserve the integer powers of the uniformizer.

## References

* K. S. Kedlaya and R. Liu, *Relative p-adic Hodge theory: foundations*, Astérisque 371 (2015),
  Definition 5.1.1.
-/

public section

namespace TauCeti.RamifiedWittVector

open IsLocalRing Set Filter Topology

variable {O : Type*} [CommRing O] [IsLocalRing O] {π : O} {A : Type*}
  [Finite (ResidueField O)] [Fact (maximalIdeal O = Ideal.span {π})]
  [Fact (π ∈ nonZeroDivisors O)] [CommRing A] [Algebra O A]
  {F : Type*} [FunLike F A ℝ] [RingSeminormClass F A ℝ] {f : F} {c : ℝ}
  (hpow : IsPowMul f) (hπ : algebraMap O A π = 0) (hc : c ∈ Set.Ioo 0 1) (r : ℝ)

local notation "q" => Nat.card (ResidueField O)

/-- The bounded ramified Witt vectors. -/
local notation "Wᵇ" => boundedSubalgebra (π := π) (f := f)
  (hpow.isNonarchimedean_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ)
  (hpow.apply_algebraMap_le_one_of_algebraMap_eq_zero (le_of_eq Fact.out) hπ) hπ

/-- The ring of functions on the punctured disc. -/
local notation "D" => PuncturedPeriodDiscRing hpow hπ hc

variable {hpow hπ hc r} {s t : ℝ}

/-! ### Powers of the uniformizer -/

section Uniformizer

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} {c' r' : ℝ} {hpow' : IsPowMul f'}
  {hπ' : algebraMap O A' π = 0} {hc' : c' ∈ Set.Ioo 0 1}

local notation "D'" => PuncturedPeriodDiscRing hpow' hπ' hc' r'

/-- `O`-algebra maps between rings of punctured discs preserve the integer powers of the
uniformizer. -/
@[simp]
theorem map_puncturedDiscUniformizer_zpow {G : Type*} [FunLike G (D r) D']
    [AlgHomClass G O (D r) D'] (g : G) (n : ℤ) :
    g ((puncturedDiscUniformizer hpow hπ hc r ^ n : (D r)ˣ) : D r) =
      ((puncturedDiscUniformizer hpow' hπ' hc' r' ^ n : D'ˣ) : D') :=
  Units.map_val_zpow (by simpa using AlgHomClass.commutes g π) n

/-- `O`-algebra maps between rings of punctured discs preserve the inverses of the integer powers of
the uniformizer. This is the simp-normal form of `map_puncturedDiscUniformizer_zpow` for negated
exponents. -/
@[simp]
theorem map_puncturedDiscUniformizer_zpow_inv {G : Type*} [FunLike G (D r) D']
    [AlgHomClass G O (D r) D'] (g : G) (n : ℤ) :
    g (((puncturedDiscUniformizer hpow hπ hc r ^ n)⁻¹ : (D r)ˣ) : D r) =
      (((puncturedDiscUniformizer hpow' hπ' hc' r' ^ n)⁻¹ : D'ˣ) : D') := by
  simpa only [zpow_neg] using map_puncturedDiscUniformizer_zpow g (-n)

/-- `O`-algebra maps between rings of punctured discs preserve the inverse of the uniformizer. -/
@[simp]
theorem map_puncturedDiscUniformizer_inv {G : Type*} [FunLike G (D r) D']
    [AlgHomClass G O (D r) D'] (g : G) :
    g (((puncturedDiscUniformizer hpow hπ hc r)⁻¹ : (D r)ˣ) : D r) =
      (((puncturedDiscUniformizer hpow' hπ' hc' r')⁻¹ : D'ˣ) : D') := by
  simpa only [zpow_one] using map_puncturedDiscUniformizer_zpow_inv g 1

end Uniformizer

/-! ### Restriction to a smaller punctured disc -/

section Restrict

variable {r' r'' : ℝ}

variable (hpow hπ hc) in
/-- **Restriction to a smaller punctured disc**, `B_(0,r] → B_(0,r']` for `r' ≤ r`. -/
noncomputable def puncturedDiscRestrict (h : r' ≤ r) : D r →ₐ[Wᵇ] D r' where
  toRingHom := puncturedDiscLift
    (fun _ hs hsr ↦ (puncturedDiscToInterval hs hsr h : D r →ₐ[Wᵇ] _).toRingHom)
    fun _ _ hs hst htr x ↦ intervalRingRestrict_puncturedDiscToInterval hs _ h hst htr le_rfl x
  commutes' a := PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

@[simp]
theorem puncturedDiscToInterval_puncturedDiscRestrict (h : r' ≤ r) (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r') (x : D r) :
    puncturedDiscToInterval hs hst htr (puncturedDiscRestrict hpow hπ hc h x) =
      puncturedDiscToInterval hs hst (htr.trans h) x := by
  simp [puncturedDiscRestrict]

/-- Restricting a vector of functions to a smaller punctured disc and then to an annulus restricts
it to the annulus. -/
@[simp]
theorem puncturedDiscToInterval_comp_puncturedDiscRestrict_comp {κ : Type*} (h : r' ≤ r)
    (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r') (y : κ → D r) :
    puncturedDiscToInterval hs hst htr ∘ puncturedDiscRestrict hpow hπ hc h ∘ y =
      puncturedDiscToInterval hs hst (htr.trans h) ∘ y :=
  funext fun k ↦ puncturedDiscToInterval_puncturedDiscRestrict h hs hst htr (y k)

@[fun_prop]
theorem continuous_puncturedDiscRestrict (h : r' ≤ r) :
    Continuous (puncturedDiscRestrict hpow hπ hc h) :=
  continuous_puncturedPeriodDiscRing_iff.2 fun s hs hsr ↦ by
    simpa using continuous_puncturedDiscToInterval hs hsr h

/-- Restriction to a smaller punctured disc preserves the integer powers of `π`. -/
@[simp]
theorem puncturedDiscRestrict_puncturedDiscUniformizer_zpow (h : r' ≤ r) (n : ℤ) :
    puncturedDiscRestrict hpow hπ hc h
        ((puncturedDiscUniformizer hpow hπ hc r ^ n : (D r)ˣ) : D r) =
      ((puncturedDiscUniformizer hpow hπ hc r' ^ n : (D r')ˣ) : D r') :=
  map_puncturedDiscUniformizer_zpow ((puncturedDiscRestrict hpow hπ hc h).restrictScalars O) n

/-- Restriction to a smaller punctured disc preserves the inverses of the integer powers of `π`.
This is the simp-normal form of `puncturedDiscRestrict_puncturedDiscUniformizer_zpow` for negated
exponents. -/
@[simp]
theorem puncturedDiscRestrict_puncturedDiscUniformizer_zpow_inv (h : r' ≤ r) (n : ℤ) :
    puncturedDiscRestrict hpow hπ hc h
        (((puncturedDiscUniformizer hpow hπ hc r ^ n)⁻¹ : (D r)ˣ) : D r) =
      (((puncturedDiscUniformizer hpow hπ hc r' ^ n)⁻¹ : (D r')ˣ) : D r') :=
  map_puncturedDiscUniformizer_zpow_inv ((puncturedDiscRestrict hpow hπ hc h).restrictScalars O) n

/-- Restriction to a smaller punctured disc preserves the inverse of `π`. -/
@[simp]
theorem puncturedDiscRestrict_puncturedDiscUniformizer_inv (h : r' ≤ r) :
    puncturedDiscRestrict hpow hπ hc h
        (((puncturedDiscUniformizer hpow hπ hc r)⁻¹ : (D r)ˣ) : D r) =
      (((puncturedDiscUniformizer hpow hπ hc r')⁻¹ : (D r')ˣ) : D r') :=
  map_puncturedDiscUniformizer_inv ((puncturedDiscRestrict hpow hπ hc h).restrictScalars O)

/-- Restriction to the same punctured disc is the identity. -/
@[simp]
theorem puncturedDiscRestrict_self :
    puncturedDiscRestrict hpow hπ hc (le_refl r) = AlgHom.id Wᵇ (D r) :=
  AlgHom.ext fun x ↦ PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

/-- Restricting to a punctured disc and then to a smaller one is restricting to the smaller one. -/
@[simp]
theorem puncturedDiscRestrict_puncturedDiscRestrict (h : r' ≤ r) (h' : r'' ≤ r') (x : D r) :
    puncturedDiscRestrict hpow hπ hc h' (puncturedDiscRestrict hpow hπ hc h x) =
      puncturedDiscRestrict hpow hπ hc (h'.trans h) x :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

/-- **Restriction to a smaller punctured disc is injective.** -/
theorem puncturedDiscRestrict_injective (hr' : 0 < r') (h : r' ≤ r) :
    Function.Injective (puncturedDiscRestrict hpow hπ hc h) := by
  refine .of_comp (f := puncturedDiscToInterval hr' le_rfl le_rfl) ?_
  simpa only [Function.comp_def, puncturedDiscToInterval_puncturedDiscRestrict] using
    puncturedDiscToInterval_injective hr' le_rfl h

/-- **Restriction to a smaller punctured disc has dense image.** -/
theorem denseRange_puncturedDiscRestrict (h : r' ≤ r) :
    DenseRange (puncturedDiscRestrict hpow hπ hc h) := by
  refine dense_setOf_pow_mul_eq_algebraMap_puncturedPeriodDiscRing.mono ?_
  rintro x ⟨n, w, hx⟩
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_self_puncturedPeriodDiscRing (hpow := hpow) (hπ := hπ)
    (hc := hc) (r := r)).pow n
  refine ⟨↑u⁻¹ * algebraMap Wᵇ (D r) w, ?_⟩
  refine ((isUnit_algebraMap_self_puncturedPeriodDiscRing (r := r')).pow n).mul_left_cancel ?_
  have hO : algebraMap O (D r') π ^ n =
      puncturedDiscRestrict hpow hπ hc h (algebraMap O (D r) π ^ n) := by
    rw [IsScalarTower.algebraMap_apply O Wᵇ, IsScalarTower.algebraMap_apply O Wᵇ (D r), map_pow,
      AlgHom.commutes]
  rw [hx, hO, ← map_mul, ← hu, Units.mul_inv_cancel_left, AlgHom.commutes]

end Restrict

/-! ### Frobenius -/

section Frobenius

variable (hpow hπ hc r) in
/-- **The Frobenius `B_(0,q r] → B_(0,r]`**, given on annuli by the Frobenius
`B_[q s, q r] → B_[s,r]`. It extends the Frobenius of bounded ramified Witt vectors and fixes `π`.
-/
noncomputable def puncturedDiscFrobenius : D (q * r) →ₐ[O] D r where
  toRingHom := puncturedDiscLift (fun s hs hsr ↦
      (intervalRingFrobenius hpow hπ hc hs (hs.trans_le hsr)).toRingHom.comp
        (puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
          (mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg _)) le_rfl :
            D (q * r) →ₐ[Wᵇ] _).toRingHom)
    fun s t hs hst htr x ↦ by
      simp [intervalRingRestrict_intervalRingFrobenius]
  commutes' a := PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by
    simp [IsScalarTower.algebraMap_apply O Wᵇ (D _)]

/-- The definition of the Frobenius, on the annuli with outer exponent `r`. -/
private theorem puncturedDiscToInterval_puncturedDiscFrobenius_aux (hs : 0 < s) (hsr : s ≤ r)
    (x : D (q * r)) :
    puncturedDiscToInterval hs hsr le_rfl (puncturedDiscFrobenius hpow hπ hc r x) =
      intervalRingFrobenius hpow hπ hc hs (hs.trans_le hsr)
        (puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
          (mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg _)) le_rfl x) := by
  simp [puncturedDiscFrobenius]

/-- The Frobenius is given on each annulus by the Frobenius of interval rings. -/
@[simp]
theorem puncturedDiscToInterval_puncturedDiscFrobenius (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (x : D (q * r)) :
    puncturedDiscToInterval hs hst htr (puncturedDiscFrobenius hpow hπ hc r x) =
      intervalRingFrobenius hpow hπ hc hs (hs.trans_le hst)
        (puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
          (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
          (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) x) := by
  rw [← intervalRingRestrict_puncturedDiscToInterval hs (hst.trans htr) le_rfl le_rfl hst htr,
    puncturedDiscToInterval_puncturedDiscFrobenius_aux,
    intervalRingRestrict_intervalRingFrobenius, intervalRingRestrict_puncturedDiscToInterval]

/-- **The Frobenius preserves the norms of vectors of functions on annuli**: the maximum norm of
`φ(y)` on the annulus with exponents in `[s, t]` is that of `y` on the one with exponents in
`[q s, q t]`. -/
@[simp]
theorem norm_puncturedDiscToInterval_comp_puncturedDiscFrobenius_comp {κ : Type*} [Fintype κ]
    (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r) (y : κ → D (q * r)) :
    ‖puncturedDiscToInterval hs hst htr ∘ puncturedDiscFrobenius hpow hπ hc r ∘ y‖ =
      ‖puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
        (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) ∘ y‖ := by
  simp only [Pi.norm_def, Function.comp_apply, puncturedDiscToInterval_puncturedDiscFrobenius]
  exact congrArg _ (Finset.sup_congr rfl fun k _ ↦ NNReal.eq (norm_intervalRingFrobenius _))

@[fun_prop]
theorem continuous_puncturedDiscFrobenius :
    Continuous (puncturedDiscFrobenius hpow hπ hc r) :=
  continuous_puncturedPeriodDiscRing_iff.2 fun s hs hsr ↦ by
    simp only [puncturedDiscToInterval_puncturedDiscFrobenius]
    fun_prop

/-- On bounded vectors, the Frobenius is the Frobenius of ramified Witt vectors. -/
@[simp]
theorem puncturedDiscFrobenius_algebraMap (x : Wᵇ) :
    puncturedDiscFrobenius hpow hπ hc r (algebraMap Wᵇ (D (q * r)) x) =
      algebraMap Wᵇ (D r) (boundedFrobenius _ _ hπ x) :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

/-- Every exponent is at least `q s` for some `s ≤ r`. -/
private theorem exists_mul_le (s : ℝ) (hs : 0 < s) (hsr : s ≤ q * r) :
    ∃ t : Ioc (0 : ℝ) r, q * t.val ≤ s :=
  ⟨⟨s / q, div_pos hs (Nat.cast_pos.2 Nat.card_pos),
    (div_le_iff₀' (Nat.cast_pos.2 Nat.card_pos)).2 hsr⟩,
    (mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Nat.card_pos.ne')).le⟩

/-- **The Frobenius `B_(0,q r] → B_(0,r]` is bijective.** -/
theorem puncturedDiscFrobenius_bijective :
    Function.Bijective (puncturedDiscFrobenius hpow hπ hc r) := by
  refine (Function.bijective_iff_existsUnique _).2 fun y ↦ ?_
  -- `y` corresponds to the family of the inverse images of its restrictions to `[s, r]`.
  convert existsUnique_puncturedDiscToInterval_eq (hpow := hpow) (hπ := hπ) (hc := hc)
    (r := q * r) (u := fun s : Ioc (0 : ℝ) r ↦ q * s.val)
    (fun s ↦ mul_pos (Nat.cast_pos.2 Nat.card_pos) s.property.1)
    (fun s ↦ mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg _)) exists_mul_le
    (fun s ↦ (intervalRingFrobeniusEquiv hpow hπ hc s.property.1
      (s.property.1.trans_le s.property.2)).symm
        (puncturedDiscToInterval s.property.1 s.property.2 le_rfl y)) ?_ using 2 with x
  · refine ⟨fun h s ↦ ?_, fun h ↦ PuncturedPeriodDiscRing.ext fun s hs hsr ↦ ?_⟩
    · subst h
      rw [puncturedDiscToInterval_puncturedDiscFrobenius,
        intervalRingFrobeniusEquiv_symm_intervalRingFrobenius]
    · rw [puncturedDiscToInterval_puncturedDiscFrobenius, h ⟨s, hs, hsr⟩,
        intervalRingFrobenius_intervalRingFrobeniusEquiv_symm]
  · intro s t h
    have hst : s.val ≤ t.val := le_of_mul_le_mul_left h (Nat.cast_pos.2 Nat.card_pos)
    refine (intervalRingFrobeniusEquiv hpow hπ hc t.property.1
      (t.property.1.trans_le t.property.2)).injective ?_
    rw [intervalRingFrobeniusEquiv_apply, intervalRingFrobeniusEquiv_apply,
      ← intervalRingRestrict_intervalRingFrobenius (hr := s.property.1)
        (hs := s.property.1.trans_le s.property.2) hst t.property.2 le_rfl,
      intervalRingFrobenius_intervalRingFrobeniusEquiv_symm,
      intervalRingFrobenius_intervalRingFrobeniusEquiv_symm,
      intervalRingRestrict_puncturedDiscToInterval]

variable (hpow hπ hc r) in
/-- **The Frobenius `B_(0,q r] → B_(0,r]` as an isomorphism.** The algebra `A` need not be perfect.
-/
noncomputable def puncturedDiscFrobeniusEquiv : D (q * r) ≃ₐ[O] D r :=
  .ofBijective _ puncturedDiscFrobenius_bijective

@[simp]
theorem puncturedDiscFrobeniusEquiv_apply (x : D (q * r)) :
    puncturedDiscFrobeniusEquiv hpow hπ hc r x = puncturedDiscFrobenius hpow hπ hc r x := (rfl)

@[simp]
theorem puncturedDiscFrobenius_puncturedDiscFrobeniusEquiv_symm (x : D r) :
    puncturedDiscFrobenius hpow hπ hc r ((puncturedDiscFrobeniusEquiv hpow hπ hc r).symm x) = x :=
  (puncturedDiscFrobeniusEquiv hpow hπ hc r).apply_symm_apply x

@[simp]
theorem puncturedDiscFrobeniusEquiv_symm_puncturedDiscFrobenius (x : D (q * r)) :
    (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm (puncturedDiscFrobenius hpow hπ hc r x) = x :=
  (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm_apply_apply x

/-- The inverse of the Frobenius is given on each annulus by the inverse for interval rings. -/
@[simp]
theorem puncturedDiscToInterval_puncturedDiscFrobeniusEquiv_symm (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r) (y : D r) :
    puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
        (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _))
        (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _))
        ((puncturedDiscFrobeniusEquiv hpow hπ hc r).symm y) =
      (intervalRingFrobeniusEquiv hpow hπ hc hs (hs.trans_le hst)).symm
        (puncturedDiscToInterval hs hst htr y) := by
  obtain ⟨x, rfl⟩ := (puncturedDiscFrobeniusEquiv hpow hπ hc r).surjective y
  rw [puncturedDiscFrobeniusEquiv_apply, puncturedDiscFrobeniusEquiv_symm_puncturedDiscFrobenius,
    puncturedDiscToInterval_puncturedDiscFrobenius,
    intervalRingFrobeniusEquiv_symm_intervalRingFrobenius]

@[fun_prop]
theorem continuous_puncturedDiscFrobeniusEquiv_symm :
    Continuous (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm := by
  rw [(isUniformInducing_puncturedDiscToInterval (u := fun s : Ioc (0 : ℝ) r ↦ q * s.val)
    (fun s ↦ mul_pos (Nat.cast_pos.2 Nat.card_pos) s.property.1)
    (fun s ↦ mul_le_mul_of_nonneg_left s.property.2 (Nat.cast_nonneg _))
    exists_mul_le).isInducing.continuous_iff, continuous_pi_iff]
  intro s
  simp only [Function.comp_def, puncturedDiscToInterval_puncturedDiscFrobeniusEquiv_symm
    s.property.1 s.property.2 le_rfl]
  fun_prop

/-- The Frobenius commutes with restriction. -/
theorem puncturedDiscRestrict_puncturedDiscFrobenius {r' : ℝ} (h : r' ≤ r) (x : D (q * r)) :
    puncturedDiscRestrict hpow hπ hc h (puncturedDiscFrobenius hpow hπ hc r x) =
      puncturedDiscFrobenius hpow hπ hc r' (puncturedDiscRestrict hpow hπ hc
        (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)) x) :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

variable (hpow hπ hc) in
/-- **The inverse Frobenius `φ⁻¹ : B_(0,r] → B_(0,r]`**: the isomorphism
`φ⁻¹ : B_(0,r] ≅ B_(0,q r]` followed by restriction to `B_(0,r]`. It is an endomorphism that is
usually not surjective, since its values extend to exponents in `(0, q r]`. -/
noncomputable def puncturedDiscFrobeniusInv (hr : 0 < r) : D r →ₐ[O] D r :=
  ((puncturedDiscRestrict hpow hπ hc
    (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos))).restrictScalars O).comp
      (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm.toAlgHom

theorem puncturedDiscFrobeniusInv_apply (hr : 0 < r) (x : D r) :
    puncturedDiscFrobeniusInv hpow hπ hc hr x = puncturedDiscRestrict hpow hπ hc
      (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos))
        ((puncturedDiscFrobeniusEquiv hpow hπ hc r).symm x) := (rfl)

/-- The inverse Frobenius is given on each annulus by the inverse Frobenius of interval rings: the
restriction of `φ⁻¹(x)` to `[q s, q t]` is the image of the restriction of `x` to `[s, t]`. -/
@[simp]
theorem puncturedDiscToInterval_puncturedDiscFrobeniusInv (hs : 0 < s) (hst : s ≤ t)
    (htr : q * t ≤ r) (x : D r) :
    puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
        (mul_le_mul_of_nonneg_left hst (Nat.cast_nonneg _)) htr
        (puncturedDiscFrobeniusInv hpow hπ hc
          ((mul_pos (Nat.cast_pos.2 Nat.card_pos) (hs.trans_le hst)).trans_le htr) x) =
      (intervalRingFrobeniusEquiv hpow hπ hc hs (hs.trans_le hst)).symm
        (puncturedDiscToInterval hs hst ((le_mul_of_one_le_left (hs.le.trans hst)
          (Nat.one_le_cast.2 Nat.card_pos)).trans htr) x) := by
  rw [puncturedDiscFrobeniusInv_apply, puncturedDiscToInterval_puncturedDiscRestrict,
    puncturedDiscToInterval_puncturedDiscFrobeniusEquiv_symm]

/-- The inverse Frobenius undoes the Frobenius `B_(0,q r] → B_(0,r]`, up to restriction. -/
@[simp]
theorem puncturedDiscFrobeniusInv_puncturedDiscFrobenius (hr : 0 < r) (x : D (q * r)) :
    puncturedDiscFrobeniusInv hpow hπ hc hr (puncturedDiscFrobenius hpow hπ hc r x) =
      puncturedDiscRestrict hpow hπ hc
        (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos)) x := by
  rw [puncturedDiscFrobeniusInv_apply, puncturedDiscFrobeniusEquiv_symm_puncturedDiscFrobenius]

/-- The Frobenius `B_(0,q r] → B_(0,r]` undoes the inverse Frobenius of `B_(0,q r]`, up to
restriction. -/
@[simp]
theorem puncturedDiscFrobenius_puncturedDiscFrobeniusInv (hr : 0 < q * r) (x : D (q * r)) :
    puncturedDiscFrobenius hpow hπ hc r (puncturedDiscFrobeniusInv hpow hπ hc hr x) =
      puncturedDiscRestrict hpow hπ hc (le_mul_of_one_le_left
        (pos_of_mul_pos_right hr (Nat.cast_nonneg _)).le (Nat.one_le_cast.2 Nat.card_pos)) x := by
  rw [puncturedDiscFrobeniusInv_apply, ← puncturedDiscRestrict_puncturedDiscFrobenius,
    puncturedDiscFrobenius_puncturedDiscFrobeniusEquiv_symm]

/-- The inverse Frobenius is injective. -/
theorem puncturedDiscFrobeniusInv_injective (hr : 0 < r) :
    Function.Injective (puncturedDiscFrobeniusInv hpow hπ hc hr) :=
  (puncturedDiscRestrict_injective hr
    (le_mul_of_one_le_left hr.le (Nat.one_le_cast.2 Nat.card_pos))).comp
      (puncturedDiscFrobeniusEquiv hpow hπ hc r).symm.injective

/-- The inverse Frobenius is continuous. -/
@[fun_prop]
theorem continuous_puncturedDiscFrobeniusInv (hr : 0 < r) :
    Continuous (puncturedDiscFrobeniusInv hpow hπ hc hr) :=
  (continuous_puncturedDiscRestrict _).comp continuous_puncturedDiscFrobeniusEquiv_symm

/-- The inverse Frobenius commutes with restriction to a smaller punctured disc. -/
theorem puncturedDiscRestrict_puncturedDiscFrobeniusInv {r' : ℝ} (hr' : 0 < r') (h : r' ≤ r)
    (x : D r) :
    puncturedDiscRestrict hpow hπ hc h
        (puncturedDiscFrobeniusInv hpow hπ hc (hr'.trans_le h) x) =
      puncturedDiscFrobeniusInv hpow hπ hc hr' (puncturedDiscRestrict hpow hπ hc h x) := by
  obtain ⟨y, rfl⟩ := puncturedDiscFrobenius_bijective.surjective x
  simp [puncturedDiscRestrict_puncturedDiscFrobenius]

variable (hpow hπ hc) in
/-- Restriction `B_(0,r] → B_(0,r']` intertwines the inverse Frobenii, as ring homomorphisms. -/
theorem puncturedDiscRestrict_comp_puncturedDiscFrobeniusInv {r' : ℝ} (hr' : 0 < r') (h : r' ≤ r) :
    (RingHomClass.toRingHom (puncturedDiscRestrict hpow hπ hc h)).comp
        (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc (hr'.trans_le h))) =
      (RingHomClass.toRingHom (puncturedDiscFrobeniusInv hpow hπ hc hr')).comp
        (RingHomClass.toRingHom (puncturedDiscRestrict hpow hπ hc h)) :=
  RingHom.ext (puncturedDiscRestrict_puncturedDiscFrobeniusInv hr' h)

end Frobenius

/-! ### Functoriality in the coefficient algebra -/

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} (hpow' : IsPowMul f') (hπ' : algebraMap O A' π = 0)

variable (hpow hπ hc r) in
/-- **Functoriality of `B_(0,r]` in the coefficient algebra**: a contractive map `A → A'` induces a
map `B_(0,r](A) → B_(0,r](A')`. -/
noncomputable def puncturedDiscMap (g : A →ₐ[O] A') (hg : ∀ a, f' (g a) ≤ f a) :
    D r →ₐ[O] PuncturedPeriodDiscRing hpow' hπ' hc r where
  toRingHom := puncturedDiscLift (fun s hs hsr ↦
      (intervalRingMap hpow hπ hc hs (hs.trans_le hsr) hpow' hπ' g hg).toRingHom.comp
        (puncturedDiscToInterval hs hsr le_rfl : D r →ₐ[Wᵇ] _).toRingHom)
    fun s t hs hst htr x ↦ by simp [← intervalRingMap_intervalRingRestrict]
  commutes' a := PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

variable {hpow' hπ'} {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)

@[simp]
theorem puncturedDiscToInterval_puncturedDiscMap (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (x : D r) :
    puncturedDiscToInterval hs hst htr (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x) =
      intervalRingMap hpow hπ hc hs (hs.trans_le hst) hpow' hπ' g hg
        (puncturedDiscToInterval hs hst htr x) := by
  simp [puncturedDiscMap, ← intervalRingMap_intervalRingRestrict]

@[fun_prop]
theorem continuous_puncturedDiscMap :
    Continuous (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg) :=
  continuous_puncturedPeriodDiscRing_iff.2 fun s hs hsr ↦ by
    simp only [puncturedDiscToInterval_puncturedDiscMap]
    fun_prop

/-- On bounded vectors, the induced map is given by `g` on coordinates. -/
@[simp]
theorem puncturedDiscMap_algebraMap (x : Wᵇ) :
    puncturedDiscMap hpow hπ hc r hpow' hπ' g hg (algebraMap Wᵇ (D r) x) =
      algebraMap _ (PuncturedPeriodDiscRing hpow' hπ' hc r) (boundedMap _ _ hπ _ _ hπ' g hg x) :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

@[simp]
theorem puncturedDiscMap_id :
    puncturedDiscMap hpow hπ hc r hpow hπ (.id O A)
      (fun a ↦ (congrArg f (AlgHom.id_apply a)).le) = AlgHom.id O (D r) :=
  AlgHom.ext fun x ↦ PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

/-- The map induced by a composite is the composite of the induced maps. -/
@[simp]
theorem puncturedDiscMap_puncturedDiscMap {A'' : Type*} [CommRing A''] [Algebra O A'']
    {F'' : Type*} [FunLike F'' A'' ℝ] [RingSeminormClass F'' A'' ℝ] {f'' : F''}
    {hpow'' : IsPowMul f''} {hπ'' : algebraMap O A'' π = 0} {g' : A' →ₐ[O] A''}
    (hg' : ∀ a, f'' (g' a) ≤ f' a) (x : D r) :
    puncturedDiscMap hpow' hπ' hc r hpow'' hπ'' g' hg'
        (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x) =
      puncturedDiscMap hpow hπ hc r hpow'' hπ'' (g'.comp g)
        (fun a ↦ (congrArg f'' (AlgHom.comp_apply g' g a)).trans_le ((hg' _).trans (hg a))) x :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

/-- The induced maps commute with restriction. -/
theorem puncturedDiscMap_puncturedDiscRestrict {r' : ℝ} (h : r' ≤ r) (x : D r) :
    puncturedDiscMap hpow hπ hc r' hpow' hπ' g hg (puncturedDiscRestrict hpow hπ hc h x) =
      puncturedDiscRestrict hpow' hπ' hc h (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x) :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp

/-- The induced maps commute with the Frobenius. -/
theorem puncturedDiscMap_puncturedDiscFrobenius (x : D (q * r)) :
    puncturedDiscMap hpow hπ hc r hpow' hπ' g hg (puncturedDiscFrobenius hpow hπ hc r x) =
      puncturedDiscFrobenius hpow' hπ' hc r
        (puncturedDiscMap hpow hπ hc (q * r) hpow' hπ' g hg x) :=
  PuncturedPeriodDiscRing.ext fun s hs hsr ↦ by simp [intervalRingMap_intervalRingFrobenius]

/-- The induced maps commute with the inverse Frobenius. -/
theorem puncturedDiscMap_puncturedDiscFrobeniusInv (hr : 0 < r) (x : D r) :
    puncturedDiscMap hpow hπ hc r hpow' hπ' g hg (puncturedDiscFrobeniusInv hpow hπ hc hr x) =
      puncturedDiscFrobeniusInv hpow' hπ' hc hr
        (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x) := by
  obtain ⟨y, rfl⟩ := puncturedDiscFrobenius_bijective.surjective x
  rw [puncturedDiscFrobeniusInv_puncturedDiscFrobenius, puncturedDiscMap_puncturedDiscRestrict,
    puncturedDiscMap_puncturedDiscFrobenius, puncturedDiscFrobeniusInv_puncturedDiscFrobenius]

end Map

end TauCeti.RamifiedWittVector
