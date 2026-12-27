/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.WittVector.Ramified.RobbaRing.PuncturedDisc.Basic

/-!
# Maps between the rings of punctured relative period discs

Let `B_(0,r]` be the ring of functions on the punctured relative period disc with exponents in
`(0, r]` (`TauCeti.RamifiedWittVector.PuncturedDiscRing`). The maps between the rings of annuli in
`TauCeti.RingTheory.WittVector.Ramified.IntervalRing.Map` are compatible with restriction, so they
pass to the inverse limit. This file constructs in this way

* *restriction* `B_(0,r] → B_(0,r']` for `r' ≤ r`, which is injective with dense image if `r' > 0`;
* the *Frobenius* `B_(0,q r] → B_(0,r]`, an isomorphism of topological rings that fixes `π` and
  divides exponents by `q`;
* the map `B_(0,r](A) → B_(0,r](A')` of a contractive map `A → A'` of coefficient algebras.

These maps are functorial and commute with each other.

## Main definitions

* `TauCeti.RamifiedWittVector.puncturedDiscRestrict`: restriction to a smaller punctured disc.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobenius`,
  `TauCeti.RamifiedWittVector.puncturedDiscFrobeniusEquiv`: the Frobenius.
* `TauCeti.RamifiedWittVector.puncturedDiscMap`: functoriality in the coefficient algebra.

## Main results

* `TauCeti.RamifiedWittVector.puncturedDiscRestrict_injective`,
  `TauCeti.RamifiedWittVector.denseRange_puncturedDiscRestrict`: restriction is injective with dense
  image.
* `TauCeti.RamifiedWittVector.puncturedDiscFrobenius_bijective`: the Frobenius is an isomorphism.
  The coefficient algebra need not be perfect.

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
local notation "D" => PuncturedDiscRing hpow hπ hc

variable {hpow hπ hc r} {s t : ℝ}

/-! ### Restriction to a smaller punctured disc -/

section Restrict

variable {r' r'' : ℝ}

variable (hpow hπ hc) in
/-- **Restriction to a smaller punctured disc**, `B_(0,r] → B_(0,r']` for `r' ≤ r`. -/
noncomputable def puncturedDiscRestrict (h : r' ≤ r) : D r →ₐ[Wᵇ] D r' where
  toRingHom := puncturedDiscLift
    (fun _ hs hsr ↦ (puncturedDiscToInterval hs hsr h : D r →ₐ[Wᵇ] _).toRingHom)
    fun _ _ hs hst htr x ↦ intervalRingRestrict_puncturedDiscToInterval hs _ h hst htr le_rfl x
  commutes' a := puncturedDiscRing_ext fun s hs hsr ↦ by simp

@[simp]
theorem puncturedDiscToInterval_puncturedDiscRestrict (h : r' ≤ r) (hs : 0 < s) (hst : s ≤ t)
    (htr : t ≤ r') (x : D r) :
    puncturedDiscToInterval hs hst htr (puncturedDiscRestrict hpow hπ hc h x) =
      puncturedDiscToInterval hs hst (htr.trans h) x := by
  -- This holds by definition.
  have hx : puncturedDiscRestrict hpow hπ hc h x = puncturedDiscLift
    (fun _ hs hsr ↦ (puncturedDiscToInterval hs hsr h : D r →ₐ[Wᵇ] _).toRingHom)
    (fun _ _ hs hst htr x ↦
      intervalRingRestrict_puncturedDiscToInterval hs _ h hst htr le_rfl x) x := rfl
  rw [hx, puncturedDiscToInterval_puncturedDiscLift]
  exact intervalRingRestrict_puncturedDiscToInterval ..

@[fun_prop]
theorem continuous_puncturedDiscRestrict (h : r' ≤ r) :
    Continuous (puncturedDiscRestrict hpow hπ hc h) :=
  continuous_puncturedDiscRing_iff.2 fun s hs hsr ↦ by
    simpa using continuous_puncturedDiscToInterval hs hsr h

/-- Restriction to the same punctured disc is the identity. -/
@[simp]
theorem puncturedDiscRestrict_self :
    puncturedDiscRestrict hpow hπ hc (le_refl r) = AlgHom.id Wᵇ (D r) :=
  AlgHom.ext fun x ↦ puncturedDiscRing_ext fun s hs hsr ↦ by simp

/-- Restricting to a punctured disc and then to a smaller one is restricting to the smaller one. -/
@[simp]
theorem puncturedDiscRestrict_puncturedDiscRestrict (h : r' ≤ r) (h' : r'' ≤ r') (x : D r) :
    puncturedDiscRestrict hpow hπ hc h' (puncturedDiscRestrict hpow hπ hc h x) =
      puncturedDiscRestrict hpow hπ hc (h'.trans h) x :=
  puncturedDiscRing_ext fun s hs hsr ↦ by simp

/-- **Restriction to a smaller punctured disc is injective.** -/
theorem puncturedDiscRestrict_injective (hr' : 0 < r') (h : r' ≤ r) :
    Function.Injective (puncturedDiscRestrict hpow hπ hc h) := by
  refine (injective_iff_map_eq_zero _).2 fun x hx ↦ puncturedDiscRing_ext fun s hs hsr ↦ ?_
  -- `x` vanishes on `[min s r', r']`, hence on `[min s r', r]` and on `[s, r]`.
  have hm : 0 < min s r' := lt_min hs hr'
  have h0 : puncturedDiscToInterval hm ((min_le_right _ _).trans h) le_rfl x = 0 := by
    refine intervalRingRestrict_injective le_rfl (min_le_right _ _) h ?_
    rw [intervalRingRestrict_puncturedDiscToInterval, map_zero,
      ← puncturedDiscToInterval_puncturedDiscRestrict h hm _ le_rfl, hx, map_zero]
  rw [← intervalRingRestrict_puncturedDiscToInterval hm ((min_le_right _ _).trans h) le_rfl
    (min_le_left _ _) hsr le_rfl, h0, map_zero, map_zero]

/-- **Restriction to a smaller punctured disc has dense image.** -/
theorem denseRange_puncturedDiscRestrict (h : r' ≤ r) :
    DenseRange (puncturedDiscRestrict hpow hπ hc h) := by
  refine dense_puncturedDiscRing.mono ?_
  rintro x ⟨n, w, hx⟩
  obtain ⟨u, hu⟩ := (isUnit_algebraMap_self_puncturedDiscRing (hpow := hpow) (hπ := hπ) (hc := hc)
    (r := r)).pow n
  refine ⟨↑u⁻¹ * algebraMap Wᵇ (D r) w, ?_⟩
  refine ((isUnit_algebraMap_self_puncturedDiscRing (r := r')).pow n).mul_left_cancel ?_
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
  commutes' a := puncturedDiscRing_ext fun s hs hsr ↦ by
    simp [IsScalarTower.algebraMap_apply O Wᵇ (D _)]

/-- The definition of the Frobenius, on the annuli with outer exponent `r`. -/
private theorem puncturedDiscToInterval_puncturedDiscFrobenius_aux (hs : 0 < s) (hsr : s ≤ r)
    (x : D (q * r)) :
    puncturedDiscToInterval hs hsr le_rfl (puncturedDiscFrobenius hpow hπ hc r x) =
      intervalRingFrobenius hpow hπ hc hs (hs.trans_le hsr)
        (puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
          (mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg _)) le_rfl x) := by
  -- This holds by definition.
  have hx : puncturedDiscFrobenius hpow hπ hc r x = puncturedDiscLift (fun s hs hsr ↦
      (intervalRingFrobenius hpow hπ hc hs (hs.trans_le hsr)).toRingHom.comp
        (puncturedDiscToInterval (mul_pos (Nat.cast_pos.2 Nat.card_pos) hs)
          (mul_le_mul_of_nonneg_left hsr (Nat.cast_nonneg _)) le_rfl :
            D (q * r) →ₐ[Wᵇ] _).toRingHom)
    (fun s t hs hst htr x ↦ by simp [intervalRingRestrict_intervalRingFrobenius]) x := rfl
  rw [hx, puncturedDiscToInterval_puncturedDiscLift, intervalRingRestrict_self,
    AlgHom.coe_id, id_eq]
  -- Both sides apply the same two maps; the left one through a composite of ring homomorphisms.
  rfl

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

@[fun_prop]
theorem continuous_puncturedDiscFrobenius :
    Continuous (puncturedDiscFrobenius hpow hπ hc r) :=
  continuous_puncturedDiscRing_iff.2 fun s hs hsr ↦ by
    simp only [puncturedDiscToInterval_puncturedDiscFrobenius]
    fun_prop

/-- On bounded vectors, the Frobenius is the Frobenius of ramified Witt vectors. -/
@[simp]
theorem puncturedDiscFrobenius_algebraMap (x : Wᵇ) :
    puncturedDiscFrobenius hpow hπ hc r (algebraMap Wᵇ (D (q * r)) x) =
      algebraMap Wᵇ (D r) (boundedFrobenius _ _ hπ x) :=
  puncturedDiscRing_ext fun s hs hsr ↦ by simp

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
  · refine ⟨fun h s ↦ ?_, fun h ↦ puncturedDiscRing_ext fun s hs hsr ↦ ?_⟩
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
  rw [AlgEquiv.symm_apply_apply, puncturedDiscFrobeniusEquiv_apply,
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
  puncturedDiscRing_ext fun s hs hsr ↦ by simp

end Frobenius

/-! ### Functoriality in the coefficient algebra -/

section Map

variable {A' : Type*} [CommRing A'] [Algebra O A'] {F' : Type*} [FunLike F' A' ℝ]
  [RingSeminormClass F' A' ℝ] {f' : F'} (hpow' : IsPowMul f') (hπ' : algebraMap O A' π = 0)

variable (hpow hπ hc r) in
/-- **Functoriality of `B_(0,r]` in the coefficient algebra**: a contractive map `A → A'` induces a
map `B_(0,r](A) → B_(0,r](A')`. -/
noncomputable def puncturedDiscMap (g : A →ₐ[O] A') (hg : ∀ a, f' (g a) ≤ f a) :
    D r →ₐ[O] PuncturedDiscRing hpow' hπ' hc r where
  toRingHom := puncturedDiscLift (fun s hs hsr ↦
      (intervalRingMap hpow hπ hc hs (hs.trans_le hsr) hpow' hπ' g hg).toRingHom.comp
        (puncturedDiscToInterval hs hsr le_rfl : D r →ₐ[Wᵇ] _).toRingHom)
    fun s t hs hst htr x ↦ by simp [← intervalRingMap_intervalRingRestrict]
  commutes' a := puncturedDiscRing_ext fun s hs hsr ↦ by simp

variable {hpow' hπ'} {g : A →ₐ[O] A'} (hg : ∀ a, f' (g a) ≤ f a)

@[simp]
theorem puncturedDiscToInterval_puncturedDiscMap (hs : 0 < s) (hst : s ≤ t) (htr : t ≤ r)
    (x : D r) :
    puncturedDiscToInterval hs hst htr (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x) =
      intervalRingMap hpow hπ hc hs (hs.trans_le hst) hpow' hπ' g hg
        (puncturedDiscToInterval hs hst htr x) := by
  -- This holds by definition.
  have hx : puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x = puncturedDiscLift (fun s hs hsr ↦
      (intervalRingMap hpow hπ hc hs (hs.trans_le hsr) hpow' hπ' g hg).toRingHom.comp
        (puncturedDiscToInterval hs hsr le_rfl : D r →ₐ[Wᵇ] _).toRingHom)
    (fun s t hs hst htr x ↦ by simp [← intervalRingMap_intervalRingRestrict]) x := rfl
  rw [hx, puncturedDiscToInterval_puncturedDiscLift]
  refine (intervalRingMap_intervalRingRestrict hg le_rfl hst htr _).symm.trans ?_
  exact congrArg _ (intervalRingRestrict_puncturedDiscToInterval ..)

@[fun_prop]
theorem continuous_puncturedDiscMap :
    Continuous (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg) :=
  continuous_puncturedDiscRing_iff.2 fun s hs hsr ↦ by
    simp only [puncturedDiscToInterval_puncturedDiscMap]
    fun_prop

/-- On bounded vectors, the induced map is given by `g` on coordinates. -/
@[simp]
theorem puncturedDiscMap_algebraMap (x : Wᵇ) :
    puncturedDiscMap hpow hπ hc r hpow' hπ' g hg (algebraMap Wᵇ (D r) x) =
      algebraMap _ (PuncturedDiscRing hpow' hπ' hc r) (boundedMap _ _ hπ _ _ hπ' g hg x) :=
  puncturedDiscRing_ext fun s hs hsr ↦ by simp

@[simp]
theorem puncturedDiscMap_id :
    puncturedDiscMap hpow hπ hc r hpow hπ (.id O A)
      (fun a ↦ (congrArg f (AlgHom.id_apply a)).le) = AlgHom.id O (D r) :=
  AlgHom.ext fun x ↦ puncturedDiscRing_ext fun s hs hsr ↦ by simp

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
  puncturedDiscRing_ext fun s hs hsr ↦ by simp

/-- The induced maps commute with restriction. -/
theorem puncturedDiscMap_puncturedDiscRestrict {r' : ℝ} (h : r' ≤ r) (x : D r) :
    puncturedDiscMap hpow hπ hc r' hpow' hπ' g hg (puncturedDiscRestrict hpow hπ hc h x) =
      puncturedDiscRestrict hpow' hπ' hc h (puncturedDiscMap hpow hπ hc r hpow' hπ' g hg x) :=
  puncturedDiscRing_ext fun s hs hsr ↦ by simp

/-- The induced maps commute with the Frobenius. -/
theorem puncturedDiscMap_puncturedDiscFrobenius (x : D (q * r)) :
    puncturedDiscMap hpow hπ hc r hpow' hπ' g hg (puncturedDiscFrobenius hpow hπ hc r x) =
      puncturedDiscFrobenius hpow' hπ' hc r
        (puncturedDiscMap hpow hπ hc (q * r) hpow' hπ' g hg x) :=
  puncturedDiscRing_ext fun s hs hsr ↦ by simp [intervalRingMap_intervalRingFrobenius]

end Map

end TauCeti.RamifiedWittVector
