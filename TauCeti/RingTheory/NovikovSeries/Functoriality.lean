/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.NovikovSeries.Map
public import TauCeti.RingTheory.NovikovSeries.TopologicalRing

/-!
# Functoriality of Novikov rings

Let `N : H →+ ℝ` and `N' : H' →+ ℝ` be period homomorphisms and `φ : H →+ H'` a homomorphism of
exponent groups rescaling periods by a positive constant, `N' (φ h) = c * N h` with `c > 0`. The
pushforward `TauCeti.NovikovSeries.map ρ φ hφ` of `TauCeti.RingTheory.NovikovSeries.Map` sums the
coefficients of a Novikov series along the fibres of `φ` after applying the coefficient map `ρ`.

The pushforward is natural for convolution: if coefficient maps intertwine two biadditive maps
`B` and `B'`, the pushforward of the convolution along `B` is the convolution along `B'` of the
pushforwards (`TauCeti.NovikovSeries.map_convolution`). The coefficients of both sides at `h'` are
the finite sum of the images of `B (v.coeff u) (w.coeff u')` over the pairs of support exponents
with `φ u + φ u' = h'` (`TauCeti.NovikovSeries.finite_setOf_map_add_eq`). In particular, when `ρ`
is multiplicative, so is the pushforward. For a
unital ring homomorphism `ρ : R →+* S` this gives the unital ring homomorphism
`P_(ρ,φ) : Nov(R, H, N) →+* Nov(S, H', N')`, which sends the monomial `r e^g` to `ρ r e^(φ g)`
(`TauCeti.NovikovSeries.map_single`). It satisfies the identity and composition laws, and for an
algebra homomorphism `ρ` it is an algebra homomorphism. No finiteness of the kernel of `φ` and no
injectivity of the period maps is needed.

The pushforward moves the period neighbourhood `U_C` into `U'_(c * C)`, so it is continuous for the
period topologies; along injective coefficient and exponent maps a series lies in `U_C` exactly
when its pushforward lies in `U'_(c * C)`. Since `c > 0`, it preserves nonnegative and strictly
positive supports, and it restricts to a ring homomorphism of the nonnegative subrings which maps
the positive ideal into the positive ideal. Likewise, when `φ` has finite kernel, the restriction
along `φ` moves `U'_(c * C)` into `U_C` and is continuous.

For a subgroup `K ≤ H`, with the restricted period map `N.comp K.subtype`, the pushforward along
the inclusion makes `Nov(R, H, N)` an algebra over `Nov(R, K, N|K)`; its algebra map keeps every
coefficient at its exponent (`TauCeti.NovikovSeries.coeff_algebraMap_addSubgroup_coe`). The
restriction of coefficients `comap K.subtype` to `K` satisfies the projection formula
`comap (b * a) = b * comap a` for `b` in `Nov(R, K, N|K)`
(`TauCeti.NovikovSeries.comap_subtype_algebraMap_mul`). Applied to the inclusion of a
finite-index subgroup of exponents, these maps compare the Novikov rings of a finite abelian
covering and of its base.

A character `χ : Multiplicative H →* R` twists Novikov series by multiplying the coefficient at
`h` by `χ h`. Since `χ (u + v) = χ u * χ v`, the twist `TauCeti.NovikovSeries.twist χ` is a ring
endomorphism. For `H ≃ F × T` with `T` finite, twisting by `h ↦ e^(t-component of h)` in `R[T]`
and pushing forward to `F` rewrites a Novikov series on `H` as one on `F` with coefficients in
the group ring `R[T]`.

## Main definitions

* `TauCeti.NovikovSeries.mapRingHom`: the pushforward `P_(ρ,φ)` along a ring homomorphism of
  coefficients, as a ring homomorphism.
* `TauCeti.NovikovSeries.twist`: the twist of Novikov series by a character of the exponents.
* `TauCeti.NovikovSeries.mapAlgHom`: the pushforward along an algebra homomorphism of
  coefficients, as an algebra homomorphism.
* `TauCeti.NovikovSeries.mapNonnegSubring`: the restriction of `mapRingHom` to the nonnegative
  subrings.
* `TauCeti.NovikovSeries.instAlgebraAddSubgroup`: `Nov(R, H, N)` as an algebra over
  `Nov(R, K, N|K)` for a subgroup `K ≤ H`, along the pushforward of the inclusion of exponents.

## Main results

* `TauCeti.NovikovSeries.map_convolution`: the pushforward is natural for the convolution along
  biadditive maps intertwined by the coefficient maps.
* `TauCeti.NovikovSeries.map_mul`: the pushforward along a multiplicative coefficient map is
  multiplicative, and `TauCeti.NovikovSeries.map_one`: along a ring homomorphism it preserves `1`.
* `TauCeti.NovikovSeries.mapRingHom_id` and `TauCeti.NovikovSeries.mapRingHom_comp`: the
  identity and composition laws.
* `TauCeti.NovikovSeries.map_mem_periodFiltration`: the pushforward sends `U_C` into `U'_(c * C)`.
* `TauCeti.NovikovSeries.map_mem_periodFiltration_iff`: along injective coefficient and exponent
  maps, the pushforward lies in `U'_(c * C)` exactly when the series lies in `U_C`.
* `TauCeti.NovikovSeries.continuous_map` and `TauCeti.NovikovSeries.continuous_mapRingHom`: the
  pushforward is continuous for the period topologies.
* `TauCeti.NovikovSeries.continuous_mapNonnegSubring` and
  `TauCeti.NovikovSeries.mapNonnegSubring_injective`: the pushforward on the nonnegative subrings
  is continuous, and injective along injective coefficient and exponent maps.
* `TauCeti.NovikovSeries.mapNonnegSubring_algebraMap`,
  `TauCeti.NovikovSeries.mapNonnegSubring_comp_algebraMap` and
  `TauCeti.NovikovSeries.mapNonnegSubring_smul`: the pushforward on the nonnegative subrings is
  compatible with constants and semilinear over the coefficient map.
* `TauCeti.NovikovSeries.comap_mem_periodFiltration` and `TauCeti.NovikovSeries.continuous_comap`:
  the restriction sends `U'_(c * C)` into `U_C`, and is continuous for the period topologies.
* `TauCeti.NovikovSeries.mapNonnegSubring_mem_posIdeal`: the pushforward maps the positive ideal
  into the positive ideal.
* `TauCeti.NovikovSeries.map_unitsOneSubSingle`: the pushforward sends the unit `1 - r e^g` to
  the unit `1 - ρ r e^(φ g)`.
* `TauCeti.NovikovSeries.comap_subtype_algebraMap_mul`: the projection formula for restriction
  of coefficients to a subgroup `K`.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
-/

public section

noncomputable section

open Finset

namespace TauCeti

namespace NovikovSeries

variable {R S T H H' H'' : Type*}

section Convolution

variable [AddZeroClass H] [AddZeroClass H'] {N : H →+ ℝ} {N' : H' →+ ℝ}
  {U V W U' V' W' : Type*} [AddMonoid V] [AddMonoid W] [AddCommMonoid U] [AddCommMonoid U']
  [AddCommMonoid V'] [AddCommMonoid W'] (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The coefficient of `map ρ φ hφ (convolution B v w)` at `h'` is the sum of
`ρ (B (v.coeff u) (w.coeff u'))` over the pairs of support exponents with `φ u + φ u' = h'`. -/
private theorem coeff_map_convolution_eq_sum (ρ : U →+ U') (B : V →+ W →+ U)
    (v : NovikovSeries V H N) (w : NovikovSeries W H N) (h' : H') :
    (map ρ φ hφ (convolution B v w)).coeff h' =
      ∑ p ∈ (finite_setOf_map_add_eq v w hφ h').toFinset, ρ (B (v.coeff p.1) (w.coeff p.2)) := by
  classical
  set T := (finite_setOf_map_add_eq v w hφ h').toFinset
  have hT (p : H × H) : p ∈ T ↔ φ p.1 + φ p.2 = h' ∧ v.coeff p.1 ≠ 0 ∧ w.coeff p.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  -- Group the pairs `(u, u')` by their sum `u + u'`, the exponent of the convolution.
  rw [coeff_map_eq_sum _ φ hφ _ (T.image fun p => p.1 + p.2) ?_ ?_,
    ← sum_fiberwise_of_maps_to (s := T) (g := fun p : H × H => p.1 + p.2)
      fun p hp => mem_image_of_mem _ hp]
  · refine sum_congr rfl fun h hh => ?_
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.1 hh
    rw [coeff_convolution_eq_sum (s := T.filter fun p => p.1 + p.2 = p₀.1 + p₀.2)
      (fun p hp => (mem_filter.1 hp).2) fun u v huv hu hv => mem_filter.2
        ⟨(hT _).2 ⟨by rw [← map_add, huv, map_add]; exact ((hT p₀).1 hp₀).1, hu, hv⟩, huv⟩,
      map_sum]
  · rintro h ⟨hh, rfl : φ h = h'⟩
    obtain ⟨u, u', rfl, hu, hu'⟩ := exists_add_eq_of_coeff_convolution_ne_zero (mem_support.1 hh)
    exact mem_image.2 ⟨(u, u'), (hT _).2 ⟨(map_add φ u u').symm, hu, hu'⟩, rfl⟩
  · intro h hh
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hh
    rw [map_add]
    exact ((hT p).1 hp).1

/-- The coefficient of `convolution B (map ρ φ hφ v) (map σ φ hφ w)` at `h'` is the sum of
`B (ρ (v.coeff u)) (σ (w.coeff u'))` over the pairs of support exponents with
`φ u + φ u' = h'`. -/
private theorem coeff_convolution_map_eq_sum (ρ : V →+ V') (σ : W →+ W') (B : V' →+ W' →+ U')
    (v : NovikovSeries V H N) (w : NovikovSeries W H N) (h' : H') :
    (convolution B (map ρ φ hφ v) (map σ φ hφ w)).coeff h' =
      ∑ p ∈ (finite_setOf_map_add_eq v w hφ h').toFinset,
        B (ρ (v.coeff p.1)) (σ (w.coeff p.2)) := by
  classical
  set T := (finite_setOf_map_add_eq v w hφ h').toFinset
  have hT (p : H × H) : p ∈ T ↔ φ p.1 + φ p.2 = h' ∧ v.coeff p.1 ≠ 0 ∧ w.coeff p.2 ≠ 0 :=
    Set.Finite.mem_toFinset _
  -- Group the pairs `(u, u')` by their image `(φ u, φ u')`, a pair of exponents of the factors.
  rw [coeff_convolution_eq_sum (s := T.image fun p => (φ p.1, φ p.2)) ?_ ?_,
    ← sum_fiberwise_of_maps_to (s := T) (g := fun p : H × H => (φ p.1, φ p.2))
      fun p hp => mem_image_of_mem _ hp]
  · refine sum_congr rfl fun q hq => ?_
    obtain ⟨p₀, hp₀, rfl⟩ := mem_image.1 hq
    obtain ⟨hp₀h', hv₀, hw₀⟩ := (hT p₀).1 hp₀
    -- Each factor's coefficient is a sum over one coordinate of the fibre through `p₀`.
    rw [coeff_map_eq_sum _ φ hφ v ((T.image Prod.fst).filter fun u => φ u = φ p₀.1)
        (fun u hu => mem_filter.2 ⟨mem_image.2 ⟨(u, p₀.2),
          (hT _).2 ⟨by rw [hu.2]; exact hp₀h', mem_support.1 hu.1, hw₀⟩, rfl⟩, hu.2⟩)
        fun u hu => (mem_filter.1 hu).2,
      coeff_map_eq_sum _ φ hφ w ((T.image Prod.snd).filter fun u' => φ u' = φ p₀.2)
        (fun u' hu' => mem_filter.2 ⟨mem_image.2 ⟨(p₀.1, u'),
          (hT _).2 ⟨by rw [hu'.2]; exact hp₀h', hv₀, mem_support.1 hu'.1⟩, rfl⟩, hu'.2⟩)
        fun u' hu' => (mem_filter.1 hu').2]
    simp only [map_sum, AddMonoidHom.finsetSum_apply]
    rw [sum_comm, ← sum_product']
    refine sum_congr (Finset.ext fun p => ?_) fun _ _ => rfl
    simp only [mem_product, mem_filter, mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨p₁, hp₁, h₁⟩, hu⟩, ⟨p₂, hp₂, h₂⟩, hu'⟩
      exact ⟨(hT _).2 ⟨by rw [hu, hu']; exact hp₀h', h₁ ▸ ((hT p₁).1 hp₁).2.1,
        h₂ ▸ ((hT p₂).1 hp₂).2.2⟩, hu, hu'⟩
    · rintro ⟨hp, hu, hu'⟩
      exact ⟨⟨⟨p, hp, rfl⟩, hu⟩, ⟨p, hp, rfl⟩, hu'⟩
  · intro q hq
    obtain ⟨p, hp, rfl⟩ := mem_image.1 hq
    exact ((hT p).1 hp).1
  · intro u' v' huv hu hv
    obtain ⟨u, hvu, rfl⟩ := support_map_subset _ φ hφ v (mem_support.2 hu)
    obtain ⟨u'', hwu, rfl⟩ := support_map_subset _ φ hφ w (mem_support.2 hv)
    exact mem_image.2 ⟨(u, u''), (hT _).2 ⟨huv, mem_support.1 hvu, mem_support.1 hwu⟩, rfl⟩

/-- **Pushforward is natural for convolution.** If the coefficient maps `ρ`, `σ` and `τ`
intertwine the biadditive maps, `τ (B x y) = B' (ρ x) (σ y)`, then pushing a convolution forward
along a period-rescaling exponent homomorphism `φ` is the convolution of the pushforwards. -/
theorem map_convolution {B : V →+ W →+ U} {B' : V' →+ W' →+ U'} {ρ : V →+ V'} {σ : W →+ W'}
    {τ : U →+ U'} (hB : ∀ x y, τ (B x y) = B' (ρ x) (σ y)) (v : NovikovSeries V H N)
    (w : NovikovSeries W H N) :
    map τ φ hφ (convolution B v w) = convolution B' (map ρ φ hφ v) (map σ φ hφ w) := by
  ext h'
  rw [coeff_map_convolution_eq_sum, coeff_convolution_map_eq_sum]
  exact sum_congr rfl fun p _ => hB _ _

end Convolution

section Mul

variable [AddZeroClass H] [AddZeroClass H'] {N : H →+ ℝ} {N' : H' →+ ℝ}

variable [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] {F : Type*} [FunLike F R S]
  [NonUnitalRingHomClass F R S] (ρ : F) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The pushforward along a multiplicative coefficient map is multiplicative. -/
theorem map_mul (a b : NovikovSeries R H N) :
    map (ρ : R →+ S) φ hφ (a * b) = map (ρ : R →+ S) φ hφ a * map (ρ : R →+ S) φ hφ b := by
  simp only [mul_eq_convolution]
  exact map_convolution φ hφ (fun x y => by simp) a b

end Mul

section RingHom

variable [AddMonoid H] [AddMonoid H'] [AddMonoid H''] {N : H →+ ℝ} {N' : H' →+ ℝ}
  {N'' : H'' →+ ℝ} [Semiring R] [Semiring S] [Semiring T]

/-- The pushforward `P_(ρ,φ)` of Novikov series along a ring homomorphism `ρ` of coefficients and
an exponent homomorphism `φ` rescaling periods by a positive constant, as a ring homomorphism: the
coefficient at `h'` is the sum of the images under `ρ` of the coefficients at the exponents `h`
with `φ h = h'`. -/
def mapRingHom (ρ : R →+* S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) :
    NovikovSeries R H N →+* NovikovSeries S H' N' where
  __ := map (ρ : R →+ S) φ hφ
  map_one' := by
    rw [AddMonoidHom.toFun_eq_coe, one_def, map_single]
    simp
  map_mul' := map_mul ρ φ hφ

variable (ρ : R →+* S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

@[simp]
theorem mapRingHom_apply (a : NovikovSeries R H N) :
    mapRingHom ρ φ hφ a = map (ρ : R →+ S) φ hφ a :=
  (rfl)

/-- The pushforward along a ring homomorphism of coefficients preserves `1`. -/
@[simp]
theorem map_one : map (ρ : R →+ S) φ hφ (1 : NovikovSeries R H N) = 1 := by
  rw [one_def, map_single]
  simp

/-- The pushforward ring homomorphism along the identity coefficient and exponent maps is the
identity. -/
@[simp]
theorem mapRingHom_id :
    mapRingHom (RingHom.id R) (AddMonoidHom.id H) exists_period_rescale_id =
      RingHom.id (NovikovSeries R H N) := by
  ext a h
  exact coeff_map_id_right _ a h

/-- The composite of pushforward ring homomorphisms is the pushforward ring homomorphism along the
composite coefficient and exponent maps. -/
theorem mapRingHom_comp (ρ' : S →+* T) (φ' : H' →+ H'')
    (hφ' : ∃ c > 0, ∀ h, N'' (φ' h) = c * N' h) :
    (mapRingHom ρ' φ' hφ').comp (mapRingHom ρ φ hφ) =
      mapRingHom (ρ'.comp ρ) (φ'.comp φ) (exists_period_rescale_comp hφ hφ') :=
  RingHom.ext <| map_map (ρ : R →+ S) φ hφ (ρ' : S →+ T) φ' hφ'

/-- The pushforward ring homomorphism along injective coefficient and exponent maps is
injective. -/
theorem mapRingHom_injective (hρ : Function.Injective ρ) (hinj : Function.Injective φ) :
    Function.Injective (mapRingHom ρ φ hφ) :=
  map_injective (ρ : R →+ S) φ hφ hρ hinj

end RingHom

section AlgHom

variable [AddMonoid H] [AddMonoid H'] {N : H →+ ℝ} {N' : H' →+ ℝ} {A : Type*} [CommSemiring A]
  [Semiring R] [Semiring S] [Algebra A R] [Algebra A S]

/-- The pushforward of Novikov series along an `A`-algebra homomorphism `ρ` of coefficients and an
exponent homomorphism `φ` rescaling periods by a positive constant, as an `A`-algebra
homomorphism. For `ρ = AlgHom.id A R` this is the pushforward of `A`-algebras of Novikov series
with fixed coefficient ring. -/
def mapAlgHom (ρ : R →ₐ[A] S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) :
    NovikovSeries R H N →ₐ[A] NovikovSeries S H' N' where
  __ := mapRingHom (ρ : R →+* S) φ hφ
  commutes' s := by
    rw [RingHom.toFun_eq_coe, mapRingHom_apply, algebraMap_apply, algebraMap_apply, map_single]
    simp

@[simp]
theorem mapAlgHom_apply (ρ : R →ₐ[A] S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    (a : NovikovSeries R H N) :
    mapAlgHom ρ φ hφ a = map ((ρ : R →+* S) : R →+ S) φ hφ a :=
  (rfl)

end AlgHom

section Filtration

variable [AddZeroClass H] [AddZeroClass H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [AddGroup R]
  [AddCommGroup S] (ρ : R →+ S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- If `φ` rescales periods by `c ≥ 0`, the pushforward sends the period neighbourhood `U_C` into
`U'_(c * C)`. -/
theorem map_mem_periodFiltration {c C : ℝ} (hc : 0 ≤ c) (hcφ : ∀ h, N' (φ h) = c * N h)
    {a : NovikovSeries R H N} (ha : a ∈ periodFiltration R N C) :
    map ρ φ hφ a ∈ periodFiltration S N' (c * C) :=
  mem_periodFiltration.2 fun _ hh' =>
    coeff_map_eq_zero_of_lt ρ φ hφ hc hcφ (mem_periodFiltration.1 ha) hh'

/-- If `φ` rescales periods by `c > 0` and the coefficient and exponent maps are injective, a
series lies in the period neighbourhood `U_C` exactly when its pushforward lies in `U'_(c * C)`. -/
theorem map_mem_periodFiltration_iff {c C : ℝ} (hc : 0 < c) (hcφ : ∀ h, N' (φ h) = c * N h)
    (hρ : Function.Injective ρ) (hinj : Function.Injective φ) {a : NovikovSeries R H N} :
    map ρ φ hφ a ∈ periodFiltration S N' (c * C) ↔ a ∈ periodFiltration R N C := by
  refine ⟨fun ha ↦ mem_periodFiltration.2 fun h hh ↦ hρ ?_,
    map_mem_periodFiltration ρ φ hφ hc.le hcφ⟩
  rw [map_zero, ← coeff_map_of_injective ρ φ hφ hinj]
  exact mem_periodFiltration.1 ha _ (by rw [hcφ]; exact mul_lt_mul_of_pos_left hh hc)

end Filtration

section Topology

variable [AddZeroClass H] [AddZeroClass H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [AddCommGroup R]
  [AddCommGroup S] (ρ : R →+ S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The pushforward of Novikov series is continuous for the period topologies. -/
@[fun_prop]
theorem continuous_map : Continuous (map ρ φ hφ) := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  refine continuous_of_continuousAt_zero (map ρ φ _) ?_
  rw [ContinuousAt, map_zero]
  refine (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).2 fun C _ => ⟨C / c, trivial,
    fun a ha => ?_⟩
  simpa [mul_div_cancel₀ C hc.ne'] using map_mem_periodFiltration ρ φ _ hc.le hcφ ha

end Topology

section ComapFiltration

variable [AddGroup H] [AddZeroClass H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [AddGroup R]
  (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hker : (φ.ker : Set H).Finite)

/-- If `φ` rescales periods by `c > 0`, the restriction sends the period neighbourhood
`U'_(c * C)` into `U_C`. -/
theorem comap_mem_periodFiltration {c C : ℝ} (hc : 0 < c) (hcφ : ∀ h, N' (φ h) = c * N h)
    {b : NovikovSeries R H' N'} (hb : b ∈ periodFiltration R N' (c * C)) :
    comap φ hφ hker b ∈ periodFiltration R N C :=
  mem_periodFiltration.2 fun _ hh =>
    coeff_comap_eq_zero_of_lt φ hφ hker hc hcφ (mem_periodFiltration.1 hb) hh

end ComapFiltration

section ComapTopology

variable [AddGroup H] [AddZeroClass H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [AddCommGroup R]
  (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hker : (φ.ker : Set H).Finite)

/-- The restriction of Novikov series is continuous for the period topologies. -/
@[fun_prop]
theorem continuous_comap : Continuous (comap (R := R) φ hφ hker) := by
  obtain ⟨c, hc, hcφ⟩ := id hφ
  refine continuous_of_continuousAt_zero (comap φ hφ hker) ?_
  rw [ContinuousAt, map_zero]
  exact (hasBasis_nhds_zero.tendsto_iff hasBasis_nhds_zero).2 fun C _ =>
    ⟨c * C, trivial, fun b hb => comap_mem_periodFiltration φ hφ hker hc hcφ hb⟩

end ComapTopology

section NonnegSupport

variable [AddMonoid H] [AddMonoid H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [Ring R] [Ring S]
  (ρ : R →+ S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The pushforward sends series supported in nonnegative periods to series supported in
nonnegative periods, for any additive coefficient map. -/
theorem map_mem_nonnegSubring {a : NovikovSeries R H N} (ha : a ∈ nonnegSubring R N) :
    map ρ φ hφ a ∈ nonnegSubring S N' := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  simpa using map_mem_periodFiltration ρ φ _ hc.le hcφ (C := 0)
    (mem_periodFiltration.2 (mem_nonnegSubring.1 ha))

end NonnegSupport

section TopologyRing

variable [AddMonoid H] [AddMonoid H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [Ring R] [Ring S]
  (ρ : R →+* S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The pushforward ring homomorphism is continuous for the period topologies. -/
@[fun_prop]
theorem continuous_mapRingHom : Continuous (mapRingHom ρ φ hφ) :=
  continuous_map (ρ : R →+ S) φ hφ

/-- The restriction of the pushforward ring homomorphism to the nonnegative subrings. -/
def mapNonnegSubring : nonnegSubring R N →+* nonnegSubring S N' :=
  (mapRingHom ρ φ hφ).restrict _ _ fun _ ha => map_mem_nonnegSubring (ρ : R →+ S) φ hφ ha

@[simp]
theorem coe_mapNonnegSubring (a : nonnegSubring R N) :
    (mapNonnegSubring ρ φ hφ a : NovikovSeries S H' N') = map (ρ : R →+ S) φ hφ a :=
  (rfl)

/-- The pushforward on the nonnegative subrings is continuous for the period topologies. -/
@[fun_prop]
theorem continuous_mapNonnegSubring : Continuous (mapNonnegSubring ρ φ hφ) :=
  continuous_induced_rng.2 <| (continuous_mapRingHom ρ φ hφ).comp continuous_subtypeVal

/-- The pushforward on the nonnegative subrings along injective coefficient and exponent maps is
injective. -/
theorem mapNonnegSubring_injective (hρ : Function.Injective ρ) (hinj : Function.Injective φ) :
    Function.Injective (mapNonnegSubring ρ φ hφ) := fun _ _ hab =>
  Subtype.ext <| map_injective (ρ : R →+ S) φ hφ hρ hinj (congrArg Subtype.val hab)

/-- The pushforward maps the ideal of series supported in strictly positive periods into the
corresponding ideal. -/
theorem mapNonnegSubring_mem_posIdeal {a : nonnegSubring R N} (ha : a ∈ posIdeal R N) :
    mapNonnegSubring ρ φ hφ a ∈ posIdeal S N' := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  obtain ⟨C, hC, haC⟩ := exists_pos_mem_periodFiltration_iff.2 (mem_posIdeal.1 ha)
  rw [mem_posIdeal, coe_mapNonnegSubring]
  exact exists_pos_mem_periodFiltration_iff.1
    ⟨c * C, mul_pos hc hC, map_mem_periodFiltration (ρ : R →+ S) φ _ hc.le hcφ haC⟩

/-- The pushforward sends the unit `1 - r e^g` of the nonnegative subring to the unit
`1 - ρ r e^(φ g)`. -/
@[simp]
theorem map_unitsOneSubSingle {g : H} (hg : 0 < N g) (hg' : 0 < N' (φ g)) (r : R) :
    Units.map (mapNonnegSubring ρ φ hφ : nonnegSubring R N →* nonnegSubring S N')
      (unitsOneSubSingle hg r) = unitsOneSubSingle hg' (ρ r) :=
  Units.ext <| Subtype.ext <| by simp

end TopologyRing

section AlgebraMap

variable [AddMonoid H] [AddMonoid H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [CommRing R] [CommRing S]
  (ρ : R →+* S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The pushforward on the nonnegative subrings sends the constant `r` to the constant `ρ r`. -/
@[simp]
theorem mapNonnegSubring_algebraMap (r : R) :
    mapNonnegSubring ρ φ hφ (algebraMap R (nonnegSubring R N) r) =
      algebraMap S (nonnegSubring S N') (ρ r) := by
  ext : 1
  simp [algebraMap_apply, map_single]

/-- The pushforward on the nonnegative subrings commutes with the constant embeddings. -/
theorem mapNonnegSubring_comp_algebraMap :
    (mapNonnegSubring ρ φ hφ).comp (algebraMap R (nonnegSubring R N)) =
      (algebraMap S (nonnegSubring S N')).comp ρ :=
  RingHom.ext <| mapNonnegSubring_algebraMap ρ φ hφ

/-- The pushforward on the nonnegative subrings is semilinear over `ρ`. -/
@[simp]
theorem mapNonnegSubring_smul (r : R) (a : nonnegSubring R N) :
    mapNonnegSubring ρ φ hφ (r • a) = ρ r • mapNonnegSubring ρ φ hφ a := by
  rw [Algebra.smul_def, Algebra.smul_def, _root_.map_mul, mapNonnegSubring_algebraMap]

end AlgebraMap

section Subgroup

variable [AddCommGroup H] {N : H →+ ℝ} (K : AddSubgroup H)

/-- The inclusion of a subgroup preserves periods, for the restricted period map. -/
theorem exists_period_rescale_subtype :
    ∃ c > 0, ∀ k, N (K.subtype k) = c * (N.comp K.subtype) k :=
  ⟨1, one_pos, fun k => by simp⟩

variable [CommSemiring R]

/-- Novikov series on `H` form an algebra over Novikov series on a subgroup `K`, with the
restricted period map, along the pushforward of the inclusion `K → H`. -/
instance instAlgebraAddSubgroup :
    Algebra (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N) :=
  (mapRingHom (RingHom.id R) K.subtype (exists_period_rescale_subtype K)).toAlgebra

/-- The algebra map from Novikov series on `K` is the pushforward along the inclusion. -/
theorem algebraMap_addSubgroup_eq_mapRingHom :
    algebraMap (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N) =
      mapRingHom (RingHom.id R) K.subtype (exists_period_rescale_subtype K) :=
  (rfl)

variable {K}

/-- The algebra map from Novikov series on `K` keeps every coefficient at its exponent. -/
@[simp]
theorem coeff_algebraMap_addSubgroup_coe (b : NovikovSeries R K (N.comp K.subtype)) (k : K) :
    (algebraMap _ (NovikovSeries R H N) b).coeff k = b.coeff k := by
  rw [algebraMap_addSubgroup_eq_mapRingHom, mapRingHom_apply, ← AddSubgroup.subtype_apply,
    coeff_map_of_injective _ _ _ K.subtype_injective]
  simp

/-- The algebra map from Novikov series on `K` has zero coefficients outside `K`. -/
@[simp]
theorem coeff_algebraMap_addSubgroup_of_notMem (b : NovikovSeries R K (N.comp K.subtype))
    {h : H} (hh : h ∉ K) : (algebraMap _ (NovikovSeries R H N) b).coeff h = 0 := by
  rw [algebraMap_addSubgroup_eq_mapRingHom, mapRingHom_apply]
  exact coeff_map_eq_zero_of_notMem_range _ K.subtype _ b (by simpa using hh)

/-- Restricting to a subgroup and then including recovers a series supported on that subgroup. -/
theorem algebraMap_comap_subtype_of_support_subset (a : NovikovSeries R H N)
    (ha : a.support ⊆ (K : Set H)) :
    algebraMap (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N)
      (comap K.subtype (exists_period_rescale_subtype K)
        (by simp [K.subtype.ker_eq_bot K.subtype_injective]) a) = a := by
  rw [algebraMap_addSubgroup_eq_mapRingHom, mapRingHom_apply, RingHom.toAddMonoidHom_id]
  exact map_comap_of_support_subset K.subtype _ _ K.subtype_injective (by simpa using ha)

/-- A series comes from the subgroup Novikov ring exactly when its support lies in the subgroup. -/
-- Rewrite before the generic simp rule that expands membership in a range to an existential.
@[simp high]
theorem mem_range_algebraMap_addSubgroup_iff (a : NovikovSeries R H N) :
    a ∈ Set.range (algebraMap (NovikovSeries R K (N.comp K.subtype))
      (NovikovSeries R H N)) ↔ a.support ⊆ (K : Set H) := by
  constructor
  · rintro ⟨b, rfl⟩ h hh
    by_contra hK
    exact (mem_support.1 hh) (coeff_algebraMap_addSubgroup_of_notMem b hK)
  · intro ha
    exact ⟨_, algebraMap_comap_subtype_of_support_subset a ha⟩

/-- The algebra map from Novikov series on `K` sends the monomial `r e^k` to `r e^k`. -/
@[simp]
theorem algebraMap_addSubgroup_single (k : K) (r : R) :
    algebraMap (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N) (single k r) =
      single (k : H) r := by
  simp [algebraMap_addSubgroup_eq_mapRingHom]

variable (K) in
/-- The coefficient scalars act on Novikov series on `H` through Novikov series on `K`. -/
instance instIsScalarTowerAddSubgroup :
    IsScalarTower R (NovikovSeries R K (N.comp K.subtype)) (NovikovSeries R H N) :=
  .of_algebraMap_eq (S := NovikovSeries R K (N.comp K.subtype)) fun r => by
    simp only [algebraMap_apply, algebraMap_addSubgroup_single, AddSubgroup.coe_zero]

variable (hφ : ∃ c > 0, ∀ k, N (K.subtype k) = c * (N.comp K.subtype) k)
  (hker : (K.subtype.ker : Set K).Finite)

/-- Restricting the image of a Novikov series on `K` back to `K` recovers the series. -/
@[simp]
theorem comap_subtype_algebraMap (b : NovikovSeries R K (N.comp K.subtype)) :
    comap K.subtype hφ hker (algebraMap _ (NovikovSeries R H N) b) = b := by
  ext k
  simp

/-- The algebra map induced by inclusion of a subgroup of exponents is injective. -/
theorem algebraMap_addSubgroup_injective :
    Function.Injective (algebraMap (NovikovSeries R K (N.comp K.subtype))
      (NovikovSeries R H N)) :=
  Function.LeftInverse.injective
    (comap_subtype_algebraMap (exists_period_rescale_subtype K)
      (by simp [K.subtype.ker_eq_bot K.subtype_injective]))

/-- The projection formula: restriction of coefficients to `K` is linear over Novikov series
on `K`. -/
theorem comap_subtype_algebraMap_mul (b : NovikovSeries R K (N.comp K.subtype))
    (a : NovikovSeries R H N) :
    comap K.subtype hφ hker (algebraMap _ _ b * a) = b * comap K.subtype hφ hker a := by
  ext k
  rw [coeff_comap, AddSubgroup.subtype_apply]
  refine (coeff_mul_eq_sum_of_injOn (F := (finite_setOf_add_eq b (comap K.subtype hφ hker a)
    k).toFinset) (f := fun p : K × K => ((p.1 : H), (p.2 : H)))
    (fun p hp => ?_) (fun u v huv hu hv => ?_) fun p _ p' _ hpp' => ?_).trans ?_
  · rw [Set.Finite.mem_toFinset] at hp
    simp only [← AddSubgroup.coe_add, hp.1]
  · have huK : u ∈ K := by_contra fun huK => hu (coeff_algebraMap_addSubgroup_of_notMem b huK)
    have hvK : v ∈ K := by
      rw [← add_sub_cancel_left u v, huv]
      exact K.sub_mem k.property huK
    refine ⟨(⟨u, huK⟩, ⟨v, hvK⟩), (Set.Finite.mem_toFinset _).2 ⟨Subtype.ext huv, ?_, ?_⟩, rfl⟩
    · rwa [← coeff_algebraMap_addSubgroup_coe (H := H)]
    · rwa [coeff_comap]
  · simp only [Prod.mk.injEq] at hpp'
    exact Prod.ext (Subtype.ext hpp'.1) (Subtype.ext hpp'.2)
  · simp only [coeff_algebraMap_addSubgroup_coe, coeff_mul, coeff_comap, AddSubgroup.subtype_apply]

end Subgroup

section Twist

variable [AddMonoid H] {N : H →+ ℝ} [CommSemiring R]

/-- The twist of Novikov series by a character `χ : Multiplicative H →* R`: the coefficient at
each exponent `h` is multiplied by `χ h`. Since `χ (u + v) = χ u * χ v`, every term of a
convolution product is multiplied by the same value, so the twist is a ring endomorphism. -/
def twist (χ : Multiplicative H →* R) : NovikovSeries R H N →+* NovikovSeries R H N where
  toFun a :=
    { coeff h := χ (.ofAdd h) * a.coeff h
      finite_lt C := (a.finite_lt C).subset fun _ hh => ⟨right_ne_zero_of_mul hh.1, hh.2⟩ }
  map_one' := by
    ext h
    classical
    simp only [one_def, coeff_single, Pi.single_apply]
    split_ifs with hh <;> simp [hh]
  map_mul' a b := by
    ext h
    set s := (finite_setOf_add_eq a b h).toFinset
    have hs : ∀ p ∈ s, p.1 + p.2 = h := fun p hp => ((Set.Finite.mem_toFinset _).1 hp).1
    rw [coeff_mul_eq_sum (a := ⟨_, _⟩) (b := ⟨_, _⟩) hs fun u v huv hu hv =>
      (Set.Finite.mem_toFinset _).2 ⟨huv, right_ne_zero_of_mul hu, right_ne_zero_of_mul hv⟩]
    dsimp only
    rw [coeff_mul_eq_sum hs fun u v huv hu hv => (Set.Finite.mem_toFinset _).2 ⟨huv, hu, hv⟩,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [← hs p hp, ofAdd_add, _root_.map_mul]
    ring
  map_zero' := by
    ext h
    exact mul_zero _
  map_add' a b := by
    ext h
    exact mul_add _ _ _

variable (χ : Multiplicative H →* R)

@[simp]
theorem coeff_twist (a : NovikovSeries R H N) (h : H) :
    (twist χ a).coeff h = χ (.ofAdd h) * a.coeff h :=
  (rfl)

/-- The twist multiplies the coefficient of a monomial by the value of the character at its
exponent. -/
@[simp]
theorem twist_single (g : H) (r : R) :
    twist χ (single g r : NovikovSeries R H N) = single g (χ (.ofAdd g) * r) := by
  classical
  ext h
  simp only [coeff_twist, coeff_single, Pi.single_apply]
  split_ifs with hh <;> simp [hh]

end Twist

end NovikovSeries

end TauCeti
