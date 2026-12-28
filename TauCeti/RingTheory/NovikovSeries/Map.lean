/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import TauCeti.GroupTheory.Coset.Fiber
public import TauCeti.RingTheory.NovikovSeries.Count.Basic

/-!
# Pushforward and restriction of Novikov series

Let `N : H →+ ℝ` and `N' : H' →+ ℝ` be period homomorphisms and `φ : H →+ H'` a homomorphism of
exponent groups that rescales periods by a positive constant: `N' (φ h) = c * N h` for some
`c > 0`. For instance, the inclusion of a subgroup `K ≤ H`, with the restricted period map
`N.comp K.subtype`, rescales periods by `c = 1`. For a finite cyclic covering, the exponent
group of the cover is such a finite-index subgroup of the exponent group of the base.

Together with an additive map `ρ : R →+ S` of coefficients, `φ` pushes a Novikov series forward
by summing coefficients along the fibres of `φ`:

`(map ρ φ hφ a).coeff h' = ∑ᶠ h ∈ φ ⁻¹' {h'}, ρ (a.coeff h)`.

Since `φ` rescales periods, only finitely many nonzero coefficients of `a` lie in a fibre, and
the result is again a Novikov series: the generating series `TauCeti.NovikovSeries.countSeries`
of the family `h ↦ ρ (a.coeff h)` with classes `φ h`. No finiteness of the kernel of `φ` is
needed. The pushforward is additive and satisfies the identity and composition laws, which
include its naturality in the coefficient map. It extends the pushforward
`Finsupp.mapDomain φ ∘ Finsupp.mapRange ρ` of the group ring, and sends series vanishing below
the period cutoff `C` to series vanishing below `c * C`.

When `φ` has finite kernel, a Novikov series on `H'` also restricts along `φ` by precomposing its
coefficients (`TauCeti.NovikovSeries.comap`), sending series vanishing below `c * C` to series
vanishing below `C`. Restricting a pushforward along an injective `φ` gives back the series with
`ρ` applied to its coefficients. Restriction keeps a monomial `r e^(φ h)` as `r e^h` when `φ` is
injective, and kills a monomial whose exponent is not in the range of `φ`.

For a linear equivalence `e : V ≃ₗ[R] W` of coefficient modules, the pushforward along `e` and
the identity of exponents is an `R`-linear equivalence `TauCeti.NovikovSeries.mapLinearEquiv e`.
Novikov series with coefficients in a finite product are families of Novikov series
(`TauCeti.NovikovSeries.piLinearEquiv`), so a finite basis of `V` identifies Novikov series with
coefficients in `V` with families of scalar Novikov series (`TauCeti.NovikovSeries.basisCoords`).

## Main definitions

* `TauCeti.NovikovSeries.map`: the pushforward of Novikov series along a coefficient map and a
  period-rescaling exponent homomorphism.
* `TauCeti.NovikovSeries.mapLinearEquiv`, `TauCeti.NovikovSeries.piLinearEquiv`,
  `TauCeti.NovikovSeries.basisCoords`: coefficientwise linear equivalences, and the coordinates of
  a Novikov series with coefficients in a module with a finite basis as a family of scalar
  Novikov series.
* `TauCeti.NovikovSeries.comap`: the restriction of Novikov series along a period-rescaling
  exponent homomorphism with finite kernel.

## Main results

* `TauCeti.NovikovSeries.finite_support_inter_preimage_singleton`: a fibre of a period-rescaling
  homomorphism meets the support of a Novikov series in a finite set.
* `TauCeti.NovikovSeries.finite_setOf_map_add_eq`: only finitely many pairs of support exponents
  of two Novikov series have images under a period-rescaling homomorphism adding up to a given
  exponent.
* `TauCeti.NovikovSeries.finite_setOf_map_le`: a period-rescaling homomorphism keeps finitely many
  indexed exponents below each cutoff.
* `TauCeti.NovikovSeries.exists_period_rescale_id` and
  `TauCeti.NovikovSeries.exists_period_rescale_comp`: the identity rescales periods by `1`, and
  composites rescale them by the product of the factors.
* `TauCeti.NovikovSeries.period_rescale_neg`: negating both a period-preserving exponent map
  and its target period rescales periods by `1`.
* `TauCeti.NovikovSeries.coeff_map_eq_sum`: a coefficient of a pushforward as a sum over any
  finite set of exponents in the fibre containing the nonzero coefficients there.
* `TauCeti.NovikovSeries.map_surjective`: pushforward along surjective coefficient and exponent
  maps is surjective, even when the exponent map has infinite kernel.
* `TauCeti.NovikovSeries.map_injective`: pushforward along injective coefficient and exponent
  maps is injective.
* `TauCeti.NovikovSeries.map_eq_of_support_subset`: along an injective exponent homomorphism, a
  series supported in its range is the pushforward of any series with the matching coefficients.
* `TauCeti.NovikovSeries.map_id` and `TauCeti.NovikovSeries.map_map`: the identity and composition
  laws of the pushforward.
* `TauCeti.NovikovSeries.map_ofFinsupp`: the pushforward of a finitely supported series is the
  group-ring pushforward.
* `TauCeti.NovikovSeries.map_single`: the pushforward of the monomial `r e^g` is the monomial
  `ρ r e^(φ g)`.
* `TauCeti.NovikovSeries.map_geometric`: the pushforward of the geometric series
  `∑ₖ r e^(k h)` is the geometric series `∑ₖ ρ r e^(k φ h)`.
* `TauCeti.NovikovSeries.coeff_map_eq_zero_of_lt` and
  `TauCeti.NovikovSeries.coeff_comap_eq_zero_of_lt`: the pushforward moves the period cutoff `C`
  to `c * C`, and the restriction moves `c * C` back to `C`.
* `TauCeti.NovikovSeries.comap_comap` and `TauCeti.NovikovSeries.comap_map_of_injective`: the
  composition law of restriction, and restriction of a pushforward along an injective
  homomorphism.
* `TauCeti.NovikovSeries.map_comap_of_support_subset`: a series supported in the range of an
  injective homomorphism is the pushforward of its restriction.
* `TauCeti.NovikovSeries.map_mapLinearEquiv`: coefficientwise linear equivalences commute with
  pushforward of exponents.
* `TauCeti.NovikovSeries.comap_single_of_injective` and
  `TauCeti.NovikovSeries.comap_single_of_notMem_range`: restriction of monomials.

## References

* M. Hutchings, *Reidemeister torsion in generalized Morse theory*, Forum Math. 14 (2002),
  Section 2.
* A. Pajitnov, *Circle-valued Morse Theory*, de Gruyter 2006, Chapter 3.
-/

public section

noncomputable section

open Function Set

namespace TauCeti

namespace NovikovSeries

variable {R S T H H' H'' : Type*}

/-- Negating both the target period and a period-preserving exponent map rescales periods
by `1`. -/
theorem period_rescale_neg [AddZeroClass H] [AddCommGroup H']
    {N : H →+ ℝ} {N' : H' →+ ℝ} {φ : H →+ H'} (hφ : ∀ h, N' (φ h) = N h) :
    ∀ h, (-N') ((-φ) h) = 1 * N h := fun h => by simp [hφ h]

section Map

variable [AddZeroClass H] [AddZeroClass H'] [AddZeroClass H''] {N : H →+ ℝ} {N' : H' →+ ℝ}
  {N'' : H'' →+ ℝ}

/-- If `φ` rescales periods by a positive constant, only finitely many exponents in a fibre of
`φ` carry a nonzero coefficient of a Novikov series. -/
theorem finite_support_inter_preimage_singleton [Zero R] (a : NovikovSeries R H N)
    {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (h' : H') :
    (a.support ∩ φ ⁻¹' {h'}).Finite := by
  obtain ⟨c, hc, hφ⟩ := hφ
  refine (a.finite_le (N' h' / c)).subset ?_
  rintro h ⟨hh, rfl⟩
  exact ⟨mem_support.1 hh, (le_div_iff₀' hc).2 (hφ h).ge⟩

/-- If `φ` rescales periods by a positive constant, then for two Novikov series only finitely many
pairs of support exponents have images under `φ` adding up to a given exponent. -/
theorem finite_setOf_map_add_eq [Zero R] [Zero S] (a : NovikovSeries R H N)
    (b : NovikovSeries S H N) {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (h' : H') :
    {p : H × H | φ p.1 + φ p.2 = h' ∧ a.coeff p.1 ≠ 0 ∧ b.coeff p.2 ≠ 0}.Finite := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  refine (finite_setOf_period_add_lt a b (N' h' / c + 1)).subset fun p hp => ⟨?_, hp.2⟩
  rw [← hp.1, ← map_add, hcφ, mul_div_cancel_left₀ _ hc.ne']
  exact lt_add_one _

/-- If `φ` rescales periods by a positive constant and only finitely many `i ∈ s` have
`N (f i) ≤ C` for each cutoff `C`, then only finitely many have `N' (φ (f i)) ≤ C`. -/
theorem finite_setOf_map_le {ι : Type*} {s : Set ι} {f : ι → H} {φ : H →+ H'}
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hfin : ∀ C : ℝ, {i ∈ s | N (f i) ≤ C}.Finite)
    (C : ℝ) : {i ∈ s | N' (φ (f i)) ≤ C}.Finite := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  refine (hfin (C / c)).subset fun i hi => ⟨hi.1, (le_div_iff₀' hc).2 ?_⟩
  rw [← hcφ]
  exact hi.2

/-- The identity rescales periods by `1`. -/
theorem exists_period_rescale_id : ∃ c > 0, ∀ h, N (AddMonoidHom.id H h) = c * N h :=
  ⟨1, one_pos, fun h => (one_mul (N h)).symm⟩

/-- If `φ` rescales periods by `c` and `φ'` by `c'`, then `φ'.comp φ` rescales them by `c' * c`. -/
theorem exists_period_rescale_comp {φ : H →+ H'} {φ' : H' →+ H''}
    (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hφ' : ∃ c > 0, ∀ h, N'' (φ' h) = c * N' h) :
    ∃ c > 0, ∀ h, N'' (φ'.comp φ h) = c * N h := by
  obtain ⟨c, hc, hφ⟩ := hφ
  obtain ⟨c', hc', hφ'⟩ := hφ'
  exact ⟨c' * c, mul_pos hc' hc, fun h => by rw [AddMonoidHom.comp_apply, hφ', hφ, mul_assoc]⟩

/-- A homomorphism that rescales periods by a positive factor sends elements of positive period to
elements of positive period. -/
theorem period_pos_of_rescale {φ : H →+ H'} (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) {h : H}
    (hh : 0 < N h) : 0 < N' (φ h) := by
  obtain ⟨c, hc, hcφ⟩ := hφ
  rw [hcφ]
  exact mul_pos hc hh

/-- If an additive equivalence rescales periods by a positive factor `c`, its inverse rescales
them by `c⁻¹`. -/
theorem period_rescale_symm {e : H ≃+ H'} {c : ℝ} (hc : 0 < c)
    (hcN : ∀ h, N' (e h) = c * N h) (h' : H') :
    N (e.symm h') = c⁻¹ * N' h' := by
  have h := hcN (e.symm h')
  rw [e.apply_symm_apply] at h
  rw [h, inv_mul_cancel_left₀ hc.ne']

/-- The inverse of an additive equivalence that rescales periods positively also rescales
periods positively. -/
theorem exists_period_rescale_symm {e : H ≃+ H'}
    (he : ∃ c > 0, ∀ h, N' (e h) = c * N h) :
    ∃ c > 0, ∀ h', N (e.symm h') = c * N' h' := by
  obtain ⟨c, hc, hcN⟩ := he
  exact ⟨c⁻¹, inv_pos.mpr hc, period_rescale_symm hc hcN⟩

/-- Successive additive equivalences rescaling periods positively have a composite that also
rescales periods positively. -/
theorem exists_period_rescale_trans {e : H ≃+ H'} {e' : H' ≃+ H''}
    (he : ∃ c > 0, ∀ h, N' (e h) = c * N h)
    (he' : ∃ c > 0, ∀ h, N'' (e' h) = c * N' h) :
    ∃ c > 0, ∀ h, N'' ((e.trans e') h) = c * N h := by
  simpa only [AddEquiv.trans_apply, AddMonoidHom.comp_apply,
    AddEquiv.coe_toAddMonoidHom] using
    exists_period_rescale_comp (φ := e.toAddMonoidHom) (φ' := e'.toAddMonoidHom)
      (by simpa only [AddEquiv.coe_toAddMonoidHom] using he)
      (by simpa only [AddEquiv.coe_toAddMonoidHom] using he')

variable [AddMonoid R] [AddCommMonoid S] [AddCommMonoid T]

/-- The pushforward of a Novikov series along a coefficient map `ρ` and an exponent homomorphism
`φ` rescaling periods by a positive constant: the coefficient at `h'` is the sum of the images
under `ρ` of the coefficients at the exponents `h` with `φ h = h'`. -/
def map (ρ : R →+ S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) :
    NovikovSeries R H N →+ NovikovSeries S H' N' where
  toFun a := countSeries (N := N') φ (fun h => ρ (a.coeff h))
    (finite_setOf_map_ne_zero_and_lt (e := id) ρ φ hφ a.finite_lt)
  map_zero' := by
    ext h'
    rw [coeff_countSeries, coeff_zero]
    exact finsum_mem_eq_zero_of_forall_eq_zero fun h _ => by rw [coeff_zero, map_zero]
  map_add' a b := by
    ext h'
    rw [coeff_add, coeff_countSeries, coeff_countSeries, coeff_countSeries]
    refine (finsum_mem_congr rfl fun h _ => map_add ρ _ _).trans (finsum_mem_add_distrib'
      ((a.finite_support_inter_preimage_singleton hφ h').subset fun h hh => ?_)
      ((b.finite_support_inter_preimage_singleton hφ h').subset fun h hh => ?_)) <;>
    exact ⟨mem_support.2 fun hab => hh.2 (by simp [hab]), hh.1⟩

variable (ρ : R →+ S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- The coefficient of a pushforward at `h'` is the sum of the images under `ρ` of the
coefficients at the exponents in the fibre of `φ` over `h'`. -/
theorem coeff_map (a : NovikovSeries R H N) (h' : H') :
    (map ρ φ hφ a).coeff h' = ∑ᶠ h ∈ φ ⁻¹' {h'}, ρ (a.coeff h) :=
  coeff_countSeries h'

/-- A coefficient of a pushforward is the sum over any finite set of exponents in the fibre
containing the exponents of nonzero coefficient there. -/
theorem coeff_map_eq_sum (a : NovikovSeries R H N) {h' : H'} (s : Finset H)
    (hs : a.support ∩ φ ⁻¹' {h'} ⊆ s) (hsφ : ∀ h ∈ s, φ h = h') :
    (map ρ φ hφ a).coeff h' = ∑ h ∈ s, ρ (a.coeff h) := by
  classical
  rw [← Finset.filter_true_of_mem hsφ]
  exact coeff_countSeries_eq_sum s fun h hh hρ =>
    hs ⟨mem_support.2 fun ha => hρ (by rw [ha, map_zero]), hh⟩

/-- Every exponent of nonzero coefficient of a pushforward is the image of an exponent of nonzero
coefficient. -/
theorem support_map_subset (a : NovikovSeries R H N) : (map ρ φ hφ a).support ⊆ φ '' a.support :=
  support_countSeries_subset.trans <| image_mono fun _ hh =>
    mem_support.2 fun ha => hh (by rw [ha, map_zero])

/-- A pushforward has zero coefficient outside the range of the exponent homomorphism. -/
theorem coeff_map_eq_zero_of_notMem_range (a : NovikovSeries R H N) {h' : H'}
    (hh' : h' ∉ range φ) : (map ρ φ hφ a).coeff h' = 0 := by
  by_contra hne
  obtain ⟨h, -, rfl⟩ := support_map_subset ρ φ hφ a (mem_support.2 hne)
  exact hh' ⟨h, rfl⟩

/-- If `h` is the only exponent of nonzero coefficient in its fibre, the pushforward moves the
coefficient at `h` to `φ h`. -/
theorem coeff_map_of_support_inter_subset_singleton (a : NovikovSeries R H N) {h : H}
    (hs : a.support ∩ φ ⁻¹' {φ h} ⊆ {h}) : (map ρ φ hφ a).coeff (φ h) = ρ (a.coeff h) := by
  rw [coeff_map_eq_sum ρ φ hφ a {h} (fun g hg => Finset.mem_singleton.2 (hs hg))
    fun g hg => by rw [Finset.mem_singleton.1 hg], Finset.sum_singleton]

include hφ in
private theorem exists_lift_of_rightInverse (σ : H' → H) (hσ : RightInverse σ φ)
    (b : NovikovSeries S H' N') (f : H' → R)
    (hf₀ : ∀ h', b.coeff h' = 0 → f h' = 0) :
    ∃ a : NovikovSeries R H N, (∀ h', a.coeff (σ h') = f h') ∧ a.support ⊆ range σ := by
  classical
  obtain ⟨c, hc, hcφ⟩ := hφ
  have hσ_supp (h : H) (hh : extend σ f 0 h ≠ 0) : ∃ h', σ h' = h := by
    by_contra hσh
    exact hh (extend_apply' f (fun _ => 0) h hσh)
  let a : NovikovSeries R H N :=
    { coeff := extend σ f 0
      finite_lt C := by
        refine ((b.finite_lt (c * C)).image σ).subset ?_
        rintro h ⟨hh, hC⟩
        obtain ⟨h', rfl⟩ := hσ_supp h hh
        rw [hσ.injective.extend_apply] at hh
        refine ⟨h', ⟨fun hb => hh (hf₀ h' hb), ?_⟩, rfl⟩
        have hp := hcφ (σ h')
        rw [hσ h'] at hp
        exact hp.trans_lt (mul_lt_mul_of_pos_left hC hc) }
  exact ⟨a, hσ.injective.extend_apply f 0, fun h hh => hσ_supp h (mem_support.1 hh)⟩

/-- Pushforward along surjective coefficient and exponent maps is surjective. The exponent
map may have infinite kernel and the period maps need not be injective or discrete. -/
theorem map_surjective (hρ : Surjective ρ) (hφs : Surjective φ) : Surjective (map ρ φ hφ) := by
  classical
  obtain ⟨σ, hσ⟩ := hφs.hasRightInverse
  obtain ⟨τ, hτ⟩ := hρ.hasRightInverse
  intro b
  let f : H' → R := fun h => if b.coeff h = 0 then 0 else τ (b.coeff h)
  have hf (h : H') : ρ (f h) = b.coeff h := by
    simp only [f]
    split_ifs with h
    · simp [h]
    · exact hτ _
  obtain ⟨a, ha, hs⟩ := exists_lift_of_rightInverse φ hφ σ hσ b f
    (fun h hh => by simp [f, hh])
  refine ⟨a, ?_⟩
  ext h'
  rw [← hσ h', coeff_map_of_support_inter_subset_singleton ρ φ _ a ?_]
  · rw [ha, hf, hσ h']
  · rintro h ⟨hh, heq⟩
    obtain ⟨k, rfl⟩ := hs hh
    simp only [mem_preimage, mem_singleton_iff] at heq
    rw [hσ k, hσ h'] at heq
    exact congrArg σ heq

/-- Along an injective exponent homomorphism, the pushforward moves each coefficient to the image
exponent. -/
@[simp]
theorem coeff_map_of_injective (hinj : Injective φ) (a : NovikovSeries R H N) (h : H) :
    (map ρ φ hφ a).coeff (φ h) = ρ (a.coeff h) :=
  coeff_map_of_support_inter_subset_singleton ρ φ hφ a fun _ hg => hinj hg.2

/-- The pushforward along the identity of exponents applies the coefficient map to each
coefficient. -/
@[simp]
theorem coeff_map_id_right (a : NovikovSeries R H N) (h : H) :
    (map ρ (AddMonoidHom.id H) exists_period_rescale_id a).coeff h = ρ (a.coeff h) :=
  coeff_map_of_injective ρ _ _ injective_id a h

/-- Pushforward along injective coefficient and exponent maps is injective. -/
theorem map_injective (hρ : Injective ρ) (hinj : Injective φ) : Injective (map ρ φ hφ) :=
  fun a b hab => ext fun h => hρ <| by
    rw [← coeff_map_of_injective ρ φ hφ hinj, hab, coeff_map_of_injective ρ φ hφ hinj]

/-- Let `φ` be injective and let the exponents of nonzero coefficient of `b` lie in the range of
`φ`. If `ρ (a.coeff h) = b.coeff (φ h)` for every `h`, then `b` is the pushforward of `a`. -/
theorem map_eq_of_support_subset (hinj : Injective φ) {a : NovikovSeries R H N}
    {b : NovikovSeries S H' N'} (hb : b.support ⊆ range φ)
    (hab : ∀ h, ρ (a.coeff h) = b.coeff (φ h)) : map ρ φ hφ a = b := by
  ext h'
  by_cases hh' : h' ∈ range φ
  · obtain ⟨h, rfl⟩ := hh'
    rw [coeff_map_of_injective _ _ _ hinj, hab]
  · rw [coeff_map_eq_zero_of_notMem_range _ _ _ _ hh', eq_comm]
    by_contra hb'
    exact hh' (hb (mem_support.2 hb'))

/-- The pushforward sends a series vanishing below the period cutoff `C` to a series vanishing
below `c * C`, where `c` is the period rescaling factor of `φ`. -/
theorem coeff_map_eq_zero_of_lt {c C : ℝ} (hc : 0 ≤ c) (hcφ : ∀ h, N' (φ h) = c * N h)
    {a : NovikovSeries R H N} (ha : ∀ h, N h < C → a.coeff h = 0) {h' : H'}
    (hh' : N' h' < c * C) : (map ρ φ hφ a).coeff h' = 0 := by
  by_contra hne
  obtain ⟨h, hh, rfl⟩ := support_map_subset ρ φ hφ a (mem_support.2 hne)
  rw [hcφ] at hh'
  exact mem_support.1 hh (ha h (lt_of_not_ge fun hCh => hh'.not_ge
    (mul_le_mul_of_nonneg_left hCh hc)))

/-- Pushing forward along the identity coefficient map and the identity exponent homomorphism is
the identity. -/
@[simp]
theorem map_id {M : Type*} [AddCommMonoid M] :
    map (AddMonoidHom.id M) (AddMonoidHom.id H) exists_period_rescale_id =
      AddMonoidHom.id (NovikovSeries M H N) := by
  ext a h
  exact coeff_map_id_right _ a h

/-- The pushforward along composite coefficient and exponent maps is the composite of the
pushforwards. -/
@[simp]
theorem map_map (ρ' : S →+ T) (φ' : H' →+ H'') (hφ' : ∃ c > 0, ∀ h, N'' (φ' h) = c * N' h)
    (a : NovikovSeries R H N) :
    map ρ' φ' hφ' (map ρ φ hφ a) =
      map (ρ'.comp ρ) (φ'.comp φ) (exists_period_rescale_comp hφ hφ') a := by
  classical
  ext h''
  have hφφ' := exists_period_rescale_comp hφ hφ'
  set t := (a.finite_support_inter_preimage_singleton hφφ' h'').toFinset
  have ht : ∀ h, h ∈ t ↔ a.coeff h ≠ 0 ∧ φ' (φ h) = h'' := fun h => by
    simp [t, mem_support]
  rw [coeff_map_eq_sum ρ' φ' hφ' _ (t.image φ) ?_ ?_,
    coeff_map_eq_sum (ρ'.comp ρ) (φ'.comp φ) hφφ' a t
      (fun h hh => (ht h).2 ⟨mem_support.1 hh.1, hh.2⟩) fun h hh => ((ht h).1 hh).2,
    ← Finset.sum_fiberwise_of_maps_to (g := φ) fun h hh => Finset.mem_image_of_mem φ hh]
  · refine Finset.sum_congr rfl fun h' hh' => ?_
    rw [coeff_map_eq_sum ρ φ hφ a (t.filter fun h => φ h = h') ?_ fun h hh =>
      (Finset.mem_filter.1 hh).2, map_sum]
    · simp only [AddMonoidHom.comp_apply]
    · rintro h ⟨hh, hφh⟩
      obtain ⟨g, hg, hgh'⟩ := Finset.mem_image.1 hh'
      refine Finset.mem_filter.2 ⟨(ht h).2 ⟨mem_support.1 hh, ?_⟩, hφh⟩
      rw [(hφh : φ h = h'), ← hgh']
      exact ((ht g).1 hg).2
  · rintro h' ⟨hh', rfl⟩
    obtain ⟨h, hh, rfl⟩ := support_map_subset ρ φ hφ a hh'
    exact Finset.mem_image_of_mem φ ((ht h).2 ⟨mem_support.1 hh, rfl⟩)
  · intro h' hh'
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.1 hh'
    exact ((ht h).1 hh).2

/-- The pushforward of a finitely supported series is the pushforward of the group ring, along
`ρ` on coefficients and along `φ` on exponents. -/
@[simp]
theorem map_ofFinsupp (f : H →₀ R) :
    map ρ φ hφ (ofFinsupp f) =
      ofFinsupp (Finsupp.mapDomain φ (Finsupp.mapRange ρ ρ.map_zero f)) := by
  classical
  induction f using Finsupp.induction_linear with
  | zero => simp
  | add f g hf hg => simp [hf, hg, Finsupp.mapRange_add, Finsupp.mapDomain_add]
  | single h r =>
    ext h'
    rw [Finsupp.mapRange_single, Finsupp.mapDomain_single, coeff_ofFinsupp]
    have hs : (ofFinsupp (N := N) (Finsupp.single h r)).support ⊆ {h} := by
      rw [support_ofFinsupp, ← Finset.coe_singleton, Finset.coe_subset]
      exact Finsupp.support_single_subset
    by_cases hh : φ h = h'
    · subst hh
      rw [coeff_map_of_support_inter_subset_singleton ρ φ hφ _ (inter_subset_left.trans hs),
        coeff_ofFinsupp, Finsupp.single_eq_same, Finsupp.single_eq_same]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hh), coeff_map_eq_sum ρ φ hφ _ ∅ ?_ (by simp),
        Finset.sum_empty]
      rintro g ⟨hg, hφg⟩
      exact absurd (by rw [← mem_singleton_iff.1 (hs hg)]; exact hφg) hh

/-- The pushforward of the monomial `r e^g` is the monomial `ρ r e^(φ g)`. -/
@[simp]
theorem map_single (g : H) (r : R) : map ρ φ hφ (single g r) = single (φ g) (ρ r) := by
  rw [← ofFinsupp_single, map_ofFinsupp, Finsupp.mapRange_single, Finsupp.mapDomain_single,
    ofFinsupp_single]

end Map

section Geometric

variable [AddGroup H] [AddGroup H'] {N : H →+ ℝ} {N' : H' →+ ℝ} [AddMonoid R] [AddCommMonoid S]
  (ρ : R →+ S) (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)

/-- **The pushforward of a geometric series is a geometric series.** Pushing `∑ₖ r e^(k h)` forward
along `φ` gives `∑ₖ ρ r e^(k φ h)`: the period of `φ h` is positive, so the multiples of `h` lie
in distinct fibres of `φ`. -/
@[simp]
theorem map_geometric {h : H} (hh : 0 < N h) (r : R) :
    map ρ φ hφ (geometric N hh r) =
      geometric N' (period_pos_of_rescale hφ hh) (ρ r) := by
  have hh' := period_pos_of_rescale hφ hh
  ext g'
  rw [coeff_geometric]
  by_cases hg' : g' ∈ range fun k : ℕ => k • φ h
  · obtain ⟨k, rfl⟩ := hg'
    rw [indicator_of_mem (mem_range_self k)]
    dsimp only
    rw [← map_nsmul, coeff_map_of_support_inter_subset_singleton ρ φ hφ _ ?_, coeff_geometric,
      indicator_of_mem (mem_range_self k)]
    rintro g ⟨hg, hφg⟩
    rw [mem_support, coeff_geometric] at hg
    obtain ⟨j, rfl⟩ := mem_of_indicator_ne_zero hg
    simp only [mem_preimage, mem_singleton_iff, map_nsmul] at hφg
    rw [mem_singleton_iff, (N'.nsmul_left_injective_of_map_ne_zero hh'.ne' hφg : j = k)]
  · rw [indicator_of_notMem hg']
    by_contra hne
    obtain ⟨g, hg, rfl⟩ := support_map_subset ρ φ hφ _ (mem_support.2 hne)
    rw [mem_support, coeff_geometric] at hg
    obtain ⟨j, rfl⟩ := mem_of_indicator_ne_zero hg
    exact hg' ⟨j, (map_nsmul φ j h).symm⟩

end Geometric

section Comap

variable [AddGroup H] {N : H →+ ℝ} [AddMonoid R]

section Restriction

variable [AddZeroClass H'] {N' : H' →+ ℝ}

/-- The restriction of a Novikov series along an exponent homomorphism `φ` with finite kernel
rescaling periods by a positive constant: the coefficient at `h` is the coefficient at `φ h`. -/
def comap (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h)
    (hker : (φ.ker : Set H).Finite) : NovikovSeries R H' N' →+ NovikovSeries R H N where
  toFun b :=
    { coeff h := b.coeff (φ h)
      finite_lt C := by
        obtain ⟨c, hc, hcφ⟩ := hφ
        have := hker.to_subtype
        exact ((b.finite_lt (c * C)).preimage' fun h' _ => finite_coe_iff.1 (φ.finite_fiber h')
          ).subset fun h hh => ⟨hh.1, (hcφ h).symm ▸ mul_lt_mul_of_pos_left hh.2 hc⟩ }
  map_zero' := rfl
  map_add' _ _ := rfl

variable (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hker : (φ.ker : Set H).Finite)

/-- The coefficient of a restriction at `h` is the coefficient of the series at `φ h`. -/
@[simp]
theorem coeff_comap (b : NovikovSeries R H' N') (h : H) :
    (comap φ hφ hker b).coeff h = b.coeff (φ h) := by
  rfl

/-- The exponents of nonzero coefficient of a restriction are the preimages of those of the
series. -/
@[simp]
theorem support_comap (b : NovikovSeries R H' N') :
    (comap φ hφ hker b).support = φ ⁻¹' b.support := by
  ext
  simp

/-- The restriction sends a series vanishing below the period cutoff `c * C` to a series
vanishing below `C`, where `c > 0` is the period rescaling factor of `φ`. -/
theorem coeff_comap_eq_zero_of_lt {c C : ℝ} (hc : 0 < c) (hcφ : ∀ h, N' (φ h) = c * N h)
    {b : NovikovSeries R H' N'} (hb : ∀ h', N' h' < c * C → b.coeff h' = 0) {h : H}
    (hh : N h < C) : (comap φ hφ hker b).coeff h = 0 :=
  hb _ ((hcφ h).symm ▸ mul_lt_mul_of_pos_left hh hc)

/-- Restricting the monomial `r e^(φ h)` along an injective `φ` gives the monomial `r e^h`. -/
@[simp]
theorem comap_single_of_injective (hinj : Injective φ) (h : H) (r : R) :
    comap φ hφ hker (single (φ h) r) = single h r := by
  ext g
  rw [coeff_comap]
  by_cases hg : g = h
  · rw [hg, coeff_single_same, coeff_single_same]
  · rw [coeff_single_of_ne (hinj.ne hg) r, coeff_single_of_ne hg r]

/-- Restricting a monomial whose exponent is not in the range of `φ` gives zero. -/
@[simp]
theorem comap_single_of_notMem_range {g : H'} (hg : g ∉ Set.range φ) (r : R) :
    comap φ hφ hker (single g r) = 0 := by
  ext h
  rw [coeff_comap, coeff_zero, coeff_single_of_ne (fun hh => hg ⟨h, hh⟩) r]

/-- Restricting along the identity exponent homomorphism is the identity. -/
@[simp]
theorem comap_id :
    comap (AddMonoidHom.id H) exists_period_rescale_id (by simp [AddMonoidHom.ker_id]) =
      AddMonoidHom.id (NovikovSeries R H N) := by
  ext
  simp

/-- Restricting a pushforward along an injective exponent homomorphism gives back the series with
the coefficient map applied to its coefficients. -/
theorem comap_map_of_injective [AddCommMonoid S] (ρ : R →+ S) (hinj : Injective φ)
    (a : NovikovSeries R H N) :
    comap φ hφ hker (map ρ φ hφ a) = map ρ (AddMonoidHom.id H) exists_period_rescale_id a := by
  ext h
  rw [coeff_comap, coeff_map_of_injective _ _ _ hinj, coeff_map_id_right]

/-- **A series supported in the range of an injective homomorphism is the pushforward of its
restriction.** If the exponents of nonzero coefficient of `b` lie in the range of an injective
`φ`, then pushing the restriction of `b` along `φ` forward gives back `b`. -/
theorem map_comap_of_support_subset {M : Type*} [AddCommMonoid M] (hinj : Injective φ)
    {b : NovikovSeries M H' N'} (hb : b.support ⊆ range φ) :
    map (AddMonoidHom.id M) φ hφ (comap φ hφ hker b) = b :=
  map_eq_of_support_subset _ φ hφ hinj hb fun h => by
    rw [AddMonoidHom.id_apply, coeff_comap]

end Restriction

section Composition

variable [AddGroup H'] [AddZeroClass H''] {N' : H' →+ ℝ} {N'' : H'' →+ ℝ}
variable (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (hker : (φ.ker : Set H).Finite)

/-- The restriction along a composite exponent homomorphism is the composite of the
restrictions. -/
@[simp]
theorem comap_comap (φ' : H' →+ H'') (hφ' : ∃ c > 0, ∀ h, N'' (φ' h) = c * N' h)
    (hker' : (φ'.ker : Set H').Finite) (b : NovikovSeries R H'' N'') :
    comap φ hφ hker (comap φ' hφ' hker' b) =
      comap (φ'.comp φ) (exists_period_rescale_comp hφ hφ') (φ'.finite_ker_comp φ hker' hker)
        b := by
  ext
  simp

end Composition

end Comap

section LinearEquiv

variable [AddZeroClass H] {N : H →+ ℝ} [Semiring R] {V W : Type*} [AddCommMonoid V]
  [Module R V] [AddCommMonoid W] [Module R W]

/-- A linear equivalence of coefficients, applied coefficientwise to Novikov series: the
pushforward `TauCeti.NovikovSeries.map` along `e` and the identity of exponents, which is linear
for the ground-ring actions. -/
def mapLinearEquiv (e : V ≃ₗ[R] W) : NovikovSeries V H N ≃ₗ[R] NovikovSeries W H N where
  toFun := map e.toAddEquiv.toAddMonoidHom (AddMonoidHom.id H) exists_period_rescale_id
  invFun := map e.symm.toAddEquiv.toAddMonoidHom (AddMonoidHom.id H) exists_period_rescale_id
  left_inv v := by ext h; simp
  right_inv w := by ext h; simp
  map_add' := map_add _
  map_smul' c v := by ext h; simp

/-- `mapLinearEquiv e` is the pushforward along `e` and the identity of exponents. -/
theorem mapLinearEquiv_apply (e : V ≃ₗ[R] W) (v : NovikovSeries V H N) :
    mapLinearEquiv e v =
      map e.toAddEquiv.toAddMonoidHom (AddMonoidHom.id H) exists_period_rescale_id v := by
  ext h
  simp [mapLinearEquiv]

/-- The coefficients of `mapLinearEquiv e v` are the images under `e` of those of `v`. -/
@[simp]
theorem coeff_mapLinearEquiv (e : V ≃ₗ[R] W) (v : NovikovSeries V H N) (h : H) :
    (mapLinearEquiv e v).coeff h = e (v.coeff h) := by
  simp [mapLinearEquiv]

/-- A coefficient of `mapLinearEquiv e v` vanishes exactly when that of `v` does, so the two series
have the same support. -/
theorem coeff_mapLinearEquiv_eq_zero_iff (e : V ≃ₗ[R] W) (v : NovikovSeries V H N) (h : H) :
    (mapLinearEquiv e v).coeff h = 0 ↔ v.coeff h = 0 := by
  rw [coeff_mapLinearEquiv, LinearEquiv.map_eq_zero_iff]

/-- The coefficients of `(mapLinearEquiv e).symm w` are the images under `e.symm` of those of
`w`. -/
@[simp]
theorem coeff_mapLinearEquiv_symm (e : V ≃ₗ[R] W) (w : NovikovSeries W H N) (h : H) :
    ((mapLinearEquiv e).symm w).coeff h = e.symm (w.coeff h) := by
  simp [mapLinearEquiv]

/-- **Coefficientwise linear equivalences commute with pushforward of exponents.** Applying `e` to
the coefficients of a series and then pushing it forward along `φ` is pushing it forward and then
applying `e`. -/
theorem map_mapLinearEquiv {H' : Type*} [AddZeroClass H'] {N' : H' →+ ℝ} (e : V ≃ₗ[R] W)
    (φ : H →+ H') (hφ : ∃ c > 0, ∀ h, N' (φ h) = c * N h) (v : NovikovSeries V H N) :
    map (AddMonoidHom.id W) φ hφ (mapLinearEquiv e v) =
      mapLinearEquiv e (map (AddMonoidHom.id V) φ hφ v) := by
  rw [mapLinearEquiv_apply, mapLinearEquiv_apply, map_map, map_map]
  simp only [AddMonoidHom.id_comp, AddMonoidHom.comp_id]

variable {ι : Type*} [Finite ι] {M : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, Module R (M i)]

variable (R) in
/-- Novikov series with coefficients in a finite product are families of Novikov series. -/
def piLinearEquiv : NovikovSeries (∀ i, M i) H N ≃ₗ[R] (∀ i, NovikovSeries (M i) H N) where
  toFun v i :=
    { coeff h := v.coeff h i
      finite_lt C := (v.finite_lt C).subset fun h hh =>
        ⟨fun hv => hh.1 (by rw [hv, Pi.zero_apply]), hh.2⟩ }
  invFun v :=
    { coeff h i := (v i).coeff h
      finite_lt C := (Set.finite_iUnion fun i => (v i).finite_lt C).subset fun h hh => by
        obtain ⟨i, hi⟩ := Function.ne_iff.1 hh.1
        exact Set.mem_iUnion.2 ⟨i, hi, hh.2⟩ }
  left_inv v := by ext h i; rfl
  right_inv v := by ext i h; rfl
  map_add' v w := by ext i h; rfl
  map_smul' c v := by ext i h; rfl

/-- The `i`-th series of `piLinearEquiv R v` has the `i`-th components of the coefficients of
`v`. -/
@[simp]
theorem coeff_piLinearEquiv_apply (v : NovikovSeries (∀ i, M i) H N) (i : ι) (h : H) :
    (piLinearEquiv R v i).coeff h = v.coeff h i :=
  (rfl)

/-- The coefficients of `(piLinearEquiv R).symm v` collect the coefficients of the series
`v i`. -/
@[simp]
theorem coeff_piLinearEquiv_symm_apply (v : ∀ i, NovikovSeries (M i) H N) (h : H) (i : ι) :
    ((piLinearEquiv R).symm v).coeff h i = (v i).coeff h :=
  (rfl)

/-- The coordinates of a Novikov series with coefficients in a module with a finite basis: one
Novikov series with scalar coefficients for each basis vector. -/
def basisCoords (b : Module.Basis ι R V) :
    NovikovSeries V H N ≃ₗ[R] (ι → NovikovSeries R H N) :=
  (mapLinearEquiv b.equivFun).trans (piLinearEquiv R)

/-- The `i`-th coordinate series has the `i`-th basis coordinates of the coefficients. -/
@[simp]
theorem coeff_basisCoords (b : Module.Basis ι R V) (v : NovikovSeries V H N) (i : ι) (h : H) :
    (basisCoords b v i).coeff h = b.repr (v.coeff h) i := by
  simp [basisCoords]

/-- A family of scalar series is the coordinates of the series with coefficients
`∑ i, (v i)_h • b i`. -/
@[simp]
theorem coeff_basisCoords_symm [Fintype ι] (b : Module.Basis ι R V)
    (v : ι → NovikovSeries R H N) (h : H) :
    ((basisCoords b).symm v).coeff h = ∑ i, (v i).coeff h • b i := by
  simp [basisCoords, Module.Basis.equivFun_symm_apply]

end LinearEquiv

end NovikovSeries

end TauCeti
