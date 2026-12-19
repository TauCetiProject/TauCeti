/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
module

public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.ClassGroup
public import TauCeti.RingTheory.DedekindDomain.FiniteAdeleRing.Units.LocalPowers
import TauCeti.GroupTheory.FiniteAbelian.Generators

/-!
# Finitely many finite ideles detect the characters unramified outside `S`

Let `R` be a Dedekind domain with fraction field `K` and finite class group, let `S` be a set of
finite places and `m : ℕ`, and write `U^S` for the finite ideles that are local units outside `S`
(`IsDedekindDomain.FiniteAdeleRing.sIntegralUnits`) and `P` for those that are `m`-th powers at the
places of `S` (`IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup`). A homomorphism `θ` on the
finite ideles that is killed by `m`, trivial on `Kˣ`, and trivial on the everywhere-integral units
whose components at `S` are `1` vanishes on the subgroup `A = Kˣ · (P ∩ U^S)`. This subgroup has
index dividing `h · [𝔸_{K,f}ˣ : P]`, `h` the class number. Here, as for `Nat.card` and
`Subgroup.index`, an infinite cardinal or index counts as `0`, so the divisibility always holds
but says nothing unless the class group is finite and `P` has finite index. When they are,
`𝔸_{K,f}ˣ ⧸ A` is a finite abelian group, and lifting a basis of it gives finitely many finite
ideles `p i` and integers `n i ≥ 2` with `∏ n i ∣ h · [𝔸_{K,f}ˣ : P]` such that every such `θ` is
killed by `n i` at `p i`, and is trivial as soon as it vanishes at every `p i`.

This is the idelic half of the detecting points of a totally complex number field. Let `χ` be a
character of its absolute Galois group that is killed by `m` and unramified outside `S`, and let
`θ` be `χ` composed with the Artin map on the finite ideles. Then `θ` is killed by `m`; global
reciprocity makes `θ` trivial on `Kˣ`; and local reciprocity, which identifies the image of the
local units at `v` with the inertia group at `v`, makes `θ` trivial on the local units outside
`S`, so `θ` satisfies the hypotheses above. Since the field has no real places, the archimedean
components `ℂˣ` are connected and the Artin map sends them to `1`, so the surjectivity of the
idelic Artin map onto the abelianization of the Galois group restricts to the finite ideles.
Hence `θ = 1` forces `χ = 1`, and the Artin images of the `p i` detect the characters `χ`. These
reciprocity statements are not used here: they are the input needed to transfer the points to the
Galois side.

The index bound is the product of two divisibilities. Modulo `Kˣ · U^S` the finite ideles are a
quotient of the class group, and `A ∩ U^S ⊇ P ∩ U^S`, so `[A ⊔ U^S : A] = [U^S : A ∩ U^S]`
divides `[U^S : P ∩ U^S]`, which divides `[𝔸_{K,f}ˣ : P]`. That `θ` vanishes on `P ∩ U^S` comes
from a factorization: an idele `x` that is an `m`-th power `r_v ^ m` at each `v ∈ S` and a local
unit outside `S` is `w ^ m · z`, where `w` has components `r_v` at `S` and `1` elsewhere, and `z`
is an everywhere-integral unit with components `1` at `S`. For `m ≠ 0` the roots `r_v` of the
almost everywhere local units `x_v` are themselves almost everywhere local units, so `w` is a finite
idele, even for an infinite set `S`.

## Main results

* `IsDedekindDomain.FiniteAdeleRing.index_range_unitEmbedding_sup_sIntegralUnits_dvd`: the index
  of `Kˣ · U^S` divides the class number.
* `IsDedekindDomain.FiniteAdeleRing.index_range_unitEmbedding_sup_inf_sIntegralUnits_dvd`: for
  every subgroup `N` of the finite ideles, the index of `Kˣ · (N ∩ U^S)` divides the class number
  times the index of `N`.
* `IsDedekindDomain.FiniteAdeleRing.exists_unitsProj_pow_eq_of_mem_localPowerSubgroup`: a finite
  idele that is an `m`-th power at the places of `S` agrees there with the `m`-th power of a
  finite idele whose components outside `S` are `1`.
* `IsDedekindDomain.FiniteAdeleRing.localPowerSubgroup_inf_sIntegralUnits_le`: an idele that is
  an `m`-th power at `S` and a local unit outside `S` is an `m`-th power times an
  everywhere-integral unit with components `1` at `S`.
* `range_unitEmbedding_sup_localPowerSubgroup_inf_sIntegralUnits_le_ker`, in the namespace
  `IsDedekindDomain.FiniteAdeleRing` (its full name is longer than a line): a homomorphism killed
  by `m`, trivial on `Kˣ` and on the everywhere-integral units with components `1` at `S` vanishes
  on `Kˣ · (P ∩ U^S)`.
* `IsDedekindDomain.FiniteAdeleRing.exists_detecting_points_of_le_ker`: for a subgroup `N` of
  finite index, finitely many finite ideles `p i`, with integers `n i ≥ 2` multiplying to a
  divisor of `h · [𝔸_{K,f}ˣ : N]`, detect the homomorphisms vanishing on `Kˣ · (N ∩ U^S)`.
* `IsDedekindDomain.FiniteAdeleRing.exists_detecting_points`: the detecting points for the
  homomorphisms killed by `m`, trivial on `Kˣ`, and trivial on the everywhere-integral units with
  components `1` at `S`, with `∏ n i ∣ h · [𝔸_{K,f}ˣ : P]`.

The index bound and the detecting points are adapted from grh-lean
(https://github.com/lsernau/grh-lean, Apache 2.0, Copyright 2026 Anthropic PBC, commit
`72fead102f663d5c7a407964a13dc0cf9d977207`), file `src/Lib/ClassField/Global/ExistenceTheorem.lean`:
`New.index_map_artinMap_dvd_classNumber_mul_index` and `New.OddPart.exists_detecting_points_hom`.
There, the points lie in the Galois group and the index is that of the image of `A` under the
Artin map; here they are finite ideles, and the hypotheses on `θ` replace the reciprocity laws
that pass between the two.

## References

* J. Neukirch, *Algebraic Number Theory*, Chapter VI, §1 and §6.
* J. S. Milne, *Class Field Theory*, Chapter V, §4 and Chapter VII, §5.
-/

public section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

namespace IsDedekindDomain.FiniteAdeleRing

variable {R : Type*} [CommRing R] [IsDedekindDomain R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### The index of `Kˣ · (N ∩ U^S)` -/

variable (K) in
/-- **The class number bounds the index of `Kˣ · U^S`.** For every set `S` of places, the
principal finite ideles together with the finite ideles that are local units outside `S` have
index dividing the class number: they contain the kernel `Kˣ · 𝒪̂ˣ` of the class-group map. When
the class group is finite this bounds the index by the class number. An infinite cardinal or
index counts as `0` in `Nat.card` and `Subgroup.index`, so with an infinite class group the
statement is trivial. -/
theorem index_range_unitEmbedding_sup_sIntegralUnits_dvd (S : Set (HeightOneSpectrum R)) :
    ((unitEmbedding R K).range ⊔ sIntegralUnits R K S).index ∣ Nat.card (ClassGroup R) := by
  have hle : (toClassGroup R K).ker ≤ (unitEmbedding R K).range ⊔ sIntegralUnits R K S := by
    rw [ker_toClassGroup, ← sIntegralUnits_empty]
    exact sup_le (le_sup_of_le_right (sIntegralUnits_mono R K (Set.empty_subset S))) le_sup_left
  calc ((unitEmbedding R K).range ⊔ sIntegralUnits R K S).index
      ∣ (toClassGroup R K).ker.index := Subgroup.index_dvd_of_le hle
    _ = Nat.card (ClassGroup R) := by
      simp [Subgroup.index_ker, MonoidHom.range_eq_top.2 toClassGroup_surjective]

variable (K) in
/-- **The index of `Kˣ · (N ∩ U^S)`.** For a set `S` of places and a subgroup `N` of the finite
ideles, the principal finite ideles together with the members of `N` that are local units outside
`S` have index dividing the class number times the index of `N`. An infinite cardinal or index
counts as `0` in `Nat.card` and `Subgroup.index`, so the statement is trivial unless the class
group is finite and `N` has finite index. -/
theorem index_range_unitEmbedding_sup_inf_sIntegralUnits_dvd (S : Set (HeightOneSpectrum R))
    (N : Subgroup 𝔸ᶠ[R, K]ˣ) :
    ((unitEmbedding R K).range ⊔ N ⊓ sIntegralUnits R K S).index ∣
      Nat.card (ClassGroup R) * N.index := by
  set U := sIntegralUnits R K S
  set A := (unitEmbedding R K).range ⊔ N ⊓ U
  -- `A ⊔ U` contains `Kˣ · U^S`, whose index divides the class number.
  have hclass : (A ⊔ U).index ∣ Nat.card (ClassGroup R) :=
    (Subgroup.index_dvd_of_le (sup_le_sup_right le_sup_left U)).trans
      (index_range_unitEmbedding_sup_sIntegralUnits_dvd K S)
  -- `A ∩ U` contains `N ∩ U`, so `[U : A ∩ U]` divides `[U : N ∩ U]`, which divides `[𝔸ˣ : N]`.
  have hrel : A.relIndex U ∣ N.index := by
    refine Dvd.dvd.trans ?_ (Subgroup.relIndex_dvd_index_of_normal N U)
    rw [← Subgroup.inf_relIndex_right N]
    exact Subgroup.relIndex_dvd_of_le_left _ le_sup_right
  calc A.index = A.relIndex (A ⊔ U) * (A ⊔ U).index :=
        (Subgroup.relIndex_mul_index le_sup_left).symm
    _ = (A ⊔ U).index * A.relIndex U := by rw [Subgroup.relIndex_sup_left, mul_comm]
    _ ∣ Nat.card (ClassGroup R) * N.index := mul_dvd_mul hclass hrel

variable (K) in
/-- For a finite class group and a subgroup `N` of finite index, `Kˣ · (N ∩ U^S)` has finite
index in the finite ideles. -/
theorem finiteIndex_range_unitEmbedding_sup_inf_sIntegralUnits [Finite (ClassGroup R)]
    (S : Set (HeightOneSpectrum R)) (N : Subgroup 𝔸ᶠ[R, K]ˣ) [N.FiniteIndex] :
    ((unitEmbedding R K).range ⊔ N ⊓ sIntegralUnits R K S).FiniteIndex :=
  ⟨ne_zero_of_dvd_ne_zero (mul_ne_zero Nat.card_pos.ne' Subgroup.FiniteIndex.index_ne_zero)
    (index_range_unitEmbedding_sup_inf_sIntegralUnits_dvd K S N)⟩

/-! ### Local powers at `S` that are local units outside `S` -/

/-- **`m`-th roots at the places of `S`.** If a finite idele `x` is an `m`-th power at every place
of `S`, there is a finite idele `w` whose `m`-th power agrees with `x` at the places of `S` and
whose components outside `S` are `1`. The set `S` need not be finite: for `m ≠ 0`, at the almost
all places where `x` is a local unit, so are the chosen local roots. -/
theorem exists_unitsProj_pow_eq_of_mem_localPowerSubgroup {S : Set (HeightOneSpectrum R)}
    {m : ℕ} {x : 𝔸ᶠ[R, K]ˣ} (hx : x ∈ localPowerSubgroup K S m) :
    ∃ w : 𝔸ᶠ[R, K]ˣ, (∀ v ∈ S, unitsProj K v w ^ m = unitsProj K v x) ∧
      ∀ v ∉ S, unitsProj K v w = 1 := by
  classical
  have hx' (v : HeightOneSpectrum R) (hv : v ∈ S) : ∃ y, y ^ m = unitsProj K v x := by
    simpa only [MonoidHom.mem_range, powMonoidHom_apply] using mem_localPowerSubgroup_iff.1 hx v hv
  rcases eq_or_ne m 0 with rfl | hm
  · -- For `m = 0` the components of `x` at `S` are `1`.
    refine ⟨1, fun v hv ↦ ?_, fun v _ ↦ map_one _⟩
    obtain ⟨y, hy⟩ := hx' v hv
    simpa using hy
  choose! r hr using hx'
  -- The idele `w` with components `r v` at `S` and `1` elsewhere.
  let r' (v : HeightOneSpectrum R) : (v.adicCompletion K)ˣ := if v ∈ S then r v else 1
  have hr' (v : HeightOneSpectrum R) : Valued.v ((x : 𝔸ᶠ[R, K]) v) = 1 →
      Valued.v ((r' v : (v.adicCompletion K)ˣ) : v.adicCompletion K) = 1 := by
    intro hxv
    by_cases hv : v ∈ S
    · rw [← coe_unitsProj_apply, ← hr v hv] at hxv
      simpa [r', hv, hm] using hxv
    · simp only [r', ite_eq_right hv, Units.val_one, map_one]
  let w : 𝔸ᶠ[R, K]ˣ := (unitsContinuousMulEquiv R K).symm ⟨r', by
    filter_upwards [eventually_valued_coe_units_apply_eq_one x] with v hv
    exact adicCompletionIntegers.mem_units_iff_valued_eq_one.2 (hr' v hv)⟩
  have hw (v : HeightOneSpectrum R) : unitsProj K v w = r' v :=
    Units.ext <| (coe_unitsProj_apply v w).trans <|
      (unitsContinuousMulEquiv_symm_apply_apply _ v).trans
        (congrArg Units.val (RestrictedProduct.mk_apply _ _ r' _ v))
  exact ⟨w, fun v hv ↦ by simp [hw, r', hv, hr v hv], fun v hv ↦ by simp [hw, r', hv]⟩

variable (K) in
/-- **Splitting off the `m`-th powers at `S`.** A finite idele that is an `m`-th power at every
place of `S` and a local unit at every place outside `S` is the `m`-th power of a finite idele
times an everywhere-integral unit whose components at the places of `S` are `1`. The set `S` need
not be finite. -/
theorem localPowerSubgroup_inf_sIntegralUnits_le (S : Set (HeightOneSpectrum R)) (m : ℕ) :
    localPowerSubgroup K S m ⊓ sIntegralUnits R K S ≤
      (powMonoidHom m : 𝔸ᶠ[R, K]ˣ →* 𝔸ᶠ[R, K]ˣ).range ⊔
        integralUnits R K ⊓ ⨅ v ∈ S, (unitsProj K v).ker := by
  intro x hx
  obtain ⟨hxP, hxU⟩ := Subgroup.mem_inf.1 hx
  obtain ⟨w, hwS, hw⟩ := exists_unitsProj_pow_eq_of_mem_localPowerSubgroup hxP
  -- `x = w ^ m · z` with `z` an everywhere-integral unit with components `1` at `S`.
  have hz (v : HeightOneSpectrum R) (hv : v ∈ S) : unitsProj K v ((w ^ m)⁻¹ * x) = 1 := by
    simp [map_mul, map_inv, map_pow, hwS v hv]
  have hz' (v : HeightOneSpectrum R) (hv : v ∉ S) :
      unitsProj K v ((w ^ m)⁻¹ * x) = unitsProj K v x := by
    simp [map_mul, map_inv, map_pow, hw v hv]
  rw [← mul_inv_cancel_left (w ^ m) x]
  refine Subgroup.mul_mem_sup (MonoidHom.mem_range.2 ⟨w, rfl⟩) (Subgroup.mem_inf.2
    ⟨mem_integralUnits_iff.2 fun v ↦ ?_, Subgroup.mem_iInf.2 fun v ↦
      Subgroup.mem_iInf.2 fun hv ↦ MonoidHom.mem_ker.2 (hz v hv)⟩)
  rw [← coe_unitsProj_apply]
  by_cases hv : v ∈ S
  · rw [hz v hv, Units.val_one, map_one]
  · rw [hz' v hv, coe_unitsProj_apply]
    exact (mem_sIntegralUnits_iff.1 hxU) v hv

/-- **Homomorphisms vanishing on `Kˣ · (P ∩ U^S)`.** A homomorphism `θ` on the finite ideles that
is killed by `m`, trivial on the principal finite ideles, and trivial on the everywhere-integral
units whose components at the places of `S` are `1`, vanishes on the principal finite ideles
together with the finite ideles that are `m`-th powers at `S` and local units outside `S`. -/
theorem range_unitEmbedding_sup_localPowerSubgroup_inf_sIntegralUnits_le_ker {M : Type*}
    [Monoid M] {S : Set (HeightOneSpectrum R)} {m : ℕ} {θ : 𝔸ᶠ[R, K]ˣ →* M} (hm : ∀ x, θ x ^ m = 1)
    (hK : ∀ u : Kˣ, θ (unitEmbedding R K u) = 1)
    (hU : ∀ x ∈ integralUnits R K, (∀ v ∈ S, unitsProj K v x = 1) → θ x = 1) :
    (unitEmbedding R K).range ⊔ localPowerSubgroup K S m ⊓ sIntegralUnits R K S ≤ θ.ker := by
  refine sup_le ((MonoidHom.range_le_ker_iff _ _).2 (MonoidHom.ext hK))
    ((localPowerSubgroup_inf_sIntegralUnits_le K S m).trans (sup_le ?_ ?_))
  · exact (MonoidHom.range_le_ker_iff _ _).2 (MonoidHom.ext fun y ↦ by simp [hm])
  · intro x hx
    obtain ⟨hxI, hxS⟩ := Subgroup.mem_inf.1 hx
    refine MonoidHom.mem_ker.2 (hU x hxI fun v hv ↦ ?_)
    exact MonoidHom.mem_ker.1 (Subgroup.mem_iInf.1 (Subgroup.mem_iInf.1 hxS v) hv)

/-! ### Detecting points -/

variable (K) in
/-- **Finitely many finite ideles detect the homomorphisms vanishing on `Kˣ · (N ∩ U^S)`.** For a
finite class group, a set `S` of places and a subgroup `N` of finite index of the finite ideles,
there are finitely many finite ideles `p i` and integers `n i ≥ 2` with `∏ n i` dividing the class
number times the index of `N`, such that every homomorphism `θ` from the finite ideles to a monoid
that vanishes on the principal finite ideles together with the members of `N` that are local
units outside `S` satisfies `θ (p i) ^ n i = 1`, and is trivial if `θ (p i) = 1` for all `i`. -/
theorem exists_detecting_points_of_le_ker [Finite (ClassGroup R)] (S : Set (HeightOneSpectrum R))
    (N : Subgroup 𝔸ᶠ[R, K]ˣ) [N.FiniteIndex] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → 𝔸ᶠ[R, K]ˣ) (n : ι → ℕ),
      (∀ i, 2 ≤ n i) ∧ ∏ i, n i ∣ Nat.card (ClassGroup R) * N.index ∧
        ∀ {M : Type*} [Monoid M] (θ : 𝔸ᶠ[R, K]ˣ →* M),
          (unitEmbedding R K).range ⊔ N ⊓ sIntegralUnits R K S ≤ θ.ker →
            (∀ i, θ (p i) ^ n i = 1) ∧ ((∀ i, θ (p i) = 1) → θ = 1) := by
  have := finiteIndex_range_unitEmbedding_sup_inf_sIntegralUnits K S N
  obtain ⟨ι, _, p, n, hn, hprod, hdet⟩ :=
    Subgroup.exists_pow_eq_one_and_eq_one_of_forall_apply_eq_one_of_le_ker
      ((unitEmbedding R K).range ⊔ N ⊓ sIntegralUnits R K S)
  exact ⟨ι, inferInstance, p, n, hn, hprod ▸ index_range_unitEmbedding_sup_inf_sIntegralUnits_dvd K
    S N, fun θ hθ ↦ hdet θ hθ⟩

variable (K) in
/-- **Detecting points for the finite ideles.** Let the class group be finite, `S` a set of places
and `m : ℕ` such that the finite ideles that are `m`-th powers at the places of `S` have finite
index. There are finitely many finite ideles `p i` and integers `n i ≥ 2` with `∏ n i` dividing the
class number times that index, such that every homomorphism `θ` from the finite ideles to a monoid
that is killed by `m`, trivial on the principal finite ideles, and trivial on the
everywhere-integral units whose components at `S` are `1`, satisfies `θ (p i) ^ n i = 1`, and is
trivial if `θ (p i) = 1` for all `i`. -/
theorem exists_detecting_points [Finite (ClassGroup R)] (S : Set (HeightOneSpectrum R)) (m : ℕ)
    [(localPowerSubgroup K S m).FiniteIndex] :
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → 𝔸ᶠ[R, K]ˣ) (n : ι → ℕ),
      (∀ i, 2 ≤ n i) ∧ ∏ i, n i ∣ Nat.card (ClassGroup R) * (localPowerSubgroup K S m).index ∧
        ∀ {M : Type*} [Monoid M] (θ : 𝔸ᶠ[R, K]ˣ →* M), (∀ x, θ x ^ m = 1) →
          (∀ u : Kˣ, θ (unitEmbedding R K u) = 1) →
          (∀ x ∈ integralUnits R K, (∀ v ∈ S, unitsProj K v x = 1) → θ x = 1) →
            (∀ i, θ (p i) ^ n i = 1) ∧ ((∀ i, θ (p i) = 1) → θ = 1) := by
  obtain ⟨ι, _, p, n, hn, hprod, hdet⟩ :=
    exists_detecting_points_of_le_ker K S (localPowerSubgroup K S m)
  exact ⟨ι, inferInstance, p, n, hn, hprod, fun θ hm hK hU ↦ hdet θ
    (range_unitEmbedding_sup_localPowerSubgroup_inf_sIntegralUnits_le_ker hm hK hU)⟩

end IsDedekindDomain.FiniteAdeleRing
